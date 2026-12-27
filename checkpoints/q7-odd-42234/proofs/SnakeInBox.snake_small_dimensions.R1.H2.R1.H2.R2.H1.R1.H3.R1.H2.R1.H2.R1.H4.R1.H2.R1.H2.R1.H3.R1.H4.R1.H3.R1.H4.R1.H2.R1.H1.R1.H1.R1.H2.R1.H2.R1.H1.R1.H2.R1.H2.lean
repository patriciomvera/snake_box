import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2314775 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (lf 97318121808009) (lf 972891882010476680) (lf 130307900350669)) (node (node (lf 1695903) (lf 3416479) (lf 1695903) (lf 1695903)) (lf 3288703017) (lf 6107603027) (lf 136904835801273)) (node (node (lf 101715631349909) (lf 15301927012) (lf 101715631349909) (lf 101715631349909)) (lf 12819194011) (lf 999920078253801626) (lf 3449251)) (node (node (lf 4362346521) (lf 15301640246) (lf 4362346521) (lf 4362346521)) (lf 9445602264933595480224) (lf 61029808136231) (lf 3162411))) (node (node (node (lf 1351813) (lf 3375461) (lf 1351813) (lf 1351813)) (lf 15772016811) (lf 129206509461699) (lf 8523735143)) (node (node (lf 5570224147) (lf 1187845) (lf 5570224147) (lf 5570224147)) (lf 169328817668132) (lf 121510599237781) (lf 1711436586065690684)) (node (node (lf 14698143899) (lf 1187894) (lf 14698143899) (lf 14698143899)) (lf 16980091037) (lf 140202699612375) (lf 3211535)) (node (node (lf 55528088969251) (lf 119860995244116) (lf 55528088969251) (lf 55528088969251)) (lf 1613893) (lf 16712016103) (lf 3473717))) (node (node (node (lf 237585) (lf 3309933) (lf 237585) (lf 237585)) (lf 12685025453) (lf 15906480331) (lf 140203773485231)) (node (node (lf 116558702747780) (lf 14630821978) (lf 116558702747780) (lf 116558702747780)) (lf 35737953558569) (lf 119311441649815) (lf 1720444884832075838)) (node (node (lf 14832378013) (lf 16644186232) (lf 14832378013) (lf 14832378013)) (lf 12953575583) (lf 6913040483) (lf 3408153)) (node (node (lf 56627600613411) (lf 128657491050586) (lf 56627600613411) (lf 56627600613411)) (lf 125908377247941) (lf 109411845445267746617638954) (lf 3309887))) (node (node (node (lf 918828892453732484) (lf 3375481) (lf 918828892453732484) (lf 918828892453732484)) (lf 91277957943850287122169894) (lf 14027448519) (lf 202317522141232)) (node (node (lf 963857191877664902) (lf 1187975) (lf 963857191877664902) (lf 963857191877664902)) (lf 106115288604825) (lf 16711884953) (lf 141304358969537)) (node (node (lf 14966595743) (lf 139648178307096) (lf 14966595743) (lf 14966595743)) (lf 11806208975238779568160) (lf 1603336999258325028) (lf 3391779)) (node (node (lf 26940786663433) (lf 138555109113976) (lf 26940786663433) (lf 26940786663433)) (lf 127007486173379) (lf 7315742797) (lf 3293511)))) (node (node (node (node (lf 548899) (lf 3359067) (lf 548899) (lf 548899)) (lf 128105521160329) (lf 1044953874766004360) (lf 139104127590605)) (node (node (lf 139273) (lf 3539325) (lf 139273) (lf 139273)) (lf 97318524526761) (lf 5839151171) (lf 136904768684216)) (node (node (lf 6789122479188201341064) (lf 15704580202) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4362575917) (lf 139103053766869) (lf 3383707)) (node (node (lf 725166411895472272) (lf 16912449590) (lf 725166411895472272) (lf 725166411895472272)) (lf 4765294659) (lf 1612349146650951718) (lf 3326251))) (node (node (node (lf 188423) (lf 3506533) (lf 188423) (lf 188423)) (lf 3020251173) (lf 1053955576194228418) (lf 8523735087)) (node (node (lf 46730922074131) (lf 10201636888) (lf 46730922074131) (lf 46730922074131)) (lf 34638441930775) (lf 120960776315028) (lf 141304224653501)) (node (node (lf 1946378261) (lf 14228267092) (lf 1946378261) (lf 1946378261)) (lf 1564735) (lf 140202699579599) (lf 3326223)) (node (node (lf 3020234789) (lf 136353669906516) (lf 3020234789) (lf 3020234789)) (lf 55531042086981) (lf 136904835899561) (lf 3408183))) (node (node (node (lf 630813) (lf 3408241) (lf 630813) (lf 630813)) (lf 15906349229) (lf 14832738501) (lf 1144045712696983726)) (node (node (lf 30238650343447) (lf 15436128358) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136297) (lf 118761685827734) (lf 1720444884832075838)) (node (node (lf 8117414157133615939732) (lf 17046839422) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 17114325167) (lf 7181492323) (lf 3162395)) (node (node (lf 30239724199971) (lf 126459138850916) (lf 30239724199971) (lf 30239724199971)) (lf 56630151012419) (lf 131407546245323) (lf 3440961))) (node (node (node (lf 253959) (lf 3473785) (lf 253959) (lf 253959)) (lf 16040468655) (lf 14966972619) (lf 811091)) (node (node (lf 18143619768329) (lf 11275395112) (lf 18143619768329) (lf 18143619768329)) (lf 105565532782744) (lf 1558295504352788506) (lf 141304291852480)) (node (node (lf 12819095703) (lf 117659019165736) (lf 12819095703) (lf 12819095703)) (lf 141300197744825) (lf 128108474179749) (lf 3227941)) (node (lf 10920724715757726105608) (lf 14564253893) (lf 59930565189677) (lf 3244363)))) (node (node (node (node (lf 13020217476) (lf 3318163) (lf 13020217476) (lf 13020217476)) (lf 8560118005452542083208) (lf 58829979607107) (lf 1067481769849749676)) (node (node (lf 1187977) (lf 3441023) (lf 1187977) (lf 1187977)) (lf 797232803100295312) (lf 1744981) (lf 8389615707)) (node (node (lf 7969822190145161576584) (lf 16912539772) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723839311901) (lf 139103053717709) (lf 3326217)) (node (node (lf 2885984291) (lf 119859653066816) (lf 2885984291) (lf 2885984291)) (lf 5033746499) (lf 130857454854310) (lf 3178801))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (lf 4094009381) (lf 5167996997) (lf 69826438324271)) (node (node (lf 1946361877) (lf 1089590) (lf 1946361877) (lf 1946361877)) (lf 1396149973103861782) (lf 1761367) (lf 140754468831420)) (node (node (lf 4093878293) (lf 14630920282) (lf 4093878293) (lf 4093878293)) (lf 69823350956079) (lf 1144036915530088606) (lf 3195157)) (node (node (lf 88255274378863047984037892) (lf 125358687682646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14295802051) (lf 1925227) (lf 3522871))) (node (node (node (lf 1417361) (lf 3506545) (lf 1417361) (lf 1417361)) (lf 3288719399) (lf 1695823) (lf 7449976913)) (node (node (lf 47830836371475) (lf 16644087928) (lf 47830836371475) (lf 47830836371475)) (lf 8120705081) (lf 136903762043093) (lf 140203773386943)) (node (node (lf 4228128799) (lf 116558433779736) (lf 4228128799) (lf 4228128799)) (lf 35738356260921) (lf 7181459491) (lf 3391773)) (node (node (lf 88858040197222780681601030) (lf 139653278580836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12027736546106338197510) (lf 130857723322570) (lf 3178821))) (node (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 16040845519) (lf 25233924152)) (node (node (lf 10330428900450345582600) (lf 12886007872) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1564861) (lf 12765696388194831515674) (lf 3195139)) (node (node (lf 1318945) (lf 128654135607336) (lf 1318945) (lf 1318945)) (lf 141300197728441) (lf 1062977070777794724) (lf 3227943)) (node (lf 101716168335525) (lf 15637995657) (lf 7315693645) (lf 3375445)))) (node (node (node (node (lf 303109) (lf 3473761) (lf 303109) (lf 303109)) (lf 1342097980676988962) (lf 120410282221763) (lf 7449960551)) (node (node (lf 1543675923) (lf 57349) (lf 1543675923) (lf 1543675923)) (lf 4094107669) (lf 1531270608053633044) (lf 13946306041455445885018)) (node (node (lf 1270031589472165906) (lf 10201735192) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12953559213) (lf 1135028616763703452) (lf 3260685)) (node (node (lf 6644129827) (lf 136352327729216) (lf 6644129827) (lf 6644129827)) (lf 13356277955) (lf 130857387475110) (lf 3326257))) (node (node (node (lf 9739988966106397196292) (lf 3359083) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11611234469) (lf 7315497029) (lf 140203773485287)) (node (node (lf 83418980732527781374738436) (lf 14228168788) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4362543159) (lf 1540278906820018198) (lf 1153060608667254972)) (node (node (lf 12684861595) (lf 15436226662) (lf 12684861595) (lf 12684861595)) (lf 11732417495893667069982) (lf 2883616) (lf 3211543)) (node (node (lf 125355869642884) (lf 138552827412566) (lf 125355869642884) (lf 125355869642884)) (lf 125908377182403) (lf 61030076801099) (lf 3309885))) (node (node (node (lf 1679493) (lf 3473779) (lf 1679493) (lf 1679493)) (lf 4228243499) (lf 5302214727) (lf 202317522370640)) (node (node (lf 84023517438318590189256710) (lf 17046741118) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953443865) (lf 136903762043033) (lf 1153061708313116862)) (node (node (lf 10551816850933027127318) (lf 126454038577176) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 35738356162593) (lf 55531981545509) (lf 3211553)) (node (node (lf 126455112851590) (lf 139653412798566) (lf 126455112851590) (lf 126455112851590)) (lf 14430101703) (lf 130857655943338) (lf 3342661))) (node (node (node (lf 1302663) (lf 3309947) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 663629) (lf 25233924152)) (node (node (lf 119307817394327) (lf 14362402902) (lf 119307817394327) (lf 119307817394327)) (lf 1548443) (lf 122610245001371) (lf 3293443)) (node (node (lf 4362346527) (lf 12885426230) (lf 4362346527) (lf 4362346527)) (lf 141300197630113) (lf 1892455) (lf 3424553)) (node (lf 128104984289447) (lf 15637979273) (lf 68726792429645) (lf 3490133))))) (node (node (node (node (node (lf 286725) (lf 3473751) (lf 286725) (lf 286725)) (lf 128104984289445) (lf 1044949476048404616) (lf 130307900350637)) (node (node (lf 1695919) (lf 3441021) (lf 1695919) (lf 1695919)) (lf 4362477613) (lf 5704933443) (lf 140754200363224)) (node (node (lf 119307817394325) (lf 15435874311) (lf 119307817394325) (lf 119307817394325)) (lf 1400987) (lf 120960977551514) (lf 3482023)) (node (node (lf 87045020344130017658339344) (lf 15435874358) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9445602264933327044768) (lf 1612349146651181126) (lf 3195179))) (node (node (node (lf 1613957) (lf 3391845) (lf 1613957) (lf 1613957)) (lf 128654538801323) (lf 129207314800843) (lf 7449927759)) (node (node (lf 10109185061857406386195) (lf 1089553) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 169328817668116) (lf 121510330671253) (lf 208915598884924)) (node (node (lf 119857371906203) (lf 12885426193) (lf 119857371906203) (lf 119857371906203)) (lf 139101174472877) (lf 122610245099679) (lf 3244303)) (node (node (lf 3020202019) (lf 125358553464916) (lf 3020202019) (lf 3020202019)) (lf 46734412128323) (lf 136904835915945) (lf 3506485))) (node (node (node (lf 368657) (lf 3285391) (lf 368657) (lf 368657)) (lf 15906250925) (lf 14027432133) (lf 140203773452495)) (node (node (lf 1237015) (lf 15301640197) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 122609976533143) (lf 210015244730430)) (node (node (lf 12684861589) (lf 16912449553) (lf 12684861589) (lf 12684861589)) (lf 17114341567) (lf 7181475939) (lf 3424537)) (node (node (lf 30239724216359) (lf 136354072559706) (lf 30239724216359) (lf 30239724216359)) (lf 8412670172895966150788) (lf 109412288176133265261412394) (lf 3350935))) (node (node (node (lf 253969) (lf 3408249) (lf 253969) (lf 253969)) (lf 11879702699) (lf 14966989007) (lf 202317387923504)) (node (node (lf 117658348609670) (lf 10200743943) (lf 117658348609670) (lf 117658348609670)) (lf 136902151184553) (lf 1117012018962530456) (lf 141304224751809)) (node (node (lf 10671579287) (lf 11274731560) (lf 10671579287) (lf 10671579287)) (lf 11806208975238511067168) (lf 13134568224772871192612) (lf 3522851)) (node (node (lf 31339370061861) (lf 139654620758136) (lf 31339370061861) (lf 31339370061861)) (lf 127008023044291) (lf 7315742765) (lf 3342663)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391835) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 1663051) (lf 139104127590573)) (node (node (lf 270353) (lf 3359103) (lf 270353) (lf 270353)) (lf 106114751783085) (lf 5839151123) (lf 1153058409375531192)) (node (node (lf 7969714099905612644488) (lf 16643981319) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362575901) (lf 121510733455517) (lf 3178761)) (node (node (lf 864779649745649808) (lf 17046683702) (lf 864779649745649808) (lf 864779649745649808)) (lf 5033730115) (lf 13208364209366475784230) (lf 3440943))) (node (node (node (lf 319495) (lf 3539301) (lf 319495) (lf 319495)) (lf 3288703013) (lf 1053962173398221003) (lf 69826438324327)) (node (node (lf 1946329107) (lf 11274616837) (lf 1946329107) (lf 1946329107)) (lf 31339772698647) (lf 118761551593620) (lf 141304224522429)) (node (node (lf 4093878299) (lf 14362001425) (lf 4093878299) (lf 4093878299)) (lf 35738356211759) (lf 140202699579551) (lf 3391763)) (node (node (lf 55528357437477) (lf 138552693194836) (lf 55528357437477) (lf 55528357437477)) (lf 11953868503918561476612) (lf 15638241449) (lf 3424567))) (node (node (node (lf 630829) (lf 3441009) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 15906480325) (lf 1076488969238724782)) (node (node (lf 47830836387863) (lf 15704342533) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136281) (lf 999917878962077846) (lf 141304358887647)) (node (node (lf 1302559) (lf 92369177608216) (lf 1302559) (lf 1302559)) (lf 17114325151) (lf 6913024067) (lf 3195163)) (node (node (lf 56628003266595) (lf 128658162139236) (lf 56628003266595) (lf 56628003266595)) (lf 56630687883331) (lf 131407546245291) (lf 3473729))) (node (node (node (lf 385055) (lf 3506553) (lf 385055) (lf 385055)) (lf 11745452199) (lf 16040714443) (lf 203417839222866)) (node (node (lf 10330428900450345598996) (lf 442375) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136352328261800) (lf 1558312547387064346) (lf 141304157634752)) (node (node (lf 14966579351) (lf 119858042454056) (lf 14966579351) (lf 14966579351)) (lf 106115691323553) (lf 130307497435301) (lf 3309861)) (node (lf 10920724719606218145800) (lf 15637995717) (lf 68726792478797) (lf 3260747)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (lf 8560118009301034123400) (lf 12175256455500821782594) (lf 1135037413930401964)) (node (node (lf 1319057) (lf 3473791) (lf 1319057) (lf 1319057)) (lf 864788446912544912) (lf 46734814781461) (lf 8523833451)) (node (node (lf 7969822190145161560200) (lf 17046683655) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8389107757) (lf 139103053717661) (lf 3178765)) (node (node (lf 6644080675) (lf 125357211287616) (lf 6644080675) (lf 6644080675)) (lf 5570617411) (lf 1071984270166769830) (lf 3211569))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (lf 7315234853) (lf 7315497035) (lf 69826438291535)) (node (node (lf 46731190542357) (lf 12885426181) (lf 46731190542357) (lf 46731190542357)) (lf 1396146674501730326) (lf 47834326425623) (lf 140754468700348)) (node (node (lf 10478020867438799962132) (lf 15301640209) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 69823350956063) (lf 1144036915530023070) (lf 3227925)) (node (node (lf 125905692598437) (lf 126458199326806) (lf 125905692598437) (lf 125905692598437)) (lf 15369543875) (lf 61030211084387) (lf 3178813))) (node (node (node (lf 1679505) (lf 3359091) (lf 1679505) (lf 1679505)) (lf 4228259887) (lf 5436465227) (lf 7449976881)) (node (node (lf 47832446984211) (lf 16912449541) (lf 47832446984211) (lf 47832446984211)) (lf 3825541145) (lf 119311441764505) (lf 140754603065566)) (node (node (lf 2080595991) (lf 117657945423896) (lf 2080595991) (lf 2080595991)) (lf 35738356260913) (lf 1876069) (lf 3490077)) (node (node (lf 88859811084653856798556166) (lf 128658296356966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13893165251) (lf 130857723322538) (lf 3195205))) (node (node (node (lf 1302673) (lf 3195259) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 8781650092566125297862) (lf 25233924152)) (node (node (lf 88520954929301) (lf 14227767303) (lf 88520954929301) (lf 88520954929301)) (lf 12819341483) (lf 122610379350219) (lf 3219847)) (node (node (lf 2214846493) (lf 136350717116456) (lf 2214846493) (lf 2214846493)) (lf 106115557105825) (lf 127558718357668) (lf 3309863)) (node (lf 92919941079177) (lf 15638077637) (lf 7315693613) (lf 3391829)))) (node (node (node (node (lf 565253) (lf 3490145) (lf 565253) (lf 565253)) (lf 1342130966160048171) (lf 129206375243971) (lf 8523735147)) (node (node (lf 1812111379) (lf 1105925) (lf 1812111379) (lf 1812111379)) (lf 3825508373) (lf 1531270608053633044) (lf 2072701)) (node (node (lf 1270064574955225115) (lf 11274616849) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 12953559197) (lf 1135028616763637916) (lf 3293453)) (node (node (lf 10699552938607316860963) (lf 138551351017536) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 13624713411) (lf 136904835916005) (lf 3375413))) (node (node (node (lf 9740061023700435124228) (lf 3391851) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12684992683) (lf 14027432139) (lf 131407411994831)) (node (node (lf 117108525703317) (lf 14362001413) (lf 117108525703317) (lf 117108525703317)) (lf 3825655849) (lf 188022327394326) (lf 2089087)) (node (node (lf 14832345243) (lf 15704342545) (lf 14832345243) (lf 14832345243)) (lf 11732696719620923834398) (lf 23622975520) (lf 3227927)) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (lf 14295867589) (lf 58830516477995) (lf 3211583))) (node (node (node (lf 1417373) (lf 3506547) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 7449731147) (lf 202317522370608)) (node (node (lf 118208171548823) (lf 139271) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023593) (lf 16711885013) (lf 140203706269886)) (node (node (lf 10805829787) (lf 128653061865496) (lf 10805829787) (lf 10805829787)) (lf 35738222010401) (lf 59930162274341) (lf 3244321)) (node (node (lf 126455515504774) (lf 136355146301546) (lf 126455515504774) (lf 126455515504774)) (lf 15503843527) (lf 1941613) (lf 3162439))) (node (node (node (lf 1433735) (lf 3342715) (lf 1433735) (lf 1433735)) (lf 3288719401) (lf 14027448525) (lf 141303956185305)) (node (node (lf 101715094462601) (lf 14630469639) (lf 101715094462601) (lf 101715094462601)) (lf 12684976283) (lf 122060556427466) (lf 3326211)) (node (node (lf 35736342732825) (lf 14227767350) (lf 35736342732825) (lf 35736342732825)) (lf 7121298999747529801888) (lf 61029808365639) (lf 3457321)) (node (lf 101716168335497) (lf 15638143185) (lf 68726792429613) (lf 3539285))))) (node (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (lf 128105521160357) (lf 1044953874094915720) (lf 139104127639757)) (node (node (lf 927837191354318982) (lf 3473789) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362477609) (lf 5704933395) (lf 140754200363192)) (node (node (lf 101715094446217) (lf 15436144742) (lf 101715094446217) (lf 101715094446217)) (lf 104466222497946) (lf 122060489179290) (lf 3514795)) (node (node (lf 106113677910169) (lf 15704342582) (lf 106113677910169) (lf 106113677910169)) (lf 9445602263833815416992) (lf 1612349146651181094) (lf 3244331))) (node (node (node (lf 1105927) (lf 3424613) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 129207314768067) (lf 7449927727)) (node (node (lf 1220629) (lf 1187973) (lf 1220629) (lf 1220629)) (lf 169328549068820) (lf 120960776315076) (lf 208915598770236)) (node (node (lf 1286173) (lf 12886089792) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 140202699612367) (lf 3260687)) (node (node (lf 55528357404707) (lf 126458065109076) (lf 55528357404707) (lf 55528357404707)) (lf 55530505150531) (lf 15638257833) (lf 3522869))) (node (node (node (lf 630801) (lf 3342703) (lf 630801) (lf 630801)) (lf 12684992677) (lf 14832771277) (lf 140203773452463)) (node (node (lf 30238247673875) (lf 15301910628) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023607) (lf 122060287959238) (lf 1720444884832075838)) (node (node (lf 14832345237) (lf 16912621692) (lf 14832345237) (lf 14832345237)) (lf 140200686117039) (lf 6778806339) (lf 3490073)) (node (node (lf 56628003282983) (lf 138553095848026) (lf 56628003282983) (lf 56628003282983)) (lf 1630279) (lf 109412288167125515646877738) (lf 3375425))) (node (node (node (lf 385041) (lf 3424633) (lf 385041) (lf 385041)) (lf 11879702695) (lf 16040730831) (lf 1007715)) (node (node (lf 1253401) (lf 10201653272) (lf 1253401) (lf 1253401)) (lf 136902151184537) (lf 1794139) (lf 141304291885304)) (node (node (lf 12819095707) (lf 105564391079976) (lf 12819095707) (lf 12819095707)) (lf 11806208974138999439392) (lf 1603340847750348836) (lf 3178789)) (node (node (lf 89462576903014139050622984) (lf 139654889193596) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127008023109831) (lf 68726792478821) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (lf 8560118009301034123428) (lf 58829979623499) (lf 1135037413930598604)) (node (node (lf 401425) (lf 3383707) (lf 401425) (lf 401425)) (lf 106114751783081) (lf 6107586627) (lf 8523849851)) (node (node (lf 7969822190145161576596) (lf 16644104312) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8389140541) (lf 139103053766861) (lf 3211529)) (node (node (lf 864779649745617040) (lf 116561118134336) (lf 864779649745617040) (lf 864779649745617040)) (lf 5570601027) (lf 131407277777095) (lf 3457327))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (lf 4094042157) (lf 1679437) (lf 61030076833839)) (node (node (lf 46731190509587) (lf 11275378728) (lf 46731190509587) (lf 46731190509587)) (lf 34638307581975) (lf 120960574849172) (lf 139104127525053)) (node (node (lf 2214830101) (lf 14362484822) (lf 2214830101) (lf 2214830101)) (lf 35738356211743) (lf 1144036915530088654) (lf 3522835)) (node (node (lf 6778331173) (lf 139652204838996) (lf 6778331173) (lf 6778331173)) (lf 11953940561512599404548) (lf 16712016041) (lf 3473719))) (node (node (node (lf 9887797121271134814212) (lf 3457393) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 15906611405) (lf 1144045712696787118)) (node (node (lf 47832447000599) (lf 15704563818) (lf 47832447000599) (lf 47832447000599)) (lf 4362543145) (lf 122060220711062) (lf 141304358887615)) (node (node (lf 2214846491) (lf 10200989720) (lf 2214846491) (lf 2214846491)) (lf 1144019871287591070) (lf 6913024035) (lf 3244315)) (node (node (lf 56628540137507) (lf 136354743648356) (lf 56628540137507) (lf 56628540137507)) (lf 56630687948871) (lf 130307900137643) (lf 3522881))) (node (node (node (lf 647199) (lf 3539321) (lf 647199) (lf 647199)) (lf 12819226795) (lf 14966972615) (lf 2039929)) (node (node (lf 10330428896601853558792) (lf 1105974) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136352328261784) (lf 1558312547386998810) (lf 3162371)) (node (node (lf 14966841503) (lf 125355600674856) (lf 14966841503) (lf 14966841503)) (lf 141300197744817) (lf 129757943210180) (lf 3162407)) (node (lf 10920724719606218129416) (lf 15638143175) (lf 68726792478765) (lf 3293515)))) (node (node (node (node (lf 73733) (lf 3408225) (lf 73733) (lf 73733)) (lf 8560118009301034107016) (lf 12175328513094859710530) (lf 1135037413527748780)) (node (node (lf 1450129) (lf 3506559) (lf 1450129) (lf 1450129)) (lf 864788446912512144) (lf 186922681647172) (lf 8523833435)) (node (node (lf 1269787) (lf 17046757502) (lf 1269787) (lf 1269787)) (lf 8389107741) (lf 1135028616763703500) (lf 3195149)) (node (node (lf 2886000675) (lf 126456722931776) (lf 2886000675) (lf 2886000675)) (lf 6644359235) (lf 127558852591782) (lf 3244337))) (node (node (node (lf 1630343) (lf 3506535) (lf 1630343) (lf 1630343)) (lf 7315365933) (lf 5436448837) (lf 69826438291503)) (node (node (lf 5704458261) (lf 12885991488) (lf 5704458261) (lf 5704458261)) (lf 11437260579666835849238) (lf 188022327492678) (lf 1153060608667254972)) (node (node (lf 10805813403) (lf 15302008932) (lf 10805813403) (lf 10805813403)) (lf 69823216672815) (lf 1144036915261587614) (lf 3277077)) (node (node (lf 94569275629700) (lf 128657222615126) (lf 94569275629700) (lf 94569275629700)) (lf 117111747289283) (lf 67627415085163) (lf 3244349))) (node (node (node (lf 1286277) (lf 3391859) (lf 1286277) (lf 1286277)) (lf 7449485359) (lf 5436465223) (lf 7449747505)) (node (node (lf 47832447049751) (lf 16912523388) (lf 47832447049751) (lf 47832447049751)) (lf 8120639529) (lf 16711885015) (lf 140754603065534)) (node (node (lf 4228112411) (lf 119856968712216) (lf 4228112411) (lf 4228112411)) (lf 35738356260897) (lf 59930162520133) (lf 3440927)) (node (node (lf 127005338443943) (lf 136354877866086) (lf 127005338443943) (lf 127005338443943)) (lf 14430036163) (lf 1071986469458493610) (lf 3227973))) (node (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 1712209) (lf 25233924152)) (node (node (lf 101715094462613) (lf 14228185172) (lf 101715094462613) (lf 101715094462613)) (lf 12819341467) (lf 122610379350171) (lf 3227907)) (node (node (lf 35736342749209) (lf 138549740404776) (lf 35736342749209) (lf 35736342749209)) (lf 141300197728433) (lf 129757741613220) (lf 3375401)) (node (lf 128104447402149) (lf 15638143173) (lf 8389501005) (lf 3424597)))) (node (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (lf 11745468587) (lf 129207314784459) (lf 7449960527)) (node (node (lf 5570207763) (lf 1089543) (lf 5570207763) (lf 5570207763)) (lf 4093943829) (lf 186922681532436) (lf 68727732019261)) (node (node (lf 10671595675) (lf 11275477032) (lf 10671595675) (lf 10671595675)) (lf 16980123837) (lf 1135028616360984732) (lf 3326221)) (node (node (lf 1351717) (lf 139650862661696) (lf 1351717) (lf 1351717)) (lf 13624729795) (lf 15638257893) (lf 3391797))) (node (node (node (lf 11342651529) (lf 3441003) (lf 11342651529) (lf 11342651529)) (lf 15906218155) (lf 13758980293) (lf 131407411994799)) (node (node (lf 85772108734596) (lf 14362386518) (lf 85772108734596) (lf 85772108734596)) (lf 3825655833) (lf 1540278906820018198) (lf 69827243663423)) (node (node (lf 10805813397) (lf 15704662122) (lf 10805813397) (lf 10805813397)) (lf 11732696719070564040734) (lf 23622975520) (lf 3277079)) (node (node (lf 25841275035683) (lf 125358956118106) (lf 25841275035683) (lf 25841275035683)) (lf 15369609413) (lf 109412288176133265261609034) (lf 3244351))) (node (node (node (lf 1679517) (lf 3539315) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 7449731143) (lf 1657385143260282928)) (node (node (lf 86871620378758) (lf 1187847) (lf 86871620378758) (lf 86871620378758)) (lf 66524816023577) (lf 14564368537) (lf 141304359002361)) (node (node (lf 10805829783) (lf 136349643374616) (lf 10805829783) (lf 10805829783)) (lf 35738221944865) (lf 1603340847750594628) (lf 3277089)) (node (node (lf 1384489) (lf 138554169589866) (lf 1384489) (lf 1384489)) (lf 15503909063) (lf 7315742821) (lf 3211591))) (node (node (node (lf 1695879) (lf 3375485) (lf 1695879) (lf 1695879)) (lf 4362477615) (lf 114912791199888) (lf 141303956185273)) (node (node (lf 119307280507017) (lf 14630838362) (lf 119307280507017) (lf 119307280507017)) (lf 1564843) (lf 999920078253801626) (lf 3350935)) (node (node (lf 2214830105) (lf 14362001462) (lf 2214830105) (lf 2214830105)) (lf 9445602264933595545776) (lf 61029808365607) (lf 3506473)) (node (lf 128105521160359) (lf 15638143113) (lf 110016824868412175078228012) (lf 3359063))))) (node (node (node (node (node (lf 548883) (lf 3539287) (lf 548883) (lf 548883)) (lf 128105521225897) (lf 1044953874766020744) (lf 139104127639725)) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (lf 91880723694654925561987088) (lf 6107619411) (lf 140754200232120)) (node (node (lf 119309428007061) (lf 15704342535) (lf 119309428007061) (lf 119309428007061)) (lf 1548349) (lf 121510733455565) (lf 3547567)) (node (node (lf 106113677893785) (lf 16643981366) (lf 106113677893785) (lf 106113677893785)) (lf 1597507) (lf 1612345298024710182) (lf 3309867))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (lf 3288703019) (lf 981897982156300482) (lf 8523735119)) (node (node (lf 1677893651) (lf 10200743941) (lf 1677893651) (lf 1677893651)) (lf 169328817504276) (lf 990910679573102740) (lf 141304224653533)) (node (node (lf 2214830107) (lf 14227767313) (lf 2214830107) (lf 2214830107)) (lf 1135012671898615964) (lf 140202699612319) (lf 3293455)) (node (node (lf 6778298403) (lf 128657088397396) (lf 6778298403) (lf 6778298403)) (lf 55531042021443) (lf 16712016101) (lf 3359031))) (node (node (node (lf 368645) (lf 3375473) (lf 368645) (lf 368645)) (lf 15906218149) (lf 15906513101) (lf 1144045712696983758)) (node (node (lf 47830433718291) (lf 15435874309) (lf 47830433718291) (lf 47830433718291)) (lf 31339772715033) (lf 122060287959190) (lf 210015244632126)) (node (node (lf 14832607389) (lf 17046683665) (lf 14832607389) (lf 14832607389)) (lf 140200686117023) (lf 6778806307) (lf 3522841)) (node (node (lf 56628540153895) (lf 139652607492186) (lf 56628540153895) (lf 56628540153895)) (lf 47834057990211) (lf 109412288176132714901618730) (lf 3408193))) (node (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (lf 12819243183) (lf 13893198023) (lf 1007699)) (node (node (lf 18143619768341) (lf 11274616839) (lf 18143619768341) (lf 18143619768341)) (lf 136901614182553) (lf 1558312547387064394) (lf 141304291885248)) (node (node (lf 14966579355) (lf 116559507521576) (lf 14966579355) (lf 14966579355)) (lf 106115691421881) (lf 130307766132933) (lf 3195173)) (node (lf 10920724719606218145828) (lf 8486466157489704943750) (lf 59930565189709) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (lf 8560081976655523119240) (lf 58829979639883) (lf 1135037413930598572)) (node (node (lf 663569) (lf 3408255) (lf 663569) (lf 663569)) (lf 106114751766697) (lf 6107586579) (lf 8389615723)) (node (node (lf 7969822186296669536392) (lf 16912449543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723839311917) (lf 139103053766813) (lf 3227913)) (node (node (lf 2617548835) (lf 117660629778496) (lf 2617548835) (lf 2617548835)) (lf 6644342851) (lf 130857454854342) (lf 3522863))) (node (node (node (lf 1122439) (lf 3408231) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 5436448843) (lf 69826438324303)) (node (node (lf 5704425491) (lf 442373) (lf 5704425491) (lf 5704425491)) (lf 1396149973103861798) (lf 990910679573102740) (lf 140754468831452)) (node (node (lf 4093911069) (lf 14630469649) (lf 4093911069) (lf 4093911069)) (lf 69823350956087) (lf 1004422578034032798) (lf 3178773)) (node (node (lf 6778363941) (lf 119861129461846) (lf 6778363941) (lf 6778363941)) (lf 13758931139) (lf 1117020816129425576) (lf 3506487))) (node (node (node (lf 1286289) (lf 3482023) (lf 1286289) (lf 1286289)) (lf 3288719403) (lf 8707854109071898132676) (lf 1144045712428351662)) (node (node (lf 30238650327059) (lf 16643981317) (lf 30238650327059) (lf 30238650327059)) (lf 4362543129) (lf 14564384981) (lf 141304358756543)) (node (node (lf 2214846487) (lf 105563317338136) (lf 2214846487) (lf 2214846487)) (lf 1581121) (lf 7181459523) (lf 3277083)) (node (node (lf 56628540203047) (lf 138553766936676) (lf 56628540203047) (lf 56628540203047)) (lf 12027664488512300269574) (lf 131407411765419) (lf 3547567))) (node (node (node (lf 647215) (lf 3162491) (lf 647215) (lf 647215)) (lf 16040452267) (lf 16040714439) (lf 3080313)) (node (node (lf 10330428900450345598984) (lf 12885426183) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136351858360472) (lf 12765696388194831515674) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 126455112319016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197744801) (lf 129757943210148) (lf 3211559)) (node (lf 97318121824421) (lf 14564253833) (lf 8389501029) (lf 3342667)))) (node (node (node (node (lf 172037) (lf 3440993) (lf 172037) (lf 172037)) (lf 1400875) (lf 113813212455107) (lf 1957999)) (node (node (lf 1712273) (lf 3539327) (lf 1712273) (lf 1712273)) (lf 4094107685) (lf 186922681647124) (lf 8255266907)) (node (node (lf 50029725442067) (lf 10200743953) (lf 50029725442067) (lf 50029725442067)) (lf 11658900736126696652828) (lf 995415378645057692) (lf 3244301)) (node (node (lf 6644097059) (lf 128655746220096) (lf 6644097059) (lf 6644097059)) (lf 6644392003) (lf 1071984270166769830) (lf 3309873))) (node (node (node (lf 1122313) (lf 3539303) (lf 1122313) (lf 1122313)) (lf 11879686315) (lf 7315529805) (lf 110621361574202983892762670)) (node (node (lf 5704491029) (lf 14227767301) (lf 5704491029) (lf 5704491029)) (lf 1515577) (lf 188022327492630) (lf 139104060407996)) (node (node (lf 10537361557) (lf 15435874321) (lf 10537361557) (lf 10537361557)) (lf 69823216672799) (lf 2883664) (lf 3162391)) (node (node (lf 125355601207428) (lf 136353804124246) (lf 125355601207428) (lf 125355601207428)) (lf 125907840311491) (lf 67627280850987) (lf 3277117))) (node (node (node (lf 1417349) (lf 3424627) (lf 1417349) (lf 1417349)) (lf 3154468903) (lf 7449747535) (lf 7315529777)) (node (node (lf 84022336846697872777953286) (lf 17046683653) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8120639513) (lf 14564384921) (lf 140754602934462)) (node (node (lf 4228112407) (lf 125354526933016) (lf 4228112407) (lf 4228112407)) (lf 35738356228129) (lf 59930162520101) (lf 3178785)) (node (node (lf 95668787273862) (lf 138553901154406) (lf 95668787273862) (lf 95668787273862)) (lf 15503777987) (lf 129758144315562) (lf 3293509))) (node (node (node (lf 1695889) (lf 3277179) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 663631) (lf 25233924152)) (node (node (lf 88520954929289) (lf 14362001415) (lf 88520954929289) (lf 88520954929289)) (lf 1548459) (lf 121510733373595) (lf 3260675)) (node (node (lf 2214846489) (lf 139649252048936) (lf 2214846489) (lf 2214846489)) (lf 141300197695665) (lf 1062977070777794724) (lf 3408169)) (node (lf 101716705222823) (lf 14564237449) (lf 8389500973) (lf 3473749)))) (node (node (node (node (lf 1220741) (lf 3539297) (lf 1220741) (lf 1220741)) (lf 15772000427) (lf 120410416439491) (lf 7449960495)) (node (node (lf 1812127763) (lf 1106053) (lf 1812127763) (lf 1812127763)) (lf 1387141674337337364) (lf 121510599237829) (lf 208915598884972)) (node (node (lf 14698127515) (lf 442385) (lf 14698127515) (lf 14698127515)) (lf 16980091053) (lf 122610245099727) (lf 3162383)) (node (node (lf 2751766563) (lf 117661971955796) (lf 2751766563) (lf 2751766563)) (lf 111063963566275) (lf 128108608659625) (lf 3424565))) (node (node (node (lf 6198790635083801870468) (lf 3457387) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 14832738507) (lf 140203773485263)) (node (node (lf 116558434312324) (lf 14630469637) (lf 116558434312324) (lf 116558434312324)) (lf 8120639543) (lf 122610110881991) (lf 210015244730478)) (node (node (lf 12684894365) (lf 16643981329) (lf 12684894365) (lf 12684894365)) (lf 12953575599) (lf 23622975520) (lf 3375385)) (node (node (lf 30239321546787) (lf 126458467762266) (lf 30239321546787) (lf 30239321546787)) (lf 15369674949) (lf 109412288176133265261609002) (lf 3277119))) (node (node (node (lf 1679533) (lf 3252619) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 14027448523) (lf 1657385143260282928)) (node (node (lf 117657945956486) (lf 1105937) (lf 117657945956486) (lf 117657945956486)) (lf 66524279021593) (lf 136903762026649) (lf 141304359002305)) (node (node (lf 12819112095) (lf 138548666662936) (lf 12819112095) (lf 12819112095)) (lf 11806208975238779568176) (lf 1603340847750594596) (lf 3359011)) (node (node (lf 26940786663461) (lf 139653681234026) (lf 26940786663461) (lf 26940786663461)) (lf 118211393151171) (lf 8389501035) (lf 3227975))) (node (node (node (lf 1433759) (lf 3391869) (lf 1433759) (lf 1433759)) (lf 35737416605737) (lf 5839167571) (lf 141303956054201)) (node (node (lf 119309428007063) (lf 15301640199) (lf 119309428007063) (lf 119309428007063)) (lf 1564827) (lf 122060556427418) (lf 3416479)) (node (node (lf 4362346525) (lf 14630469686) (lf 4362346525) (lf 4362346525)) (lf 9445602264933595545760) (lf 56631493189671) (lf 3522857)) (node (lf 101716705222821) (lf 1044953874766020804) (lf 139104127639781) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p2314775 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dec45381e511661b8446b84e10d12169c2d088c31676231a0f2c77b114e13844578bab0032005c152879b0f3a1e7c38486ff0e02222c3bb87c711062e9c46b86dd03ca234c34488ab140216a44614ac591021dda0f2c019002a0a140f282ad0dba2b141af4bad911a20825d5c77b114e006400b82e5115e22cc152879b0f3e1c24380888b11062e9c46b86dd11a62ea618686a2974f0cbc3614ba5955e12d25d1c86710012e8651f84b4973722343fe4b018b52168c5cd88c3118e0ab42a0862116022dda5cfca8b10412e765cc88c6973716a42d188c3118e2ddc31088270d821c0c4494b9996ee230a19cc07106722e5e39288430f7d2b1618688d28ef71dec46782d70032005c152879d0dfe218c3bd8673119d1ca600d801709391bf603886fd0e511dee562877a972b1b1c5c9c363170f195429e4b3b8c422ddc572cb7f0d7d2a5e24384ea8ef722ec54b877b057a22ba3bdc6670036006400b877b09a22b923bdc77b158e2e1c4594a9791762cec54b4b91856e1a1a59dc4d516752e3e3f9888110292e363f986ff1713205429c4b3b856e1a242d688ab058e22ba54bc8bb152e134445b801b002e2e22592c31d0d652a5e54b88bb0ef71dec38187a1156d1dee341877b164a2cec4574a979176135454b4b8b8dfe1fcc24e4a979176030c00d8017170e22cc54b88b7171312743fc87050f462ada54bc6e111ae13241e283dd152e231a5c3c017002a060407887430e022e1640b8538970718cc35f4b819672132244dc89b002600423bfc7070efd2a5e31086bf11221c0441888af152e16223bcc8670ef12dfe56a882096fb2dcc3514b7b91161c243cd82a496f30f742644b77803600645654b75877e15b25b9c9f10f3d2dc64f887f496df18845b6c5410b052dae2a0858696d32d343bb4b678a522d9632186d296c70f742c74b618d7e2d7e56a881296bb09c40424b5b8a7e2d663808816946b28d44454b57878a160a5aac53d16a7115c35f4b518f660c5a592c019002a16b45924b4f91021e7259dc4d516752d364408822969728343ba4a97953e0f7446381c711562a5c1718688969321ac5a3c81d0e892d1644887010f560aba5a1c3bb09492d063d3888d0f892cee3418a9783762a5c59d4b3f8e0221923a4c8710e912cf643288670f912cee46385ad038e22aa59cc3d500212cde2948084966b0cbc1574b33861a0d823a5c8750e952cc600c8015165f0a140f64b2d884a140a595c4b508ba1afa594c6270d7d2c9e384888b0d852c960f488aa9647006c00b8b1c964321a458fca530b092c7623f84989637126445b4b198e061dea58bc51f0846141258ac60b00c12c4e3708b118b460b8c3424b0f8d462c364318b0b910221fa584c4d10d112c1e26886869543006c00b8aa0960b13443414b03941a1e6a580c8230b0a2bfe37f882e95932b243bd4afd8a46133257dc6170b212be6212850495ef1c1c3d24af586460182579cad70ce52bc655e886295df1c143fc4aed8dfe208c2b04aeb8dc61a1a574c49915cf209c42787f6958f1b843718ac695cb22dc24c8ae3854a2b863fc8adf903a1e8a56ec8810fe52b6e52287a095b3188433c86c115af218456ac88d11152af637f8abc95a7160c568ca8b10c12b3e432886710952b3629084cc959715042b04ac9909e21a2563c8d70d1a234a3b8c85f0ee12b1606688ae95871b7c3574ac187ba2a7a55fc3bf08112af63ce82a4957701c43908ab98de61d2c08c4ab78032005c1524ab58b361a0a559c5ff0d612ac626d8682955f20044338890955b0f742ca4aab8e462aa642f87de954f121c552c3cd09692a8e1e285949543120424c4a9f899e132254ec59d0b292a6e52c879c9533120445b4a9787ba2a562d085949527152c244866a95230aec0e382a5151f161c546c79b151722344164a898a82157a543c1470a3610fc22685d6950b17d42fb804c94cb10fc5324a8389a2131a540c24f043129fe3f288710fa129d62378a7494fb1914237808494f7150c2ee85be94f3150c2f285bc94ef21f441cc88d107129d613a808494e7004408f81210832107c030821d010929c6220823d00c129be357844114db0be42814a6b8572199414281c7035a1614534c1e714cf20b4446877494cb11043574a6385f213fa530c21d0609297e1a583490109297624a83c507420e7a52dc82314b322044314a5781aa034c5284a558f5a294e427883294a307340e789f793ee002a527c2a1149b06742ba4a4b869614ac36d4a49814a0a92523c8690aba29163818826948703341584a41838e0aba51fca350ff928f622685d09477172c36586b09473149c2928084946f1bc40054a358e121fc2519c5750ada16a40da4a11801606bc5084a318a1a0182517c321140928b618f8060945710940084a298a1e140a513c5d30bb209242208060944b1b7436b4a238c8218fc0424a218e42287e0268a1d8de61c5250dc6190b09286637780af142f1bb40054a15884a175a509c00b1423013437688710e25283e4308a0d911a1e9a505c6dd0da928263fe8709140f21843374a058c0e18140304a038a4a13ea500c5ef13ff0c3435049fd87ba13124fdc3d313f3107c1cf49f780e21bc443a872093eb1c8403849f38d3e27c6380888293df214c4f6c88d10c127ae1cd85d093d3101c202844308f9279e15f82d112f1) (ReplayFast.packedGroup 6 0x2474173820f1232067465bc0b5054932d62d385ad126a24742a08cb3838e161257fc1c70cd6161457f885499630cbc5a28ba6995f2244656c8670f5532ae4488ca990ce20c2653c89515de1252652c3290d85328e2ff85d0994329643f94c9f90c619ca64ec0b517eb2fd433a4c9b8ba224f263fc053009e147252ec07300ee14bc2798929125a31fc64089211282238445282bf0ce6004423f886110c61c2437f87fd0fe6297425a4c99873e0042640c4e11901325e02888a503693206494892d123211fc6408bfa992b201440e87ae99271ffc4408854992312d451f8494991f044448c4c8d85ba32160c08c838ce62d6629c8b5910c931fe63f892d1252024c048804f114a320c6424ba19742315a641c47f1905322e1e280970122169c2008935074206b45654c89850a07aa643c3c50801321648c80c10215320e05a8c5719031fc438487fd18cd31fe03988e101c531f65cd886098f7033425b4c798e121ff425b4c6d98da0a8a63bc2850cb531d64a4893d0d261a046354c738c2e1afa62dc68f0d3d30c6340893d0a8630c462d4c7188fe1252618cc31104e1c0c3fb8bfa98df136c4948681127a150c2ee855f104e1c0c3fb8c5698db2e6c3cd4c6b8a86177430d8ae595ca157a634cb7f0abd319e25b8c65819a2482631c693189531862af8c5f9042214e38488530cd531762a1866f10c61bfc4118c5b8bba157a62cc3070d6d315e23f849698ab2fa42af4713809a104c3f2871298a72f342af4c5194b6157a4f7c66b13de19d23e6cba712411c1e38387cc989f013c45280bc988f18ac2c146f386860e0a340c93d0a86067437986ff105e31144a08c47188a250437986ff0f521a02626c18101d51a0634082b7033a025404881ad123a0b9c1078921123206ec15980cd09aa24b2623cc471859312e30d86be9893033448c4c47812a024410582150376168c50d893893e327c44124c458de61bfc621c8630cdd310633a82c5124130fe1948c3d863a0e0261dc62b0b0930e630b8584986f12243774c35874212b2619c483090a284a2f3c5430bce0ea42ae46f38de630b60d6891c981f1e9c446873e8e0b1b7435746f3833a24f42a180950122303c49c86f31282168c107821503760adc17389210bba30b41d084d5125a1c1423f8c3189b624a2382c919012e024406682b30f5e1c1440284b9185f0f142014c2d90461572615c32f18530abc3d5870111221b02379c6f3127a208c6124c278c2e163a612c543183b17742ae46f3981e24f4379892082f705ec05880ea8de70e8449c8c1d0de5308e43a86f0983b025c04885a507ba100a60dc18106c91bce49c819d012a024437981bb146f169410746f3857e24b40ce855b0cde218438487a71836033448c80d301aa2194380884b102e1f2446e88a1010e0abc60e82e1124a069c0d7832b183e308c1ac8b870cb211dc03884dd0e4224a437983a7146d308e32d866306ca187421a8c2182fe28865108070983f0d5429c4c1d812a02442d2821498370afc1594c1985960aca60bc0cd0565303e49e85430bba18646074c15863a1ac2609c5090a5d303e411819d0aba30444a0866f10c221943848701105a212c2c2865b031e08ac6074c118af2301604a809100ea23842d68c04981f07743f988dd1142025404880870cde218443287090e021e9c416884b0b0a160c32c865b03760e2421a845504160adc60786f30de21c543e9800b009a0eac0568485092d303e12888dd010e1c843b787930fba01c40e88287079e303619680d50561302e0bc832d06c52c7605a8b1c981301d447081da980f060429e4c0583b6083a601ca5712413006240849497ff16942c74bfd8e2601324f9c9f310c92fee26a84e1125a24645fcc47f15d302d424b4a1795d21572377c6ef142d2fde165892097eb21ac577849697e719d45f8c2bf12412fbe1a1838097db02d41514beb8aba2fa64f9882497cf02d40d682d305491f9643887e497cb0e6c21e83c295eb0c9457a4be394ca109a5f0c6d30dae0d1c53a4bdf88920f0a5eec3230c12182c518806117b70c9435943238d5e1ac41918a3097b326ec26889ac9463143c5184bd787b6163a5eacac50f392f4e26984c894b3296433a4bd18cea2cc45914bcf85a219ca5e6ca5b0cdd2f2e139821297931a545d34bc791222f1659f866e97832f040f282bf115d2f0e1eb8010978307945dfc019002e2bc25dec5db0ad92eee1f1801095e32bc43384bb1878a166259dc1bb055d2cc656e8862965f09140304b01865e1b020f2c77b114e233c58082b703ca2eaa58dc6b30d62143c5024ac78e0a20a20f2c8cf03ca2c045638bb111652c06467877b114e2cec46781e5158e22cc332801b0032005c58082a50f3a1e8437f87030eee209c2b088c30b522cc44554b0183ca199c467877b114e006c00c801716020a943d187050ff21a2426f8b1a9603233c0f28ac711661dec4538019002e005417388ab054a1e7437f8777165d079646781e516021dec45384e117212ee638487fd09692c060f288cf17722eec45986e111ae22bc15d8b0111552eee16685ad11552ee615b877b114e2ede2708688976b13643444bb3975e1a7a5d8c2b9115d2ebe56a887c83cb233c0f2877b114e2cee59d8bab89c21a1a59dc019002e0b9417388b311560a943ce86ff0eee2cc20f2c8cf1756)) (q (ReplayFast.packedGroup 6 0x21946a84b5f96be14e26a8c2d70ce532be65782b09a9b304c36b4cf78a7e206e40e881a8e132484162832914ba19cc43087090f4e1ff467b892d1a6a131a67bc097012602442438c8d096e12d448c8cef81860f1467b46ff80a6013c37f851a99371a3c380c5df0d3d1bfe4a28c1312420d0c492832914ba2384029804f114a147400882ff0a0a0c3415c8425073624f434786a310fe220c37f87010f8e218c3cf83610546060405289190956137c33989409827297403b807500a601440278c1319361b7437089450db6249428d851d1a9a184c325893d0bbe01d44708051114a0044490822305720c1418684f70d4a220c380879f104a0a8c15080a519de24d42a186810956353e1d0855c9a9b251452e88e100a601444528011124234bc15c85db0c2a0c341dc86a511061c043cf82a3054202940ce84ab0cf615ca6a5cd2f002134b653b85be9a472c343524c9b9282248415f88e1114a004452e86db0c2e304c03a807300a601440278d230d4e326c28b8123060a088c2e786390ce22184384882d1a960ee42ba8d2d0ad9352e49c89350a82160c1e28d4387620e7a64dc921057e2384452801114ba01dc03a80510ce6218c37f88231a5e24f43258223060a13dc64d8935184a0e8469dc3d7073d326e1d98c9a9a6b030c1584d2f884a285418185049a47248415f88e1114a004430b8a5d00a6014402789450a3a146c6918639084a24e42828671060621844318a150e121bfc2ed8615105a21fc1dc869f073e19945ab4d23928a248415f88e1114a004403b807500a6014449e864b0c26088c34783051a3e13dc49a8cef8772326e2b6858d073d304e52e807700ea23840298051009e2294355894500220be436d8921064e1b844a0851b057e1414212839b127a192c309868f1a3e24d42ba856d0b3e06d2562c5ef0ab929764908d3514ba34bc4a08c131a4633bc496807700e634ec365852f09e624944a280970126024418682b9158a326c43e887f11061c2437f87010ffa20543cf853905460604052891909b6101c08583c5018612ea64dcc9b0d4534ee677892d1a6a2494697894114ba304c4a28d430d06137c69d89190cce06046a4c5391a8f20546a2c6ff10fe2ea26a1cc13128a34bc4a08d35158a24926a0c48718f52b1618682b90b5a24741428ac49a7f199c25b4d3d8cca161a562c5a10b4e24e449a81c70bde06b435281e7158a21fa69dc4df123234e60c08c7b1a5614e269acd23068634d2624c2b705ca31241584d3599de24b46918d2f12822484370809501260e0c1c082b705c60b94183891d12321b5406686171a6a21f443f88830e121bfc38087a710921e7c15982a1038e06740d681df127224d432d859b1a6f176c2b74d35860e304c4a286a30d4a1a3c34885db127a24c42798d3385ee175a697cd2f124a348c609894517e6218c37f887f0686218438487fd19de0254049807700e614bc27989211a66199c34f86a30bb6177c183893d07021b2c2e84d3399de24b452e80970126024425b84b518f6030c1e2891909ba33de67b810a9a5f34bc43f86ff10c63102697cc13128a297464689191a5e34c618686a49a5f137404b809100a222942ed85ef126a0efc2ba84091a5b16ac0da4c9b8d4a1a3c2ed8c9a9a572e6c4094cd18652334252cca5910fd34a637f887f0d3d1bce04a80930de5304e6778a5d00ee01cc6094d27905e349637f88550cd5348e677807700e614d2690c6210d7d347e3388d1d8bde27ca68dc3b90021346635f8cab0b11345e445870910fa17bc34f4d15951621f2689c07311c203d406e4d1191122bdc1504d0f9116343644688469a1724d464b856e9a13193c2e84d07974e3416445870910fa2ea2681c329060e0dea680cbaf0d4533fe34f8cfd975e1afa67dc5390d4633e6585881499ef128c2004cf58c3215242c14cf38ca214da677ca5d099e33ba678c5ab05dd33be52e8097012223844528cc508020ec40084ced8b5a2472675c07311c20372674c5a712692eb62a082b70dba0d9c49086b1038e176c66e8bad19a5339e08a84ea99cb0c1c671c5db0d6133560528cd48e07213438188190a6d33861948cdf99b6196a66ec7a7105a0abc2c2832919b7185c36a4cd9891e19aa66bc181123133561d084aa99a706b45444cd190661c0c3d682ae999f0d0c36a4c99975a1e9a52ec053009e297464c85210a2d333604a8093187e1b1a665c6c719930cbc4904c9980a6013c28b84f314ba31fc64c89209973077c32d4c99929224a465c8c9912822524349893d0cca01dc03a88e1114a135466089390c9e188459c80970122014c4528401080e0e8465a85a7105a24d41e1870913d62084663c5db0ab9331647088a5167132663378cb90cce199425888dd010e218443188650e121bfc380882d11161fcc40b84950a6e0e8423b8c991272188436385850b06096c19b8389079e2aae55580709933238445283dd193132e604a809300ea238465c8939198a25041ee866f10c21c244458ba70d7e1b0c492861706520c742cc858f06f607f40eb4cc59972330e49c8cc1812e024465fc3dd0b4213542034cb98c421afc44588910e121c044308831197219bc4a08cb5197b13543444cbb830214e265cc2b70c421afc44887011062222c38488610f3602540488671128232d426a86830dc6249465881bb038e) (ReplayFast.packedGroup 6 0x229447089211b7a24941978dbf0d4e36c406e80c1022537061ce85049b63252449080c300ea22944708077056e0ac43d887cf112e330449c864f0c4236c43608693127936fe4908a5d125a1c8c4a08db5098e13146de8925065e1a1c6cb82b712420f14061807311c224e406e82e7123a071c15887ad109e20cc31085889b7b01cc47086e31b7d36d66de8db49b7f1a1c17280dc9b7b1c8c4a0892d009e014c268851c9b6b25146da8c7e9b771b843434db58e12248452e892d098e030c2628095012622944708011073a0e6428284ab05f20bfc6898d4d06f62524492868d065e2ea415c8db49b731a342f78b6f1a2a1a7a6dbc4cf13f934d61948d349b6b220c65682b08e471c8c4964db38f9e1ec26d8ca2b0ba12eee37f86d28e472eec26787229b5f1a4c3604bbb9776297426680c3124231fc3918095012601cc47080dd01fe19bc430888d0f4e0afc15883291a9a25241978925063a0dea6a6ca5d1a992eee45288e1177631fc494872314ba19bc434884f106624e41e289210cda135c1f68919059636bc3348c9c9b5f248404a80910b0e160c0dd81c70c2e188448e894904261b4c36f82ec9b5b02d424e4d9b8caa0d8a6ccc68d13e533ae06e84cc994718e4369472394ba1c8c6cc89388e47248465180c30e46251452e84c519d6252415f867110c2366c44686170f4e1b6c19482b09b370f14490807311c2218c4348881109e21fc41985830b1219942a081bb038e24d448e80dd012a02446d082e11b3536862d5821299d70f14490809501261a343108cef10c621a44328881109e219c43f883311221a8c2c486c1060e071c194832f123a33ac4928d5585c20dea677c2bf0ce1328e52e84c68e47297426389211946252452e866f10c222343d384c5057e248406182b11242030c04a809306520cbc492831d06f633ac15988a511c20b8448e81c70e45328e52e866f10c222343d384c7018624844f68925058a0ac41948d4c93db1b7c6ad47cd8c3224f2384c04f00a6145c4f68931012e024c04887cd12821c2449684870cde35544308919111a1ff425a8cef096d1c2652e89ed114a238426287090e472eec49c470994ba27b44988ca3126a36843e689410e46252426283c517e215043388869109e20cc2c186170db61b4c36f870912491c8e39189390c4236a2391c57913fa24b4243869511ba021c6d4866f0c52189c431886510c22204433888d1016205c44887fd0a721b0c0a880710e46217c3ef84b509ce0e441e84dab835a0a9255dc25f157536a634a8bac9b4f12d42c18da594a6200a6cfc0970122238403b840708120ec41f346778cee20b26c4cad70d7d332657986c2975b2f1c35f47cd9b42328c4f68a5d0f9a33244a486d30dae1a0c2d08617175a176c6c44bad92721a0c34389350b5a24746cf88671096196c1428bad1249367e2d6891d104a334a664cda10f9a328c4f68a5d12621a5466489250d0e0adc4908c3f0d86224443387ab056231240618a83125930fe04a8093187d3326498869519920c1c490832f174e222c44687c50d0e335e15b836106be0604142891905ce2472664c9310d2a24d435885db1992025c0488cc31272188466b86c3078a224c427884d0cb60a1448e85ad080d330e2d086828f9b3684651893513da297436e86e3129224943e68cc31259335e5b78cab0d851f366cf8da112621b744a486e3124a27b424387cd1122222c433888d10021f146648d8f012e024c0488401080e128c2d6891d050a0d8c33e811319ad1f3649886950f99367e6d089310dba252434a86e3124a328c4f68d9f056e025c04980910802101c25185ad0226247416c89189b3f24d41e28d9f127218845b78da399561afa6cfc2b71b3e1a22661ccc9098a0f1449886950d862244433883116de330a6d0c04f00a6146a6cfc5a3059a24726cec0c3021624626cdcba91249328e02780531946146a6ccc4c51b2f0f8c6cac8a511c200426c8c59b0b21362e37f89489af3169c55f4ca39b1625246bc89ed1262013c0298517157e167465189389b1736446c5894113da24c404b8091009e229447080530dbe145c49283bf157e10042d583c5123a0b6c59c892d090e364e25a8c7d0cf136466bc89ed1262297402780530a2e364455fc09701222afa6c8cd910b3a24e26c8c6d31292328e3108ca29b1f0f1425a4ca3812e024434a86bf1122223c43388811062202c1df8401078a160c334854909ce24f42058ca29b17169c6c54d8d909e21326c5c9ed009e014c34186a716ea145a6c4c6dd0d620bc436b4d7993da025c0488075009e01dc0298d790bfe192c28b83bf0b3a10226c3c659178a212a6c2c1131231360e3378d81966212526bfc59d16e935f636f8c149af716742b64d1b914a238468d4d79809e014c28b83bf0ada15d42d58c969aef125c56fc7f915be0a8a6bac3a1092935ce36989489ae318e449e86811adf17746b34d6d819a0b0c63d832f192a0ac26b5c0cd016a315c1588a0d0fe135a618386b0988b24f42ee8c451acf150c2af4d658b3e15b26b1c2b114ae0aba6b0c72300e127ce4f9866e95a72b4c3374d5f99363576586866e9ab304a408c49ed9262013c029851709ba356233bc9ed0ced35666ac84db1281356e1a186d69ab324646a88d55099e24b26abc34312493556430888d0ffa121c6334d5390ce))) (q (q (ReplayFast.packedGroup 6 0x157a6f3c55f0aca15141d54de58a8218842c24de390ce20c42c24de180ba016c3084ddf82d205b45414ddd9106205c3518ddb825e14e26ecc3370d85375e3398a9b05413756289851100c1374e29e8dcb88aa12d2568c67115a2161a6e2c5490cd5370e011857296bb00cc5ae4dbd86921b526cec01f004612aa6b9c4d10951355e22286ae94bf021452f852b0dad324e0d68c9319a53476486808499af05a42664ccb8a82150c4e9471f90e21c7a649cadb0541322e1cd842898ff136c4e14c318b062e7c2ae4c118cd6324c25a4c03803e008c25647f392721fcc4a4875b0fea29744a289410cde218c440887f193624f431c87f98db61b4c1a186ea8fe71d6c4a2868d0fea250449a87df9a3a19ba3adc9350ff21fd44a087090e461424494847f0962025c048866f1b061d6c43083a11232138c44684010ffa0f146e2475b8e461c24284892908fe1fd44a0866f1b06218c432886107420ea41d3888110ce22343f9879d102e1ff424b80a501ca24e446e80970126024404388a1096a12dc29b8539078a030c22a814f025a100c08483d10b4a0adc3ee87df123a21d442f87150eb601340c18bfb83522ee618482a08ff31c8c3848509125211fc3fa89410ff219bc5dc8860958f01c406b872510861cf23fcc7f51282282439187f50e121424258892908fe25043fc84e3078a2b1c49289350cde218c44087f3092e2fec4a48861111a1e9c4328867102e21a442788330a8212dc052872307960f3452e88dd0126024404388a1018602640848539056e05e44908a510b0a0abc30b832918261b625fdc941126a19bc434884f10660f2c1e6854111ba021c45084b70c42300c2c24ac78e1214243fa8723096225043fc84e30af224a423f8097012602443378d83096e218c1d080c31102100c3f98497014a042417085ae904f125457385608ff324d4494854108fe237404388a10cde360c434886107420e9c427888d1b9a20cc3fe8aa51b96161a3facc311272209c3fa87230e1231fc2848a5d126a1504494847f0126024445287f912921b7436b8d73158e37342c1882f1066220442787f31006125c25c80a5016a3672563cbe511c30bfc28247f98a8211fc04b80910c42369c1e28dcd080e0e842d68495123a1fe45638c8a9117369425a48278fea1c8c61884b1012e024447080771b851fd663f8a5d11161b7436b8d570e1231fc44586dd14ba1b5c1948c31127235cc39185091252374c5fd87f30fea1fdc4408867109e1f1c4248cd7104e24d42a084e11232332c18386b10bb6157c32d819d050a304448e4bfb8e1231fc2848bfb1251335e3e486dd0bfe1ac41838cd719db169c3424ccd8be6157a665c18119ae0d8434282d919d9222e3918c7f0e121424494847f12923334371867b124a332c448888b1b7a219c44683a10fea2004409849d09c212dc29c80e71231332e6188ccb127133366188939129218843848c7f0a1224a46ea89251bae33326eacc7f0e1214244948dd51baf224443387f517f5375661889391292332e3108cca9ba711fc49c807500ee24f432586191b9e252434986bf1122222c433888d0fea200440984b70a72138448c8dd181ce315a6e7c6dd0da5371e34785e50d3d36e634686be9b171a3434f4c7f986224e452e8c7f0c42362c6b94d79850a198a63fc723186224e44a28c7f1b8e12c46da8d9f126a15042f78d791b9a0e842ae8821111a20b465a89209af3251461889390a82160c6dc882f1292220443f86ff1af1373604b8091190d37262a08ac49af3251463f8dc71b921a7c2f78d791269372e60184b89b9325143848a5d114a2384346868f129224f436b801105fe2be26e3c4db18fd35ce30b86211ae5371663284b89b87169c204840707660f9a6dec097012222444338801190330bc25a4c318e12370c2848dbd0b4230c439184b114ba371469786a719021a0a6e2c929114a014c1e1892108fe025c0488409080613845fd83c512321fc4066888d0ffa12e26e1cdbd18621c2452e88a511c2004402880530c2a34ba6decc310b4222944708dbd128a37062ff8dbf8ada0ecc0084dbd809e014c34d851d1b6b136c6bc4db18d3e2dc424a4d7190ce1fd26b5c6650d3d31d63468d28986316846188683127a30c463a86ff128a177c34789491766318a63ac7230e12025c048850912521a0c23f86dd1292186c34986bf1122219c40084b518970f142034c319862312c6b586ff18e935ae625893d14ba0144029861318ea1b4c4a2804f00a6147424f856d126a326c4f88d709a9b219c4124c7580a601446258613009e147424f856d18ea24d2625c7230e1214244948c3108fe24f403a807718961b744a4864d0c361a4c2c786bf078a2e92625ca5d0e461c2428489291862312c49a8685056e01d403b84e1123202d45fd87f9103a1e8c675857307d2163c32686d7065235ac4904ceb833a0a92625cc6f016a138448c4c318b3630c449a472394ba01cc470892d0e4625046d884d919d60f14384892d14ba01d445288e100ee36d428282ff060600446a683e31272312c32785d8989724f44a4862b0a921a4c2c1883110ce22446254db5914a23841ce80109b631c8c4a08db50e1224b452e88a511c213146d886dd0dae0bfc6e080108e87219c3a14db192922974384892d0e4625046da84c70a12024c0488073009e) (ReplayFast.packedGroup 6 0x269a721c9510b5632f44d4897b057e19c4430888d0f4e21a4427883310c622043ce887f069e23d449388f3125222e435d86df1356390c183831b063238cc1508061037606741de82b3055e032472585850cca393635085db0ae1392e311862500e22e5c19d4e4386f6004409a83b307aa0c142b6839f047a1734720c4410c2538f626b803d021e04440528379054a2e060ce82148d6b267c47a892913461ad45c08dfd1352386c4d6895112f60b2c310867110c621a4440884f10fe213471e89ab063a0df413c8ce30cb5386e36a86d708e214ac52f828d06fa390c1c14dfd8b5a13543454b818d6a27a44cf8e1b13522e046fe8e411359392631586be9c8325ec4a882cb0ce221a4427883310c6220441189a30a8218846f28b6f03760f1472089a3125222e4106819d0abe17742f789a713560c741bd81351c3f06e470ec21f060937f64d4897b12a20b2c3388869109e20cc42688631102208c4d1854111ea24a436f89ab0bde157c0ce8dfd041a06ec70f85849bfb09e4146865b0c2e2cde5258b370db52e064d4897b12a20b2c3388869109e20cc4d18929117237f44d686211bca2dbc0dd83c517020ff4372831d1c3a39061468e3f899a38a647a89291c5236a40428523134138a628f8da913413876105837b026a0c14705c23903712e0647a88b9170137f64d4897b12a20b2c33889a311ea22e436f89ab0bde2e041fe8e1f1c4d36fe1ea84c88d6b268c4f4899f09ae00f408881851bfa1ad44d58e0b135225ec4cf8e291b7e26b26fec4d7007a044451589a906f225ec1a78927116e37f44d68cef0c4215040ee886310d2389c440884f0be217cc411884d106637945b781bb039e0f14105819d0ac20e841c483ab08021f5423a885f0cc21e541434dfd822206144bd86df135636fe7178e1c945716b434449e992f6267c0ee88f5124e22dc47989291172030c51585530b5627a44d68cbd135236fc15f867110c621a443288611102213c433888d0f3a213444887a705620acc19b8335037607346fe89511c7e26ac72082791c8f1a34310865b0cc217dc5a980710e4221d4722c7150ece2a140d880b1054939061be820d1c730c1c718c19d054137f62d580db09ae00f4109828d010a00441ec8dfc9b7f16ac65e89a913d226b44bd80c31c62254415e867110c621a44308881109e22343ce884d0f4e0acc0dd8e3311ea22e43108e391b7d38c62d584d7007a1a244d482bf0ce2218c4308881111a1e743d382b30376084c1088379033a292408949e98b5623d449489e90daa1b5c295852914be0a34139837d0706084c18d80f7031127a64bd85ab018623d445c86e10dbe26a44d582bf0ce2218c43488611102213c446879d109a1e9c15981bb13d238e47188e331b7f0dec13c865b0bb636fa71dc3b30ad938ce18383751c7538c647a86171c6127a647a892901b6135c01e89e904261b6c13c86171446196c715c5df134d27a629484c313d128ae4bd88f51346386c4d48e2b135a28ac7198951059619c443188691102213c43f884d1c7e39044d54e4386360622720c6211c7938fe18e8e3906fd38f634685ef0cb61a8413c830706f91ad601e84d711ea24a445c831d06fa0dfc146828f030e021403083d908f610041d78bdf08961ad2714c6211c5225ea515c9a31c3638ac4cf8e33145538ee150819d041938e60ae80dc945726a44d6897b12a20b2c338886510ce22443108a2b1c7226aa515c31d0d7e1a544d088f501ba148c0b18a2b060938e634d86e4945723d449488b90d261a544d389a1043e28c451584fa9c67268c71589ad133e386c4d4803d09ae036c4d1897b1c66188471bc6bf1c6b2244433886519dd38ce31088f5125222e43498695134e268400883d5057e1314338851f1c4e02142ed8221142938ae4cf897b1c3626a447a89291c561b5436b852b0a5214845118a5f1342269c134869706fa0c7470e89aa9c5725ec70d89a90a82267c1a786df135617bc7158951059619c443188691102213c411884d1066157c0ce8e330c2e196c2c2827904a206ec6f4820c9c6723d4718ca4b01b938ae36f89ab12f600f470f8e2a9c4f150443188691102213c411884d1066157c32d8585033a389a717c8f512521a3c34889a71342288c716c5210db538ae36f89ab1c5317bc2a08e230abe067415f867110d2213c42688330cb61614713c2791c4b06ec1054e23904622044318cee9c431b7c4d58e1d12f5387e30b86db0a4226843488e1d857e347a70dc99f1c3316b465e4e0f878a383a70bc6210a8222444498867109e2094418884d0aba2dbc32c843507120eaa09ac15b026a062270ac3bd00c1380670085829c27157432c8e118742383e23a84009c1b196c0ce8279041534362d48684905b34344164e0b8b5a1a2a704c31b0181381e210839e9c0b1b5436b847102d60212701c4871341380633484b89bff11d42034d3f90c222343fe886510ce224469f86be9bfb0ecc2024dfb8cb61a846fccb0b109137de1de856c9beb01c438f870a8c1f176c331460d8c1a017c3074df3942a00426f8c2bf12f537be14380710e3e1e426f4c98d0dbe26ac30b892711e637a44b385a50b5626944d185410bde157c2ae85830cb2196c1c4845504560a1c6f6c3cf1bd71e443edc8710fb537a630b81c7134a167431c89a3134e17bc2a1865b03be)) (q (ReplayFast.packedGroup 6 0x26ac400895109c6033415982b104b62bec1ba817d02ee0cec3dd87c110ea204438a8727150a01c432d84570cc52bee0dd85ab11ea22e457d89a51786165257dca930cc2380423a8c4a9527160425d48018b5623d449488b9007a042405282a5033a08440ed801107660f5c06084030b1e0174232847c87ef16ac1bc82790dc21b8c70f8689135a26ac4a88a93100208041fb8572952707bc69b8e32900316ac49388b711e608440ce8801134a16442ca861707d22ef472e4801857a033434686211b722244433879f0f56200442b82a505660ac425d8a93014e0cdc1e68a508f6339343108e5b13491e964bd86b501c20fbc5e58afb135219bc4328867112221a44278833051e0a3413c88f5125222e43d289ad0dca318c4d387b1037637944d2801107ae163c30b863b1b5202144d08a3102422cb2731c3c50b1d1ec64d4866f10ca219c44887a5135a218444687fd0f6226942c885950c2e0f1470bc6bf0cce12d257dc37904f2077437086e3135a26ac70b85ef134a387c4a88e3315f639766dc8e519a1e196a719c0cd0d1a06ec15e82b31a521ea270fc03d09c204425e5c3ef051a09e435a85a50b5a26944d4866f0f632194433889110d2213c419897b0f4a26b472886211bca0ab436347a590d2213c4268863110221fc47a89290dbe26ac2f7865b0c2e1b6c51c89a10aef1a4434f43ef92f61ad449488b9179616ac3d88307063a0c6c18c89ab00c20ef471985ab0dc21a244d684e10d1a254406682bd1bea0fbc3d281bb03e60acc2bb87a90bb639723d2c20d033a0a843d2879d0f9e220440388970f5212ec6dc82b30b02185c2cb4df5842a084c0ce81bb05422c0c15947b192f62f2c35a837b02e21ec44d48c6b96b219ba3d8c5ab03ba249c45b88f30dc21b8c34489ad135613844a880cd057a1ec415981bb042600dc1f780ef0e8a207444a8db90c2e18842cbc59713491ec6066868d0f4e1ec444687cf10261cfc44b853d01de36e46ec8477007618a46fa4bcb92f61ad44d18bcb18d60c1c18e89ab1c3e38ce4d482bf0cde218c4308881111a1e743d382a11c6606740dd8215056600f4730c0cd12a1387e4bd89a30dc22edc4d689510d1a17bc06682bd0d42220c433879f0f560a84159819d03760832635c9a3179625ec35a837b02e231ac4d4866f10d620743a28375042a084c0ce8e1f135a06ec3378861111a1e9c4328867112221a442788331bca26940ea8e5912a230660668c189cb323d44948185010a0f6c63189a70c76163a70fc863110221fc41186df135617bc6b5855e98d70dec4d18bcb12f6077447a892911721b843718bb7135a26ac09a8e170d1a2694635837b026a0c14008868907ae0fdc2ca858f073e075423585cf0c9931ae4d188b9042a06746358e1f134d2f2e2d689a90cde218c440887f17960c1c18e89ab1c7f17bc3524bcb8b5a26a45e5866e9c4f26b45b78de5079a0f2c52b8e5097970dec0b88b5886eb00dc01e8951019a0b2c07740e1979616ac06186b5096223d445c80e1051a0a3c1ba80e301be058c0b58bb700220ecc72f86db060a088c2e5856c81c325ec5e585ab01861ad425888f51c4e26a415f867110c62184440888d0f3a1e9c15981bb042638cc01e837b02ba0382713c8f5096239625e5ce3f051a0a3c1ba88f50d6a12c406f803d13462f2c0618bb71c4e397e4d68e51134a26b472dc8f51172393430b80111caf0f5c2c74e2791ea038c0b581631c4e1b6c18289a50c72088a71fc9a317961ad42588e3f1cb623d435a84b11cae1b9272ec88110fe1a8272bc31d1cae0dea72dc8f51cb32edc06f4e5782ba038a70bc621069e249c45b86e313561a342f78db91122223c4498e1710ce220442787d5104a20c443f884d10be2a246f286a10cb61e540e78231050d38fe4d18bcb01861ad425888f50dc21b7c4d489ab0bde19bc43188611102223441187fd1cae157c0ce8e3f0429395e33484b69cab18e436d4e27935223d436f89ab01c617bc337816b1c4e394e30b86da9797394c5e589ac9ca716b42d289a501861ad4728c6211c9b26a4723cd3f0cdd2f2e2d689a90b4a269435a84b111ea1b7c4d585ef0cde2f2c71fc03d01bd2f2e25888f51c4e185c36d816b01c51ad64bd88f51252267c35a89a507ba169465e85950b1e26a40dd81d50c2e0afc59c8bcb135a19c4430888d0f4e385615980c31c7d2ce647a89290ce2218444687a70566030c2668b391c5226b259cc6cb166d27a611183048d6b267c4bd81dd11ea249c45b88f3125222e44f486b50aa616ac65e89a9057e2ce45e589ad0ce2218c4348881109e21fc3ce884d1c360df41bf8279051e188432d86610bb611d470a89511c861ac44d54e43857e19c4434884f1066188471e886510ce2244426886311021e7434686c1066e0cd47234e3d839a15342c24e158b56135c01e81871c2a102270dc92911720c1c18e831b06320a844d58061033a1a341de8e4c97971b5436b8e1b0a5200f452f828d17952ce62d58cbd135225ec15f8929117219c4434884f109a38f413c828f06ea2ce44d686210cb6176c3728da90d6e28c44d04b39851a23d449488b9166e1b2c59c84cc9c7b16ac4bd8cbd13520afc338886311021e7471e886510ce224472189ad197a23d449488b90dca0c741bd8011026a0ecc1ea839f060a15b42e68e4f98c6) (ReplayFast.packedGroup 6 0x24a44cf86d50dae14ac29485211446297c4d089a7049a191433a8697134a218c43488610a922204427888d19ba21544268833039a371466c8583091a002c37a86f110be21d43ca87dd079e11dc32c8661045e0a1a100c97b01c20b8c4d482e112a20adc3388861111a1e9c3fe8201134616ac10480cd05660dd44d68e4d0376165a1bac0e1056e25ec17189a90ce2218444687a705c2254410480cd056612c410089a30ffa0d3c36f89ab09c60ddc3388861111a1e9c06682b10566096c0dd89a30b5621a4427884d10c6220443f81dd06ea26942c886391c562d221bac67110c222343d380cd05620acc4d185ab0ffa2194433881710d2213c4198927116e23cc70083c507960f3463d848b14a205441ba8dff0a790dde0dd85ab0b2d082607082e313520b844a8897b06ee0adc3388863110221fc4328867102e08044d185ab133e08240ee8b37134a1ef44d689a3135219c44328867112223d445c86e51b82393a66fc5851673199435f47bd869e1b7c3de89aa966f16ac1ee85950376075459c47bd8ce221a44278833109a218c440879d10fe23d449388b711e624a471e87bd0376073c59b8b490bee177c4d38a230296337c43a87210f2601c414384770cc1337e2fb8e449693249c45b8d36966f23d44948b3704ee0884549cc9b134d1ef63388869109e20cc71e86bb10c222343d388b711e60acc2c282af0b12055c062854b078a002c37a885f16721ef4126833a8413082454989ac8413185c36f8a4b135638bc679869e8403038415b82e3135225ec3388861111a1ff43d38863110221fc17089510412080406682b319be2d2472689ac9a6f196c32c86a508f20c541898a1d850e013450e879299bf06ec06685978c2e12ec1e285810b2d2d2636f89ab0bde31ec333869e8fab217c3ea4201933e082407082b705c626a44bd867110d2213c419884d10c62204411834f03ba249c4798201135a2a4c3728a7316922a144d283dd167206ec2ca4a859bca073c5424b49933e2a4c0ee892711e6093454289a507ba2bee0ea8594950b2a145b74a739b52268447a89291172176c2ee89a71be6088410f8e29146213ec53984fe9527185c3108b631349080615b82e3135225ec3388861111a1e9c434884f109a218c440887f069e077449388b70dbe26ac2f782010c2e1a9432d8659062a0c4c23c87b1809a1c5443a8793050e1ad61298251055d080636f89ab14960802104c0e1056e0b8c4d4897b0ce2218444687fd0f4e21a44278833109a218c440882305c225442d28209134a1ad406682b30f6226b43108d3e8f6312c42a086df152626ac2718e010bde0f1470946b58b4a26940708205056e0b8c4d4897b0ce221a44278833109a218c440882306e20ddc1a781dd11ea249c47988b9133e1ad44d686e51bca2dbc31081cf1b52268454285db0bba269c3d88e291a952a162a08a890aba196c32c81af07120a1c23b8dec8f6324a445c85db0bba1adc4d38a310442092a35ac99f0b4a26942a080e1056e0b8c4d4897b0ce221a44278833109a218c4408823069e23d449486b5166e185c2c281cf1bd11ad636f89ab133e038417189a900fe08067178e2081c32d24147827912f62a143d88951057a16ac07086b5125222e468689a90cea218c4348881109e21fc3ce884d15f608041ba817106fe0c6c03083bd1c3615c44d685db19bd2bee3d889510d6a2a140708d0d135225ec15e8675019a218444687a705661ff4434884f106621345a482791a1a12c42718afa969325ec54287b112a20af435a80cd0b5603841be8383060e05c46fa83751a1a26a21bac67516920dd23d8c8b901c200f44bd8a850b561ad447a89291a1a26a415f867510c62194430888110ce22343ce88910ffa34dc146828f0f6238940c3818500c202141de847b08060f141ed846f134a1b544d686211c2d38961bf83ef1c130c1c702c0a5054534de1be8e3904291f4e43a87d29797176c2f78c1513552a164d180e112f61ad45428951019a381413c828d1c1226a4165867510d2213c4268bcb134a169469b8e5e97972f2c4bd4e0981c22f0a702c97b0d6a2a144a880cd01c20df41c1830702e20af45e189a90cea218c430886b1102223440e879d0f4e1d1415082b306ea06747124bc38b5a1a12542c9a301c225ec35a88b9150a09e41468bc313521ec4337886910ca213c433884d11222f2c4d285a51a6e26b472c837f1c120fba69bc6d50c2e18e432d8c4b8bba269a5e5c9a90cde218444687fd10d2213c419884d124e22dc47985411c4e23d449388b711e624a436a86d70c2e28e433085850b06268423b83cb090e295c25b47b181c22f0c35a88f51252030c70289ad1c9a1ec431085a513492f0e2d684e10d152a1601e89a301c225ec35a834f124e23cc1be8307100226a415f866f10c621a44308881109e22343ce88330f4e0a840ce8215041616940dd89a505663794157854101aa392c2c248018b5a2eda1fbc61707ed1e9609b80c087ef12ec1e2859287df00f408440e181c225ec35a83ef051a0de43d289a30b560fdc4d4866f10c622043ce8a85135a20044a880cd0f6120064bd89a9057e2002542c97b0d6a03841f787a513460a341fb89a9096219bc435881d0e8a218444687fd0f4e21a44278833109a218c440879d057e0de413c834f124e22dc47986bb0dbe)))) (q (q (q (ReplayFast.packedGroup 6 0x66a395c76303351c9e3af819a82b31d540ac41338ea204ca392c7530265028e39580a28e3b1cb405140718e4e01c238cc72500e1013638e804c8e2f1c5c02646fb8e320132005c6fb00151be637c800a8def1bdc00546f58dea002a722c6211c9531562f78c54986315046184a578052295a528c02b14a1390e16b8c9c97c300d45f046ed80321bb2568c54115a105ee167817a9c3f0b9c70f4bbf857e2efa71cc2c50ce529f601a8a7c81b300a406c41838116060a05cc01701710a1e0468286836300640d840d78052035a0e9c02b03a5074601581d0879f00b41e743d1805a0f421d6c01b07590eae00d83aa8073005401c403b802a00ea715c68d13fd371634686c094f31a3c53c4ca58b4e32f260ac6e318292f7e0118bde87cf00d41f3447d812e11f205ec01f017902fe00f80be8183007c0604291812a0a4214ac09505290636049818c807f00bc01f4a81844e2a020c4c093031129d601a8a7481bb00c406e40df8062037a0ebc03303ad038e01880e285270254149418b8126062a0ecc03303b1076e01981da8787008c1e141b9804206e20dbc021036d06d601081b4826b024c09a47a5803e1e92645c43d19152f960118be48ddb15042a5854d001606c437688710ec92f2e0c082cf06c12f0e0a3851d00be0c9a56cc03d022128a630d88911b5d0d9e1f2859881c32f0c4d4836701c225ec1a189ad11ea24a419f8341010a2b644d58bcb057e2bcc194892911721b046d78695134e268431d8a28979724a445c86170c36269c51489a10d2a38d46524a29884617442ec8a05060228a256ccad913512c6e5e386c095b303841a189ad0d1a2f1c65248659a1e1b0242ac88110aa37122cbc4230ba10d9e4d28bc3135203841a189ad0c42165c49483291172219415b83671b522b644d0868d0d2626ac58d89a690cb26945e189a901c20d0c4d686210b2e0ca471c89ab063a38ac4d18bcb0d621acc721886710ca37c43384e43925222e442588910cb636bc13c89a7070a05045024e2b81c20d0c4d688f512520cfc1a0808512f60ca47154e3981c20d0c4d6862112f60ca43468e350d812f0e2cb82e3178538ce0dd8a0f855e21fe5078672904b108c27d459790fe03842cb8343135a23d4494833f0682021419488249c5f108c31d85d0952731ec4a8482593520f6c2d28c27104921fe2cb80e1068626b447a8929067e0d04042832911721b8c4d5868d1c661b04447888110fe38bc2d1858f0c762a4a719c0e111ea24a419f8341010a165c2d188b9184e38be1f080109c570afc4d2892911721884338886510ce22443608daf0d1a1a544d389ab134217fc21185d70d6e087c5184e29884611ca412c8250cdd21361ec84c49063087c2eb4597934a03841a189ad0c42165c4d4897b06520afc338882590ca219c3d5c8910d8d165e4d280e106d225ec1a189ad06520d3c0ee8927116e1b8c4d586210d1a1b04448888f1126219c440884f104a1eac418887f109a165c4d185a90d1232f42708e27933e2544712c2bd1485165e34686211bca15042f78a8916de073c2ae86a10462165a41fc84f107d38861ee84cc9c3729643504e17807a044a551c1bb154538565798db89c270b8c6864e0195aa318a6ffc5cd0a0520ee150879f90ce1e7a390c8630e2b220441d462f953619ca2f6c68d19b218bc038872110ea1c5434f85ed0bd601326fac3b3073d37ce30085d1087a15b26f6c487133d37a611582a09b832814358471f8e3e01c26a5c23d044534de23a853c99bf19bc5adcb5b10c9337611982a099b30c543514c2384be09741574b9781620c541514b498cc62cde2ed86b68e370134408871a950b121c25a4a738cd2157252fc5830cd212d251cc68f1447177c3504819825a14fa3fec84d109e20623dec0cd057a0acc64a84ba8f4f2c2c3ff479d89b21a1a3a2cc63175e326a1fbc1bb0413030c15942018b521a22070c0e105c626a4170895112f608040ee834f056e08244d68745019a19d4430888d0ffa1e9c15981bb1c8e18844d285a507ed1d1607082b705c626a44bd81dd069e0b844a88201041226b43388863110221fc3ce87bd10c222343d3899f0e8a26942d283dd144628e40fb8594947324a41c08135060a163c2ca826f03763852419c68d0d41208e2a089a28e8b267c51181dd069e25ec07082b705c626a41708951040208244d6867110c6220443f879d0f7a0d3c4a88209135a19c44328867112221a442788330e8a337a3dec307063a26ac34686a10bde268c2d58e1a8e8b073c1a78951041226b46d489a10ce2218c440887f10ca219c4488869109e20cc71e886b103a1d14426882311ea249c45b88f3125222e451c89a317ba26ac3468e430d8209e4156838102e200441c387bc9473267c49388b711e615045b78a85147229cc4d54a398bde1a34350855d0626165e1c48596944707741a7897b01c20adc17189a905c225441008209135a185c31089a506eb0f745ff420999b60824066867510d22184435884f111a207441987a70ffa1d14159837505611f5e5cb80708f7b03bc075803b014e1c34378cc230015165e32d8659050e10d43cb83ab06ef20443eb4375819a23d449388b711e624a436a86d718f612ec244848b090e268451c8645134a38f41e6800b14a21bb40a8887101de1c2c01d420999b623d449388b711e6) (ReplayFast.packedGroup 6 0x2b638f89f51eae2fd424a83a9074e2ff405686f081531c7c4fa80a91eae2fd2054c0b301522ff41d186f09eb7151c2a286f09eb32ba47abc483090a1bc27aac71f1ac21bd41d18bfc9ea7223c3614f5181a61bba7a7c77703cd3d3601c81e89e972f6c50283229e9313847914f4788fe26ea7a2cadf18ad2de626b8b789e871bf43f183d09e83022404681ec9e7f095412e81e69e6f19cc4318add1e6d3cf61c78d249e7719cc4318add17ea127477983a917f93ce638f8bfd0752127279bc71f1ac22ff41d186f51e6b12140578bf48747120c1d184949e672d4c29b4f31815e1262797c4d519853cb63108994919b23142ff861b11993cae30d89ca9e53186c4cb4f278a8626d2792c2e512993c8e2d3868297b7143c5ed4f21816a3c7e45e88a90f3b0b943ce4f1d88f214ea78dc4e119853c6675c8e990a713c5e32d865904f639fa78ac4830a9e1d52789c47f096d3c4623f87549e1f02dc1514f0d82c20e022e3c00f006510ce2df84330b8d3c2e2f884790cb13c2639880b89e0f176c1d085649e0b06b42b24f0388d2322a780c2a51dff19a424985609dfb0f145b74efb95b60a9277ccae109393bde05a8ae315d13bd622984149de7120c24286ee9de3123c37a4eef926e240c5104eed969a2d3c2b08cd505493bae2a78ee9891a3492773c1c5038227da772c71f0fa13b8e6c486709dc336dc5608b6308e205ac2994edf85aa19ca76ec5730ada091c0da4edb8fb61f4243cc28510f12f8e2ff8be31baa1aba76cc1c718752f8e30586b1048a08ec2ba85d30bae0ee42358be29d6711fc44888951ae22e8c75987549daf206c29b4ed589320a94769c3a11da306742b94ecf8bfe1abc358856d08923b360a385168e7b1bdc39e4ecb955e1afa764c707112d3b1e2a4862b1d8b349444786be9d871cbc05c4ec18b36163a75fc3b9073d3af62f18a1e91a323444a08eb713b53ab626f8eac9d771ccc38b4eb9811e022c29e4eb79d42144c2888a051d6b2bd43584ea990123aa427349319262003c4054eb3903612d474f85369d630eb400587d89d3f0e5422a8497092a02bc21a8e9e9d5f15042a189bf0c722702755cb2308fe3aaa756c2e50d0d3aae27384591d253aa625a8ea31a493a9e0a7809f024e0462752c3a707a13a8e2a085471d293a8635786b3064a281274fc3ad0fa21f6c377854d07a13a76692888e9d3729941cf844b08921aba749c5470a8a15040168c57015e3a4a74cc1831d2f1bec3ae4e95805a1164749c3d100161f8a748c3a909293a3e37a87e89d1b1d5c0c14e8b93ea1f9c20a4e89890e12da743c2d105aa2592742c2d5057e258a741c5290a56003a740c46308da101a73fc47908ee288273ec6670d1e12dc4ad80cd130939ee06684ba9cf339e44b182df129939e616582c9129539de0b081889ceb11b4234839e9ce701e403e852e9ce300d401884c89cdf11b41f34e6d8d221a3c4e04c3b8a9230ea734ce6913be17944e84e6b8c3216f2734c9df1cca2742733c84f102239962a1855c9b8700846e14e5f88e2193c298c07f0a6914b629880810a59396e03e80790a69396633384b71c9f32541594e4d87761002725c3b10801382e0b580e296832d044b182c312952d0616c82c1129924562ef85ef139524464aa80cd12fd2436484851b094924262558145094923b652e850711d924161cd83b511e924062c883ed0b3123f601a80330b3123e62c384b389660aca47ac5d110f61852478c5d310ee15d2476c4f30a1621ec03048e997fa053c38f48e589b6237e2d0868891ab06b415048c18772227e212839e911b136c440c5a70d1121ee2e8823d0bb121e60c082d906c921de11c81b490eb2d041af48738582071c0f58c7b007121c60d58a88802322f400848679172219a42fc8b510bd2176458885c90b7235442d485991a2216242bc8d910ad213e466884e908722a4421481d91922072408c8c51021203e456880e901723044054085914a02123e1c8a30f8500be00e802e804b2274012486f8042382a01fc01d007d00e604480388077022401d4039804e00e201dc0270075021644f8084801f003c042401191f20042433c8f50021217e478801090bb23b4008485b9222004242cc90d0021215e48a8010909f2424008484391ca004240ec905002120464808010901f23a4008480b91fa00423e1c8df002101ee03d801080f301e40084035806a0042019c033002100be0178010804b0094008407d80fa0042018c031002101363e1804c80171f0c00547998f861e623c4c7c30f111c463e1871080e3204403846f990221be23f6c8110fd91f8640887e08e33210c38c46fb90861bea37bc8430ded1fae42187ea8deb217c37a476990be1da239dc85f0e751cce42f87328e1f217c387478d90ea1e323f3c8750fcd1e0e43a87828ecf21d43b3473190ea1cc23c5c8710f151e0643887808edb21c43b6473790e21cda3aac8670ea9066e440819a8267220409940a39102028a404c88110151c9e44687268f9f223440447518f9e1d42395c7cf0e551c763e7871c8e8f1f3c3a34725903a1c92402c81d101d1e3e40e880484c3213c130469990ee1a623c6c8730d311e2e43786988ec721ec34c476190f21a62335c85d0cd51d7e42d866a8eab215c335475390b219aa130c78d04c11d463c782608e5b1e2c130419b8ec2)) (q (ReplayFast.packedGroup 6 0xb4c6e188ad0b5223126e1c00d059e0b4c42f88ad0dc2168c83d88d895233aac0068a90951f3aac0068a8f056e1a24548c4d920ca210a547cdc3118a3aac82588b90046007400684d5080a1a241e283dd103a150454880b511520b9c172880f116a22c40d6830d038e2a3c1504a918a820034828880f035a2a4442e505185c622d418682a30f3e220c82850838ba61644840c26b03ad41fe2a38a129a7b071c69e507d918a41ee80b881ca0cb0af442e4c6d88fe02d46368c7aa0af06b4142904f90761f241af4f7d8d2a32c2755c8bd00aa008c00f801d001a419442d8eab1efa1a1c25586e3117222d483788a902bb044c087815d03153df645e84db001a22e427090569d5722f475588d9001a419442d8f7d209d41e663d885ca09f413c33f90778cfa41d6011801d00b23e7e2028f9f081141be0c08b8d17f1413e45c800d209e415e421905d1161413e45c800d00420b9417388b1116a203c82b8693109e1384341904f118a17fc7d9504f801a168440e862114d53aae45e800d20ca216c02a801f003a41bc4588e0b1d563df445c905d11520b94824904e9d5722f4755800d20ca216c8378e0b0dba1a1c26d88b100aa007c00e80591172145c82e85250a4e13d4454808502120d240c586d5063a09bc18250738b421a12838c6390da941be36e86d71b9e09d402b802300b200841a582f1010a1ac431f90630c2141b6370885ea0d70d0c37086d6a0cb3aac02a80590d3614747bec4db1b393aae601800d1d56216c45e88b11efa22d445c9065118a17bc23f88a3113a004c15c830d0d4a220c6b8883b18ae1254834cf61035e069c05b906787520e9c509506580460084831c5a70ae541460118021061a41843524f7d9162300c45c800d1d56216c45e889d004600841a790510dc223643468f7d0d3e41862ed85ef0aea23127bec68d08fe220c43e88871ae22e8c56a881b18ae31ec6ec8db90c523df282fc85310f9414660188b9117a22c482e90511151417623f905b98f6416651f8ae8a0a30b945d54eab9d5641363718b249d57413446c88bd180622e4458847f116a35b44548055001a3aac405905920a2382c071816309fd41660c5815b209213fa82bc47f113a004c5d38891112a3acc6b88ba30eaa206c25a853708aa3a4a755c47f113a004c34a8ba71d6622444478d7117461d544048eab096941560b88538a0a711a4281504d8dba1acc45e8c03117211fc02a800d11620c7445a82f10dae382c8249051108603340c08c7b209a201a828c01f003a413e270810aa09b0b0c3a380b501d5412e2688d9ca09305840c55047835e359a822c6030c020182821c1c70a960acc06986f49b4b12e46d28586a0830f2c1e689f6965f1ac4357856f028e2cba81fc31f06423754030844b0d5d40f628486b30d5e0c7c190844b00c140ee08f8502a073029425443e787320f9a81bc4870ea940d62a08cd31926071c410830d151628342c282b3055e055c72250338cb22b3c338503184ae065410c502f850a1982816c30d059a40ae0d6883aa053150c30d855d204f31dc812cb4d1091317e2a18c5f1add408e158900d065a1c7a810c4310755407e62f855ca03b151c3aa4a11834e284280dc3130bf61a8280cc5471a49405e3108d178d1a1afc3468d16a02b13442625013905a196a808c6e10f39403e0b180dca01b0ac412d82b2a017029c15150098b56401e01e84049437152450d5005801e00c2801c48109d52a6e05a8d5115360a8a800c19303613db600b801503ca2adc7b688a69fff1d1c4034ffd8a961d527fdc24105213fe62f786589fef21f43e784e69feb2bbc3af4bed859e2fb27f9c9f51eb6214a6b7c1ad1add3fc635f8c630c42274a7f7cc2516ff2dfc6314fed835a07a27f5c08f011a19827f4c6290d812c563048b149fcf3d040d689329fcb00b401484b89fc71c7c7f0c70b0071286650c8bfc9fbf0ea42f88f049fbb0b5416689989fb717dc3504dd1974635c46e88f129fb30e846384fd785b206041b14fd58be6196a7e9c54d038216127e8c5ff0b3a3e5e7cb85d29f9f33e429f4fcd8b4e0efc2b94fcb8e0e207a7e4c479087219627e3c54f0de93f160bf85389f870efc7e0c4cf09493efe04c80d89f7b15044ec4a49833a29227ddc25303d53ee628484a89f6f14247b5488189c222027dac5f50cb13ece2d3856e96e72dcc1514fb1891212d27d7cba309793eb60478e7e9f57121c6924fa981863c4a7d3c47f09693e962d08b629f471f741e748df89c2237a7d0c39507a127f626a89fc9f3f118423e4f9d89b63daa7cdcf8f09fd3e467c884fa9f3315d443b85d69f2f21dc2b74f9588f214da7c9c9db0a86273274bc5390a6e053c0c184791d2d2ec60dd8bb09f23059c281475d83061c643ae4f8f826e02f27c6c13709593e2e2ce8b629f1317fc35b4f87833e0a927c2c5ff0ae93e0e0dd886914a616227c0c4dd1ed53dfe77385849efb3ae479985391d1b1c7c0968e8c9ef70efc2554f798c42269246dc4150fde013446d800a977f2efc4574ebb9d7602e27bbc887103614e27bac0991ee7122c25b4f718c5627527b7c017002a1dec0764571877e15c27b6c7a3168e03b27b5c3bf09493da6245809f096d3d9e0a885389ecb060c6e94f63815e0a9a7b0c485015e125a7afc45d09693d765d28b8281671acc358860b1461) (ReplayFast.packedGroup 6 0x1a5435e86931016213c02c8c030d6e3e2445c85db213e231202cc00d151e2164847907b10d6206c45888a3113a142445c85370a722fd47218477016e1d7202ac00d151e2164847907b10d6206c4308b9b15aa218c56e88b11146227469988d918c6213c02a8e770d4e016429b85d10bae11dc30b847104de1b1c35f8da90c9e021419a83370cce202c2bc85231ac2142445e8aa9117212d4638838907a139de458800d1cee217c18e908f20f6218456a8d3311b2318c4278863169a3dcc451889d0026300c45c86b71f12176c462909d066a0cdc85186bf0c4e27d4852cf5b10a6157c0d38f56a147003469988d9213a0cdc19a8a8f10b2423c83d886115aa318c42788b11cee217c18e8f89118a1adc2ed8c03117221a46c6886315ba2d34451889d0026199435e909f8abe19640d781a708ee02b284ec00d151e2164847907b10c22b5469988d918c6213c4588e7710be0c747c488c50d6e176c50682af0d861b1c0dd86650c2e188446485910b4a3aac4074e7780aa34cc547834f0dd10156006908f20f6218456a8d3311b2318c427886d0e0e28344348d8d10c62d344588f7311462274009909d0bb617fc462805518061acc45c8307063a22d45d3832f20c2199415882af0d8e0d842af855d0c4e053c0c783a713ed01560068a8f10b222c4847907b10c22b5469988d918c6213c84e85ff118a176c435881b141a21a46c6886315ba2d34451889d0026015445a8ba7065e4184332869505620abc73b86c680ab427445886ad001a2a3c42c908f20f6218456a8d3311b2318c42785ff118a176c435881b141a218c56e8b4d11462274009805505620abc36186c70cca1a543148e778c4e157c405818f0a1222e429c81af029e02b202ac00d1162423c83d886115aa34cc46c8c63109e42742ff88c50bb6218c5a68f73114622740098335066e015431386bd13ea35847ad88530abe15741c681a70de901560068d3311b20ca44588a8f10b2423c83d886115aa318c427909d0bfe23142ed88691b1a015435f865b0cca09e4755837d214622b41708e76a13b0034847907b10c22b5469988d918c6213c45886b10d5e0c7402c88b50ba20cbc30b86c69a67423c458800d0046008484e85db0aea23142ee884f214a429c3578d3300b3003402c909ea14f429436582f70ba54296458800d00b21ac435b86cb0ba2427e23484f3084d427644e801320f621a4430886d1b1a2834383909f06520ac41a188b5213a4184331836306be053c09790a186123eb284ec343116a41ec4308a0d05061ad4435881b0a7214dc0bf909ca13f427c006907b10d6206c4348d8d0daa185c32d865904f24284852885f20aa428a852d07b10c2283435a82832139428e61e88b0a14322c4006853902e205fc61e885ea13f41ec435881b11621b7c45a8fc5001a41ec4348d8d10c2283445886df116a418402a904910da1c1c5cd886310122d3c56e8f7311462274009909f0506198c23b830906be0d94850832d0302202c4fa8d6105460a843a587310172068c08c84810dea13a41c58494a143012c4588f731146227400f801d0026149c29088bd01c6421463d84b7096a22a406a810b13ea358426e87d3117212541c482a10dea06941d6509fa0f621a46c68861141a22c436f88b520c221ac40d8537213b41ec435881b113a004c84dcfad211b05e429c506184fa308c32d48b1801a2a3c42c88a30026216c83088b1057e41ec431886110d62c2c5cd881b211a1a94333868d0d220c54189830d11b2202c42f834321361b6c29088bd18f63a5c25b509b801a216c846868d11b22a3c42c88b1057e41ec4318b0b1936213c83086a506260c544308a0d10d2363444e80130c2e190431f865b0cb2021435a814b1f594236830800d151e27cc42c4f73801a21740068a8f10b20afc0068f7301a6031400888a9211a219c2698d9ca1331acc18382a29ee7003483d8861173642344338d9d099e3dcc45e5097a0f6425676b886aa12702bc15150918046007c256907b10d6206c4318b0b001a228c44e8013004215d42ed86a710b61a9418983150a6e14e40a88e7ea0c3008c0109060a11f003454782bf10b142360068a8f1e6a2162845c5cd06092ee60d78bb8a1130b1442e50878442174a842c023003e0034243847f1016219c83ec50909591556585869f15ba34942aa8494a0f70034547867310b141de18e837ea0eb1a345d4506584d6076a825c2bf10b93aae0d68c5198a219c2548c16d02ce0c12547ceab001a2a3c42d8a910dc6412c45484d920ee015400f801d0226043c06d818aa0a315142a386eea0973aac26a90751d56412c45c80b5001a2a3c42d8a910dc622d416785a70b5a1684462880f103a06b414282a50f422c640f381c71161214667b885095233aac54884d50d05404e14281c720261612790c4d91e3f0b9c3434a91801a2a3c42d8eab09aa169c2d685a10d0e2314407881d056e06b4548882b19a6176c3588307054222c418e87a1038e22d458c8dc3850a079a548c2b71d56412c45c84b10efe2bdc15280b51e3e22d44588285038e079a547ceab209622e4258800d151e2a442d385ad0b422314407881d035a405c2f78a8911b2324c415830d15ee217c15286e11e412a4654882b7151e3aac00686871b8622a445882b90576217c45690110b52168c83e88d89b87))) (q (q (ReplayFast.packedGroup 6 0xbc03e80250f86226c26e866f108611f4431886910c20b5c5a68b4f1b1a2e6c83d84ad0806029409b90e51a660a9427f81ad035e202c4078e890b4a12d4063881d0796410437786251e162ff283dc00d006600d41d083f50aba165483d5103849218446f09101877643fe25284ad21f7137405e50f9801a0b6401880351b2a1a9c3568dd50a12144c6e0860b1016213c40886970a862a7c008848721f2216402ac0550cdd43e600682d90d4e36543568509006200d454f880b0022121c2898dc1109e1a5c6ea860b1022136c34185ad18be203a16cc00d006200d416c8a2d953e004216cc00d05b22164516866f10d6206c4308b9b00fa144423e8509101600c401a802f090e14e40b884a121ee41e442150f789ba042a75ac00d21ed0b660068a2d0a2601e46ca85111d6a062c42f807d08fa14240188035005e128426d84070b5a203c142810b1086060416c8539103e1c1c1b28fd7060e43cc35886dd10ad3ad600686e31d6928b635b90f9001a365426d84a9094a050c1dd8a2ca1f3003442c86b7063a217c3378863169a43ec25683a105ee01f487c82930bae213c61283bf10210a4e21e84268483090414950fba1f643f65a78863179d43e635b8a630d5e0c7442f8d9521f21b7442c866f10c62d3c87d84ad001a0c7c17c83210a0610f403050fb860e029416882a2a1f3003403c807d0dd214d487bc4d11ce143d616e8181212143ce197885ca1e317bc54444a1828a145c25184a1080143a600690e8a1df05040c450ed857e375a875c6390b3143a630b862111fa2072871c3330d8d28461d483a7142121c62a081ab10e2439c8744871951221c487150e99dce27d40f3822f143d439e0e28f3f0b09439606584b6835706ac871c1a11425438606680ea96632cc424c50df8c7a421a86ec6a10cca157a86dc3131bad436618481af053d435e69b84008faf1f5c19e427f84fe06ac0f350d58dca0dfa869c4750805434613e8faca19f1a5436150cd8dc61a12865c47f097143262a5854d0de9431e27d90c588e21742861c63f0a4a1b6a860c1510d8542fe142830d1bf542f658587c6a1771dbc0e850b784b642da85cc18f054142de128835ea16b121469247958ee21e52859c65706c942c634886a2a15f120424b50ad86120a84855c22b06bd42a66eb90a78e560c2410d50a5815e1c72851c6911751427e26184009a8b35143e3509d84ea0d3284bc79f195a1c1c15082af03be0c341af4c0d85723032787c30b1e1d42463398b3d06c1423e30d8daea10b151437a507b8a82207282dc5a30d113f6e18680b505461e8c3cf8aef1106125c3338ba895bf02d456f8bf89ee71a1c34185a905d139de240905a98ab06b462a4d9d96e61a82642c1d70b2131f60eb8598980717e434f4be186263f6a590c33701920ac2581c673151f31f425c4a37807603c246cc3170df61eda464c59f0ae523162a08c1091632c0c15148ad8716104a454cdb30565229655483d09147035425b489d941a0aca02ac85310c1008e0e382c9164219c200ec6190a922bfa009c26905210036006885d001a423c83d8861141a008c15888a511620154009885f0186007400884cd1146227446c48a38dbe2f8244ec055001a423c83d8861141a008c15880c3003a0044266889d0c420f74464489da11e41ec4308023003f2b54363401d918a0034009885f211e41ec4308a0d00460ac406182af00aa2b5406a80cd151e23645ac8a371152003442f88a3113a007c00e81710eba04240e182e111592d6631386c6951f27b445848c5918a04bc51b48c5918a28de8478b5920f52316847907b10c62d3c45cc12d054502161b1812f06bd016621a8c70804300841b0812d18ad00860988c56802701641a7800d211e41ec4308a0d00460ac406182af00aa22740098085004222e47d680d50192004445488bd89ae131a45cc023211e41ec436870700af05fc1858360804306ec02b801d004209340e181cf052622b451b88c8916b176c62c4085a11e425a02cc023211e41ec436870705060c241af40239806016446c88b100aa0ca436b86df116a423c0068a8f10b2008c4338d9d09ba3214421402380b22364458805506521b5c36f88b50656228c44e832d001a021433386db0c2e2a3c42c908f20f621a46c68863169e008c00980211172196c2ed8575118a17cc73f80b717e922e6451889d00260a0c1a98f0f1cfd0216006805911b222c402a83290dae1b7c45a832d06561b6c30b908f20f621a46c68863169e2d344308023004222f445c8c0308ee021446285730aea16ac2ed8c77101d300e02c88d91162015419486d70dbe22d436d8617211e233483d4085914622744fa871f01092336435881b10d2363433083590a7d22f602c88d91162015419486d70dbe22d419586db001a423c83d88611b3a424446288bd10a642142678010917b00342a18541109e18e44644059801a423c83d8861173622c419a833700b223344338d9d099e137445e8843210a31ea466d08f20f6218c5a78b4d10c222c4451889d00460084601862713ea1c7c04288c5119a15d2042cf731146227400980851eb617cc2f8885317fa3d5c05b8d33834e0a92601d08f1b1241ea042cf73113a004c8524059801a2a3c42c88b1065e217c18e8337066a423c83d88691b1a218c56e8b4d1146227400986650cce) (ReplayFast.packedGroup 6 0x2e6c78941a18bf624e446e8097012222846c2893517ee1694337891d10c621845a68b9b05be12ec25b8d3f078a19a424584890c4e10041e883a10fba15840d086f085bf17ec49c8d8517ee19bc4318b4f0b4a247404980910186319415b82df191d319606189390b4a247449a80930122319448c810b014a36aa5fbcd85126a12c404b8091080e0f145fb867310c621845a78ad5173612d425d866701861b0c6e689191cf624826e6c0930122042c08880a5054a24840d6832f123a0b844924bf78126024403982b717ee450a6c2c5fb1272025c04980910b3a2afc203840912520f141d0847f1f4e1ffc3c78add10d6126433980a5056e2fdc6c245fb91ba025c0488087114219bc431886910c22b745298ad5173617ec89f892908fe3c4c25a83c507960f346e68407074216ac24c891d1eea188435f86c70cca055c7bf45fb926a3e6c3ad85fb128944fe1df8dcd0c42297a7cdc9350cde21845cd886914a6218c5a78add0a82024c048808711423e6c48c9149095202948a680c302220adc699914b07960f3489f8a57124145363108e46a2972e6c56a88dd010e228425a84bb0b0e297c333848b0912097431986c30dea055c6b04f9b926a19bc4308b9b10c62b7435d84b100e601dc29a91490952039403a807300ee452c7cd8930a29719bc43185410d2a3eaa8a4c92908fe12d46ba8dcca28f13ec49845fb8d1a237404388a10cde218c430886b167e2c2c56a881b1bba362c6dc8b830d8617ec2fc86351ece28828a2c3b11b29450e48c914181c6044289fc67110d2294c6f2513d8c020edc2e8846f073d44ee0f7837aa2730c9450251378bba16f2422c6fd108944d635f84b508ba0f42899c3492263190436d512f84a63fa252fca8b1736297a896c31b2257047c0a44f2597f23c92894c80511292b3e1428671159e196a893c4d109493bc6226814700c12aee2468ef088b7202434a84e720061b0c22d8155013604a455d5125863e1ac2891c1d50b2144861a386d6a23f1b7c88ec645068a1b5288dc921001e217288ccdb71582445e0b580dca22b106c2eb4565803600642b251138ce2296c6125053a0a613fa888c0b71f8a2e3c62b47eb882a1fac3a7510f9232003c421510d85720aba885c31d1249436e1418a20a15306bc86d503d89f610946ca4fb187123ec260dc5db0ca61adc183836495a30adc33c886b168e218c5a78add03ba441c48c84d7125a42a44904681869e154c15b8095012201443408c1b12722b440dd81b9041d306e15b866d0ce2218c4308b4d1736311431c8b63125a0bb426e8fa712511a0615b83c50d0224e43388863169a311431c858e8d03024404b83c508060e842a9875b056e025402985410cde218c434886d169a294c383855d0ac2176c0ce8681041e06ec2c286170ca627ac1e186b709ba0c1c60d8918801b003481e503f801a40fa802c00d20092c560068b14a08b00348224dc1801a370275bc00d1d6d2cbe0068b2e816700340594f4b801a3d2a191c00d0645171e00685c69d4300347504be3801a2f8a03dc00d00f5396e0068e5a91db00344764079801a01e2018c00d006101f6006807c806700340194e71801a39c201ac00d006923f600688fc9bab00346ea4bdd801a2f7257ac00d15e928c60068a3094e300345384a33801a28ca030c00d00c1289e0068a26940b00345024a2f801a28ba854cbcf10c228346068b9b10c62b745a6886d08fe237404388a10b4a24e42a08aa5188a214c2d8910b0796358c19589f50f061e347448d831e6a0ab451690a92081442e2a08bcf10d2294c23f886117362a945068c0d10da1c1c4318b4f15ba237404388a10b0612e45688625055a073485680aca20f23744509103816a060469980f11eb243e6386803aa0f7218c5a79098a0d3140c52e8504a06b177c49e4f9d828e04ec1824e73857640d2516d06918ad0b660068e73102200d4516910709b6216416c85db005e19bc4318b4d20f6100c2238f9c945b441c26d800d220e39cc87c82d91b2a28b435983f5095a050c5029102a21312b4733c143017928b60068031006a28b4006910710b239cc4088e670cde21ac5a390f90962396c36f885f09ba0fd442184ad03020b7405280eb019a2172883c00d1ce6204487c82d9006a00bc6ca84a9094a0e842259107140a440c42786b31f3a101c8848859179a3092884c00d00f200c401786e30cfa062c08880bca20f003416c90f9094a112c73983a1095220442ed8035005e02ec0a188430d663e7420391071056291438388690cde216437186dd0b5a217c42b880f050a43cc7eb51078aba3c142a0880f0b4a20727cec00d00fa11f2739d0f91ce63e7442c4e73801a01f416c85ff0c1210a46ca8b1521f200c401a9107153e0efc25681370a0639ca883c00d21f20b64304807d0bfe10a44278031006a133427d80111016121c34b800d006a00bc03e83bf08fa100c337859d10c6215440e4e67801a00c401a84cd002243e416c85db00fa36547338487101613fc27d84410852281409b84ad09522f3483d51058d2a1afa733c55321f20b642ed91051bc219bc4318b4d1cce0e8487f5105801a00d487c82d90bb600cc6ca8a05220a12a425280bb0742210c6a88863169a15747828541101e20742d28594a20b00346ca82d9140a04943028031006a133400890f90bb6)) (q (ReplayFast.packedGroup 6 0x334c0d68a8d12822b2c21c88691632294c5aa891905ae15048738b4f10da0e3415082a5060e08d405880a7229e2cdc2f289449a9f32d44308ad51a9e25143468b29151a25045aa891905ae32d44318b0b1a9e2514854868d19b221845068ad5010e22846c585f9143e38244904dc58c6a371412d91909c130b5c46e8087164227d461191749a9f0774546894116aa246416b8cb510c228344348d8d10c62d3c00f89250aa61d6c18e892116423d0c05280b5014e24a459b8d131a9e196c70481af045a0a826a7ccb510c22834546894116aa246416b8b2110c62d3446e80871142308c4fa84ad1eb6353a7a1ccb510c22834546894116aa246416b8b2110d62d1c4348d8d10c62d3c00f88dd010e228415282a3035e2cdc6898e090cb6198c6118e7f1ac204bc3878a369c13237404386b51bdd344e23b86272065340e0dc820a96ab007c4928b55123a0b84689892096ab2a344a08b55003e1a345f886651a0624a465a8863169e021c45081ad1d560a841529157046a02dc6c2c43911b12d5600f89251a06361449480e5196a21ac40d8861141a2b544318b4f169a2a344a088dd010e228449082bf1bb2344c170891d035a0a9405b80af1dfe34947ad87390eb203640c1900d16aa27d2689ca8d12820afc00f8925196a21845068863169e344a6c2c9291c121aec03b8073096214d42a98d849c1311fc65a886110c63d0c6924d8580ea01cc03b868d0d2a1a4c6c289449a27025404980911a2606740d6891d041606ec15782b30652030c1bd8e090211344e04a8093012243b41528307014a0dec69a81089a07137465a8861141a218c5a78a8d1282007c49281a10e462fc44908d0305c224740d690390549340e04a80930122044408980c31c0a340c1584cb5951a2fce5f9894098930eac1bbc3770f2d30fe5a6855c966f154c3ad8b36951b2a3449487f5003e249426d8c491272405c31089450dc630fc4908cb5160a35cc89386871a260fac54f4cb59272136c6cf8cb51d1b32ac3634c49951a24a426d801f124a025c0488cc111ca1684661892d05c60b9420484070dc6248448e891907420f144a285ef1cf640d47824a8d803e23740438a8d127231244a2868d0bde362c441887d110e35c456a881b198224b43618db918ae14e47998f6704be37447464a7394e61252624ca8d1272007c49286e31622247461f8095012646840d682b705ca248448c8cb70f3633045068c4912592a3600f89250c42468c15b82e305ca248448e8919038e06b454651a3803e249480b89450dc6025404991a1863a0e12546ccb7151a46428cfcd010d81467620383990785466e23f84b50f4e362a8ccc4370a7d465e3868038a32315042c24e2b859e3f6a5d8c5f317f921961608541038e161441b8db31669007e8c88921065e219400f87c490cb2ec448e82852322154c715875b12420b04197835f060e1adc2ed865b10ca212c3328d4d035a157a8c8ce2b12422ec448e82c12322225c38388931b1a154c3ad832f11ba2284142862922b202141b1835f1af205e48505191924246443328ba6a323188449c861723222ec403a81d7232b16842c85191928224845d8891d058238ac2a9875b035a3aac45a90ec9c5725142f78945176224747158920a2fb186c432c86518ed38ae16081ad061a34447154de3838e378a6cbc32f0d8d361649e89310eb640f25d8c9211b0a2504162867110c22e6c5068ad5065e1b1c30b862112722ec46cb892c97630b145d38667096a2ec459a4d978c2e18841ba89389b0b46446c28d9712320b9c26c91809b2f361449082c303020cbc6cb8891112a225c656881b0e0e3f1429e836308f211dc590917c9b2f0cbc36386170c4224e42d18d970b1d2e56197880717461c1c40b8891172936168c88929124224b423f8d851ada24626c2c2e709c236128c9c5a303b6082a8c8c7f512420cbc04b8091009e136c2d684070d120ae41e282e71232464449680bd1ae546465218c951cf5463e15c8920a31b0c341514905877224128c5c64f0ba54626361918782ae12da8c2cadd1885460e23f8d82a303024c048804f22ff0304089517d91ba021c45090db84fa436a8bdc5f70506196a8b8c4e70d3e102c8b85179858602d418688b122cd45de3149175866a3712595cb9b15aa2caa8b9c8910d7d45c62ed85d0a2df22444478d71161612548b6c69f177b0e845de516b96e242ba8b4c19d1511459e1978a42a2cb109427d4f4388fe2e6c25a84b715aa237404386650a820e5435f86c30c52189c0ab8f4299c333841af5163850a0d928b0c0bd0959457e05a8918a16742cc29e4a9b85ae2a6a8aec1770a7108be117835ea2b70cbc4a451598bb6194c35b830706bd455e3378a5b0ac11c262848708a2ab31c449451539fa61bba8a8c5e50abd453e45080870e2e23748a781c10de9453e46e808711421c5c5fe86f50f02086c3954beb8bde2faa6d8c5df1b6145363828944a29719fc33d8214a2930c1c14f50bda17a0d828a1c6dd129144fe65586c097df02540498beea06b2d343ff4f9b890e3a748674f7f8c2e18e481a865a9b9b19c44308a0d10c62d3c04a8093012243b4151819d014a083c1fb810a9b0b024c0488073228106f613d81bd03d5323e19a86290d8d1d4619a862904f6070c3a84c6588fe2fde73184b48bf7318c49e42df90c2) (q (ReplayFast.packedGroup 6 0xc9e4a08327123a06b42a9875b0d660c1c51b432797e2154c3ad817b12320c9c17089210ce2218c5a787f317ce24a460dc4dd09512f9e5f8867110c62d3c49285530eb6237404388a11e1e306c35c830721da0a8c0d781a7015e2f9c50885f117fa3bcc6c14c1b8ce2218c5a78f0f0bb6304e59b8be791ba021c45080af14e60ea41d38a1121da314c184907e94e72b745a68a72966f3c3c46e8087114234cc86c8f3a8fe72fc42a9875b014a4262193cbf10aa61d6c19380a520f619c2193c07302f62464049809107de044c26b80e282f7248415e8327003e25243f9893902f629144348be7128a19bc4a087f5166e20ac3838af71042237404388a117de24940c0830d1fb62f2c1b2900b05420a8c494832904a60cb40d380a51ae61b5449686172082297a193c01f12921fcc49c817b148a21a45f389450cde250459b88dd012a024c0438051009e0c9c1a1892107060b8c48e8c098bde39ca5f3cb3702f62914434866f128220ac3838be7124a06042a9875b0d661e64183836106ca094c57b82a102f620ac57b900b10422e6c3f9893911ba021c45081a712420cb415180a5016a24a46b9892d208239ea5f3cb370aa61d6c5924b3782f62914434801f12922cdc36e8bf2966f05ec522886910562bdc3f98939003e25244a2866f12821fd437089250bde0b3c1868c931fb60a84151891d125206740528be7095128de876892082f71fcc49c854102f625142f7855d074243c40ce8097012228dc59b86eb035a24745f385ad08112f9e04a809122952cde51b817b128a007c4a4807500e601dc37089410cde218c58587df1b8e199c348893d12620d0c6098b370a4240f259bc9410cde21845cd8c67125928de51b894102f625143378863161617bc698817b128a19bc4318b0b0bde007c4a489250d4a2b2e1838bee946f1fcc49c817b128a17bc878819d19a628dc48e417b803e25242a9875b02f6250436e86af0bb61fcc49c8cd3151224740ce8a37946e025404885ad041d28de3f98c088f330af4490417b97e219bc4368707003e25242a9875b02f61e642ed86af0dbe24940c08c1a8f3328dc3f989390a8215741d085530eb60394027916082f728dc24887f3127219bc4358b4710d2294c6c6854111ba021c45091910b063c2c5658cd31512157432c865b16aa06bc1c4847704a20eac3e887d90eda1bbc38f8799009a0744067817b050d2b2e337886d0e0e21ac40d801f1292154c3ad85db0d6e1abc18386df124a06048594a3792522b2c30b8a370bb62cda51bc7f3127219bc4348a532322363432c865b08ee094451b4b378aa61d6c62c8a9a95971fcc49c866f10c62d3c49480b51a662b2c4358b4715ba237404388a1166e334c54481af1eb21c3401d80f102fa3cea59bc9290fe619bc4358b4710c62d3c56e866d003e25242a9875b012e02442ed85dd127a17445f284030b5e07748838ac312492b2e494866f10c22e6c6628a8c946f1fcc49c866f10c62d3c05a8d3310d62d1c56e88dd010e22846698a89035e3d64054870d02ee28da546c92d08fe0f1425a892c8fe72a3449487f3003e2524565863917ce250466085a1125a163c23f8921057a03341598c95166d2f9e00f8949159618e45468929016a03942a9866d05ae2f9c2d2891d188b06b45784be7812e0244029858f16c60f5c27183c308112b2e5468929016a025c048893d0a8631bc4a082d717ce24742d286710bba218c5a6855d188a2b2a637c553012e02440298cc10b4224b46378e09a33a10225f3ca8d125235bc4158af717cd353e40484e699730ec48b04a8d997225043f98921057a2a3443fc87f056532e62d084db012e02448a28408996b0c7435c4b5b96b619e2616c86318072c2c6e34b558a8e063c2af484586861b6a31bc8450c6d1fce49087f3003e252415e81bb019a24b41ee8cc10b2a16644a085a50c2e18e4338891d127a21a42ee8c5d1b1a32e23f9c2bd0fe52cde1e283dd097224b2565c3a108111fce00f894903762b2c49487f312822cdc338886910c236345cd8f13125a0f742ca85990b4a185c31c891d127a077c2ee865a8fe724a400f89490aa615e43f9805100a633042d0892d0b22165423f8639078a24f430884b90a861ffc692868f22992b2e00f894916aa067460189410ce221845cd8acb0ce2218c5a68097012224f46229113074210242d28c2c9807007c4a48097012a024426d85a10d0610242c8820f0dba1b841d08639123a2514492893d050a17bc2a1855d204a3dfa5aac01f1292154c2bc87f3012e024403a807300ee014c59b89411982136c2d0892d0d0610242c886cb0dba0e841d88639128a24f421485ef0a86158c4108b9b1d12451a59bc01f129219c44308b9b18ba24f4565c6390b320f141ee8e7b12592a3606180cd158224b200fccb510c62d3c546894116aa246416b8d4f123a06b400f86691d560a841838b370bde251200fc8a1010e2a344a08b5512320b5c65a88631616007c4a290a90d1a33646a7891d18061c5c80c81ad169e23741528d25014e421200fc55315961fcc54689411a9e24740d68b5512320b5c65a8863169e2d3400f8925063a0a9465b80a512521adc78384ac9597353c48e8cb510c62d3400f89250aa6334c2ed8acb128a1d6c18e86b695972b2c65a88630a821a346924acb996a218c5a68d4f123a) (ReplayFast.packedGroup 6 0x3544384886310c22d3c56a8c63129212b436f80a522921aca391cbf1124a021c48e8921003e24d42d58095012219cc431886115ba2834391819d042a15cc17083a11b5a2462391cb4f012a024c45082a505422464052830705c20fbc69a837a82f7076c1094087810e05ec391894491432d3c65b4723809e176c0ee801f1a1517ee00f8b75126905ee492817b12920c7404382d50ce2218c4308add15aa22842fd801f126a2a347c4856d1afe1c8c1d091549143252404381dd003e24d403a80770c9e228449e8a8d1f2d228616a87bb8ce206867008860810f01dc03a82d503ba249400f89350b3a24e4338886115aa021c4a4864f0c4236e44a2831d03421c8c7c485fa8343007c49a8c63034224f41fa8a8d11e1021e492808702f62512043c01f126a0b542ce89390ce221845068921038e0acc15781570d7621a452988631616237404388a1009e17dc2fa8e451fa6008c2c486650a9633640268717143e1f8c82187bb079e01bc19d4c67877e12b25cac0cd03022e5478947cd8bb62a343e6865a98b30c34627c2b90541310619781c7221930860bc8c208e0b1fd43824c138742360a5f7c0a705492f9e43b85d2951b007c49a85db0bfe2a325ddca4909592a3602789448793135c204417b8dbe0c745f740738d1a2e9a027c3c91252014c027869b0a3a01d4039807702f625046ca8921057e19cc431886115ba2c2c5cd869f0aee362c333868f1262252424a893d084a13ec1d0839f0a422a3237fc0b5057a0a8a0bdc17b192e007c49a86ff0ae62d261d98d948dff007c674417b879224a4029804f0d36147400f8935012a02442d48d950dfe2d2449282e3042a067434f88830f3e2eec0bd891897771e6465b4b49803e24d42d483c912520c344ff88830f3e2d2415b82e71fb624625a4c095012208540ce918f054105ee02780c10126024403982e7230205ec08446ff80ee01d4039801f126a1a343478691129224f4498842520d213ec49083030a42176449686cb20ba343417389188793007c49a86ff12821fd45a486ff12820f24627801f126a23062d488c08dff365400f8935009e0ee437f84b10e46304a37fc01f126a0ee437f84ad094a013c87d48a9890e139a37fc01f126a22a41e485ab1b3e137448c86ff14bb354c44146ff8d36362c69886a51292249418386ff17dd28de3478d2891530f2400f89350d362f9c6ca83b9146e310452e88a9177531064a0801f126a167c2b9819d095a029449082bf15e1304e25284ad09a602f25f9c30d1a212f9e4a483c91b16220c59f8bf3146f007c49a87f5146e2d2668d84ac946f013c51b8ad189be02f251bc01f126a013c26082e70179230626f875b85ce1a22379c32f22190f261e489410de624e448e8921059219c44348a5310c62c2c34f801f126a01d403980770d1e1a4469e893d12620f144608d948de70f244a0891d12420b24338886316161bcc4a4869f0d1e1d6c49e48a9803e24d402880530c72184c6bf475b80ea075c6ca83d721d51bce1e48941123a2484164867118ea218a340c8a9106d13062cd86888793007c6da8934864f1b84756417b89b2038a00fc01f12920c9c3fa817b0dba1acc885817b064e1fd400f89490dba1acc18386af0bb624842a9805100a60ae417881b907922474649893920e218420bdc327003e25244a2817b0dc224942f784c082f72514193817b1232007c4a485ef0982249417286f2898324842a9805105720c340dc83c9123a06b415087a10f3e291444190dc87930c9c0bd8919012a024403a82e723260852193c921003e25241938a370dbe2494340891d050a250416283c9188221a458c8863169e2d340bd89190126024403981ad1ade079c152893d0376071c05289390212044c31c85990982038a340c01f12920c9c51b86df124a25041628c4110c2283434081bb055e007c4a48327146e1b7c492832d06561a040dd8941058a0f246208861141a21a46c68863169e154c3ad817b123223740498091010e228415980c30212029486c82a3060e0c2c1a98e7f16911a061e48553012a02440288d028793248415b8941003e25241938a370dbe24946208863169e154c1758be712523c3c3408ad10b4a24e41e48c12966f2d5c20043c98a82007c4a48327146e1b7c49289411882218c5a78f0f10c228344348a5302f6246446e80930122021c45085f10be62cdc38b8bfd014a02bc08580c30566408c0e686230dea0f242c14ad1812e02440298e088d03007c4a48327146e1b7c175801f12920c9c51b86df124a1a6c4a08ad10d012f9e00f8949064e28dc36f82b7128224946208863169e154c3ad817b12322f9c1838e0518352f9e51b801f12920c9c36f82eb056e25044928c4110c228344348d8d10c62d342a9875b02f6246446e88a10d6e176c8308c5917ce06ec0fe910d1b9a0cb4184830b06a63eb43314c5982f6137448c4be78aa628dc3ad86b700a2007c4a48a3700a6154c30885db0eb612941d0855d0a8224e431c859915970f5c01a4a37864e25040bd8919128a17bc3758a37056e0b8448e8eab0cca347a51bc3270dd625142f7801f12920254049834306f60c1c6918bf28fe719942ae432792820c9c4a285ef0fe624946208863161634c23f9c01f12922fc44a2817b12321bcc170891d193e2c2c5a685ef003e25240d68acb21b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc600f8ef0801b007c006503f803e40fa58ac01f1629411600f90449b83007c6e04eb7803e3ada597c01f165d02ce00f80b29e97007c7a54323803e0c8a750c01f1d412f8e00f8be2801f007c0074e83803e3a0a6eac01f1ba92f7600f8bdc95eb007c57a4a31803e28c253ec01f14f929c600f8a70807f007c01f4a75803e29d2030c01f00c1289e00f8a26940b007c5024a2f803e28ba834c47f13dd415e241848514a1283e0e38a0ea08f0f6c2c95041803e171c00780350b2540f600f850b0a0e018281cc4d3095540d62a19150a05309140dc5025859e402a68ec01f1a39408600f85250a4e3472802c7f5143d3f6e00f8e8310b13f6600f8dd50c253f56337886b1036218456a8863161611fc6dc868d19b214e47218f330d86430412f875c9f2f007c2d0840307fe138401f4f7f803e28142e94501898a133426b80dc85eb007c190831f05ea0184518841d0a013d0e00f800f101d3cee6fc865896a30aec0e38541035a1584410882b151628343bf8af72322161c15782b321ce079c15082a508ba055c116835302621c7c5a84f078b2a163c77cc27303ad3bbe3108e8d9d1a3792775c5070a0535b63338d6c9dcf3b1c4f28691138d3b1e346869513893aae3328c509d530a0c7ea4ea3858a358a398c7310e713a7e00f83bf1ed615b42b98909089a091c0304e9788ce0e742134e958842088a556c5a5155939fe32286da9c1305b47044e738b3a1642704c16509fd373623b86589b6b1db43b2430f861e0a0c1af4db197fa418438f44e3807a138a6d6c2e71c2d33fe3468cfe9b3f2ebc5d34d9582f23eb26a9c2170b7d34f6692888f0d9134d63478cfd1b8d349e31588649a3710fc2144d1188fe342e82f869e9a070ae4166896299d3016c28e4b95803e1b5c5ca86d2998b007c8024a8d951a2692660c5410ab910ee22f843b08f9325e5f2850509f604ec224851c99231a5c640cd2719e92e360c08b8d15d1313605a82cf189931be15c847f0a82231433587531a4a311c1e683cb15ee294c3ff832b065a3c4c6b0807101a6295c37a87872322069c30c90a7054131b663d895e988f11fc608866b079a0f2c6d98d62981f14a431f86d2980b190436a4bfb84ea192a5f8c2b9019a02d40c08a43181e03aa458c8b114852f5e00f800f10b52eee2ed85d112292e560b48a74971706b477b4b5d807a08525a4c2730b8d2afe715894c8b8f007c2e34ab5a05a25ba546c9591c562652508c6691d3d25262ee9028928b0b0c8b346498bd2411a323c01f026e018228cc6470106192228ac51500ba14624a0c4871d5124f675c8e9692730b3482b49358bde37ea496c68f1b6106ae00c81aa925300645084925805a4102490c6931d8d24760158ee6882f105c89e491985aa3aaa478c2bd18d91d76045875c91bb231c77748a18a8644da3fac2cd17f51f361c88e948f330e5c75147238d2e3baa384c549188d1c163158dae8bf71a545c140978716408204ac40508c21022049c01f001e2072048c01f001e217a03bcbd700eb007c00788fc80a3007c5ae404f93563c4c4dc401f80a20d3c00f8935009e169c2d5859d128224747438939050a19c44348d8d16321f3449081c703ce06742ba83a1077e0fd403a4053836a15d2027c05112420ae4029894100ee19cc4318add009e24a404984d7125a3f6449080510572014c4a080770ce6218402789290126135c496847f1736025c0488c80809f014449082b900a625043398863169e013c4a2801f126a0efc3848bbb0ae5024e02880531232248415c89410ce6218c5a7801f126a02d465b819d0ae60e845c54077803e24d404b8091012901d6028892105722504494867310c60d3c1758b8b2302457a029c92100a2007c49a8097012236d4029819d0ade2a3449e8093123213848c0840705ce0f1448e828500ea24e43e6882d19e901d60498919003e24d46da84e123020b9c4908053033a15bc546804f128a01dc03a8ab50dba19346424093803e24d44908053033a15cc1d08db51252014415c80b50302024c26a892d08fe033424c80eb07cf1d1c3fd4093803e24d44908053033a15cc02789451b6a24a402880770572025c0488407012624b41f38b9522862ad2049c0e5003e24d44908053033a01441a78ca5198230141744053809e25140498052812b2d242044093803e24d46da89290fea014415c809301221e7c6568c4f054a32dc18380a51232138408586b301861b748ad82b080a7014440b884b00a632ec48c4053803e24d46da8929009e251404b809109c24604204840705ce0e841e2891d00a624e4660892d010f11fc648405380a20a1415c81c70f9a079c38287751292283459a404f80a2007c49a804f061a176c2fd856f0ada24a40ce83a11242313c3d1879f15de220c35186670929014602880530f322462029c051056e007c49a805311022502028c01f126a014c4a08db51252169c492805105ca246405a8087128a013c2ed856f0ada06741d08ef9196d021e0298941124a1fd48264051810e014c4a08925012a024c02889450dc64682028c01f126a169c028804f0bb606d42b74087803e24d402989411b6a24a449282e3194a24b423f80950b4e024410a819d11023bdc48c4053924a007c49a805100a6021c48e85ab0e4624a41df8abf09ba17ec2b98919151a067416b893d0c26) (ReplayFast.packedGroup 6 0x2c2c64d8a8d12e2283c4c252a389e61744238864ea54313cc36885d098fb167c31c83eb18f943d687a910ea53f0b245074bdd8dc62f7294ec9ad133a2e344b0529b82da147c028800f04ea166294cc9ab08fe26e293cc07b24f14a5e36f8bdc967b328463842dd9b06259c4a8898d05ba2cf294ac471001d4a4e7438b41133139a691b91eb0d3e220c43e8d4d15aa1b0c734529197ae4084007884f102217945e68e64a51f16648fd528da512310c704d2371c114a2e040816519161412944c9cd17d62782943c6e30f394a164d1918313994a064148a4515de21a492dc66f135231c44db494992de25244e451f1a3f61a7c441887d1a9a2b54734855d24121b02704cb4d16161a7c60e42f3a4b6382417991f0a4fb193c93f42f39f120c7c19082f300c210f42eb51f19c120ca493e85a70766215c42d868d23e149f692d927d0da249fe17e85d2a4fb0d2c1a1925b1c1248a42b4832922ca01f4019803510be21748758fb30b56024c68e880f24eb0b145074e09a4ea49f4704927f07ea0ec403e8e710a6949d6704927f2502496c1d086cf0da2149488d89eb07d6014487580930d5e20442a080250f862f5c93a88590b5a4a0e604880ea4eb2f5c93a8810a50348a492d527f85fe13fa93ed25b17ca175c1808502a4f7168432752799a3a003c433852124ef460c00852758cde218c5a68ac4a4e727344f189e1202e27528f8c85723e22162938ccab0e0936d685c8db4a4df278c936d2570ce149ae4ee898913ae3b644ba5269899a131426c900ea4cf27944ef8d5f13c549963268074a4c73dbc45352618bbe277a92fc9970e0a265292ed25909f5496e17f91d0a4b3322c1cd807ca4af0afc4c5525593ba18ac4eb52538b4631f2928c1c71435493e4f3898705722662926d20b0d8622444478b3f161619bc4e689db1b8e2782925c9d1184a277a924d23d13c547d64d489e1136e11fc8fa5247922a1a7a60ec9cf183a2772734ce6913c94916186899293e327444ce8e6913e22802921c30d1c3549064488b3f238148fe1428992a47b27444ef898b24770afc8895237922a48dc4e75239a41e47ec91692310d8622446a6855d122a48de2ee89dca27b44f4338523593c648ce4e889df133a262c1629112a46325b44e489cb130248be3828cab1db125264e98949132948b64bb89e513b2277c4c58e69038e20845458a1aa457269c4bd898d134626946938966a41f47e4907522984ea09b42e9522792ee278c16a897713b2278c507898aa41f483c4f25225803a262a911c9e513ba30ec4eb5221939e30944ee4b31966219ba90fc10f022204f4060521d8a92161290dc9a70a92269290cc9e113ba25d44c489d7242f18642a48022a42b2bd435b521387ea0fac2625211835a25c2907c68d0d262772906c9dd0e0a275a905c9e313ca19bc52d8e689ee33dc44ed5209939618ac4e452079d0e19e2902c9e32407360c4d650918cde27527eac30d21210d461a88fd4a403071c61d51ff939e243c4a189d712ea2d444c451fd928e244c4bb89d113b230244c54ec993b226544b789d312b2318c7648fd6a3f7332c4e58549139147de8fb89baa3f31a3434789dea3ef31c44d651f593b624b44d451f3851e092a8f8cbc70d8547be35b86af063a1ba28f6ce2b12ad47ae4f289dd1fde273a8f4c9a3135a3fbc4d351e79ade259a8f2c9b1184a26d28f1cfd70e0e20aa8f0c7a910c619bc4c3895d1c4a26da8efc68f0aba272a8eec99b13ba273c1689112a3b7294415751d9a02e20428ebc16301c519de33b9190a3ab071431685849903152464051d38bde314a8e8d0531916140a8e7c4ad014a473631782a2a397142405986af0bfe2c5409c814320a6140c64584aca39331c424a8481135d20e641c873ea38f18e45b151c58b32163c2cf81d6a387036c66247c18f820cf28e0ce850cf146fe096875c9b2b36541b151bd8b3e1642138c27103ad46ee5f28402a36f14ac8db51b99b6e2b042958529198946de29485c6a36b167474f51b390c621a45858d8d19b22f8478b51b19ade177481351af86160d928d6cac30d660c9458a484d899e21328d5c1a70ddd46a625589090179411e2d29046a34f003c1ef914ea08f190c82351a5969216528d1caa90e2d46861f18598a33b102c2735193801e215a8c7c63d0c7633128c0c7690e2d45d61f18034a2cf003c008515f8e1600ea8adc6eb0dad2cf659e8fd6a2ab18fc36d51518c861914662514f9d06133259ecb3d0cf12d865b0853aa29b1134371914d07020df40a082e500c208f409a8304a29b11341218061183f3e741318290951f0b8c1be837f051e0504030435b868e1b521abc47f151e19ba1a8c68d06ae1a8c1a8867310c221ac56a881b183e1b0a1a8c35106b62d7c36143578d1a220c43e8887167e2b5440d86730d860d5c29c514b8ce2452615f8980a28f35cc8938143089601828a2c4ff09f6047c20e80609b6b0c3485b835f054242b40ef81d31b6a06c28a1c68d11221b0a6b1ccad0eaa152c6b1513da27a253c162894ca27b0b7416589789b47256c16e8996987718ac6d18c3aa2731b8c75b4fd7850a3f5a89bc54913dd442e32286d4a20f0c6c18c8060a1bb167403b50ab8642429e18f8060a1331acc3578321162942162068a20845f08d4117507f846242aa83dc2c1037e2cd200fc01f2271)) (q (ReplayFast.packedGroup 6 0x2074407885d00460efc33492b8a61311fc49052858a3e4a1263ecc7d10b2412c42c884f10220e848895307930a0cbc4cb4c7d90b2412c4278aed103a31f442b861925171a4c7714c7da4ba0e8429383bf24f12bb694592a518fa16941d0885910ae203c40890e9035a0b543388ee310c619945765305a28a4c0e18f86b6a6030c0c2eb52a584da0fac9524c7da516437c63e91ef2516437c63e859f25ff216442b885b1d0a4bf68748e14a5ef47042e988610c2e2b546dc52f593b6272c4b88985035a43b2945c59d04da4bdc94592f4a5f7318c30d8e50a5f311b42388598a5eb0e8497a528b87424a2c03d82d905e54bde2ce83a117ca3e4427d927925eb20444278fef10ad4bce6b78962a5e3251c48989d112ee2d444c54ec99d922762912c2dd19f93b269768ec89a5b48944bb4a238d1e177c6968a2283eb07d413b528d835a25d2942d28d25094bbe03d807d00f249927e3cfc71ac12f465e888b6a5db26541978982a5d71a3c4ca92e9861a288a8b1c99722c625c2918c98113260cbc91852e7a3f648dc704855d148a2d3444288490d4a25d44eb89dd133643d630c8c769c1347ec91b89c9139e25b44c989cb0d1e18641428e0921e94a3690791f5251a19bc2a1886315ba4b42942d28513614b9642c807b00fa01e45e64d27936625a44c789b51a4e25f2971c07d25c317448ec864e8a63020c29852df80f601f403c8dc8a5bb275c4e789751336262496dc62110c94b6668a8c9a9a1347648638d08a5af13cc36d91f10c82173c14a824aa5ab11fc413489d913a1fc2969c9ab230626e2968c9b518e2269a90bc9e313be27644bb921713154b3e16e8ee2a40b48147a3cf4713594b3605d84a8a18f108c86352cb8516092a862c42321894b26168899ca58f2634638898ea58b26cc63d8958a58726d463d895aa58300744a552bf92a2259c43c898ca57b26548b1896ea57707e41bd52b99a3a360c43352b7816a2cc293cc52524f14ad61be838105c204d291fd23f12d94ace0e792b181a62492957c9811fde261291cc9a3247226aa8ecc5d104de175a7dec2bf05ae2532562c9d11f7a2b126e4cbd7012647648c94bcd979a2f5c0498dc910214ab687b810f05c2062a955c07f0c9d4a9672a8e2f20e2149c36590eb0ba609ac03a52958c8a4a460ea8598a5171b6c8f884faa5130e849265281a02e260291cd017134947c62358c8aa3d3257c8f1c4b7019a26228eec3cb09693f5656a8c729cd314245ef42f38a4a149c948426d9cd20ecc13642dd8c42186c4e9426d9cd247a48ee839b05ba0bcc1d085ad0b423f548f183292472305418f834d036e09b28f1c329146248e2734c2dd23e239a4179844905ba0e841f583c30a16128c284903d07f20fcc2d685a125420ca41a48343069638a40c58093198a2f5c0488f43102243dc2f785410aba478c8874e6985ba39a48f8c5691f6539a6179844905ba0e841e18509207a16b42d08e69246e0ca490791f123fd39a61a48343052a06dc95242dd85ba0ecc734426d84da099c1254fd59faa2382734c2dd23d20ec473451e98736175c91489eb060214140b692949cd30bcc1fa83f305ba0e641cd83a123ba39a4518831f23d216bc940851925564a2494580e0a5574aa419f800f0a3e11ca954ca31063e4a2637486b0a5030d24007852508e61b34358524da5024a2c4d18c25134d47a6926928923d24a2e94091e5250a460c61289daa5134a6c262524d8692003c292864308e539a616e91dd07360e8473488e0a41b27344ed8543251143d6424865a9cd339a47eac3490a4a003a734c329241e493216ec2dd077e0bcc16e8fd51cd20e842d2903d0a120ca4950920f246e47ec9248e0923e2223c9064ac593a22b144f24e6985ba0efc7ea90f505e60b741a0833f0a120ca41d085af1cd238bc8c98bd71022216434687dea1eb0b741df90f4a3bb05b494550f585e60b747ea850906520e842d78e6921be01e41a64f279e4e26c2734d20f1cd13f5616e83bf05e60b741a1850b0696062c1a4903d0a12128c1fa832907420fac1fc83f321ea06dc2d2820523ba044c714910f01222f5c88d82bd03023f5442c4e298a4a18fc71450f586960d0c1a48329255216948ee821f0ba618fc0488cc517ae2164186810b21e9477692791fb251a47744ed868f13c1477691b91dd0ce21a3c4318c3f13954aa61a18349052a4a92507c52109890b7617983f517be15a41fc859d0b560b7450752a1a452087c2e985d70846193a507cbdf0892283a93ed18310cd283e5079229254649f421185d725270c04282527da45249f2507ca0f14620c7c05986e906da4a92507c329245e3a14907851d0dca486402d81450282051c5079293067e030c148810b05de0e12917c9e313b625cc4ea922f130d4a4e8e0886310c22c2c506869f0562497e2ef8984941f4aa48e0886310c22c2c56a869f1752497c93042f594620c7c05942dd85e62f7c2d5859d07f215a41fa844907424a4c507834906860a5495082f505d60b7217aca3105ea087c12542dd86960d0c1a483290a3a047c0a085052282108c68e916710ce11fc16e52a993b625cc4ea8999254f1a3c2ef8619217d4a9617e82f10495283e1a48343052a0d2c22483290742283c518831f05fa092a507c2eb0a3a283c0a09140a52714849094a0fa52648648fa866f10c6) (ReplayFast.packedGroup 6 0x4834085856903ea484c93e83230b5a2f94282850f14621a6c1fc83f507420c7c41881210d6247ec0c591d70cfa044476441f5a41a15a45f2810b24fa28c41fa83eb074207d45078831249907d6906856917ca042c22483c3021e49f42828a3107e60fac136831f106204842d7851908e6003c14481f4a4fb48342b4926b821e325a899c30d133138a64b489b3136a25f40e3921c8ad3169c9788569021609b47148a31252e0c7c2d5913325ae20c2899d2f10766043c13686db00fa01ec3254e29a5e2483408783a107ea0fac1f983b3141e49ac714913324f94bc62d38569241a043c085844904da4bc4518850f063e02cc374928307d60fcc1d992b90a324bdc1d983a1242649f2978d20d021e042c224826d07424bc4030811f1f3a141492c8425084608841fa8e7124f94bde23984f71c1149f603c8d1d24fa459a978d20d0216112467452e592ce071c4bd520da5ca042c978850924194bc62d392e5821614241d083bf07624b92973cd5f109d4ae6418821f09ee108c95c8304a5a700d401884caa5a30e6c4184e09a4b2141221ec21f0a12175c27b92f70609043e21e810b09ea13cc224826d0742043c290851f0a464b4c1fa83eb0b4e16b42d084c9198a4b84973851d0282051c7ce8e0904c64b42973ca6114614b4e08785210216127c1d892fc93e3441c182410f887a042c08789f114621b7489249f392ce269c4d191b1131927c608785270a4a09b421e810b09e611241d092d30a3a016c0a0814713e60f0c2d685a1001e27c48ec8e099c1248dc8fd855d148a221497391ff061a371c4cb52d3887a16844f9843d241b0ec42d6885d004a1f0c407885b1022302440e410f887a042c1d0920d1462143c284853113e60fd41fc85ad0b424a8c08743238dc60c8a087d1fb0d360c7c60a86b10182382c33e810f1d933b2497892312456349c23f89212422209a906c43d021611241368531241a14742d0805b2546088c7ce52d1870219f41bd520d8762396a902c21f0ba927ce2d3843da40a09b408584f513e628c4906843ca4ef09bc1358598a4172f1c7f85205a41648141d0924d076610f2906ca61129147ae0bc89f494c30c7c53049f3a416481421e83a124d6148490783b3246e48344f991eaa4d747d4969866f10c62b745858c9b25a1496e82e895ca4170ec421e4d99a46e482c8f58d9916fd48b68168882a40b10f408584f3074227ac50a90c523b2185c4a4800f245a149c10f8a31240a49ac34686bf112235c459f925aa4d74b4c4f0522d887a042c50a9049843e40f221ec10b07420fd421e90490a12219c42c8e7124ed412642788591abe216a21ec10b07ea13cc1d0885d0bae216473882bf043e004481e8b3d10cd042e21e839b14da042c27d4a6d94da1ada4f8c6e10702004c36a49498a3e148c00743b788e21932085c43d0736140c08f8f9115da27c41db904912921494290800f076216b41d9923707420fd41fc83af0b4201848fd8e0925ce08742ae830710522d340db8aef1092475c06091ff0496042c54682790cb618649684949876e10f41cd8aed13e20ecc2d683a10b4225221dbc43d0736140c08f8f9113e248b429283b7001d48b621e839b0a06047c7c88aed13e248b41dbc5ad076e06dc1d79282a45b003c23885ad07320e84929926b0b4e48b2935d20f1fe222444478ca9161649ac1d992371b15252691689492462405c96e52b59cca3c144b843b78ad20edc941d10725060182952c6bf0c5631f24f8c43d073627c427d4c1792f6305c4a85289851a0dec0fe8276a50b06b44b34b7f93b627342ee8b7ea14f1adc1da90a693e310f41cd850305f21adc4f85249934e265c626895a93e310f41cd8aed13e214841d983b1251127c621e839b15da140c08f8f9107424924952928523d648dc907930b13e14a1617c83a1023e4a941d89285001e09b495a83af00c14ad695a81b725054c2e9828b7f93b627345bf8e64a60b19bc4308ad525954ad614786e525694a961d085690772167c1db806124ce4a944f0874513b54a9690791c110c6218456e8ad525964a9497fc31925054a96007851f25494b2e6318c7ca54b318c9685283843a4b2a924c43d07362bb41d0928324e647ec91b920f254a22447f89248a54b353459f855d22954a0e1d9843ca447261c1978998a403264c5d3898083eb08740fa824aa18f2e9c4c4506d83ae4be263ec997174e2612576cf91218e4764007443d95da497421e8aed1e0629b25e6d20f244510f6576843d04da1adc92e83a1179a1494427885b0d1e31f4408854317d531f642785df0d1e01ec2cd85a9103a192c40786190daa42fc8364bcda41e213c5e688570b3616a440e880f24022172576cc7d14c610f457686af0dba19ec97e4c7d8d6e2bb621e8aed254a207442d85a710221f0c01285ad25062172576c43d15da2f362d092de95db169c21ecc7d15da2f3498283a125fe10f485592e4a60b2bb45e683a10d6e4b9297ece711cb52f362d58bcca5730bdc03d918aa4f3216442b885b20964bf25e6cc7d25723e245e683a1077e49e297bc2f710b2215c97b885aa5ff140c17d85d6a5732f341d083bf077a42ac93cd2ff0a4e49e25e6cc7d15da0e8427d84ff260a108c09092b910b201ec5e652b98b5631f48a2821f0ba6185c2b484ff024213ec2118aed0742298c125826910b2))) (q (q (ReplayFast.packedGroup 6 0x640d381af26da4dac4cb536d979e0b44431886910c221b433b903315ba294c56a8707005642dc0478b6f1c9211544d390e301594d96374936726ca34fa9b3d35705ba4d9c9b4c99513a60b44338886115aa4bb46d7536783b216bc69f935723f61ba435885db05ba00f43598509146208949b388ef124622cc4c689970cde3174431936926b94d9e5e782d110c221ac33b8c5115aa206c015801926cd4dae0d0866ea6d329cc56e84d7145a263a9b3c53721c63f1436383311f594d9685593638a1a1aba9adc891112635346548d8d26b54d86281842500f54d5e69f9361145e1ba49ab86af1a7d4d869ab8d3f0dd21aca9afc54118a54d76310886310d22d346c68a5326b7196423a8b378a8218846638b36a6b3281435b53579a7e28c418f8d3f0dd2143c6e053558c522aaa6c7c47d080134fe69f926f1a7e07644e889e513b215042f7886310c22d345cd8cc71a52199c90793531376215c2128d8f073d4c6e43d931aa6a74c7c42b4d898bde19bc3ef91d310c6199c56e8b0b092e0a743524d3f83b234fc939914b139e1a344e486211b114d268bb89809f7701c47d687971f7534fe0ec927326aa19bc431935310c22b544348a5313ae26e43108de51a7e4d24363535583b249cc337886310c22d3456a8c6326aa275c4ee8541198e4c7c42d535590c64d4e58593518bde362a9a7c891167e452a9a6d10706f54d2e8a48ee2a6930ab44c4534790de082a9a2c2bf05614d0e2fa8d8aa6830cbc4c4533fa02e26aa99ed01713714cee2b08adb189d3c360b68f0c9db31a4c2a081ad05763b64780882ea67311fc4bd4f01969a2d3c7808d249c931a4c7245337a1561ada99aca3109e620c2999c50909494cc652b8984a65f295c4c3532d94ae2602619c49d092a02dc619532b80fa10a2994c42510f54c960859324a64f430429d5325a63e2162319c633079a160a991cfb107554c8619f83411a394c7e2128d98a63b00e40f6531ba07a451298cc86513114c5e045808d06c54c5697686c2a62711542c1531188fe3492987c32f12f54c360e2863523210c464318b0b06221a8a985cb0b25ef17e46c552f1805a00ac2c352d794624512227c41d089d331e1d08cc703e94b3e1d485f90ab949ae1c88412a42f02dc185829ea06b129425684dd1f1d354e0d6903484db25b4659898083b309b40ec8d530b56485a0ecc5ff03b1489e51886b69aa716ac13681d9162a047c2ff82dd0c12176c91389db0d26354a917c83f1125354e4ea89db0a9225cc4c3922f24a20ca486a882f13e21c546a952279d0a0b748e0886914a64b3c332869312e2261465989d2a447152c2c1520d899a0fb42634fbb850e198260fc0a71239159e0e28fba8513159c0fa426d83b2483482286030c02176c2a985ab04da27544f189e10c4233fa136c11f0bb647044318b0b183e0a2428185cd084a27c4194826c983f47044318b0b028e142c372828924d6489c1948c1f244549ae8e0886914a6218c5858add1d0a362c469890f13ae25d44c489ab0c42071c011903314221622144d26b1b162624144832f13354ae615f8988a4fb2b5493cd2750d1a275c4c4899b0c42365a93ac6c30d7e1884976526b93ca34c44ce520d8b56483c90b8ff1112232a459f91c113aa276c4b99251130d482e906920f2415488e1be8381030e0bba86ad22313c51e9e81e84fe883f1e9c5d4420585fe107c28241d9821608140ec8575248211cc5188f890642018420e92e288e7091495092b91f110bd617a86ae83b307644f18205021615d40ce8473036628c435b90d5131511ce90b81d9840a042c2ba926b08e6081408585750a3247bc518824501661ba40ec885888e70814085857508e649ae0d98a3123dd11ce102810b0aea0b7428c81b5048a02cc37481d9109e20744078549004621720ecc9fb03b20d0419f800e83b306d411f8877021e04840ec4205821611cc93382052482215a933d24110b108162398205218a4b842129278840b11cc085866f040a1a34920885a840b11cc0859241040a216a86ac30721d9081608584730aea218456a88631616042c920807d00f64b8c40e864f083a18842e986c1043e21dc194914500c208140a381411752435442f5241884a0e7c2e8846f25c111ce2399266a41b27946af89de9cd32ecc3604d9987aa0e7a239c5ab08e533a627f84fb023e10640304a4d99ea2772239cce9021611cc0908a4c99d30b749078ce91b3111ce734810b08e606d2764d03d21fd11ce43b82dd241e146411f84731b3221644fd81d983b209dc007447399d207648e0827710d2294c4fd800f1e86024c239911a93f727ec03e4e69821615d26ccc329245d33a619492410d8129362ba810f90ee043c0da4a259f3a14722b4ca4d054911ce76c884e887b107c00743f980be33a21e1c4ff201e1332144c9d712ea27844cd9275131109b642e881d10b24a7c407410f848a0c12085c1f50b4207d4087810b04da0f0c72a8e7f0db6190c8f883f905120fcc73443f984da07d408783c31caa1b6c8f886431cfe0fcc282812117ae4b9c68e43f3801e048428243c382160f0c2848a31021e0e8414483eb17ca20c41fa84c524990f0e08581f5021e09b41e1903d07e60e6c27b8e090b4a10f21f9c3c302160a2481e83a1106236621e1d26b051316740fac10f04da49f40fa8a25021e) (ReplayFast.packedGroup 6 0x218c430886b15ba2e6c40d935d13624c7c40843718dd2383459b91ee83eb365c4c040a99a7e07642d781dd03ea02a44ea895d0c420fec4ed86930f2e0dc41a78f5913522dfc72483a1111e12b438a8f8f1142102c281437183b216bc69f80a903ea25741fd83710f2e37844ed89d50dd226643d589a90d6609245bf83a11d911eae2ee893f121639243d5888e8f2f276c2ee89d51216233c0ee85091462285c5c443fd8fda1e5a1b8c0a907f6276c0fa895d13aa34fc0ec85af03ba042c58b834f21163d644d486b7094a1abc1b883fd213d3d662ee86931216233c61d8e4925f622441288d4d1ae219245aa82871eb21e4a845c34f13b6275448588cf03ba14245188b89935208942ee86931876392497d889104a20a1c6a68d710f222d547798ae8962f02a469f81f507f6276c2ee89d512ba1ba44cc86af142f060449f890b0a1226a45c487ab859e2d3456e8b4f14e62a247b08f0f12510fee05489d503ea257469f83fb140a143c944801f0f5626a4287811f0a06109416c47ab8c421eaa227c541089d1eae05a81250bb6150449f890b119e139408f8987162e26dc23f8a1718f61eac3ff4b17962e140c990908aa5131ba4706ca050a1e2aae51786b28e2314248f7444f951224a42ae43fb9c1a02a60fa871112b20b5c338886115aa02a463189d281531c440fa895905ae19c44308a0d15aa218c5a78add03b216bc69f83fb089e176c50281251a2602a44d28aab1672256416b867110d2363432d886115aa4aa412986c6955734fc38883fb03b216bc0fa844f12b20b5c338886315ba2d3c4308ad5141a176c68980a9134a28140928b9b120624dc30b8629255219943348545155626cc26784a91f1e050c09e84ff20a6140c35985230b9a1ba4361809306524a22555d13521ca2aaa954c95905ae19c4435881b10c62d34463890318a2331c0d78fc1095a3e3c27f90530a6a052c8b4cfad0a6d02a616b88c7120624dc05a8d331306323c5908a9b196e08c4054471183b216bc0fa83fb0bb6077498492a9092219bc272886310d221ac8b481a1169a294c5a3804912b633045b782d702fa02c41c480f1075600ec38887d8a61307642d78d3f03ea0fec2ed81dd09ca281409291691f7a19c28b4c6210a82218c4348b4d1b1a294c5bb8a8919823fac32d86591f924bc45b78de5034e06bc1288477009a1c6c38b83890fb21f8c3b986f507560f3c0e880af0f55113e0ee85091462181c95489591aa2218c4358add169e2d1c8b443fb9a7e47bc22781f51a7e14241fd92a98cde218456a92a9261239244d353099c86199c7f852a99c92256a8b4c95905ae231c48189370a1228c44d28225016a390c699849d1eae3bcc1d4870d17fa00ec0be80f0889f34fc0859169266e1074227847b25c1499e37486aea2d307d469f81d90b5e14242868a310cde218c5a792a915ea435e10f8a1521ad44b621d847d08ca174286bc28f043e03841258843033a0b5c65b4b378a1a42ac35841f583b216bc01e930905c207d44ea8b3713b6427e2ee86931fe230ec97d8891037609e46a6916904152cde0fa89d50c42150449f890b119e34fc98484e5166e26dc70685db140a04942878187213e13744d4847f1b4e0f2c1e6912d014a261c50b87ab0ffe20bc7898a571bc91eae1d4847f169a2a240d789290df6034c051874f1e26046c5d181550f55427e9848d3f03ea27542a08b371c1a28140c3850f0c0e176c4db81d90b5e1884170803d26b6044c08886bf014a02ec33389a91b4e285c1e2914507421004231816b0a6938360859266966f07642d78d3f26120b8401e84d7213e4c940fac1d90b5e34fc9848b3703ea0fee9b589d283eb240c49b82e1069e03940fa83fb09ba0fd426b866f134a26cc431886110d611fc56e8ad51736206c25b9331018638342ed8a05024a061c1f780a516620e9c86b866516521b0c35f913502ae4d5286bcb4d120624dc2af892901a6260a706c44f242907d6170834f007a039470689b30cde218c430886b169a2b745cd881b2662435c0fa8cc7140a19a40c384b70186044286bc4a5134a3c4c23f80c3096a04441e2817121ad4cc6463850914622694112935c9c1b0b8401e8e0d213f1814502850f030e044c08880bb026e427a706c10b263e207259bd3570c4215040ec85af26120b8401e935f166e1374337886310d221845a68d8d14a62e6c5bb8feb1bca2dbc07081bb1c1a17744da8f130c660f2c9984b3783b216bc01e8b36a6bf00f426b8b378cde218c434886b169a294c40d8b3708ea14da9abc1d90b5e34fc98482e1007a4d5c1fd84dd07ea135c33788691b1a294c6f281bb1c1a176c9af8af50a1a113a9afc66f10c221a45298de50376218c5a68b7710d6206c5cd93650d6d38363108e0d26bd4d96170834f01ca28c41128607051e082c4378a150022038456e935d9e26315c29c812d12794d5e69f9309063a07642d7803d26ae176c9ae866ea13f2c5c23e850309fe2f9484f5357a6ae1adc69f535783b216bc69f930905c200f42868a310c0e0a3c337886310d22d345298de5166e06ec21d847d0416119443785d4a6134d5c9b289d513b64d9c26e84d713524c244db5367a6ca4d5c4ed85dd13aa0b740ec85af007a4d6c86a8704a6cb4d5c16e936926ce0c1c0ec935705ba4d942ed82491bc20184225935f1d92)) (q (ReplayFast.packedGroup 6 0x249437a85830c463582959c2b9195a2e8c606910d05624acc25a53fb8f2e0a82039c98d135625ec4d68073175e41d29fcd33d13614fde9408988a7eb0354958533fa67e26b29f9d017132545b656e8b0b22da31c269bc40302e234da9f8c5250a4e1b849d48093068a1b5432085a723f54fbe4c5897712c24f749f6c1c7058e033472753eb8bba404a9f4c96524a225e29f3c1811eed4f964e885ff13bd4f8e64a8e24a7c326d48b38c05868a30129efcbf912c14f764b08c7b13154f6e270803d0b5a3a0429a816b02c2387a9ecc2cf12994f5e30c89a6a7ab3d8422753d3888e11f29e8c489079630429e7c2b30afe12e29e6c28f03662d729e5c3bd00c11da65fe87170dde1da405782a3054e0b340d853a59d224c6c50f9325816e125a98dc5f3035e2a2222dc48108b518c633493248bdb18c42f650438a9a410a91ec03d247945f62ee917c959f0b6c5674f9b8d2a3e6a61dc69318751ab63568c14a5370f8c94d51479de2451a974c5ad09c24e928edc2b101aa034c8ed4db18aca36c2881c2cf22054ab6045931a9e2f3fac78b4a2d803628b291ec4dd255932462a48c90a2fb1a4c8be4a11805a28426f3c5651bcd21d615c88749b1f00bc6c74f5d879a3d7281ac5092069453634792e89b93003c6e446ad8d5a45320e5c54d03954756007923ca14b15248ea4ecf890a42925f1cbe31d9d4dee2bc937aa28f09248a353c989022ba27ecc44d1fb13e1e16a8f86a78f0d3c9ce4e9581063a52456c43111590a4e1cd82929de3092477853c5943e2ff44fa81cb0ddd2d761708b5ca7873f241d653c1816e315a9dfc08b011a0d929dec5ff0add4eee05b8f44a63705e498d41cb8c4a072c2c250b78c4a42dc2c253b98c4627d29dbc78f09694ed64ea893f121627342ee844ea7670cc431a86c68c5b18b40e7921c976f0b9c5db50d3878a434a9d8c0cd1e254b169628982a75f110430853ad92b225344ab929323214eae9c5847f131d3986730899e9c8315b4720839e95272a4c4cf4c37891630da9d4c6e10d0922c605a82bd116136b62708daca74f49844ef85491a214e96173868aa74715243aa53a185ce22029cfc3c508ea0ffa9cec2b9057a253a9cdc9d9118e26cc23f8d11096a3ccc749533fa67e268a9ccc99d1c5625829cbc9b913364e56837895ea72726c44c78969236226d29c8c687070a4e3e2708188a71b1b8c7a5538b9fea12529c4c9a71e2626d29c3c2bb05a6253243ac87522194e1608584a4a7071e4c14353818c4227929bfc62113a14aae04092aaa1af435c4af537d889a18526c7c03500fa363a9bdc2dd0c32277a9bcc37b0dcd3cee79d869ea6ef1d144e553758f1e1d7a9b9c883106532866508c56a6c718249b14371a69e0dc29b8c4970f2f02dc3cb536f868a0d1c68e4f119e2226da49ac27d0c4a24d29b6c9b51486256a9b4c18112b54d9e4cb82c513094d9630c89b2a6bf268c4d28619114104e609c8060a6b711dc29b535792f62ba44a653558dbe3d2a9a7c08100fe192a509c5f51425165e31f8596a663152c1d653258a9a4c6e49284b49cd71524735530992c623ac48f89850c323c5a43dc42310f54aa668a9190a5270f2c52b528982be05a408843fd87fa0a1a91ec5ef102128f620e8a3ca2970a3c1bd4c87807a321a86bc9ab17f226e284fc9a525ca305a845c42326353eee00788109bdf07341574d3f933626244dc8b7f12bd306e4da899712b626145bfc18121c12bb617083828e2310945764371868e149c36c41d9801e219a056c6cf252502a605481d913a2278c4ec8d3f0b5e0774056834f06e2277c5bf89ad0a121c446f08c1b12c20b5c88983a122c1306e26e84a5074248f2388c0a91a7e07642d781dd13b202b41a7837116fe1c444d64b7f93be18644e885dd13c6244c46b866f10c621a462e8b4d15ba36345298b892496196c50d83a704560a1c0c787911ec21bba1b8c0ad069e02a40ec89d113b215044f1891311ae251c69f869b0b5e077427285b116fe176c50281250a1e0dc44d68c1b12c20b5c6a88c5310c621a40d78b4d1b1a2e246638fc1095a3e3c27f90530a6a052c7d690330cc6188c6f74c1b8176306a1b8c5410cde218c6298b4d035e0dc46604f59807a0b8426b921e9713294c6c686252322094432d4b7f815234fc8f78b1714612cde49e8f12962f087c50a8856815b02a40ec89d113b215044f18913128e34fc2d781dd133a1ba43f689df0bba18649648bcf2226314433b903310c621a4430886b0742069c0d7847508f211dc56e8b4f1b1a294c5068b470cb633d413e83c5071202b44d683ab0a123f043e889bb142f1db438f8c0d03a102b648988d7128e0774056910312c200f420084d7131630344dd47ed9c1a0fea3cbc0af12510fee59b86ae86e3113c1d48485009a1d8c69240a983b202a44e489cd06e2272c9a78e4886e302a40ec85af1a7e27344e4862103ba0fec4ab866f10d221846c68ad5141a0b5c1b887970bb6281468981250bb6196c1a782d711fe24cc46189811642323c7dd87ab845a08ac876479783b216bc69f80a9139a0fec3378863169e0dc48f785090a1a28c457a860721ad0fee05481d91a7e27344e4862106e20fec3cb934f140a18143638329023e37fc4f8479783b234fc05489cd06e247bc1fdc34f01ca230c2848a3113460894303914b0216) (q (ReplayFast.packedGroup 6 0x40160d7931b045a20ac153caf7054d36ae49188b3174632a47898de5176f295c4bc43599122212c40b83590a791ff63fe893528162edc44889b3137618846cb897c976f26cc49588bb1a9a1de43cf931b176e25a416681ad050a3f7c0f69217143e1c3465b8038976f07742d68bb711ee22ec5a889528ffb502c49a87fd232e25bc14281ad059a276488889371206231c23f8dab0f92205c4488f95200a18a431391eb2826157c410882910562e6c577877f15ee07b4a0b8039016a439486c8f38a82f25bc16689371206231c385870d0e3e287c0bc83092579504e2f9865111ba05e429e51eb93b2199493a50059122212c14290e30d8e198463b83310be63eb26d5c285035a0b346a687790f3e3f7c6d581ed016a00e4802870c86b31b1c1ac8660a32f500c4ac93ad019a260a873c03d05ce2e7e270921e8ffb1504a05847f126a0a6ca0687fd16ee2e7c310911121ce3aa640b8eb91d512dde5918ae716ed439e6a6877916ee439c48d82cd1fcd439e656854108fe18846d383cb079a38344b182cd050a465a5cfc69b09ca235c4a38977059a0a148cb8b9f0b620b341429197102e06b42a0847f281a444487386250c46504c6698fdf2636194450f91eb0a79504e410882b17361dfc25a858103cd439e88882cd050a465c42581ad0a8211fca0690271e1619842f98477143e2ff4386878b1a4a1ddc3ff882f21ce07b478989f5019600e28cbc1ad08fe35346b887790f3e36ac9d281ed016a465a3fec541281611fca0689350cda1ff440b9403282618848888eb91d5207949d688a6a82b2d3456e93a4a82725849d680cd13154eb66268fff1e252e7e448884b0a8211fca06937b1fd62e7c631911111963aa25cfc84b26f63fac785883d0a8211fca0688d713be17745cf47fd83ba150423f940d1a9a2e8c5bb940328263c4c310847f174615046548aa503ba50342c193ad1d721ff47f553ad99522d449d6541396a22582a05c935133e26944d1940b135946be0bf91aea823188481385f30be20a1416685411a9a1de4654856121ce2dbc319838907561f443ec871f009a0ccc185904ea04f409c669540b8c4215044c68927116e2b144488cad19522dbc31983cb12f6383619782b923b52b166cb897a926b0a6c36e83fb0bb638348fd8935139627244d189b113261864562896d18ee212c654826c958b1b74974898120ba255a49ac29b0dba0fec70685db126a2b144ca898f132e502c4b28d6f10422a2c9f4540b8dba4ba4a03c97920ba253a562c9350dba2b1445d88f7136a4d949c991b125d2254c5a89309902e32ea5a8cd710e861e7c8814ac5926a47ec36e8ac50f92205c4258b5113a64c244b782cd050a46c46bc8ce10c3e187423c83090616423446e53098dba11fc97489831a7225625a8c6dd0d36501ca08808f08fe50348468d0328160c241858b5126123eb48308b890f592d4600d88af16a222aaa08cd790cb218644b8540b99c20a0c13e82851156502c4b854078dba501aa07c27d0cb55036016802900563692a03d2e9211a501c3f887f7151629145c492f116ee4c6c65d895b28171864a058658a80f2c8c5fc895b11c6186432d8659050609f4a054ac5a3f61b746a68d710e861e7c5d18b23158a240c4e98d6f12de440c91cd2e912b12b1623f93250dba334c2ae8fe50abe2fe47b0892912364ba448b49358dba26944c689a70c3224d44f9881725d22ad665d8950926b32a46568743133e263449388b7134e186467a8a1b13e60f341e592e912f625449ce8c0d14a2060405390e085370a6c49a89b913ae26ac4cd88d3121e250c9c089cf13ca11fc2a091111b4e3aa41e683cb174632a40278de514ae4fda49ac6e7158a48e455a89c913264dfc83a8baf1b710a6e272829b1372275c4d5899b11a6243c4a189cf08fe1504a0389dd246e24d430c883d10963c2c5cfc65b0cb20a0c13e84772222369c38d804d07961e1c3f784130b82086481880050b0a2e7c227540ba2223eb2a03d3fd280250145eb493599521e7c3a18d711a9a273c4eb8541121e234c4ee8c1d1ade33d41d0897522060f142d6895f09c2401a14dc935053626c44c9847f2816245469894071105502e9fe9408a80f272c3479406a8135014a008fbaa80f47ec3aa429b926a0a6c48189371366265418685ef0d4a220c6b8879f18e2315c3cb8c4f13050a6e2f7829b11061a7c3478d31132e4ff4a0294010121501603f85271c7e01e2516c3490696024214dc5ef0a8235346b890f10aba0a6c4c788ef124628b214dc5ef1a9a334c715829b12d2254ca01c4e10eb716b43ad429b974635c46a6847f092e4c947b08fe5053538fe21283f2926b26344d1830d126a220c71f54018c82088403d8a93884a176249ac9a5126a199c5d1902d1526259a9fec5252186108c31f8a030a0a0fe49be830186021752549c5ad12f62edc5494a178a82160c2c29371079a285c3e853718a82160c78583cb075524d61868541133e23cc49388b7140224d44418d4d21e2069c9fe897a9d53150423f8da7079a205c42588911f2a4ecc871871f1d522ff255ad01713662654837907512b2220c9748ab4958b27644d68913128e3d1c4ce89d1061a17bc35288831a9a35c4562937121e10a6e18685ef1c7e43c4227888905361c1c9df53ff87f24df29fecca9195a30343aa84890916) (ReplayFast.packedGroup 6 0x34c45d486510bee17d4332853f281a022c0bf89f5115e287a3b1c90f1286234c35d847f09ca1864312862313121fdc6568ba3181a1bf43b187550af618c406984b88fef262458e895f121e250c46987c9102e4e844ba908d222214dc85087f6963b03349d645818536096402384730b012b7e346847f20ea41bc441887d110e35c45d18ad510363d847f28f13174e423475c8ac68b031894311862127020c342c08d710f3e31c41d0898b0e07313c0ce90628b030c344a3891311ae205c441908d131634c44fa82b90bee17d49dd8a1e88e71cac239937a808f096438188831122011c2c0899b1b7226742db8c9b132d16de2db8a2d0e5b149431f84230da602b605685d88b6f5004861940501211606395899d18c6265c239c5ff0e56169c9de856d07660ef423981bda156489a023c259008e1cac2c08703053606f44418b1d0aa6234c4ba8943121e0ae442587c908fe31dc1428c0b0cc216dc56f87f68b6f11e414281c706120c2c38d8fad10820cac2fe872d0b6e00723fbc47708f20ae41428c0b27760d7c195871f17da3eb20dec259008e160438188831096205c3e4829b0fee0c34351908d0cca258c715830d054e45ec7f5847f281a0b3414293bb1e8a198400b80af1f5a287c5fe8da7216e1c341e5883700721bbc3bf81bc8fef1cac4c4404785361c0c448888304b2011c3fb873f163b34c42ed85a715c11fde4488b1c808f1604381829b04b2011c4488d9712ee244c46b847f27de212c63b85db0b4e03942b683a110960a1433084791fd6071c15c911118e21fc43fb8a8b141a2c647688e3d05663d4470640478d3622444258817008e305e837894c808f3fac23f855301ca258c4c582cd18ee0a1472490e30d7e4ecc7ca86612222199423b940d00e21c7c42085fd008e2fb63fa8bd51c192ef6195827d06c52b86186856f15c215b258ec98b1b722622570c3a1033a31c45708c4e82371d3c08d458184b20a6c38188171096220c44893a10b011cfe6cb89e48b03077423f85810e7e02d41678181163a1fc43fd8a8b17361d1c57b8ed11fca3dbc62680f1018e00ec38586ef0a9a16140c78cb6963b2fe439fc9611b2e25322c0c5530e561cfc3ff8803100e2b7452987470b0238ac4718c168e7f1cac23f873f0fe21fec545874715ee3b442c0830d175242343328585154a2fb44538917129a294415c90928e7f1cac2d4873f106a2d1c2c08c71177a34c239fc72b08fe3f942a98ed1182e0b3c7158181163a16044a189891ba64f0c39f80cd0fa228348114c179da22c8c4af894d054e31c471e8f611d611c0e14d82591ae232a460b8ed111de22cc9638bf91ec2253c9d089651fa61bbc3e88f611da2154c7b193c308f21c0a60bc29b04b2305c6fc4ed18796488a706c70b17fa00e40d481ec9bf311fc5d18fe51ae22c8c65484951ec23b447b184790e063f2260bc29b182e500c6b88bf91ae22c8c5d18cad08fe258448b84b5079a0f2c706894c90a31bbc3e88eb1278611e44284c1784b21cac14d8df91286234c6568fe312ea0b344c48c17038e034c1594fe38e864e842c04df984b20a6c6b88f6108fe2e8c7f28c710e520c346548df9054e3b447b1c5531d623f4c71e89629da30f2c1c785829bf30e8423f93a10b5235c49ab879f1da2313a60bcca91fa632b40e38c0d0b1244341958924958b149c2cbc34b0dad16064af80b5059e34fa14dc259134a263414d88831122165c31085808b2f26345628581935a1cac4d585971a610a6e12c87790f3e32b45d1829b134a18844d6872b0b2e26ac31186250b0226344b38285134a305c0728967059a23cc493897b25ca30347f181ea982f26344b38285059a0c3447988b712a24afc3e387cb161636343508b970cc6199c25b87f501963eb22c0c9a5131a4e844a882cf12a225ec73d8581182d24d69d0895091e3500c4a8429b84b2269414d89ad195a26344788967059a25ec9728b3491e309644d2829b135a500c4c68951030214e44098ad51589211e23c853719f234c214dc72b0b2e26344d58ca90536259c85f866525ca16122cbc9ab0bb6177c2cb429b8e5626ac1868847053605fc29c8815161634c48a685db0b2f269ca008597280a0762423cca91746249c45b82830bee45ec6fd88470cca199c52f8585096e2a941e587fd94ae25ea395c6dd016702cc9b190aa85370c3414d82a78bea11e432c8df91a610a6e0ee8927116e154c38d876b12f632a43cf8c4f1c7a06c212cc935281609644e889c913264dfc14d889103e90a6e4d8847f1266230c4e48cad174612d41e683cb1c1a260212cd40b126a0a6c34d87fd132a263c4ce88b311de248c796847f11e225940d68dab102e212c4488f950d8e47ac2f98259016e4c9429c87fb025e0a9a12cc1ad0a8211fc6d383cb079a287c38d8bfd0f720c5c8a989f5261a071412c882f106e1cac5a78f630ddd454e0ab81551e26200c4038a531d9e454a8f5c47f19a6196432d88211052094c1408b9b15de3c4c99281571f5936ae2a0847f1b4e0f2c1e68d4d1ae22e8c654931b1fbe4e949928f13261a3f4c38b89f501a21bd2478c7fd131e2654a058935133a3cb42a0847f1b4e0f2c1e6892311660a6c34d81dd1b56205c42588911f2a1b1ca01894f016a465c802865b0be61c6c3dc831711e225e2802c253200a28728cbc17d0a71))))) (q (q (q (ReplayFast.packedGroup 6 0x3dca12cc2590bfe42ac38186b6827f16dc4184047808e0dc44d983230dc20d0c36b8b8b158a1b5429289b905ea192c9f08269193625f44418ca924a225a417192e907060df409f818886470dc442189b1137626cc4cf8047267a1b8c9c68323063a2c944da850d1462090c4be8ed912d20b8c54792e9070a0d04877484386e2210c0234bdd96e61a8a5edcff515d1210e4dd8bdd1372210c3a289b4973f380443e484397ba26e44dd89b30c4200447f188018bb633fa395c9d126fe36e21b8c843008e200439586e106861b5c1b886d50a4a192c1348b8b173e269449388f301c2268c4d58967181225ea5cfd23723f62f6c4e98b9f13ad2f6e5ed82e505c63d8c7098f2521c641744ad4f25930a3c945b88dc69c272624705d05d12bd2f6e37083431b760df41c1831b271d2e7e3478d1097170d0c370831d164a14345afca8f0d591cae421880123f61cac91b8adf1c26483c688472b808e20043958e0b13491cae02386e3164a0c8c51882431002210c23f872b13a22d7c15b82e305ca25dc5c5896096bf1b8c59283231462090c18e8bdb06fa0d049c8472b88fe1b8c5928b9f05c60b9435683291ba61cac4488ba325891cae17282e308fe374c5af88911ae22e8c6548dd10e563c925cfc6e3063a0df41c2832902e22d7e5af8dd29003210c023938d10021b849fe9401158a003c0ec8cc522364174017910f05ca2e7a400c843008e4e3456f8e131f9647f44c582e31002418e82e89609f9711fc3468fcb139217bc2aa8d8b0ffe205444788831ae24e6a7e5c68d0c42405c6dc88c311fe3aca709c84315be011c4eb89cf11a627944a1890f27024fdc82e895f05ca384c40089749c2736ac7e59172968b108c2814857a58639249ee4843808e210c42b86e11c262d144bd89a5134e259c15d9251212620dc6d9909e968b011c42b88430dc20d0c36b8bdd168a274c4eb898320ba177c34789591a220b949f84b45808e2f7442188570dc22d1483190e38d1e15242ef8d10a0c7424c4ad905d13092d1623f8e1313ba25d4849895f270e262406681c71cb2007242bc843008e2f745a288571c1703844d389ad25ca30ea5a2d20f13b2274c4eb8c630bbe2eca42bc04717ba210c9078857274e279242bc47f0aa60b7435f88911ae22e8c5918fe51d65210e02388570dc20d0ca008ac521860764007911b20ba424c4214857808e2f7442b89a5116e249c07089ab12ce26b44bd92e50c420aec3468db9168a224419b8335195a32a41598fd32562162242bc04710ae260c82e909312b1215e2a9906321c6382c46b891310ae0e1c7f185db1a221a7c2a68883110e35c440d8c711ec214dc21a8eb0968b2d143614e0ba0c6438c70591690bb63f8c7d9807d00f621dc8c551699a22466c2bd8cfe9c17438c831847f0b5245a442b916d084a3f8c3ff9045023e140c28281411c16387c9ee5169a1c6418c2d4847f22de454e3108db8a1c7418c23f80470d1a438c84993eea1c71a344c58857084a3f8c822811f0a0614140a08e0b20ba387c4b0506388fe011c5ee89e52702262483186bf11222e8c63d895f21270b944405063808e2f744c49381121e250c4f288d31f9625d482e93a112bd3f8e2128d2f1cbe17427e5c66508fe0aec0e38e590b0a369c06680d5105e20d441b8a53079a2b7440d877f11264c947ca8c8f0e3e38341408bfc9a13279492a8d089edf266c4ee898912ea18648094f63930225b44e789cb25b249427a8c9c9132625b44e789cb050a1a3c30c8dfa8ec71d8c4ec4df9a46227426e9c2dd0d8d1cfe35f868d0e7d2e8623f8ba09a13275c4cd89cf13ca4c644ba473f93361cfc4c44adfa67e269251ed2dd13c928e651e8060908f1094684924123b24a8c64b482d80ba016c30947f7850a4bea3b1c99d13ca277c4c5897724c24dec396d251105a31da395d2c30e0b49444a54433a4be362a12cc601083a4b8420b92e2837b15d4085856e808f0964023899f131e06f439589b9061a25f47158953086626d451c8883195226d44d99251274225a2219d40105ea0d2c396916685eb5004861829ba80a459a0dec047131e26cc4dd81bd0c4226e483a887d15aa1a34360832f12f906f602389bb04b2267c4c789b311ee24ac45d8473037a0cbc15c829b136a152434987051122223c44b879f195a3c5438a90b50e0e3c3c88690ad039e073437a87850e2e0864219429b8bfe0a6c17a86ab0e0728c410f8831254216de27b8304853717fc3888010837b25f4023c04704b20a6c0de872b13ae265418685b713a628e44418d7118e20e843cf8703130516dea00858106961cb40494581a802430ca028092837b265423f89d90b0206f44eb868d175221f456a8b2b0d86097c56f41bd8c2e0b742ff85d10ba6107410f81bc8b0327644c19111126e240c463847f1b2e0cbc15c8891112a225c6b8879f195a2e8c40d8707181a443415884b51f2a42b406987170b02072437a838918e11606463890322d1011e02385810ec616dc30c89968ec73cb44ce458184b2011c239829b0b021d8c2a988470fed02b621180ac908f188c312830d05722fb46b88cad1746211c047808b277e3f2c29f484788fe3f946068c711ac21f547d883ad0872211a5f6c817110633cc69847f788fe1fdc6b88c7107421fdc6b893570b4e4e8476e47f78c46189440b8883211a) (ReplayFast.packedGroup 6 0x2fc434993eb0a86438c61593ab131930ae9e38c2aa1c725ec8718978a7d7268c4d888c311fe3acc9004bf1934e26d44cb9307130a2fc44ad53e59c5e04fc9ff53ad87e6011c412c82525de020c040843d09f54e6e8d889d087e70fcc2db804727364ffc2d093ad27c32f3486f9391801e4e429cdc04727364f662d093ada74a4e9e1eb92eea74b16542c782730c992bee2d18afaa737011c5e691650b424e4601a9179a34a23f21f9c3f3008e45e409f92ef0b420f5c783538d946204fc1cf84f714c2193492953398c36269a8bcc04714c616848bc43f3808e168c9c6813f25de0f5c99c859503aa0fca09fc50d215628c42878a05043e04fa9c6c0470b46298c8bc50e3931623ac4578985129a438c631517989f613fc8bc92ee94c74b5c53186070d6d4ce6518839d09ee163c530864c974b2e946cb5179873a048484fc5951692163a2dbc0470b3616dc91191750b2a163c84f8f0703aa11ac212864c8b6f4b4c023859b0b6e1b9c3428f4905d216dc37380471e92166c9c683f922f2489c99c856ca2f32f348bc807b271f0f5c1d9889ea71b011c2cd84ff024245e40ea84fb0b2a0e7403d536388d6119c2c7533d8b2211bc2ca45b7808e166c99f85b70b364cf45188e3f26730ecc97745b78fda17fc9de93390d5621dc2db85d6a67f211c99ed33909fe047c58a925d0ad94ce62ff8f890ada0ef4855533599263d0a516c34b069228b488d8fbb01262f5c7a185410bde404a98fd3c727b14c6623588e0a5d70d2c1a48329145a446c0498bd725d63d0a98ac3d500694b868b7895e96032c0497052fd8a9216fa975c30d050a071c43a4c4193ae27944cd8989188225d49c082b90f5a071c52985850cca30a2971c00f0122453442752e1a02e265296fc9d7139e266c8138974a5bb263c4bc93b1129d4b6697589d2a5a727ec1d9807ca58f071c3108c28a57f085c13b52a5817e0522951c68d0d862ebc4194ed9932a25944cb8ed912f1467e346919e8373091c0dc52a1819a253a8bcc09117ae459c0ec9193223645e4887527d843e41142eb52718f36313a92ace3f0ada11040305241a67225f2912c9d91a5b34b44ef4e698d1a39a28f5d3f9136545be4ac901712ad3d469f989949c7f15cc123856c96030b745804de393164fdc4c14dbf85722f725e6c079141f01fc0408e3e84b30b9c1004047808e096429084d5141e0f54911479da46e3d4217ac05d00b6185212cc04705ea148c8f5879d22de09646df91fb246e483c5e692250d3e27644bb898b11064dec6f15225a44a362a5e6c9d712ea26240e38bcc9b7f13548498dbe85eb011c26a879d23d6096417a84c521260f5496f52319196241c49d8a20a457230c47f89331441489e2268612a44700d490bc031099947ae02382590f3a45bc8f5852309aa4bf46df8949084a4c7c849822123b217641d085db0c2e47fc67f91fca3d7135471d518b87aa4b4a3ced16f04b2011c37186ad0f3a0d0426a8dbea2df011c12c82e31c3145a615e8cb6a257020403f812100f20fcc111843f13e11ab637186ad164943be1d98edc9883275c4cd8975188226225f9c1ad17e5438e5a888909b7f39c406e8dbea13f49a4282503b96163d4a7f1c30726753dce95293149e4b02d40784d09890612740268bb58fb20eb2421c1bb1851110e2038405088611f23b1c2e717690c8e536898c84b3011c26a832304b23c9491b8f731a12210c3b14d1b8a0a346c27f4f7386461b9c1b84f2586461b9c791486593ba266c8d889748647011c26a8259064647ec023886505ea148c06e84c9078a3f8c6fc8f2505ba11cc4488893195236345b689951ee6274a7f1d1fb03ba3f8c4ec89ad133a274446b891312c24dec2c1882f106a2b745a78b4722053f8e0ee8473112235c43a1879f19523f8c7fac9a516de268a7f1c2dd23f63f8c5b788c71206265488189589fc7160c4e442f5898e0bd480780dd0a0a13fc0408d1a9f9746c44b74a3da4e21c22432c32304b2011c43289ad0fee48aa432c259064647ec51e8df910ca3c964ec899d131625dc4ef937b27d5219616e8df91a5e3c9415c88649ee725bc7b1c5dd18ed21966fc82dd1a5e47ec239888f10ca1a4c85a88970e0e0cbc98b88931b1a22443cf8d4d0bba31dc2af8e651e1e239c494486593a621944b84e3b898a0f547384d2f930a25e48d88962947b011c3fbc2e70b5a2ed2396c9810bba2612239cdd325da374c72493068647011c26a804704b20c8c239850f162a39c42d38e3a88e739c42a98a3d0bb62c5408f8503073a132406187f713b226744c5897727ca11cc39647f785ba1fdc6978f25932a25944cb8e01838e30ea697cd9717170cbc4488cad14db0ae415847f7930a25e43fb8962947b29b435b841921550c8e02384d50645211e2878a31162a1aa60d9856e864716a410086831ce20b9c05f82f50a46063406e84c9073215b458a86a90d4e44aa17ac4c5098e0e74807850484b3096417a832315bd0bd612c82f50d364b7c51e825905ea1a6c42385db108647f251ec2f504b21a6c51e92df0d36211c2ed8843273128f617a869b0dce3c8402348438d36362c93e887c85eb09640238843147a0bd43f64843808e0c8c373870389aa0dc62d6868286471fb402382f589aa39c421282f5140a1a9c81d42f58e224cd4697425984b21b9c0238f4909aa)) (q (ReplayFast.packedGroup 6 0x191473f86d3068a1baa6c3c5dd1b0d27e64fc800ea31708f42ba428b86320a2c1bd4dbfa07a141c28484f5043a27c437547219f7634745eb8a790e4219ba6dec56d1c7e3f6467480329aab06146aa4d3fa5ce2f5a616c00d0ff2190c9a886eb158a446c0078d1d1f762f5c0488e39185a213a697c9db139a17944f04c1d83aa46f2006c4db001a168460e935119aa0204321807699ab33541d8802f006a110a66ac4a50a0e363c23e83d707fd307600684db0b421a0c29285270d96395c8204a2d877200ca3cecf6f228100462928527001d003666a800d0dba1e74697801109b6207426d89b913ae277430c85491312266c4a188d3246e273c516875b263e46a44af83a1183a30c4410882907960f345458a0d168e46446068d3f014e2942697d4011b7a422c5eb4cd58a4213448c5901496e70c346df479d8f3a217e26d881d8b4e3a7a3cec0110f3a264c4ca8979124623bc26d8c0912ca1d6c8d483b110bd1e7626d800d0dba00443ce94011b7a0c3484594092236024c8ea800f221200d422185ad05724cd23cec4db246e20743ad879d16e63354697479da48a1e7266accd5120e24ec604897099ab0ae434792df061a3352697c9811a5e18644c2481d89b646a41d892eb1039457e61b915ea5d748dc8d483a11022330452288851a614b7e6608a45110a453296ccd4d21e1422e292863f21154426007802e9edf062c09e8141095136f6040940499ab33546ce4b7392de48b496c4a2da46e47ec7b789d6801b0dc40068ac50fda500451690c30b02446c5eb8f43001e00943e18c0919a25022516c00d0fda004451686d30c7e4baa516c52525d5003600685250dae4c64369428989be3c7a006c0110512192c36986d50a4e003c4278a2d09be3c7c00692ea945b024c30c80112212136c66886830b5a28b2144cdbd0022185c13a826f0dae4e5c26f8289001b0034999428989be0a2434380a5056e1a0c78f8f49246e183496f810b094a13d41828307101f2dcc35242898d063ee42558289101d4e5e88484db19a21a0c306810b235144867338304a2131424359800d22110dc626d837085131a0c14484aa80231b8400891210a4a2d92890c6e100224474890800f25bb16840194cd18b4e2ac2407c60d02150046008852520d5004689086e119a23adc602800f01262f5c00892dd101d004688d8327221e003c75a8011019a0b1c0e382b30f522d349cb85a71f76475466953978dc22ac2668ccd125bb0b8c26d8dba99a3448419386e119a24b7403d5391996620bc5a68cd2a5bb0c9c1d884db235133467a1800f221e024c325911b109e494436a81c7058e3342890c6e10a4e4482891c63d224547de96e898c978718f42ec49e9808e01cc8fb852706962b148358e550dba04841a5852700fe13fc5e183f913d147de02385a123ed4df60ea8edca3ef01cc8fb8525008e4e4472bc6451cae01ea8fbd0e323ed4d461a48e7ea3ef01cc0238e5b806608145f88e7f001d081632183e10b1d01ce02385a1040a47dc9cb8523008e01cc9c78e5a80e747dc03980789a031a3468086be80e74e5c212820523ee011c039816d15f63e441fc937d0ba2185c291807f07ae16541cf83a103ae30ac070935120c726ec831898aa6a34d4435f868d1c2626e29a8c891111e35c45858c7121ae4d444d85397a72e011a8fbc047040a16848fb44bf87c612fc73853ad89f210644f85341a682266a9d3c97d248212d28fbd3d9165b11b4238858e80e7011c03993ad040a47dc090816d00f22cb49cbc5a1274d2cb609f8b2ca3ef011c10290e327b101ce02385a1275a011c039803307ae0ecc44f93a480e74eb4102804727b24e9c0238205006610947c893ff0ba2185c02383d7008e3c1c291889f074201cc9ed939723ee4f84333868d25394f8634f93df8d4617bc92251f7910621f46b88ad50e7e47da9ecc53522ea427a9d3d3ad008e4e949d38046a78f09ac1378590a75b011c102846d08e2163c0419252a75726c44c08e2512ad4e364dd898b1c4a2582432c865139d49ee4d693df1375499679589d097872f0c27f522392d235bc4da4c2b85ca237a1f9c5430c362892102c3f3040a30aa8ebc08301020d32102c20500f930ae61590e38b42011a615c3f3008e2fc45e693a50242011c282839d25dd2fc684f805114ea1642512c6930b7a48bc6d74033806600d42ca451d898a133426c80dc87e7011c1f98afb0a3a2fc451293e5185538be1ed8f969857011c9778c9713f30f844fc4a2581060fe42cd8c2b244e15b42248223144930ae31d8ec107c223f25f8cbf127b2011a5f8c51d008e0fcc57d8bf127fe16849f04bf18b364f84822811f1f3a17342824afb8d5a20963718b108a3b011c412851c913b273c62f89748b6f33fc4ee451d87e6011c27d84ff0242147493292ef209a33a41ce93a515f6166c0db860d25fd14760239165006600d447e807b24f616521f9c0470b6e22746158bf127fe325c1f98e2f07f24bbc8ba839f087e14747ce927704453826007922297e3011c44e8c2b17e20f9426a84c497e304fc9778bf122ea38249c693a4985713fc5f8d17524d122761f985b7113a325c4fd489da75a011c1f980830102168403b863b0c2e4cf40dd93630b6e143c0eb818b03ba14148eb8e1f13f60e845f889ad137626744c5896118e24f1c066889c97e3) (ReplayFast.packedGroup 6 0x294c1e2869f0cca1a3c2c189d285170fc4145879d877e27ea145c4dd05d60fc41df85af001a1424214903d0a161fe49a7864b17f6062436b8e3f0dd616ac177828a8e0b10a4284903d077e27744eb85490c32127c4ba80231311127e2d58e3e88530efc2ce8dbc87e30bac006849109ca0fc44ed89cd0bba10a44f0849f13aa186460188490cb211dc347854319362fac442883f14fe29e22d7c4ff023e43fa24fc00d13c24d443fc86170c86347409085050816326c53b8a788853142427f925d20690fc61f88509246e183417584290742127c08585af23f61c143378863169a477c9f7470593ba273c91d89888b5f00343fc864319a910a621485af07e2142491b84910e0a46a4267866f10c621845858b9b0d3e199c34792c313091c1691b89dd11a6250c48789cf12be275c4c486191f7a354433b9033222621a443081cf08ee11e45298b9b149a0e241d587d10fb63b2438f83cf091643922d7c3f10a1248dc81e822505d600343fc86170b5e19bc431886910c221ac5858d8d141a2d1c352869f1a620c547de86650d1e498c49d89cb130a196c78589190f6116be175800d07e214243fc86430c2e4d4491b850713ba2f5c337834b0242218c61685050e2a27c420582170b8510a61f882eb09ba12ac2148705001a0bac1f8850909ba1e743fc846f08ca16ba3cec00d07e21424175864b0ff11c1617583f108520fc428585070a121374041847d23f648dc306866f10c621a45858a530e0a1a7c698868f1396265c8e9819d25051c168fd92372632275c6438a4c885313742848507207a00343fc864308fa10a41a58121158a141468d86eb073a392c4f89107030a041411b837a8d9f43b44c44429a6a229f4884840087e30bac27f811f24ba43fa1f6cea30c323b42179c18105864382175c00d07e240841a482f3077e10a481e850709ea08744f883ed05d646a2214c3f105e63dac26e83bf095a3e3c281840b001a2574810834927f209ac10b80a50a4226dc4ed88591cce0e7454e898713aa0af42a48619105a4a5c35b89990bb606042e0883921c10fc621484f50a0e40f417983bf07e20d0c4f8823923150fc6214850905e60efc29385250d9e44f44318b0b07e246a41f6c4f3207a0efc03d8e3f07da3afa367c4290a120bcc293852513ce19cc4318b0b05d60fc69718bd685d7137427985270a42003403d8e9f1d7e16ac1f882eb0f3910a617983bf095a3dac26e8f8f0a0610a429086cf0e0a39bc0068349105b20b41df93f904c608742568f6b09ba43fc733807b027a0dec6788e40905b0034375882c885314940088e7d085120b61df834927f209bc36a47058b3a20b2367d3d905e60efc94b84ad014a3dac26e85210d9e265c6d18bcf10d62d1c60d46cf85e614847b584dd077e12b47c785030816149c8e586cb146e1b3c9fc821704c609ac94b80a5001a399c35b85db05da279c33c886310d221ac38a8a53168e2d5c3828b7f0b8749542e14b7fa6ca18645bf470592b21c144a64b5790c62d3c4f385ab19d6083251bc59d1ce64df486e472182ee3eb2179c7210762003417988588e43003417989cd13b6150c390850913c2371c4418ca909e600348108dbf00f6185c322839f16ae2752390c00d05e6276c81083490e4228dc13793f8946f0034810834913c228dc8f0834f001a275429089cd20420d2480251e1801a4fda802c6190bba1a3c49f890b119e129425690ff27f2261c26e80a5024a085c60492fd0e2a21248f0865b1e16401251bc00d20420d2436a8859275a1baa390c00d20420d24999907d206a13742818a61275e399c35b42f38a4e1494006849109ca28dc30b86cb27e64ff40088fbb109e361c39082f308ee29fe04b8a7f11594ff651b864504de1b2c368861727fa50348fd93f3246e13cc27a850713e20c144f3807b060e19c41cf886310d20f145858a530d4a160c4eb53fda7fa50361d8807aa817116445653fd946e09bc36893f9894a12b426e91219f1e44829f9c5090d5e1acc9f882490c214fbe91b8b4d16161a7c9104a37946e1424293852527de00447dd8bd7109e1a3c3ef53ef9b7e28da96fd101263136fe00683491b7e1b52737c39d1cdd47a621a8536a3571f6c61b83d1005212ea880c9dd0a86273a2d7c3ff080200f42d74ec9a5be243c8d589ce9cfb01748804a378a4e149473e80111f76213c2ee866f10c6149c2928011109e28dc16c8bd69cfb4fe49f98ec900f60ec48fd93ef246e0d2429084a521fe137408f866f0a0627c443188610816085c38a8b9b23d226d44ee8e7d1a5147a62e085c526ca199c34791e89d93017c1dd805d1d914fe600693ef06924fde37586d4a7e74fbc1a4800d0daa1bac03d93ad87620f5c2cc839f04d64eb29f7d3ef0d6e42ac18f832107763b229f7c60d1bc24fba5bfc98316fe26529f7c34927de01ea9f8c3bb088240d428153ef87623b2481a8a60a7d7501468e53e5819a0b2c806871f079a39ea981c5090c0e4c0a9e8c54b27a14f8636f8eb6a7b750049ecc01105b14e5e1968a50a66b19cc4308a0d22194c7e1a486da94bf0d2436b4a5b8cde296c6604a0794be281a81fd03f0d654c664e7891912e9495633285c09cff18e43698e55001a40f4284887b1cfe1bac1a38074905b4d8c645856d105a4952975c9db139a25cc8d88998a5bf277462e89ce9cff))) (q (q (ReplayFast.packedGroup 6 0x3c4c7d38eb90ffb2b745918b0b08fe326c4eb87fd1311368e1358d5d8dbe0d1418e8a430d6533c61a7800d134e26941bb92971abe26aa1bbc619134619bc2ee8c5d10c621a45a68d8d14a6309432d8a1b26e208ac0ef8377050d29de290826b223e29dc4db8c5b936a35745f64a7784d6447c53b89db13c2177c347869f1106353472b85a50b3a25cc6b789cc94ef19bc53b826b223e191472b886117363e9c1e292911e26218c56e8b2310d6206c585847f069e167491b92df18b6272c4b893c105aa42a4721893c94ef003413589a9134e03844b3866f10c62d346b78a77134533ae0a780e70eb933564f085490d1e2ea47888882990f0b4452c8ba8985b279c3394c1b858a2622135c00d13d209aa60ccfad1af1300e6b7899297db326c4dc4b7f89063d5c3ee935b079d1ff655292931435170624582c5272e476a0d2c3cb01aa034c9e289250be60694629426b84d617044ed899913aa18642a4800d135214844db911108fe24fc48588cf049a13946d3876115ba1c4c2a987fd096e200c4038d8d14a636cc50d898714c30f2c1e6847f0572408c0e68c0d0fa224949e18f308ffb154c56e861908fe15246d383cb079a24fc48588cf049a261c52b80d5143627d465487d310964f0c63847618c3211fc2a48da707960f3449f88cf0ffe20bc789932f14351c4e4e685dd13aa186449f88cf169a1c549da86490bce0014026871b0fde1e1c10c8a608b830034290866f10d6206c75c8861173628344348d8d10c62b7459f826b049a17044d388cb136a265c4e993c11f4e3c4c1e687610e26261460680d30c611d8648388cb13ba14dc8468bed22f63eb2389c521136a241c00689a7049a1aec272869b08fe34943b0908d00e1170600685210cde21ac40d8eb910d2294c6c688630e2a2d3c5858add069213941358b570aa61c4c2e089b3117623dc9b2898f0a92286c67a82d11f8a45344dc8a4301661b2c3fe8c0326b60f3c3ee87d3278612523fec1bb0cce2dfc2ed85e10bc61adc5fe830721723bca2e0c00d0a4209ac2728b570e2619bc435881b1d7221845cd886914a6218c56e8b231f4e3c4c5db87fd0a9217025dbc99514360f341e58bb68b831c4c337886315ba21845cd8f131f4e0f14591886b10363ae44348a530e2a2c2c1a4914d0ffa186450d83cd0796295c4c48a4310ba0ecc1cf840b09f210648559337060a176c10b85c08ffb19bc4308b9b10d6206c75c935b1f4e11fc7f2824d0ffa0f44601c38700f51ff63f1908d0df91c4e006866f10d6206c75c8861173621a4529886316160d2429084e5116e23cc4cf898d134a453430c8a1b19ea0f344d58ed114861c4c3fe84b68e2719bc4348a530c323b44435881b1b1a218c38a8b4f1f8a199c30c82d11806196c8198e6b050611e43894c038bb617842f186b717fa0c1c85c8c3696ff196c2df8279257d2d5e1268a798cde21ac40d8eb910c22e6c4318add169a47ec35d8a79134e232c48389b51396274c6c493c108fe3e9c789931b079a3a441e58bfd24621e2c06890190ddd29e6337886b10363ae44308b9b141a21a45298d8d10c62d3453c8ad9118626c44e48fa71e26286c1e683cb26592b66337886b103621a45298863169a177461286490bce15941d38a9d13664d944c78cf51b0e3f1423b8bfd0fb60f3a54ecc5d034e19bc4318b4d0bba15942f38649184a21845cd871515ba11fc7f28fa71e261e5c9e0892917fa03443c087e51e72086430e8a6094f323cc4cf898d1346269416885dd19a631748898619034e285a135c26b14ef167472b426b8c8a0d2436a86eb0a42003492683a100f60f5c69d859909f2106413590ab060929862e1940b1cc9290e51884f514c104061c0810106f928de01e90f693f70bac282483986961b6a3cec4dd200d0bb601e820e843b3f9c48d400d843a422c10e940505da00341df879d10720e8410e94012812024c4fd8d1c8f3b1e7428484ff05da0eec10e811f2606018241cc3b1107208723cec00d043a0bb41d083bf076220e43ce85270a4a5004a049021012627ee5eb85ef14b520e631c88fc8f63273c5b689d685db1ec48d484cf05d916be4dc895f18322622176c00d043a20e42d78e7f05da40f41128509211650148878d1d17ae024c007911b22ce354416b889b004a1f0c066886310d221844358b4f1b1a28345cd881b172e290c159900d1ece071c3fc93e51f5a185c3c88661119a0a1a3d8c5af05da141c26e821d211650143d842eda8020872106c2ed041916be2d788398f3a149c2928521043a0034a00911b204200442e38bd722ce00d43e1889b21d619bc4308b9b1072142c81e850709e6363c93e84dd2812443c3ef866718f520e610e9401012619bc4358b4710c22e6c506911b057e129425684dd014a443c63d8e7b21c2122c1c984b3079a05dc528479da7b60872382d1cb27e5127e09a837a8853277473589d687e3167471f42eb88ce0e7468d4165a69e059436d428b85c22b6210ec2eb001a0fc41df85af207a1424214821d13b627844ea89871936220c6549251093e25ca10ec3f10f3a0fc41df828b0956029417585af0e0a08742ed925f057e20b62ba819d15e11ec60078d8e843b0bac14583f1077e16bc00685090e0a10a4283903d0ff2363c30b864b17f6087436b8e3f0dd616ac4f891c109ee218c4348ebf1616) (ReplayFast.packedGroup 6 0x440ef845104d60fb47f587611392260467a8ed114360cac530ca5714c11d864f3867310d236342ee865b04fa29e21f6c25f0c321d82135c67310da1c1c4308a0d10d2294c98b826b13920fb44c0426b8ce621b4383931704d601ac54e41df8c9620e423f911b1f76024c45186490c324f040ef4525934a26344bd89a30a4a33a630c8bb7839e4642019c01113da00ca50bcfad0cc1284e0168029219623da367c5e30502196a271c6ef087b034c25b43578b3a396a135c67310da1c1c62e907f10c62d342ee85650bce4c5c4308b9b10d2363456e847f0042077c50f861f1ebe27d20efc5dd1b0e434432d40fd805a00a41ab88f68067039c008803306960bfc27f85050a1a10f49954033802203f42ce852721de00ca07ec0110db6190c30b869b001a039c35d84e501f2048427f85051a360bac5188387044a077c07e8f0683bf1694926939313e64bac23f801b13ce19bc5fa886310d2218456e8d8d17363fac7e48fe51ec202dc0268bfd0fb21bbc1d681a7203231743c540f98c86185c68e809114fa003c88d8fbb22120b1442785dd22262b3c6de903281cf00344f480f90022039c5db89b681fb2f9421d8dc709c60ffa07cc1df00220d2400680e72802285c62d86d70dd638b4134808300fe2d2430b935119d219bc431886915ba2c2c6c68a531fd603e44c28e3d13ba241c46580111ec209ac332854b19b21a7c5f08a1281f319bc4348a5310c62c2c64d8cf524320f1456684c501ba03f417080f904160dec0ce83070d9d33a690d897b15b303840118966942f00440ef935128022d5c4418b3f2121077e008807f142e077a135c583078a14020efc01103be279c13580e726a219cc4348a5328020934272892b136a4d947148ad90a4e26c25dbc07f142f0ddc03d47fd946233a21bbc3d50a0109ae006801126a2077ca0080e7133e26944d3921b131a18645e7886914a6160c1e2807f0a01039e006837704d6039c4ea94010962368a073c37704d6500450b8bb70ffa265ca00824d01cd1ff6337886316162d5c337886914a618643fe8cf4976f0ddc0088349069e456a3fec47f0cde21845cd886310d2294c6c68feb0ffa12da5abc9d71936274a50bc37728020034389c9ab1abe269a1bbc01104d61c4c1bb940103be265449188b31332265c337886910c2294c5cd8cf5176e3c4a0efc3490dbe1b5a0d2c47f0cde218c4308add17362c8c7f28761154a077c49d89cb278212dc25a81a51309077e23f866f10c22e6c4318add164628344348a531b1a186450d8ed11fd6077c25b914913020ab48ed41df8cde21a46c68feb10c62b745a68c5d0bba179c32d81df04564f0450e4761926e274c54e89c88e270ddc135824d00221394a008a1713b61c4c4ea940113b6242c467824d0ec244445a7852712e62d5c4c392510fea20d47d68ed696af261c6068a5524a11c4e4ea85490c3211fc6d3876115ba4c943894a1784d60ddc23f866f10c22e6c7f2886315ba2c8c435881b141a21a45298a1700224c7c30b9401049a12dc25a8eb916ae39044c28c0d1c7a4ac2720c3770cde21ac40d826b08fe218c4348a5315ba2c8c4308b9b096a3ae47e28011142e4c7c30b8fe516ae28346c6824d243a1484293896318ee40bc2f1909a96af19bc4308a0d13063034337886b10363f144318add164621a46c68b4f049a149c4b787f51f5a40ba50bd401069e09ac00684e509622d5a1bbc26b001a09344d489a5142e26349aa929706ee269a6e3c43b2375285e126800d04d626944d480112802486c292800d2802269c30c866f10d2294c2c292e50a4f16ac99f4525934a269c30c89a911e6249c4d1866f18ba177443488612362069c52d8d8d14a6283450b452187960f342e08a57096d09ae008935083570a1498e4011801a27a4293852504d600442909167204206ac88d8d3f812600340ec87c31136009469f8dbf88fe19bc431886910c221ac6c18add14a62e6c40d8fb123d2315c7898fa718f63dd429c80d5079a04b43ae81a503963ac269fc0930f86226c012847f058a38e45fa886310d221844358add14a62e6c40d8c711e263e9c7ba8fc5211a3ec48f483cd034a3ac41d681cb1dc9069606983cd07960354528866f10d2294c4318add08fe150474881a50c4a46420d5c26b204214942938011006a171c8758d3f0a4e149488d80110b8e00d4875884f204200bc0d580910dbe4a5c1a18fbb0daa17742a182bf0c2e40cc48c91131b7b11d47a183a10b4a100a0d5c5270a4a14848b3911b001a0764162867310c22e6c78980d510d6206c7e28a0d10d236344318b4d0022171c01a90eb109e1f0c01281ab0c2e1b2c0598fbb0bba179c6c3865b08ee0a0c6d841aba2363c4c0699041238a3eec62e85e7184a3ec42d281ab1e8509aea00826a958f00a45634d5d8b46448a675c47f10c621844358b3f15ba2e6c40d8ddd18ae3e9c7898fe50a6e14e422a8cea99e311fc43188611a4a2e6c2a68fa727ea3c4a53bc3a1113d09ae006826b14ee011c370911c94ef09ac290800d14ee33c44ea8d5d1b47276c4f089a9136e326c585876099e3148467889b504d619bc4318b0b1aba2fb2678ca7704d609346788da301cf0d3c6de890713a619bc431886110d62b745cd881b18ae3c4c7d3853901ce0f340a791be9b7b19bc431886910c221ac5298b9b1036)) (q (ReplayFast.packedGroup 6 0x4407380331c5a192c22b81210dae13fc353850523e2346c3fe86ab060a08e42ba821705d62bf406d80c30816003430b89ed227a0764431886b0e2a2d1c92485c30bba264c626895688af331453e8acc83b3004401980e71c5a192c30b86d713da00344bd81d9131a0b1409086731a36141427f82eb10c21ff48f886ab0d4e2bf45068305018608e4159857503762ab44f943f995ba2d3c9fd8494860302941f7429b8c4a2eda08dc48b0912073c0e68a51186e249473d87570b06060c22b853c80b3071c0f540338066039c008800d00b203e41fc93ea81f3046c1808d1c80b300cc0738011001a03e402c829b07f318fc2118a030a0a0fe408f8a3880b303e4019801100b202b631f87f880b301641a5801101ce00cc056911b001e34fa02cc0f9002200cc5e6800d01ce02b42c090c30db6076488d800f0c2e226c012866f10d2294c7688e3d0d1e154c15f80588d1f00340ec8bd7281215046c440f98066039c008811b01f2459c180c34b01f9046e31f811b0da503e60088033060203e405986cd01fb04fc53140f980660c0431f861701f219bc07e886310d221845298b9b00221a6c07380ad0b621aec272868f179a3b4456e8b2308fe446c0078fbb14c2228c3e185412322073c52889f50f1a42d2347cbcd01250c060088839006603e4073866f10c62b7459188611736283443580fd08fe27b436d86d306520c0408d80912236003c53087c31d460f2c9db4301907202b4049811b8846280c96b86a7240903e60738011001a03e431f8bcd03b103e600880e7001a20e436d86d303b2108c50185050d4e0c02056ce550c720d2c36980ad00e900ce08d8033001a03e46d189d481f300cc00880f90686046c4f089db0d1e26dc00689a908fe242c467834f01ce1b6c8fa86170c86177c64d8d1d1106052c6b88ae9264a3d846888f150aa2150c3778757030621421abd21d13b9046e0198c5b001a00cc07c83570e26046c1a7866f10c621844358c3315ba2c2c5cd881b0d1e1ca45ab8a131d7236fc4c24c3388fe218c430886b15ba2c2c5cd881b0e52315c64d8b5719b22f8434f8a131d7202bc4c282bf0bea27bc86487168237277408d89d69833294c6594bed8a86015254ec2bf12f90d5e1ab801101f200cc3fc864300220d0c073800d034a29e600792e68a4f150c271c2bf20d10d5e019835701f10e8e2718bfc80b319cc4318add10d6206c79a8c710a6e01647584357801a004407383430ff2190c5eb81a5824213fc1fc912a81f3003407c81a5135200cc4cc89d519aa276a0d2c0330cde218c58581a517da26d20d2c00d006619bc436870710d6206c4308b9b141a21a4529886316162b7407c86eb0e262d5c07e8b23023624ec4ee8997130a4d9c530908d034a0ca4010830f06ae189491883a31d450d5e7688ea2834b004436b411b8cde218c5858c9b07da262207cc0330dd6004436980e7158a0d5c07c4033802227b401940a3810a3652019d24f0022039c01981a50ec226dc4c389db01461ea43ff882f1092276c4ea800d135211fc451801101ce1d842288999127e242c467811b0ff62bdc787861903be18b47d689f50cb2178450f411b88a211fc99288a30c32149c30c91db055e001c0048ed1039e3d54654884b03bd028e56e89d50c3226644db800d135224fc46780a31006201c5298db319ea18b471e8c0d1ec22492051c9b7001a26a423f8add264a139445192d3169a11fc4ea893f119e27349da931b0bce034c05786fb0236028a3b0c64b107234720d2c033001a06944d389b5130a4d9c4e9867310c22e6c3b08a61879a3e9a3b0c00d134e19cc4308a0d13a6265c34d86bb09ca1d843ebc1cf06560aba3b0c47f10c22e6c45189d31276241c46589f50f1a33c22d9d1fb1a490fb633788691b1a18647f5847f10c22e6c5298aa51da2286c4318add16460fb20d2c03301ce00440d2897d136619bc4348a531436073c2d98451131e4d944d9800d133e19bc4348d8d03be294c71e8863169e0b1447b892b11763c3c1358f368b67192c41c916684d71f5c33741df8506178c32d41a5806600444f3867310c621a44308add14a62e6c0d281df08fe2c8c1358995124625e430c8ed114362a941f6ca571e2509ae01989e7002219cc4348a5310c228340d281df1736284c4318add0aa6363407386bb04d611441f685b30ce6218c56e886d0e0e00844348d8d1fd611445918861173628345298b4f0ec2260c2a48ed114c214942f085e31e6a4f12530c6730faf21ac40d908c8ec300847f58b2308fe228c8868525215a178450f804d13ea1f640e48c331f624f0a2d9c47f0b664c9429345b39fd6260c50d825b1e26055c3eb45279fd62c8c23f88a3065627d429285e11d7914967f58b230cb6196402c90da87db0044073803313ce19cc4318add10d236345298861141a2e6c0d2855303be284c1358451164621b4383886b10362d3c30b86190c3e24dc4c18c0d278235843b883ed0a4a1b6c194910d215a074c7d690b90a7e0d7433145258fea30621f6c5b50b6641a2135cb2308fe192c41c911b001e024c3e1861919ea3b4450d8aa5039e29820efc00d134a25ec928852712cd069600689e70ce621a4529803309ca14940ef8995034a25e4674899283bf00344f3867310c22e6c50984e517a228344348a531b1a218c56e8b4d01ce) (q (ReplayFast.packedGroup 6 0x1c1415f824f0ce109a607b8269001a27649bd89df0a9219bc434886110d6294c56a8b9b168e160c2c29257001a262c4ef89d90a924dec011834d099e3eda1a6c00d13b2262c71e89471226235c4dd8fb7077e3b441e684dd20fa295c4b08857014a457c0764269801a03dc92b926f049f218c5a781e38b3a0efc2b98a4920f903de07b89db001a278c4e6869318c6223c2a1890b119e13940f189a9216a186c3498c63111e1c5453d88a1112636344488d4d0bba150c32c8fef0abe11dc1d388ad03223a3a0f1c9cd13b600344f184e509221a4c30d8c63111e1c5445088931b1a177432c847714fe3fba07bc033069e003427280f713ca27740f189ce81ef00cc07b800d04d2093c4e8426984d247ec1a784e5069a0b740f189a71196241c49d898513a619bc011886310d221845a68add1b1a294c56a829b1fe2374c33383371e164c6c9928a1d142d0d368fd800d13b2262c4ef89ad26f6008c2ee866f15a60fb462e8d8710c621a423b8b4d1b1a2e24925865b074e08ac1438deb079d09a6006826907fa272c349834c87fb09a416e91fb001a14641a784e503c6232c49d898513a6008c4b883fb136a148c28f80e7051a142400682bf0cee06ec19f91ef04ee08f49f8861087f719bc5038e4710d20f341e58a57163d09a6248800d13b2262c4ef89d10a024dec4e889471226235c4dd866f140e218c4348861079a0f2c5a68d8d14a62e6c92591911c7a4dc452b87d1186e12da07bc03307f61fe407b824fa6d6272a0f1c6930c36318c7f785430bba3b8c448888f11264bec6a687151b1a157c4508a7b0cb2078c1158453115a093c1fe40f78ff200343c4851f0a464dac4d3898501ce0c7419f8a430d6e19bc435881b10c228344318b4f15ba2d3415f824d067e24ec48388cb0bb64f4c689826912b62de407b80c307420acc95a81bb155909a665b80b5164206bc8cb8f3881ef0f7415f84d716f20ffc20080c301ee169407d82b312e20dec0dd891904d24a3a3fcc00d0f12147c29189df13a226b48c98c5d0cde0674431886910d62d346c6881b07ba179c12685dd128e235c1a786491ade25dc2d2828d25222d7430b89610cb6465c50e4789869e19bc431886110d62d3456e8ad51736206c75c878918c6269c4c289cb136a4e24647847f18f6034c06a847f1f2a232c15f93c10ff217cc50f92310eb23d923fcc9071196344c4fa92311eb606bc62847899226262c4ef89d1135a26ec9258c5d1e26034c389d3c1125110f626787131f810fee019857907f615e421e911909a64ccc389c3b11ce110f621e8705a6d6261221ec2bf0a120034338886310c22d3456a8b9b18c647bc4e589b50bb6344c21e85819bb2199c451443d98c626d449d89071196323c4fa858126660e842ae8669087a3d6a2c0c93b191e241c6b08aa9136a1374961895b09120f4473d43fb801a277c4e883fb0a03495c284911307423f021fdc00d0cde218c5a68c2507424ccc92b89bb10c22e6c4318b4d10d6206c50688691b1a0d3c6128fb123d231742ee898b092219246b781a707f6196c35a8c49050d0fee7d891e911ae124430e83ab09ba1f448d593dc8067140401983fb13c100ce280800d00660fec4f2920f1312266c16e82c51dc51406019800d09ca14044ed89e321aa26644e689d50c321a4c2ee8473147a3a3497d83f3111e224c141845907221c546c68a7b0cb210bc20987ef0f1240c2280c033001a160400685010e0a1fe44c54705801a1c1425887130ff32f1c2394713a3f600344ec89ad11ae251c4ef899d13a248cc337937b15a6361c1d483a710d221ac23b8d8d10360f3c0ef8fc523451c16337886115aa11cc4ec89ad13be0fb44dd4501801a1ba43824033801a00cc2c044938a3e0f749d2403380660fee00686e9016500ce00685810a0200ca1a6c9cd13a249949a54033801a1ba41fd85db069a1ba435983070e26124c4d389071276276c4c29367139600cc8764493892627344e887f3a4ca452494544938a861fcc4d489e318c61a4c9278891111e34943cf849305451fce2a189e70ce23144431886110d62d3c56a881b18c63ae44d689130f2e0a8a1a6c00d09ea28c4778823d15220c14977834d253614c2389d235255e1c4c3f98c631fde22444e68993167e38e23f9c9db132e1d8671c8ad71b2d1c4e91a92af24ca3ca430d832f13b64d9c71c886310c221b45a68ad50e0e2e9c8ac87f28d1f0c1c8e74501801a14042c0c9e513c227744c4899b18c62b5c71c4501801a1ba428486b314de42aa0ecc24304920e020d2c4751af103e66ad809081cf003c42740ad8bea1a7a019c797239900460c28aec801b00344f481d901ce004407c8033015a4faa019c0f9006600443fc81a5010211bc28041a580221fe407381a481f3076401980e700221a3c2c0801101ce076407c8d1d0ec2048442c85050ffa322c1f8468f81f2276c4e685dd0d1e2b3428080c313da266400689a90696292c0908ac501b6185c28284ff12ba102c3558305189a085c3a087150b851a3e07c868f07b21d82347c3e507c634740908d1a83b3076401980110b030204280846f08ce23847164323864625ea0ecc03301ce0044704940503b1115e1d0849c85d7036c45e41d98066039c00882eb1c5a07640d2c64b0066004407382eb1c5a00348ad81a508ad0bae1a58e0883b3) (ReplayFast.packedGroup 6 0x3e468e800f0f8600bc44d802519ca443c17082bf198e029408182a5054639c40ce823122ce14bc1058a851d122a9c1b583790796034c52b86d90dda30e2672c8611736218c56e911b001a24c40078035198a33926abd10f19cb35048b38a9f2792219a663ccc522360d3c07c8d1d001e1f0c44d8025030e48f47ac88671b7e459a58ec00f006a171c875859501ce167c2a188109273167c2ca48fd8c2e23f2107c00f005e171c109820f056e0b840ce8cb7221d222e67282a08d03222c2c4464b9d963a220d2c1c70d02464207cc00f006a171c07c8a95012503e67169167001e00d401780f90886138426d910f10ce417442e40f99c5a331c29781a50cf62c7407c41a5801e169c40885410b5a3d0c0d28579198e0034716852f1b92216c36e8dcf0dae192c1948d5712720b645ef4d8f835a3bb249cc6b31d420c1c49c80909aaf00d40178d8f080218146ab4dc9801e20444988035005e1a448ea8f3b1c222faa0d2ccc7001a24c4716852f001e00d401786171b9e2f5c34886d30dc2024458e84430b4e16b440891d51e8615042bb8beb110a0e846c681a508012c760078e2d22ce138426d910f10ce2c7442e4cc7801e464c96e80930c42003c96e80931c5a464c29785791d1a1afc4488d4d198e32a473f4cc79c5a459c0078035005e19a423f848710ce202c26d84430b4e20446e48cc726653a36007868d0d2a1a4c42d880b01ce011c2849303228939fe71691671da2003c3e1889b0d7e3d744488ba3096e39fc2c28a5710b939fe7169167001e00d401785411f76169c22184e120f2443a716c4d51c5939f687486be9cdf35c49e44e6782861aca653c481194e2f2272dc69718bd395e00782c910b9392e56b8e489c8321ac40d85370a72218c40489f508f21d2c3f38ea71c6f10542744e3580b6087c7bf4e2d801e00d466284c89c13302c5de90a106c9380e3738f1e988326244cd89e5065e31026fbc4ab089235ca624cc4913710b7e16f86729bd70ca47eb4dbd898605ac84f4a19859a0a140d6832f174e32c4448904f037e35343cf875506120c2c7ef82a50a8a286222dc69508b61afa6d1c3dd197e3e9423293a49b2b3b0477c8594975b18845d64d239a4619ba587cb0f0ce135b6497800d128d35ae3488d5f931600344bf4d4582fe04ac1b24d3f9306262c689c621220933a641d937299ab016c28d4c659a82255a62dce970ba13126624895e98a7121c69c4c49933626244f28c339ada2e9c4488cad128930962a1899697ef1b0c5578fa6979b3d1c0068851979a21444cf4911922226ba5f7c97f065e26425e6c8511c052ede4a98cbb131d2ec64c6818112a10f9e1f380f097173b9c4f293810d7d2dfe5c58ba6963f1b9c5824afd8992445c2624acd89a216b43b18acd23512bb61d882d8959b0ec475a4ac582164cca53fc6930d2a270253ac5f1176129be4f489c694d30e241e74a6389022e32524c5511a49290e2d18684947b05ac2974a39a79a4f2a50bc03d1472137426b8a1694732b2c2034a17807a0b844278a170682410250bc03d142e4ba4170884f1472100c1d0834101c24c848c1916694730d0453a4a17807a0b84427836d04260d042e34a0787ae0ecc2014a0380c22c546fb49ed8dbe0d1c1bf485990b621644088857101505ee170803d02f514d61ea83d30a5f14bc006853491f3113428b48e1830e385a45ec9d51436276a42bc6910fbd02a600680a890a3120423f89ae909f0754146821288f70f6c23d84029073020c03f828d042601441bd47fda3d626ea3fcc00d0a5e1b623d5c2d717dd1e56431886110d62b745cd881b18e22a1429b83a121a51e266b58c528e130b040e38a6919651c1624089c68b270b9c82d453180e60b9c1718501938e26b4249c48125390fee0c782510456074c3ca8286878f24a424c434d83a61dbc3b986f100e212241e384b4849f0c341428d4506bd078e186832f20ea450c84b8888823732b48a140f78d961b340b74033806603dc1278987023626a44c3800d13c6276c30d8c631122225440d8ca91216233c0f189d512421c2471e847f16fd078e00689e313b6318c4488ba30b3a0fec2988501136d046e4ed834f001a278c6318895103622446548ba3195a1e7c3a189e1127e242c4678fb7077e137483e895d099e029415e8b21136e0a8c0f18c7b21c204bc4ea8669023623e2127c00d049e27944ee89891c6a318a127c24f01ee00cc006834d0e0a262a1fdc59d09250d361a6800d0cde218c434886110d62b746c68ad51736206c6318c8f1d72269c46589070b260b747f88dd313a619943338329066e0fec99289b50a46147c0738a4323de176c32c865b0f563eb22c9c00d0b3a124c29889b50a030edc632434d869e003446b8913128e277c4d6925724de21a4430886b14a628345cd881b069a164c4ec85490b0a18b429b853908ee09a428090571c85164e006859d092614c47a389bb076e2fda249c00d092514667a388a313751406134875d07fb02dc09791cc869b2e6c50689df128e244c30b937b0c3a187c4ec859d1f163d1c4dd88a3096a1c641e287bf0b2606ec19d82ae84d305440a782b0849f0034127920f13ba262400689e50c3638da127c0f704d2093c1a643ed859619ca1a6c70505ba19bc43488611b1a2b547f58ff118c6199446589d31f6e0fec26789b4849f))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x179407e8f4301f2347433a886300eb2d346b7402f81f234740178bd70cde218456a868d02061afa017c00f00ea03f47a1802f102206b407c8d1d02063b7c4308ad510c62d3c5a682d50d361f0c44d80910d7d042615282a1026208d446c40918cca375c2af9157054a04c411a8d84805f0b6c073810301fa3d0c07c8d1d001e01d40488edf10c22b540178cc5063a3e245598da9101604fc284850f06520da41b7886701821b0408486671c86443a16dc10301fa3d0c07c8d1d1b923b7a081c00f004a23f4049407581f2347407e8f4305b632844308ad5069e01d430b810280eb009403a8092841f47a424a4025804a464c07e8f4301f2347416a867510d221845298a0d041e199488d8cb30d7a2902107c0f91a3a03f47a182d50cea218456a802523261afc01286212325009607c8d1d001e003449880250bca19d4431820f0902219c16c88588bcb03f47a180f91cae3472107c00f004a20442a0800d1262083c2f28bd6841f2d3c5a6800f004a204407c8d1d01fa3d0c16a8675035a334c150886910c2176c1838b19141a1ac436f911b0122071c886835303cd0096007802510ce0034498848101fa03e468e8d830742083c42d866f10c617e407385ff0ace15d4213885580be06d22fcc69710a9159e2ff8f98841f003c0128867001a24c407c8d1d0cde218c58590b115ba42bc09886910d3e08d444d87c30902360c21c87170faa20242a984e707160eb2012c00d126203f47a180f91a3a003c3e1889b004a19bc434886114a62e6c88d9251041e2a147448487154e0bec06a83cb06231894720420f801e083a17dc861141a071c164886914a6161415982af02ae152c2c48fd31632033406989250dde3f842b340fd801e00d42e382fb1f7624e4049831101f2347433985f901fa446a2fcc00f10ba219c107c035198a2a7c8b340fd90c2283407c8d1d1a3603f4048910d039a073c9a28b9b041e464c007800d12621f0c44d8c0d01a62494542431181fa024407c82d11a390bee07e809101f234740079089041e464c006893105f62f5c07c8d1d0cde218c58583110aed17963488d24862303f40488d1b01f2347417d8bd70cde083c8c9800d12621a44188800f10da1c1c4308a0d10c600d43e1889b004a171c2fc822f0bca1c5c07390eb0126446c6f785411576349217dc00f05f62176007885d01fa024407c8d1d058a083c8c9800d1262120468d800f006a1f0c44d80250b8e2c74348869710b6039c8758093179e2fd479a886310c221b46c180b7169e283438383a1221a42b40e690671f7617fc663c5ab0ad92c7607e809101f23474162820f232600344988481163a083c8c980fd012203e468e82c5001a24c42408d1b001e1f0c44d8025198e3c3c5e7886310da360c4048d250e0e139c1c7854d0a8242b42188769058a2fd4098867310c62b7424a8861141a1f0c44d802517fa443479a8d25032e0e3c3774d1b9a36459c0078035198a37fc54f88669bff03f404880f91a3a446c162867310da1c1c435881b10c62d3c007889b004a3c3c6ff835506a6382429f4dff841e464c0068931090203f404880f91a3a446c162867310c62b7424a83a1092e2d3c00787c3004a0a841fc819d1f7616ac2b94d1b841e464c007800d126212c419480fd012203e468e80350f86226c2e382d122360cac1968d1b0cca1a5c07390eb012619cc434886114a628345cd852f150a148472985849a37083c8c980fd012203e468e82d1001a24c42438d1b163b024c58e89ee9a37083c8c9911b001e03f404880f91a3a0b440068931090e1f0c44d80250ce6218c4308d25141a2e6c2a5854d154e27d43788ce581a64f3a663c0f921fa3472650c0f90ce6347217dc2d910cd083e66380fd01f23474048810311222cfc71c911a8207024400790f30d8d03f607c8d1d001e412c07c8d1d0206464c00787c311360094339886310c22c2c5a78ad5141a3284405911b041e2c8407e8319063a441c1838bd70dfe20cc34688670bb60bec07385ed0d7d0bee81e841d0a060bec35f86170ba903f60078ca11016346c6ff80e701f2347408191930ce6218456a86c701f2040c8c9800f06521afc346885b01fa047c6724dff9a36040c8c980f9251634726e4c86115aa355e34986be9a37040c8c98cc7801e43a2107c0f91a3a19cc0078863169e00bc66285c7221e083c170830705420a8c0ce80a504160dcc084420f801e328440580f91a3a040c8c9867310c22b544318b4f041e331c08f8d1b21d236e268dc00f10b6339463180e699cb04fc9ac420f81f2040c8c9800f06521b0c346869310b6039c16c8f4b10ce0db410785a50151331e0078ca1101603e468e8103232619cc435881b10c22b544318b0b069e009488d80fd17ae1a3466c8dd90d863ccc29c83350eb903f6182869b01fa00cc09f8dff0d6d03f607e8d1a994303e468e8103232619cc4308ad5001e1a5473e4c399e662f4e3ae853886d7120477b4103a23603e468e8cef0b8e0034498800f006a218c081809321d62c7407386971a4a121c240836b22ce4464433436b801e00d466284870902459c5e988668207040c4308b9b10c62b74662911b001a24c400780351aae331488d80f91a3a003c017828b05c2042426b84dd014a0afc8b38ca110cd040e4308b9b10d2294c4318b4f0b8e446c006893103ba) (ReplayFast.packedGroup 6 0x3fde0d6836a9f771b540b686d28e0b1c144d64e8d9d1a25627dbc985132e2f244e04fb3930223544b147c38f861aba6dec4d50b420f744fe84711b793e9626a8f2f0b420f7437386cb0d12132c8a880db05d13e663708cce9e3f1b5c1a380348e4314e4390853691f31acc47c86b09e2b3c5478f4f678dba3d2265fc0fd0989119626a85a7197e0f747c5846508853d960668e4f1a813b363578ecd0d613d6614287089e97003428b4f478d0a3c6c1744c1f85a603bc0768177183d3c8e26a8f229e871b7436b8f398daa4d3c64ac4710a5d0e1664a8d4084cf0dfc1c2826705213c7e2ff8ab30d5e051c03082451f653c5630286af14ca11242b34f1189b63a7a77cc29308d6174a774cedd1daf0ee403d4ecb859a2af60d68abc9d7f12c42489093147d39be31193130cb135a64e889d9131625dc64cc2bb19310e9637883a5143d32666698c9914812bb62e9846b0bad0d9e31d8366951f174c2ec8441084d23f674e8ba68fd7137c17286888e7b0b9457546c58b5a1b144d684db0d121b144d6898b0b5a136c34186e3133a2b3417389610e7a2bb4999473d9376314c4e346c5892214c470c940320c51456270803d243d124e2a084810d2a1d52102c7eb13d2145410286dd0d8a2a3c249873d1322255475f81810cce14e44098ad511f91cf64f485150d8a081416d87eb151e1b7424984810d2a35a4574894f09022ba447188a70d2a12c470c82b726ae23f45bf8891111e32c43aa8809032e139c275839702a6027c39e80d89ad31fc456a86bf24ea2f7e30b8fa491fb2e9c47e4a8f8fee0b6a3f5c2db0fee27a44d08515040a1b744d686c5131a1fac4a882cf03021a5445b892711e6301c23c847712f60cbc5e48b7f112e03243838bcb151e0d8a3f5c9e9134226344098ad5179225ea16dc9e90a2a081436e86c510a2500c94e82db131a267c4a88d3912f50b6e75f82db18de263a16dc69517be224444788951ae22e8c404881b17f23d8425a894f05b624843f54bdfa19e2f7c19784629abb10fc74b47eb8d2a4444448888f112a35c45d18809103631c47b08fb12006139c7ca908d0a6e046422987ea98df2e344a94463a80e263a102c6c513d239bc10284631e422f7e4bc88fd92fe298c4a64463840a39bc36292e9129a25e4837897c840b4ba438182051cde1b144f4885108c623f44a9894f12aa229c48b88e3222231bc51f85ad17bd31be5e4869518de3aca5efc9e90a2a238c48b88a712aa254c42884630d0a0adc5ef832906960d2401a84511aba256c40889571d922b7474d84970bb635a41fc4ec98f521ffc8ee91da9d372d3456e93d49abb1a5c2a48c4697bf27a428a8685056e238c48b88a712a6214423186d70daa11c430b852f02964d3c40889570a82369c1e683cb17be0c1c51dca3b15212f7e7a280af07f220bc528919091fb41745c6898e88c7256482e89b2840b39bc36289e90af2168c52182e70e0623f46ae82050daa1b5c321852f0a2a01e41eb85951d3607ec28b90ab08fa281c6f086b0840b0d2c1a480350c86411c5b2846d08c608148e281fb17be100a6aec5a30c72328c6ae907102da01da47ec9e910a24a7475f869511fa2e9c448888f112a2e8c404881b20062edc7b482db09693afe4c88b8d12a9124e24989c69d6b2d9c75a8ebd86960d2401a4eb596ce3ad2737c6c513d239bc4c64eb58dae442c750c52b006939be974870312a225ec4cf88511a712a3e18590da8d8b27a428a80e105c61b8c362897f1c324ba44d7905d12a91b1607086c501ca27a428a86e316223054226831d151e0ca41a182e31d4239bc4488eb51c3228fa75ac4810d2a3ad475dc54117b51b16070848113d214543718b11182a113418e8a8f06520d0c7508ebb12c2188434a86c5124222444ad8755156615044ab4ebb93d2145437192e89d6b1a54364937f15660b72750c9bf13b21a5436188911ae24f2491c4b5fa20e1b8c5af4e8f863a413460a86e30d5a18145474e8d808e269473b89be9cff459403d4e7da41e3fc25c5cb8b13ad395e8b58d8a9ca73fdc2bb4e418a963ba2012c347068a00921ffc3d707620ffa6dec4c91b7a1312716c9610c36256a708d06d006938262ce8dff965a427a662c4411d2e33126f7c69f13c937262b288c29b0b18ec68ec63d0069346e1a0803499af05b466b407d937a31744e0407b80f201f403d8034998b17242c74ca1a20e0d041c04c4b8bb617bc60a89e4947f2f344dd927b147e4f72612c3dd252a46e25ebc00d135d2e3e4f08d0113c50bb6294852b07ba4a4401a420d85da0832597c23705212c766128992955f12046854a79a19e2abc7444005834e001469982a102623aea47ec98d0d2a263c23f894f11fa225435f86171e5a16842c783c520b23e9a47ec78f23ed236629585290049226e014802b056623aa433c6bf04be1b0a42ec5a92751216e2d58b7490b344144c548118bfe202e357856d0f87112459745e5889612922e3c6210d8d0dbe5c7849686d3256c4e08c5313090b6e7e28537211a13ac273845502320e44452874c827f1294254844b0c8d01ce2848072820713441ee85a11b6e03f6740844281cf17bc2bb40939896268a01ac0e71f76003c0128093006a16748bc402f804a024c007802f232600d42e390eb01f229e468e40e7805e464c0078035004a024c2e390eb01ce)) (q (ReplayFast.packedGroup 6 0x412c3489091033a35d42b9521d8ec63b4a90cc9911c562552902ced7121147d62d48f10a3e30ccc86d51e192d64b1c4df51dfa0da26928eed34113c9474e4c884811319472e2bb8b71212d46fe4418d309d073a0c262459791b2165c07c51238dc230148918c0f0a5603e2891c6e1180a1b4c36b863f068e03e2769c5a71dba364e1d9807a9637220c3bc8c88942727949c08b1a93cf35c43cf849d1da645a24a4cf1b18561b9a419d12300ed180e6a889588c03030c145451988fe364a017c02f23ba27a2017c00d0bb6472c01789e31b161a3443e8ad5001a278c35f862113aa4e3c03d402fa3ba472c00685ff0dca46fc30190450c02176c41989e7005e4a8c352888309e72cfc936402f801a176c01792570d1a1b0c63a888e805f047c09285db142605b42798b4526c200ba279c4f3001a01ec17e85190bb209d44a44a13860e00342ed8305044201ec4a4851893cf18048228603237e17fc00686e523964774419811f024a176c19491d3060e0c142e6807b0a06279c28c822112911466339886310c221ac56e8b0b169e2e6c40d8d8b156e284c75c898b137614641868dbf20ba468a4f3c2b7236e279a8e9d1cb0bb6348a419c00d0bb626b434691d323be0ca48f08833110621f459f8ad50d7e185c2ec8221065200344d68d5112a247c4987898ca3e3441c070818705220e028f0c11f060e0c34182898d04420384281829102820e028efc00d135a1a3495186c3061a22444c68b3f01c247028eed045023e180c8ee51cb8bfe411408f860313c2472c4d591dda07a475628191d3884a01ea8e5c90f001a279446981252396262415f867310c621844358b4f15aa283440d8c8f0a7214dc13484771f5a0c2411891690eb9472e4c48943121e00344f288d3024a0afc8e58a9b0ce621844358ad5141a206c64785390a6e09a423b875ca3970b44339886d0e0e21845068ad510c62d3c1978c4f191e44345ac8361215a063c0bc8f36a37f411408f8af900f546ee23f8b2a80ef00d431d8076a36f11341bf837d0282090c03051ab866a308c36351a39f4e31c429c85371f62060c22a875723271f6c1e84ceb90c233ac56a8866a31708d474c51839e2a01ca8bcc6dd21a545ae05d850b09513ebe7d78890a2cf137c3444fed8a820aec6c74bd5838e0aec7f6411b8236443213fc2cd0fea2f5413f5165a2ca0c7c5178dd50d5d459635985131b81457e34a88fc895f35fc1df86a7162a02ec25751598b363ba25e9c7f115ba35c456a8b2b102a37746ec886717a5455e0d6885324e131860d68c60994718e48388ca31f760d247085151a4a6163a8a2c34306fd1a2e27085a10d1544f636e8682a25716846de4b7d96fa0a827d2c5a11e5e2d8c36e8fa4908716841ee8b630b2a185c4214bf182da2fc2540c7d10f022a02892d03d094a12a48e883bb0c8d44760bf853c956316b4458800d223a0b8c4f486e7156144764f484db0d11446e34482e30dcd443e9ce894d059e25e2885c00d0dcd44262829259235143fe565858e8b27137c2c94dbd9b7a2d8a458c8b113d141d662f89769df730bc5fb4e1f87c6163a458c50909b6062e25280e3876201ea039c8b113d2136c458800d241e01cc8268deb13d212947dc83a123a2029408f81211f1e062c83a8efb159a038c70f4efb8cca43fc4e58971035a15841668efaa1ff1a4c4bb89d1059a17740d68efb256941d61e08b15266d37ae4cb8693133922c63368a7f1e421b744588eb520ea27044d78deb0b4643bc341897f12aa417463f89a0a0eb29fc79086dd11623ad434b89b521fe256c83a85a3130a1a0c82e9108a0eb3c8434b8a7f21e6265c87f895b059e1b74458897120ea272c0d6836b1986442626d89a6a1ff29fc79086dd1e3622c2877c2e714850e164da895b070a4db284dc53d1a5631ea6f5c96b20ea26f46b7882b0e0e43cc4c886dd1e3625548d886171bd61b5283ad0f30dba3d1e2cd8f469e4339b484d89dc916329fc36e90f31162274c4c290ff1e4233b616d8f6705d233b2790c8b114fe274c36e898521e6265c4e590e912e222c453f89d30dba261487f89a721e6265c4e090ef136a3c8483a50ff94fe43cc4cb86dd21a6272c874837112e143a614281c7057243a2458c8b10d2e29fc36e897f21e626444df861921a225ac5358cd11379434636e8370916329fc879869713221b744bf89bf1342434410286b3060e1c0c97489af1e86255419488b0a1fb048c18250f38dba2c9460a8343089a2d7a877c69714fe1b749748368a1d306b453581e70c2e1dd436a8a0d06522902869d0991baa182c89242db8ec60b6c84c50d18d2e25ac30c866714d649444de882f15ba2ba47a4895494ff29fc4ef8697138d4326183887483c70b340f14bf3865e413a500c2cd17e62802861d16b17513d467a8899aa1434b844b0509f92be2ba44d5509b8d2e271284bc98d15d2253a848c30d1752220c6b8879f189e4d5a845c63f0c8200d2837d06f134d42264ad92c112b11d8e2d48763210b01ec26a83d515f941e638186dd0d8941d64cb895b14c62702837c95b27922702836cae912b13ad636e8eb4a0c746dc1db440f881e4212077c74301dd2b8e05a8ae2a0b326fc24089a4a0af25ac2408966a09725442408954a083445c264503592fa121c4bf50219376121c4e3500786521ab2802c7ff1a81) (ReplayFast.packedGroup 6 0x16b498e8c5f12dd43de987930324a643dc879932aa1ef4c3c30b930314160ca430c8985057243dc52085ad12e143de9818617261e282c36e8fbb1b9e4cb429788b1065218644c282b9136a2704243893b1196241c3128451195a1f242d6931d12e243dc916532da606185c98786dd0da54cae4cb86191329494e9818617261e1b743699252a6434f8c6a05253a6064c3c30b86dd1f76373c297808308da494a98fc9711382261415d8384a63b16842d39313939218644e5530f8b424c2a62ac54318a94c2e9bd89d8a607169c91b85a125de0b742d6930313be272c4e98971001a270407388831a9a334a981c5a70b424bbc16e85ad0c3227644e4896f001a26fc07388831a9a354a977c9d70c322772975d38113ad4b9e23485d8a5c7166c2b65239801a17742a1894712260c2c1688c511e6a24a2655c6930c36228264fc5f9193d09566a5830484571964331822b04aa2872230cd1319563792202c3bf0b4e136c204840508c248e2970c6950c4e3b8a96fc3b90ae918be317829ea5af0f7496b52dd80be182402952d78b3a3c1a8d2cb7909ae4692969cb7909ae0f748d2cf8b0b3a036c262847123491b4e36986d506923a82953c1bb22c745d42cc4e7187c639c23b4ca5514810a9e34d8f21254e1a6c79089a712e2059c166830d069e270485888890e0e458c0a888830f3e280443e8481120e24ec465817f130a2dcc62c87f510a602bc0cf854b061a1da437892b1054d4a9e2ef8549254e415c68552c7940225ba5d9c39900f52c065d98b00a58308f418252bf93a61eb44cb52b18c4a4ee2957c3991db94a760dd8d90a537255405a89a09a1f343c8825297890e394c2dc8d0a972b2e5426250e5890e4392949cea1109a0bac01a50bda17a1a8a947cfab10c53a862948ea0883f121c20f84b4a507148c28f803487cf02d41f352718992131406d8dfea4cf0e8473a525d82c6048a610c5370a7210dc61052598b3e02a2586c66f161a336292ac2bf11b30c545874025804a236436b50c3816a430a925c4d507ba32fc01f924985c6416a91ecca508ca0b8c01f523b8b36136c1df840508120f6c91c4fcd833a3f32257ccc309be12ba661c4db198548e69e98b748f5b18843d652359a26124e24988908e7b138439e4c198afe0aca3d6c2cd065e071c5208c290f5a199460c522d8a8243a463049ffa45a27fa919c1a72396406290ac6670752360a6e2c509242a499a2c0cb9b15aa1602510d30b1b8a288290fc3330d85481631483310d8147c68608538a3c702bc15251cb8cce19a478051a78ee6074a8c7cf5b0abe15740d383a4a1ef17cc2f886531816021451040a3850a302c04280a30e3e29d46bc5013899e3a7a7e3c5c30b8a187c30e8fc69d5f3ec41d64e9382d6463a1f3c3e7092d39f697893c48b8312242e04b018d1a2c0239fc6bb0e7d39be00693529c872c8c7494bf385722fca5afc5411cdd2c5e35d8e7c946f1504809424f801a2c5a0b3c2cd049d05960b3816494272d7c82648e98c7217422fdc00d1d5d114e1ec84d7099509ae2ff8ab513c2390c01789c513561204337886b103609ac8f48d8284d717fc55a89e113ae390c4d58a370cde218456a88691b1a266c0179045024a176c2fd826b0cb6185c229832927ed114e2ff8ab513c2275c4348d8d0bb628dc32d86230c4a21b43838861141a41144cd8c1b1286243c469812506c60d7c4c4830911d229b2135c5ff208a04944f0899b1286243c46984530c46436c2ff826b1335114e2ff8943121e234c82281251336154c2ed89e1005e2714141871708a609ac86d44538cde21a46c686590faa218c404848108a6115456986650a9a152c27883ad0dea026c59845fb938a250c48788d31dce27949c08a130bf647c432d509fa34e01ea721ce43021928de0868a371c8741146dfc4cf240928de2ff8ab513c204341a789d7005e27144a1890f208a04942ed89ab0cde21a44358d8d103628dc6df853902a239126dfc481069e243c32c865b08ee094c29c81511c861d7251bc5ff13c219bc4308a0d10c62b744d5802f138a12048228a37030e427a51bc5ff005e271424089e11c86257c26b8989268a030c94f828b12e904362ff802f156a26e4086895f138a121c18888611736478a188c66f13c104362ff89b9156a27844eb802f138a41148e58311069e061c51b866f1372275c4a188d310c22e6c5428aa71d120f2c0618a57021928de4a1890f11a636fc4d5410d90d6206c4348b191286243c46980bb09ba28dc87b810d12ea00dc15b82fb03d6195429b4311a39617fc55a89e1005e27144dc848713ae411409285db0b62266c162867910c22e6c74488a3062213749024311938a21845cd8a8507962a9c4348d8d10c62b742438943121e26ac1888524a39717fc4c45091814a2cc2690c0d51e252ad62ed85ff005e3b4c42f921d1a422ad48259091138a4e8490c50918d224242825c9ab0d22268255acd21209626ac4c6869f110e206c9d08ab4a0973484825869f212326e44cd93a12729412e42888831ae2412c9d0909ea09734849d0904a9a430b8c42e8ee71a424244440895ea1231a7c440887d12b225544b08ad51a253486773885101ca472c34f887d15aa42444d68d211349472e86b8a35171542464418d7115d1412e2d4904b1322474c8e5504b9a62220c6b88e2b12aa))) (q (q (ReplayFast.packedGroup 6 0x16e436289768b7327644ef82a70e7a15244ce82850b7227444c58fcd0e1116e62ee902687d326b425789d9054e277c362897707d200fc2dc8405273626721f4c8b10d8a271c24383e88b731b8c4ec89ad17b2262c928882f1fda33444e844af895e26b2065c0cb018e27da257c9df054e16e43628977133a46c44e888e5095e0ba22dcc6e3198514064ef8a6f15c2119458444cb85c64332232c6c508ca124438285b888cb0a9c4ef84910e0a329c4e886c51a5a140427088df1ba23e2c23283dd01f64e9423884ca9ba326ec76e8f0707420f140434d2d9d7e1cf492589ba994f1b144bb8d6f236220a44ce8aef0e7a2ba44b04b0999362792570c9df193641d2537c49121c6124403987050b5a168491245b993b20fa60398d2c854f2c24153816721ee185c1f489bb0b723a2c4dc45b987d22c240b389bb0c2e3e6458483e9131e16e44b4816713760a9c30b80731402401c4d845b996120fa4a01898f12a601cc65343e9854e059c2dc869b15c20fa453786e719864ba49cc89ac94df0fa40b382a70b722b8493089df00e60b8c4728a6e87d32b842dc82a71626374417383e9253a25e21f4c617054e16e45708dd105ce2c4c006816700e60fa4006807326264bfc4ad4dd1854e2b8400685b91612059c03988e5179a3744a019303253937461538ae10c2e2c4c00685b902ce01cc1f4c3e91f6e4a5c4cb4ae18b722b846e883e98d360a9c0b390f70c2e176c93085df246e265c7608d7b0dc20fa43414dd18b722b8434d82a702ce43dc30b923b001a26744f48c6d0c1a374291dc5b915c2059c30b80731f6e4a5c4ef8f99132d3ede4e38f9913212b862dc816700e62b844b88977001a3edc4b550079ce64af40eb4ae1a47600342dc869b21ee4c8480385db0bbe48dc92f8ae1134d401e2dc932b0b7201cc91d800d054e185c803931ca65701cc50053218b721a6c153807318da48dc500931ca63f121c685531d937a4a5c4e55313801a060462989c11eee326a987c3c509794c0e1b48d3925ff177c94b8954a57b020c03f852f26a14a764c2894d27ce326a91dc5b9069e1a6c153816700e6277c93086e7198629be94b8a6e8b73059c2dc9075801a22c44f245b99612059c87b85b920422f3424384db227a27122dcc61721ee0a9c58485b91d1648ec0b3807313be1b1483a9264a4770a9c30b900795963b0244ecdcf17e2282a2dcc617054e01cc4ee89c5113a3b041e284b50ffe202427385b9182131b626d91b4913b277403991011312227469294030ffe31b27dbc5df252d3a2e6e78a0b02da2cb42974b8788da373a5b1c07f03ad2c265b182a782ce185c98582a725de1b743698b87161218640b3930b0c2e0a9c9778a0b065243dc36e8685001a26d474582e3263d3a2e5848619170e059c985800d06d24caa5c3c16726160a9c87b92ef0dba13843414b0982ce4c2c15392ef21ee1b7434184e112b2059c985800d137e185c15392ef14160ca436e86d313064c844d942a782ce4c2c30b82a71f322c22153c61902ce4c2c87b861700e63e649958e8b061a2ea44ad88830f3e0a9c8b382e712e226145008c4f1f9a4c4a153c0730c2e059c9858f992656003430c8e8b12b6500c1534b09a656059c985800d13a626fc5c38959161226cc795cc5313052e1ea01896f13a6187430f8903126e4cac0b3930b00e60c345d482cd110621f4444879f0f9e1c1c95e817f02f235844b78903126e231c00689bf1306313c3fa819f081e2aec2734b098c3225640b3930b001a2c244df4b63a1ee2d8a584c0731d16326c4418887111235c440d870727922e1c584898c970f0b3c5c34e8b932e329e5d482cf110e222440d8707170d2c2687b8b09056e186407286171936221c444881b0e0e0ba45c3899505da36da5c3c30d03022e1c1b24b638c2e2d8a49dc6e305d10e163f88b9b1d11059e87b8ca70d12186c1c289dd1d1624ec4b8807305ca3ca498381669d1724ec17382dd20b6329e270893b8c360e144ee80731276205c40a8d711616329c34f861b070a277416e85db1afe2452653c9e920dd24ee30d838513ba1aec71686270c5201cc49d9339016a45744c282bd17ba329c18a83130bea48c2653ce5713d2270249dc6bb1c5a186c1c289dd1196241c314893b12e200fc1698ca7246e49940d68ce9062a0c4c3904dd189b606dc89292ff1909329e91d82dc92771aec716893b1e520b745efc2e311c92c4629b85390ca237444418d8a92771aec1c2834f0dce186c4ee90f71c564ce458289b5186626121c2c61b0d7622c41c28f2912762c447168fb7130a4c1c44b8c330e0e26d47eb8acd12e12c4645882dd21ee24ec1c28f290c4e18a430d861700e6459c2c982b712e226149818f2b253a32c249dc3851e5222c492986270c52186c0399339162226d4240893b120e3edc4c293071122223c44a8ca714f22e8c404881b23d23ec406a8e8b09cd2c465ef82dc870b22c4929861b05ba1aec87b86170dc6433458882b705ca25c471683852672401c4da8ff71f163caa803ce7713090e1687b86e3130a0b7486682e5056e2c444589253160a401c1c25303859a06b4142893b1196241c1a78fb7130a4c1c449889717e63634383830901452bf67388afca4a7186c4e0522d9bc223e287bd0f70b420b7287bd303116201cc929932d21ee274c4df89b3090e) (ReplayFast.packedGroup 6 0x26ec8108ddd0cde203427588170bee177c2fa886117364a3c2a5854d1ed2236a279c9e309e6205c6214d099b2615b2621c9e31612310c05989e50bee17d43378861141a26b429c834f128e235c6848e2f127a3a640a89345131534266a880b505ae218c5fa8add1c5e342275fc38b082938be56e8b0b19b2199c9924b0993a238bc4f289e324da218c5858b089c6315b471f86129c5f0e844f289e309e6220c34f86671dae480a584c5770d3e271c8fc81bd005e15b2523c6711a3e199452341bd8b3a02a2059c0b3133a38bc4e88ebf0bb6278c3378863169e2794168830d1c62278c33788631616279418681bd16113afe71789d113c602cc3378863161627944ce8577138e4b24186914d1bae277c0ce8e8b805e06f2717c9e3016619bc4318b0b13ca2674713c5ef1a6136562ed8d7a9b0f185c0dd8e729a6b0f4476d83aa99c70f3c3f6c45909cd171623b861d1b0d02ce4f185c513a202cc4ef86e9128e244c3f69165135a1c146c1866f10c62b7496484971a6a0fe43cb830719c63aaa69ac6e90166277c3f691650e0a26b44f185c50cde218c56e84971b2a4b244ce80af1a6936568b280b7135934d63f691650e0a27444d68d83138e251c46b89130ce2218c56e8b4f10123a445dc92331999171605989df0dd2278c84c8ab3060e42ac96486730892218c7c28b4f1c6102ce374899d13c6251c46b89130b6217144e880b321a6271c53f89ad0e0a4b243398f3517ea218c43080b715ba202424a8d350612214c2a88ccd0862139a69ad0d3135a02cc38292c90ce6218c56e849507422d3c05990d30e0a271c15085f9033a27642ce85728b8b26742a185dd0b62251c48982d10ce2444c628886307422d3c2e28a7f1a6a0a8c052907d0f2e26b269ac307247234d44d645c585a219c44318b4f10c2150c4a388d71226214c2e2809d091e121415189c7135a0c1c69ac5090d65171616891130a8619c44308853071a21a46c688630e2a2d3c2ee8c51034e06bc37c800b0f0e1f642e28d351e1e0eaa2e2cfc90862171269ac5430e361c5c3c386f5071622842e2c5c50c3e0862555caab0d5d333638b86f50716139a3dcc1ad05aa06ac666822d20a238320d5c71b0e2e1ee438781ab062d236e29b847711b6139a584cee70d46279251ac12f026203c22dbc14300c1059e0b3923726ee34d42db484392ae26049d889b08b7316ec4af89891372033432585b882ab17bc6c5887d15aa220c6b886bf0d86219c313815513ea1f9c4218431074e1052421cbeb0936026c7ad447392ea277400e898888a7169c5658d9481f7114c2b740858b4e29ac4f48b091ad2021451a80fb08e625bc82b892112e111ce07d8073108611cc95f898481f732942d380fa9087329415b898d12f60cbc3d68843134928d61748ca4810b29ac2d389e91ad2059c0398b09146a169c4f48d6914d6059c0424d69a77a17fc229c8770ada3be42eb408589c227a458485a714d601cc9658891111e225444b8d710f3e32b45d18ca91012206c3838085189626bc4b489b508a638a2625cc71074214dc9cf8fa6810b21444c6897b124e269c45b88f312ce267c4d0832f05764434606828509ce1fd40e18085081d2ec64488d7116463aca51ac851007e1afc51a86bf112222545d1881b176e14e429b84b508ea0f1420183a1092a2ec2584c9e90b4e29ac3718c150d5a0c74826881123063c8c3058b1506520cfc1a0814102ce2144364803504ce224444a82e51ae232b4654881b26ae14dc23a8e27007e47241d08e2f1df638a2535ced31896267453584db13a2368c4ec8977050a2c244c54c4b94d60fa4625913913c9312e6d191fc94d7368c4e889d912ee3a2c4f28ec11d7e312c4ce8977050a27440d6898b038e29ac0f387770efa2d3440d8cf319a5312e1f48da313a23a3c62583291ad13b0615d898a9d7f25dc4e88da3008e1c144d689d90a8206b44c58853038e3c04630877503ce20bc3298cb29d17011c4e389d91ba306b4696cd2d01cd368e2d08acb1e0d34b696c88829a1f316c03d4ca78c2e38d262dc4a9094a02ec50290a697b30c746e04b09838e0aec0d68fed1e9d2b862689041202929be7f6882e926f364c2b9446b8ba6175c2358426903b185c0b38c5b0b1d1d4668786608b7727a477345b993d22712260c4e1103911ce0ee88b107d20a9c0398f490dc611cc4c885a7059a25fc5f78c2923c206ec2ca8843078a2fdc4d744739e921b8c1f482a700e6114c24084731122223c44b879f10121c1c27385f9118e24dc481898325da265415d8c29050a070c60590ad1e1e103a229c4e10b4e0fa424081dd054e01cc26082b701f61afc448888f112e35c44048edd09d6139c1d08c710b7225f207dc3dd1b464e9407d8b2d08a516e6656889b0e0e1e7c0ee87550b761d4496b8ab71256263c1428d450fea302c20744af97de47821f4c9df095e220c6a685b911621b144bb8d6f13a2169c1f445b9895e21f44ef80730b7225dc5378acd08ca274455885432042214a537c5b912ee12bc4418d71135a2ac44e393c9280625822dcc9df095e220c6548d711a9a35bc4e88465135a27942dc899d0dce38ac7a489608b73424c4c5927b24a248f44ec446599a2140484986e687d311941f4450199a2223437382e3007e1012257c50113be0fa44f280730e010fa64d684af07d2)) (q (ReplayFast.packedGroup 6 0x1a1434680591236114c49f85a30116023c29b8b61102e185c5d18e631509248e229893f09aa114c49f8059123625149248922928b1a1440f89430d1a022c48f832f05720c3485e481f88a624fc4a280591236168c8668923103e0ae448f481f80b2246c229893f128a168c86689230d0a022c047853d103e1c1c98b832f123d251634280591236114c49f808d0112022c15b82e705c6245c491891f065e0d8c3e48743195a25144958acd1e4a249a342c0591236114c49f85a30116023c4a38d6d16b6250c36e90ef0d0a245c15b83e7123e2c14495848721352d6e6b6869116b6248c045808f1a8e14fa5adc94708a624fc02c8b1312352b2617193a894631ac42268f9d0a2d24ce30c90328cbb375435b445388a6022c0478b5a88a70afc48f40599d72016440b43e78112022c493848107cd093e36e9164843b18843a840598ef2247c03180650086019c0208045043a237404680890576016210ec24f127e0874153865d1246010c033804500ca0104031923103ba46c422989328cbb197449f824f9dbe010c033804500ca0104031821d246228c42ce824e8cbb3b7c0218067008a01940208063043a48c46158917054e28c42cd865d1b7a24aa32ec08d0cba1b8437189471286177c72e465d811a0224045808f1592197448f884b019a03ba564c5db0bba177c49989430b36202a518c06700ca018c0228041008648ac7f38b691add183e4f4892e849f02340478a310ce20674434856f1b1a183a10ec21d12860234033806500c60114020808f0086093c91585ef0cc6093c42587791dbe3f9a127cac9049e08744a18ec1011a023c6ae856f0c2e176c017892f0cbe21246b4cb0b0aed35761278ec10ade00bc66285d895933b040ee93c7190a093c76085cb0add093e0ee81b703ba21dc1278ec11db9093e2b5824f0ba6175c31d8292946319c45648f40843b0774760821d126617fc9de8d6910ee093a10ecec11d2624fc76d8923059a3b04749893f1db6248c2a981dd011a023c10e8b190ef21f2c42593bf0cc63fac18385db0c2e38d435b858f0ba228c46ae4edba19a44e445882b705ca249c4978ff7122d3a4e2a981dd1db63a4a760cec11dbf0aec48f4edb8592247a760c59d03ba08743be881b1d713a4e338886916320872745c3e30b32131474984c89cdf4abc7834e05a25e0a1a535c9c5150a26e251fc53103791b16298925713c514c65358a3f0a62168c82d868305c61b1437345318a62381442f89d09c0b29ac36289d90a8238144f285ef094240847738d0a9c0b14c45668a6a8a63381451f8a6b0a621a22702c5ad14d528fe26d84d509c228fa5f8c541136127de48588cf13ed155e11991810aad1fe65968bf085230e041488013010601fc3fc420185c608026f7d38712c60af44a54d938d1212a415b8e048aaf155c8004c43871a3cf2218c38f09ce3e9c218879908b22c261d68edb07a1236e52c869e908f19bc4318add1ec2360c99290668f134ca403d450185c613ce26d8a2a894300345588a6a87d301ec165c3b1017a12aa127ca1500f505f6006817702fa0b2c12789e482fb0034054817d14d50b2e0068177094213cc02383e9059640f2279c00d0d3606f2250c00d0d3629ac0de424f9462364c71f4177801a13cc0bb85090a0206f20bbc00d09e625842508a310a1e2c54458824f02ed128600684a089e700342798a6b037a143c6c98b151af513ce00684f30a12164c0de44f3801a167c42384a193d206f2165c1b31d1505f62d480a882ef05dc05a89ac82ef278c4c582cb0ce62184506886315ba03940de89ad0d36315c24b89bb0e0a00cc71080c3201e037415989fb010201fc0dd864d0b3105ce8cb80c71cf903c61dd91ce8077278c3378863169a06f4059855f0aba05dc46d847508ee0e840ce89e30cde21ac5a3886315ba251c46b8913035a069c4bb817309220e9c9e08797092e3d8437889bb0e0a1c3401d80f112c200f427940f182fa03c20b9c977024a0e84337886b103621a452989ad161213940b984cf1f8212ac6ea8511051e02f43c4803d078a12820b9c0490cde21ac40d8861173621a44a3891313762a147d885391a6a0eac0b98b891dc92c264e3933309ba465c4b048db93c608ae84a866e82ef278c3378863169a1574435881b23d2278c3378863169a15742af819d10d2363456e81bd01660d3c4a388d7122606b40d381af12ee08ac5fe87170e1e00ec0bb89ad0f2e3bcc24b40f185ae03c2279c4d7080210241ee80a882ef235c4a387170faa0e843378861173621a4529849107560e2427980a502ee25843c484dd051e3754252478985c200f45ae820b0b4a06ec5b589d882ef19bc4358b4710c22e6c43482d702ed13ce83e89c7150a26ec26784aa82ef235c48980ed01e2030c0bb8fad1f622e244dd8ac113b106f64f189e5037a17bc9378863161613cc4d68def0cca3622279c1bd24de21ac40d88611736218c4f285ef161621545a689e309e61e244dd4855862a1a923c4c5ef0f1206bc42a855d23d212444a388d70e2e1f5499148558cca1f7a279cb0b169a278c27989e50bde15dc4e387df0cca15741d08e6e89e727942f7920f1a5106f64f189d11612176c279885b12ee06f459f8ede837b176c5ba81bd1afe27641df857510b6236c2678fc11212215428d48db9dce271c4f289e311ae) (q (ReplayFast.packedGroup 6 0xd321e3c041004e0f1a084c0410211286602080271431287e0208cf08b8301042e045218082148250ec04128290e8e013804107450fe6020802707f11c4e01380410e2514960138524941301048ed49f580822b1a4a3c027186d251602092b29287010473e493f804e3ac2497c041143924ae0138ea8925301047064927804e2d42492c041004e5042491c027008236aa48fc0270082436a3cbc041004e1e5a227c041004e113a318c0410c61247601391029237009c0208ea2922f009c02091b29227009c0208d62921f01040138c46921701040138db086a3009c1a84907804e2aea481c027008224a2438c041004e21c247fc027208523ee0208027204523de020892491e7009c0208c0891df009c7ab48eb804e3bca473c0271eb5238e0138f16913b009c0208f368ebb009c3ae489b804e01047aa4899804e3eb237cc0270df1002e013800a8def009c37b46f1804e1bc237ac0270de91bbe01386ee90ff009c02089f490df009c0208d608e3f0104013871e8dfb009c02086fc8e33009c020871880e3009c02080708df7010437d471b80821c6a026c04100991c5e02087169087010450f483380822ff240fc0271d65201e020891c8ddb009c3764803804e010472245ed8082009c2f647bd8082295a3d7c04114a11a2e2a086951d3a344a342c4d50d0d00ee4ec89d10a8200ea307c60f24ee075a307c5d908d22d8c29945718b4a20ca28ac3671a39107e92e84c887cf070c0e7896e84c7098c5974385804e219c6ee8c3886df318c4e041558d1a35aa077c48117e900b63468cea8057010401384810d1a17bc729869f10fa2b543e78c6302aa13aa013c02b10c22834475802707ce242a015c027083e242a014c5a507ba135c9384027805200b428a88f700562e6c01390cb11e5009e013890311ca0adc077802b86de23bc3f88027120600ac00686e111f6330c47993c911c601a6172868a8057145447b836f11de009c48185a1005a00ac4798fa7100e36cc0348385219901a602088f30fe2145447b847f264a244c1b7881310fa01a444c802d121e16ec638919b15d214dc3518539086a462a015c51511ee009c48185a1005600b43f588e30f7a23aa1b7c51511ee00ac01488eb05720acc3d7878f06dd1456013912b12050b0e2d08c2b249506e62cd807b0ec639ba013c1b911ee14540138541243a23fa013d2f1106e1dfc2b882c325e220dc6d98515004e06e447b83851bf915c641b8db30a2a009c475889b056e0aec68688e68a2b242c47582bf005623ac014887e87cf0afc014802b0565009e013890b07ce145407788608a2b009c339890a804f00ac01388ff0a2a244c80b8de5121e20dc3718db311de1bcc4754515804e23fc015802d001a1b7447d890f01ce220c6548b6a804f00ac013851511ce15c4489800d0dba1b8447d890f11de1a441668b1b175115c6015802d0ae2243c34686211a3115c628a88e70056009c01686e311de1884166858914ce322228ac1b90ec623da1c2c2b7113508762b881b31ba906e61c288fb090e15e40158029005a06e4485821d121e12f43ff88031012294c5b585870b1223fc2a48617120e2ad43488453a33a174210ec1b912160e1447d8487005600a40168453043a241c2a48da488a70e1447d8487005200b436e89131f5e344a10ec38511f6121c10e802b005200b440888ff0a8236920dcc3850371107e33983e7857e23aa1c2c00d12260dbc4018ba314a62244015802d0c422ce42c5436f805200b425d421d86de08742d3890a86df0874485802b005a23fc5b588370efe16b4161c8ff004e239c5ea88ea843b15e433680a9037323ec2438a091fc903be506889a811f01045cd8f1301a62b548dd88671fe5023625a8abd0ffd022e33286910b0626fa044c21f00f6047420d806080cf3d84069838480cb039c4214063a052085202cc86f0372174a022c04505ce237a022c5a30c7201642c891c70376163c1e28063008a26e43de8988808b018c2d186390b1e0f142c881bb238e003402289af0f7a25fa022c0630b4618e4589858f078a16440dd91c700b200340228065206a25e40c08539102a2c2c40484e7081615dc2ed88e880cb018c2d18639162616448e381bb0b1e0f1403287bd131d019603185a30c722c4c2c783c50b2206ec8e38059001a01146298d47176d018e2d186391626163c1e285910376471c02c800d008a253c4a98955083e257a022c04512aa1a444af404580c61a440228991058625fa031c9b91336262406682c31cb101662c78b87113901163338691135e24444bf8e4f0969010e4e2899b1312257c62989b88083022402c808d128635b403180650086019c020804511ba3ae44098ad522a5016602c80ef1256022c047848707cd016648b8453127e0164a01891a811b114c49f808d116224ba046c36f08a624fc02c891b011a43444a3408d80c6019402180670082011404488dd011a023c10e43e7a136247a1b7c453127e249c077892b00b2246c047836f016a245c1738537102e2e8c7d4851486df114c49f8089008e03bc4288927011e0dbc29b40ef8112114c49f8059123603bc15b82e7122e2b3402383e7125d03be229893f00b2386448d4089923e248c49580591236114c49f80890116183c2c989171d72033415e80ef102d183e229893f0c1e248c495881f1286) (ReplayFast.packedGroup 6 0x27141a7885f1342486439ed3a11da51b6644c8536895f12bc4bf41b98372271435d8ee7069e2fbc81d8ba883731b643b1896b03721cf44df41b983721b6636c89bf0b36284c30b82a71be617fc40e4a138db226fc4d78ed31426164c428834f12fe2fbc15c8d97174a22441e28cad167624e2509c9550f5b30cc4bf46d98db225ac39ec7ad12fd1b664bf89af18664e844aa45978c82165a368ccd11e923c8c4aa89af12fe41744d0460b938643cc60a904d0a621134509832912fe182c03989c1211e224465689c30e7a255415e8e25135e1c0c79791e08c17413460a844d14260cfc1a0803512fe0ca42ed8be3227226f4102896b1932075c4df863b23290d6e34d8f210d223b9c1ad830512fe01ec11082bf006a291c933915486b71a4418386a511062cfc3388291857e25fa11ec39f00f50766041807f0a5d062636f86b10d66062488f823d136e076436c8b150c16144c0a089a9130e0d6c36891b705220b8492d435b86b614bc23691c48db31b7c0c481d9223e08f46b686b30d62113430882431e1a325466741d996ca076211ecb671fb607669b786d6831335b436f86b30d620d0c0c44165847a05920c4c6df236e00344e189db0d2e11340c489cd162a144c4d4848113aa15244c3801d1ad506264ed89d50c3215242ed85531bc2184412181d9130e1b640c482e1272225ca36cd34f1e1a1b620b2c00d13e205940914d6d8dbe1acc3588dc106863e742e586d49ad72f6c4b982e112b9358e36f834320e1358617b90ab222a01ea6aec8090ffd34be57a91f290bb0b8c42e4d19955221ba66ac04d0fb127ee4fd841499431f9441948418c2e188450585308bfb1c6c42085fc8ed31da49284c8b8bba264a641c21f1ba92fee5488532941f3d0c36e8a0f17f63eea63ec4cf098908762d58513043921362d58fc31b7e087658a821c8a5314a44264c65838e3df2610c05f19a92b5e35392cd1409092e35b824b1ba92b0e04181d72679297e4de8c65130129661c3807a941f14bc52f803493f71f9c43f47a7932630846298531001a26f233fc9591e5626fa2f6c59f25b916de36f8ac30d62144457a4459877e216c2b3441981760522068c71f01a21bba1ddc3bb1f810c662a486930c421afc448888f19521c542c184591cd5041e1538d1881ff06a418990ec8153235c463862b119500ce18c812101521a6c28488b1006613fa054c31901fe01ec054812100fe003408384190bda223c585920f248e0ec42db45ed801a14c490792ca8b6f14c44ee8c4923ba266c4c489cf211e0ae426f889109561e7c05282a51c064a3220cd28313f64052083c107063301ec50784251f2240f410f883104922a42083c00d015203fc0a58106846f29649234107820e483c18c8915046d0c668ee899b13ca1b0c56b8bce846f041c927920f15e608dc921899c846f493c907873f18fa19cc70d8863061a2c2c45985ec820f278c4f08d2f21aa44cc95140ff8152048400683411aba041c27f87a70a12141c18c89f1046e03fc0c2910908320df426d86e48a17276c15f8984883305c415b84db241e10647bb92468833320c4f040ff8682048408384ff0a0e27c43d382371aba003428480810a0a322c18c816f19420dec07f867f221103fe07f80f50955041e6ae834100f604840b0850b1f22474420c84ad094a16dc88389f100b608dc05e810706f5142e006807b02c20d040908509207a142c283831913e208dc650837b1ac219fe33f86e49ac305841bd8d6105ca0b2a6b0c00d0dc935761a0807b024210947c88eeb207a347610f89f09a33186c4ed40a980f602a4017810f942a412438840a9877234640548121021e16dc3d3410f9c7e496408745b780fe40f41118f91095a2a4420c85b69a33048403f8d19207a1e9c7c88ed7095a01e420c842500c2088c0a18a909a333b5c68c410f821e15d412492c09a33169c71f40a9824205b43d38ed71c7e02a40b681210f4e3b5c1f84d0d8c4a503a678c7e30fba4c6c0d3804d022e1bc2675cfbd1bad333640f86c299133a144b982bb130d311e71e88f716d930e64308a0d05920bec47f8c2310dd30de40d8c4a984330cc4c9438580ce121c7ae93d1070a2af4394854d0a82207c37a8dd910ce21ba1c2c4871f3634943aa83370ffe20544478d4107092e1e2989275112232b45d188511ae2307c25b80c30eaa14c48738ed316d215045c34c1f8a6226bc4d9899f131e4f241978a6d0f5a254c06190e712d130261cb8bfd8dee1d3a520ca410dd92f8e5f185a91e29208e41189a497e32fc44d9402b805627225eaca0d14812f4e377883297631c7c4194b8790a2231c4df89a5132a25bc34a8a1896d327244c987ad12d927de4b7901712d9023e89f9190804f009c0474041808227da2abc0410aad211e0138041108d05ce020817296c7010474c4b5b804e010466647b98082009c3dc41ab808206aa5a8c0271761032e013804101952ce6013804118412cbe013804125612c6e02080271f8d103e0208027081d2b1e0208027231d028e020802701450ce6013804106712886020802714412af60138bd29577010460f4a75808229d2533c02700823a6a1d2c041004e0e92002c04100091c86013872094af010476442fb804e010417d445b804e010422d40918082024231bc041004e18da528c0270082419a1a6c0270082))))) (q (q (q (ReplayFast.packedGroup 6 0x41671e8294810f161c26586e100ea500c432807313ba1014082808690cb003431c85910b1e0f6c1eb87cba1022a3a082c4cb0dc20414202458789961b844af899b0b0e298c081c3dd202a46e408186cb252200fa2c3c00d09961b8402144cb99863cbc4d589b91e36384a253c0750d06135426d84e1094e26e203ac5a10b4e16b44eb89cf12ea26242c389dd24a201d441742c1858220d441b878f0efe1c1c4398c0b0995161e2d688650b42169c13fc9751312266c160828513ae071c4e7854111a64a343848dc304fe188c3bb8775163247fc5a68b4f151628343e58cd3189e0a942c382b3181617c418583890132250a432c5ad12ea16844eb8989038e003405886e1224626e44328dbb17220b947b2895e90cb262426d84e1094f382c4d54405854e21921f8cffb06fd0e5631c8f98810f003405889ab090225d446990931312266c7d289b922223b741d091c92716021c3f887fb072a15445cd87cf15ee139c20687f5074504166bf83bf111a101426d83f1007e041491384a694c700340588a6313550f861f091c4944727844ed89d50a9218645114bf983b21b6a55acab50add2fce05780b717a52fa637c91a680230d1c0084bd785f619d2068c66f10d6206c4348a5b171247a41d580d10fa12d9e12d815706712c461e091ce947b3adc9f084d315ae28f46ea85110a121aac235c21f106211ac74b842117f6131251eceb715ae4f8489c91ee94570f7c70349ff8176209a495cdb707ba148c6ff48f9a7c244e42ff93bd0ada0f041dc8af51b8a11ac7c482391ba923864e8911313bd210616a8c44904f0b8447047fd8a821f162f78d0a8c1726e44d887fd01ce2f5a0adc15b02c60442257c1a7012e0e9600587d8852b1a5c30c8e6b25fa196c540809683733a0451e852f02c204420dbcb2f205d02c60dc89bd016225ac14a8991036e2704166c2a7236106de05181b7138a1b748b281b7138a028c36e83a511f2049435885db134202c44b5829513220a140dc89bd117e06b416684af061225fc3058d4d0ef21e7c7ef91690355182e0db89c501461b741d288f9052a26440dc89bd016225ac14286b10bb606b416684af12fe0c2409288bf0f92212c6058c771af222643128ca3137d0e96058896b052a264414280a3036e271436e81b9137a0c1c1d285db035a0b34257c83b0f92212c67043a5837226f405181b7138a1b747668a6511d226fc2a08307052a2644058896b035a25fc16682850e12413c1948840852b028c0db83a483c748b435841b7836e028c0f180b112d606e44de8f990c7226fc479897e83c7078c4c881b9137a17bc8df41e3932206e44de80b1205a25aa0dbc9c100e606e44de85ef016225ac5f48d6e814714c4058896b037226f40f189a1052a01cc77391391322028c4df92db12fd028e0399165227202c40dc80a31baa1a9c35581b6852b14c40dc89bd052a271480b89bf0162368a22ec62710fd0a56305897f016214c44b58991058212bc0dc89bd065e45f44e0828503c6268422e8dd50c0e1f141af8307036f087c86f8295036e092a3e2c32f0f8a2b5465386c088bb02c4298896b13220b04197845d164e1f1222ec991016225ac29881b9137a45f44e0828503c626847eb835f12aa0c1c26f92cd26b1028e0dc80b112fe25ac4de88bf0cca182c4c88bef035a0aec1428bf3060e0c2435b85db0abe20844158b4d15aa2834383884916b2418405141e38a62078c0dc80b10d3625fc4de896b117e117433286670c1626440d682bb1dee0a140d68bf306160c2415d8827075206ac3bb877515ba28347b0907b14a1117629881e30c162fbc22e897f016225ac15d81b9137a06b48e58f5288bb25fc058896b0a62078c0dc89bd0c16264445f8a1883c714c44bf81b9137a1244058896b138a16ec0f189af10a217bc8cd89ff18c233fc82e845d157a390a0f1c531138a25fc058896b1256078c4c8492b8a6227140dc89bd202e0b0c4df4923861622623d6cd71174630da368c6212222248c49544cb8e1e21ba1d2d0f3138902c626589a106e2132c4d080b1138a2b3436e86e3135e14c44c887ad12aa0b9c51540b189962684058899105c628aa058c4cb134202c44df85a30da2222438388871036220c3cf859312aa22fc18682cf03022f2c1b2827d050625fc1968b971132301a058c1b9137a17bc26589a10cda22fc80b85310dc226441868d31110622144448d4d0f3e32a46c68707263643c46608d0d034e31fc515875b056e25544bf918d20162f2c05883a5065a2d7c43f4ac9887e1742515c66d18fe28aa40ec4d1224e242428d44cb8996500c4aa460b8cda1b8c30544cb8b5a20744e284cb103a271405a81b9137a26441678ac90fe21fec56e8a0d0e8e2bdc383881521b22c444d7897f059e02d48708e2506aa1bfa588c991059e22fc83c915d030225fc5f78bbd0a7e015c44c4ac993220b3c40e89c5016a06e44de81dd117e2fe424b89af0cce41e4493818117de1f2440b88910a7e366c360481d8b5a02d440e8bf9092e26bc3338e19056e0b8c5ee830d132120766b888830da306e44de85ef1b1634c42988ac9132106e62a986d10372264437086e30a623b9c4e2881d13423b4c17190931c3225544d78bf916a21afc56e8a47902a2c42509c3351fd1207636881b913221b8c370846483731b440dc85310dba) (ReplayFast.packedGroup 6 0x138401f802b001a02c4348885d0b52443c2318ba9061a2df416984b289c3254c01f802b001a02c43488075801a02c4240894d12b2229c4a58def00d23b4c4ab4069a7a2150446281ad1a4a1d4c335885327160f343bb87ff105e291457b87f10752228c8f1932510e100fe01f85a1005601d448a855500d2138400680b10d22120434f8883110e35c45d1881b092a14dc1d084751f2e0f1425a93c912a500fe270802b0b3601a42aa803f001a02c42dd8add102a14dc23a8a0700f516ee3488553090212549e483a112a635ec8b685db0ffe20542538d108aab01a4270802b001a02c434884810aaa154c42e846321862ea44a98883110e35c45d1881b094e1d522aac02b008a01a424884e1001a02c434884810aaa118c8f69247110635c43cf8497092a4d5c3cb8c588aab2c4c01544e180561384176cf2f09aa0f7426286cb05d91386034803f0b4213541ee8cbe80d300ac03484e100523e92270d40309c101a6370806889c300ac2d084e10aaa190c32280351e0e16e61eb80788aab2fe464244e180563c6c36685a1280609c42c844b38d22120424888831ae22a349d1906e829b1a4424090b119f6220c43e88871ae21f3c40d8497092a139c27591e9071605341d687d10e92037a253cfa71646284429b44618d220c3492287fd13290f6e4c98d2d13290e1634893df0aed0b4e0ce8ab4855b0e2c0b3c04d1769037e04d8d58810f0a9c67e924680cb037c0b7402b810e019401540a3975225e2046d05f216100ae2988491008e02c434d85bb0cda3b4c6f1808d01ca27dc15d802b202e18840e38c6519fe230c68086bf185217dc2fa8315112a0cd419b8b63113233da015c8c70055023634d8481214237bc05a8ae91eda0dac72b8bdd0fe22b74119831515aa205404640658d360ab405185a1010e14c434d84910b76059c4f48f0707b60f5c03286bf0c2e1f2c2c840658922028c4f480b10b42223c0328b0b09c2039c23089b081473b4c043c0a305a614c424889e90162021c2d6869b0b76500c03286bf0c2e43fa0b3c69b02cd028e1698531092227a40588481010e16b434d85bb01460d3c6f191eb1cee0e1455e916f1392138407d8555102a312a051c2d32806028a169c531092227a4058808705a6129c4488d712792500c8b744a785a614c42d6869b24f20b8c65e445b97b6253a169c69b05590196448888f17462c2c03240a38d3612442dd80a30a61021e9d0869b092216ec29880870dce3c8c051c4631752367c55f4087a74216b4298869b092216ec04384d5069e154c051894d12fa2d448b68a471b71028e2a980a3016a02dc4a98b5122da36e46ec8867102a189c3ae85388147028c4a9847f157a315a051d05d057a279c45d8bdd102e22446ee8313011b219c3904075808a2192027c7f10f363b52021c0751356013c4e7804313ca023415689d7008e2e2c24980a2855b0b0c3738f2e811b01d44f4804313ca26e403a92990b7626ac02789cf014602342d6923513ae262407d8a6b27620f144af8c2709c2118435f40fb8ffe2e8c56e889108b6125a046c0431372013c4e78975055a257c046898905a6033407d408d80ea26ac156895f016a25d402789cf13724a64169808d078a1684783446191221eb444a42ad855a129c021804f13ca028c4e78c2b08c2275a156c0750086028c4f289b90b7626ac02789cf037648d44c489d70b4216542c883c50c2e2fdc156864a894f266c2598891195a16e4253899b0086279403a92990b7626ac02789cf11a625d450c89888b73010c4f2861725d616842c881bb0de62622259c99b0086279403a85bb218d129e03a804313ca500c2dc42c7a43e219c43f41a58c52070c61440fb93ae4bac0d2407581f601d426884a71ce22b8203ac2c712ea140407d8074858f010c4dc84a713ca19b42598617020e0b1c019807b084a24142ec822113f10b1e02189e5137212cc3138629131226e402180a3090e3b9c0ee80fb12be279402789cf11a60b1c0668d4114f21ffc19b8b4f10fe4a3469282a510e7029c47344b381f6257c02189e51312033425980a31dce192a259c0fb12be262406682c7009e273c0ee849111a621cc44888931a9a32b45d18d8d097612dc78584b30cd2122c24481bf0dde1f4494683ab0ac121ce4c4804f139e077407d895f008627942538c630d7e27743328667006631ec03d87ff251a2d342b0855f0742176c86f89f8894f010c26d84a706e216b488d44a78086013c26d89cf13ae4bac4ba898908e715045378cb281f7500c4ba84df009e273c02189e5131203ec4eb827f838e29bc6f242018eba14f207dc5a101f5043604d84ea81f7137c34187eb00861b9a027c043009e3c8c26a80870dcd013e07d898913723b4c9d0895f019a013c3ff8add21ad03ee636804301f6500c8498c4081f726244dc895f00ea021c26d8872810f080476940759892010e00680b104fe262453189b9090e010c9d0885d12be34e44cd4043801a021c13f8a63131201d425386e100862db4239810d01f52db62708e9e94c7487413f4473801a02c44d58481010e275c039847284ff262413f895f14c6135426d88731371298e13f8075001a1a0c3709085008509fe043807509c2500c34186e104fd21ce82e89aa8b0f20bc4248b6d1c7a2d7c265c6f11f4510162a08d250ea6407c4178849107e)) (q (ReplayFast.packedGroup 6 0xa1436e898b1a0600e426f88df1306188481385db03da34fc56280b083db15043108891112635343bc8ca91b1a15840f68b6f0cc20e8401b8e0e835700e4756828912f2258c7a4898103560b348b28988859b055450041ab859a261201cc03903562eaa249d0f3131506ae0d5898112f600ac4c486dd13161a0c4c1804712fe124c69f46838072237a0d5c881007325ec015898903561b7401c8f49130100e64bd802b13120b9c4b181ad03561b744f4897f09020b944bc8285056e03944578f1b1306150434186d10ac24b54414882b169a25f4577877f10921b4c24d81ed0c2e02dc01c865b1e161c342f988428da306b414283a707521b443bb87c703da00e4385870f0dde478c05787a10f46291498d87171a8a05fc18587248da30ea41d38b4d1d964c6c5f946838a8206b40e08dc30eee2d345a7846b9116157a0d5c97b13d225fc01582e512f226241738963056e0394457898b0d2a02144c081ad08d6478c341830906161b441d4883303561d243bb877d1012206c801908d02311b464bd802b13120b9c4f4808513021d1c2a38963035a1b442b04747856e262c173896312f600ac4c482e513d202144c081ad08d622bc4bc868306120c2c15291e314a21b447ef85610a8a2fca368c97f12f620844148ad515de34fc638912b12f91a0e4bd802b131202147d9446b93d20b9c4b182e5056e1e6c56a874688c30b9c4b182e512f211844c4815514023ba44c0446191621eb433682e512f20b9c4b184df0d0644f44c589810f961f1423086170c42420c4c1446189be1a0c33682e512f20b9c4b1913d131626043e587c512fe06b415b846b060e118442c446b89be44f44c5866d05ca25e4173896313021f2c36886b70a22375426f913d08d51b4626f913d131625fc172897905ce258c14286d10ea211d41ffc3ff00f51f2e4c2810723611f1626f8ad68f5b0b9c76946d18d061a2489e86e305ce25e436888b101611b464be898312c6262c4578d3f11223b4c4c081ad0da224923a3c97f0d7634fc3d08b190b4225e44bf86bb1a7e1a546e181bb18e6164239ec00d12fe26040738887103625e465d894c87db27844c483ed12bd1cd64d484810bf1059e4b5800d12ed0006003800102cd1c0e54c8906811715e4597887f0cb2115404546f790da1c1c4308a0d065a09a41b045a786be05441b24015802a00640f643e781ca13044e48995118e269401589d70dba4ba44b78983050a0ae40d685a70f92205c4258c0b26b61bdc63b85db0be62ce435883e70656432237bc6bb054e16c431b8c2316963cfa2ddc6411d41169e4b789c9035a26544638d4d0ef21e7c7ef8c4f0fea3c3c0d544c1932a003426089a520b200ac4eb8b8d1ece2562260c995098225648bc89d7030214e400689bf0d22351a2abc9d714ba15da2aac40d09cd1366435881b10c22b548f843db932a13644ce800d01621a442aa899307b6039c2a085ef17d606bc0d381ad11060e844b2879f174602c4348869b0056263445984f3280625e415b894f172e3504685898f120e207421687168aab00ac42f898c89b31a6c015898d0d7611947a84461907622421c2c0b512b50b4e37a87e8855b02641584259835a45a20a6c2a72552491a051c6f70e6900fe20a84e680570ab40a6802b007e1b84791403f84b20ab40a6802b001a02c434884810922169c65282b70e7a0ba40ee80a3007e220c5d48cd90d3e22cc4a78bdb06d617d42ab403f807e00ac00680b10d2212042488d710f3e1d549e4909718b215240ce8ab512b5028e0518b7126ad0966156814d007e0b4c4ca8e2b12b2136412c8ed285a7053401f802b001a02c4240869b2022448c8368d7111062d5a156c02b001a02c401f82d30dc20e1434884810aaa260c463899501ce118450082b916e638ac156888716fa25bc05289590a8e151440d81af1b5a2fcc0b88f1c8aab00ac00680b1007e0b4c370855507090ab6015800d055a02c21c2c69109022724461898113260e1415c8b73110621f444480af195a1d543e787070a96153437a874d09d6037c134832d1665165e43f80d920190b4e169870302990b4e169814d005600340588691090215544c0896d003a272c60785970da51556015800d016212042a086910f890b4e0a6803f0056003405886910902272407385ef1106342c6b891fb20da448c97492c713290ab634884810f89053601f802b001a02c434884810d360b4c07282ad0aaa1a44240814d110621f44438d7117461f3c40d872909ce1d542d4cfa71ec21e64253414d8d222ea407388c3029915563058bf120bd01a615d8068855b1cf4169414d8d2212040a68add16162024717849517c202b415684e6829b1a4424087ff102a053424b8d710967220c6ee8be1166d053640a87ff016e2cdc189814c85a70b4c248803f005600340588691090202d49e487f10ff635c45458b9b0f9e1d1c57b8883258a139c2758ba9081647dc37084b31bde498c7cc8d5b0c2e32540a585a927622e845308f6912c60f2c4038555232226022d4c97d0dfe0c1c7868263152115565d083c51bea01e2259c02b001a02c416993c90fe22e6c24886911ae2220c5d491f710ba12cc270ca5f136112ce015800d01620b4c9e487f117361a44240803f1d764b12169c03f0056003405886910902256416989570a821d5444180e685a7) (ReplayFast.packedGroup 6 0x19c44318b0b01162684717886b103621a452988bf0d3e02b45f0883319e6053c4758e3d12fd053e56e8d25092e15342a58bf28117094404580b113861c2c338886b103633cc05889c30e16236a045c0b113861c2c3388863161621ac40d856904a2195c312886914a6363435283130d3a053c4de8f95117e210c045915d0cfa13744aa414f8e1602c44e1867110c62d340a746a58162270c385867110c62c2c35280b113861c2c3388863169e176c2f7873c8caf02c438589c310aa0c54328881884a315a40ee80b113861c2c338886b1036218450688691b1a218c5a78b0b069e201c129881d04a2215418a8657103320648e6481d862637a2129c4791f69094638588bf125e094412982af12fd201e32d85db0bde216c4de456992d625fc05889c30e1619c44308a0d10d2294c4318b4f069e22fc0e388f301fe0abc15989bd02ae200c71e80230cca152c92a89170bb617d438b86f500f602641dc8568829f053c66045eb8bd6236a3fec471255614ca3e5c9bd1382245473247c58c2e458a0bac175019203aa3e0c1571e251eb624186f48f4702c44e18ec71991046e1868db502351e86238827502da00d23bec48b1a491d4602e83c122c11d1e38586e68e7b05544de40898442087c04480351d2a01ea392cca108250cfe19f8d1a8e3b17d45d8470d92fe2444159470b81620a444e147058abe0a5c35046e7816219cc4e146d181a623da34cc32d10fd1a26375907086b72d54157429d96aa074a0a7c30d0a8202c44e1814f052231420a7d017138e26441a180b1138615046c4891906260c5445f8297053a19c4431886910d621b46c68a531712206c5af8683029e198c21a87170faa29641d5414f969a246414386550f221e4c38f8ac71a52052c333835b022a1c740a7853a8d07196c7e4892e8cfb16ac74f46799da21bb42c28583031e23dc3788c0d217510de330865b046610dc42144f38a9a1bd225cc86117363d7c6e59032878726f400689d085bf035416f41779c6e1a62027c1f30b3a26b42798177179a013a0bbc1770b3a3e2c1ee859504e64a0c1e1404f931625844dd80cd016a14c44f18fbd009e28345cd84b889e707cc4b0853113c63ef438284f289730acc55184b889e707cc4d68531193a278a249c02b008507ce03d859d077e124c2b983d709e607cc49c45618ac234ea0ffc37f03fe0e022d6c88310fa32b456a86c3271915869b1842a89e70efc2ce8b75140e34ec22f93d289271674774446190d6206c26c8f33067107ee1108034808f00e44c3804709ba133c4a680e910c23542074c00d206a25344bf89850d2e00e44c380e91312297438040e9929a00e44c380e90dbe32344bc41ab80e21f02074c00d12fe261434b8853130a150c2a4898113060efc6bf859d1c7e3f6458a8e6718cd031e36f90d2808f13740748963099e003481a897d129a25fc0d5886110d62e6c40d8e89018e011c9f08cbb12f1011e4be886117362a144318b0b1312011c2bb89810bb6216a0d5c0391aa2261a0aaced7149d03a6006897f02aa260401c898703ba22bc26e83bf099e253473c897d0cf2218c434886110d62c2c58c8b9b103643947448a85232e031c0d58d7f0aea260c0ce8aa70796201c0f381e904f60a0407481ed913214f20d5c5db0bfe15dc4c441558072261c0aa93e112f21374646894c82ab00e44c3898902aa1f7a023c863101222bc4c4815509ce1e649474039807226240f68461131600344bf81fb130626040d58dd112c500e6230898b0dba011c26d8687035600e487982e888c307ec4c181ab12c607b44c0846113121aec249897f1a7e2244654930d112e1c1c44a881b008e00e44a688af09e63754112856112f23f5c43c8c070666248a2b0c1fb08c2262435d849312fe34fc4488d4d03da260402381ab12c644e46b7898489e711844c4904d03f611844c486bb092625fc69f88970e0e224c6c689830c4206ac4b18039129a25e463b88b510f1124e23088b1131111860f681fb2502260a023c1ab1da62604023846112f1011e0fd8983130225ec0158989008e25fc91a849288c306ac01c8b4103f6258c4bd894d008e25fc2409357035a2b8a166c26306090a26472893b198507ee0d58da283db3b4c0d5c1ab0b460b3427984db03da15c40408acb088607ec2ca41ed8512262416683710dba262c0d58039129a07b44be8825116225fc34a903509b646d44c08579115e261415392cb0c96224444780c71746407438a8a850f9a2282166c97b03560a244c4882512f207b44be8039182d0a26144802b12f61a6c01c84f306e20b8c39e86e6851300ac4bd81ab0b463c420f6c1ab159a25ec015898903da20944bc41ed959a25ec3b1898103ba00e44a688af124e4c220d5c1ab0a0200e44a68979030207b44c481551a9107b60d58acd03da22c481a41ed83da14040d541ed807225340d58acd12fa260c4578979221e060429c881710261e7c5d18ad5096e12d41b884db079a0f2c36e898b1a7e4ecc05891f501963ee44c080a51a6506ae01c894d12f6011c4bf848103562e344bc41ab92f600ac4c482e30b5a433201cc1ed12f230ac01c81ed12f206ac19382890cfa137c575888d1bc507b60d582890cfa00e427981ab051219f401c888d12c60a244c081ed059a2622144c03909be118434441ed835619f44b18981035a))) (q (q (ReplayFast.packedGroup 6 0x2cfc0a588bf138239b42ef85eb1bba245c421861f0c3a21fa1a0c011138a02c44e1870b0ce6218c58581ef004a26fc0f8859f05aa02c44e1870b03b2271c295867310c228344d7816102da01fc31c91c5237a0f140dd85190e1a26841708a2d1be615cc883913a85ab1aec29680111d8e07c401289bf0e8e218456a86bf0523185c7c541f180222714058874710c621ac40d886117362c2c5a689bd03b21c2c4e188bf12fe07c44e3852b135e42a42f788550fbe19943338eab0aba069c8f48fb1074507c6008874710c22b544de8ec70d7e189c14841d9802207644e38ee70a6611440f889bd052302c400889c50e16270c45f87470f463b8c431886104be2c2c56a901b25ee3364421856910fd07c60ec853308e200944df808321b9076601289bf03b23a843228f8b004a26fc0ec8ea1068a02c400889c50e16270c33888631616048c0f7cc9b1381048e11090df17860bd4091844113e1076605880110e1600944df89c30a5a076464a852f0ce611b42348863169a07c40f78571138a02c44e1870b0ce6218c5a687cb04df0e8411e41f188da00948e289be83df00944df896b002227144de8d5303ae43ac4e04011804a26fc1378011135e0a4416a83410b3e05840b6808100fa0c7403d83e312724e949de81ef03e20dea1a0c26f05220b540b0816d004a26fc00889af01620c74548851500f60bbc1f191a485ab00944df826f002226bc03e853307ca3822148c9bd004a26fc1378011135e01f405889c3052225ac16a867110c62d346b789c1068214cc1f284710c1e4be21a0c025137e0a44058826f002226bc18e834102c205ac548851516f20bba148c9bd004a26fc1378011135e01f44e380b113860a4430b925312fe0afc18e81510b8e05841fd807a8b8f00942b889be852300944df826f002226bc03e89c7052227042b88011135e00944df826f00fa02c44e189c7052227044bf82bf1dc60c740a8867110c62d3c5a686670d360d3c45f8161152201ec10f8091034e06bc1fd85cb23de375442389a087f70f8c2cc8e1f03fa4aea148c0b113860a44945407da23e3a82008c26f004a26fc05889c3096214b436f897f057e19cc43488611b1a283435283290daa41c430b8c95138220642e389bd00fa177432d896b0162270c012897f057e0d3c13c83fb00221c322e3c26f096214b401286df0d4a0ca436a8c95029602c44e1897f057e19cc435881b10c22e6c4318add069e031c2e3481984de12c429686df004a26fc352832920e2270436a86170162270c4bf82bf0ce621ac40d8861173621a46c6886315ba2d341a788bf0d9e35bc4de80c713424ec49ae46a584de12c429683430d4a02c44e18025137e09bc258852d12fe0afc3398861141a3894435881b173621a46c6886315ba2d3436f834f117e1b54838861713821b3c6b789bd018e4d744d046a584de12c4296897f0162270c15f867310c228349a289110dbe25ac17086a50daa32540c2831d13d91a9601289bf096214b44bf80b113860afc3398861141a0abc0dd8347208e14ba34ec1ad012109be4bf80b1138600944df8367138e09bc4d788bf0d3a124435289bd057e19cc4308ad5141a46ac435881b0b02218c5a78b4d0a6e14e423c847710fe1c7c3e98819113229d40d78de69033376c45c46a5804a07cc4df469d8162270c01289bf057e19cc4308367138e21ac40d826f135e16045cd886315ba0d3c2e3c9a127624f048d1436f91322d8c29e426f804a26fc1b389c70162270c385867310c22b544bf826f06dd1456131837a86cf1b7c88f8b651e3d09be18e8025137e02c44e182bf02a245d415f84cd018619cc4308a0d056606ec2cc85950a2a058c18285cf242608f20a8c329067e38cc1b340258162270c0128343138e25fc15f867310c22b5419485c6811716ac50140258116271434e80b113861a94337886115aa00944e0815118c6271a0a8c31d0dbe1b546ad8ea104de28c435940258d4a268405889c30cde218456a886914a6022c4e2869d004a271c3108bad0b8e19942c280b1138619bc435881b10c62b7445f807b070e14e429b8f6112fe054423b87ae8d3b022c4e285790162270c337886115aa1a744e08e49138e1b7c403c3431e72356a34ec0b1138619bc4308ad50116271434e87c10b8e271a3e0c31d0dbe0d0c6ad86d51476325234ec0b113861a944d089af0cde21845cd8a6110d2294c43188510116271418e834f117e1f04401869d138e1b7c55989bd2322287412d887e8d3b26bc35289a10162270c337886914a60d3c4308b9b0f82200c7688a61117e1aec789869d0cca161412d87bd06711a963528a5310d21d1a352c8070cca022c4e2857902ca271c31080b113860d3c45f85850b060f1435289af079618cc3378e4710c21ef456a8b670b8d1a96352808b138a28f426784c5222e2a7a403c08b138a15e40b2869c8e7b16142c4854b079d1a9604589c50af2059453f869c82cb0c749f086df06862c943588dd50a22144c0b240258dbe303c60280248d3b271c0588bad1385195e36f91ac8ad337644bf437786ee00c2128c4dd0315022e058870b138619c4435881b1f2a02c44e1808b029f0c4c2fb8d22811702c44e1870b0ce2218c04589a1029e19946c48add0cce125424b8e2f117e094452c8bf284a31c5c3ea80090759053e05889c30e16) (ReplayFast.packedGroup 6 0x150c2fd89c11c6a01ec6ea81ab20c20ec44e0897f0162270c008899105a222fc0ba41ed8162270c0088991117e02844d08669035607b405889c300222644168867110c62d34334855d074224644b588bf0142268403d82090a2216942b042098022264405889c30aa60b443388863169a19a42ae83a1117e02844d084ad094a473c18386b71bc243ea0f6c0b1138600444c882d10ce2218c5a6855d074221a46c6897f10c228348308b4f177221ac40d8b47117e18e471a8dd502eb12b48e780a5060e0c2c9ac80bb12aa06040ba81ec8357176c2ee89c10c7238d42e982f70cb90286168867310c62d3c7878bb9035648cc05088eb14e906ae168867310c62d3c7878b4d177248cc0508669090a29442ae40a1a466211a000c9c7000e26fc01289c5014206ac4de81f3137a2c5409285ff138202c44e1801113220b44373886b1036218c5a7897f0412313c0ce8f9500021fd44b5859f126d082605889c30022264416889bd0dce21ac40d8861141a21a46c6897f0612000423c853f06aa0d748868d870cbd00064d080b1138600444c882d1137a1b9c4308a0d10c62b744bf88bf106601ec1c380010dde292442883e3044625ac49c9295037608248a7422383ba4b5a000c0af090a000424c41ab8162270c008899105a2001c4df89bd138e00944e281ab085a0d4c4d083930612027411143938162270c008899105a21b9c4318b4f12fe313c151819d015e15bc111859f0fea25aa1a9c05f1baa0f041a0c68f0d6d06ae00889910162270c16886e7015603c44318b4f21561adc0d582d58d6e1ac47ce83490d9a0b5403d40a1800e26fc4de89c7004a27142ed80a1015627042f185e1044700444c880b1138602ac16886e710c62d3c078822300f60b54190cf8b25790b568e283e1073200d4527834b060e2a4436d4223938202c44e1801113220b44373886b168e218c5a788bf0c86191401a8079070e07cc4d08f0f0e2e1bd4524885107c63a8426680c301b631344aa40f181e2088c02f805b063e1adc0d5c1f31e9503c695e9351097e49da055c63911d2437c8e284671d2e0a4c2f68df2814326f400889910162270c04e81f3134102761688f34800f00444c880b113860b4445f80ab000e19c430c85e30bba178443488611b1a294c5068cf5226e0e4c4bf862d24a238f407880a1013a29b48e6832d06160d4c44c866081e30b443778765106606c41858dd6800f00444c880b113860b4445f8671226e186449980f110c621a423c8477000e027438a8d8d239a39ac0ef830b0e4903c62a486710c3224cc431886908f211dc38a8a531cd616fc67a8a1b0722104c0ca82d2815700444c880b113860b444e388bf01e219c4431886910c221b45a78d8d141a1c1c68680ab06520d241a58057126225fc2288a6d221a42b406181cd035608bc69285c1213e26ba117c54b0afa1bbc32c8479106506ae33888610142033c42988990afa40ca055c9c70022264405889c3004a27144e080f105a219c4435881b10c62d3445f81ab015608bc184830b07ca17fc3028607137a15042ae83a11a4a310c16a848b090a01ec4d789a11456292c0ec8931095a0884323830485ab15042af81a70aba1bbc8f48832845f02ac05889c300222644168867110c62d3c5a691cd045e0c844d080af089e26f42ff82d4864300444c880b113860b440ec8f89239e26f41d08cc083b3459435381d8845f00444c880b113860b440928f0f140a26840f7c6b703b3320c2e940ab8022264405889c305a219c44348d8d1a1a294c45f86172116196432d807b029611e423b891f070e21fc18591cd12fe02ac71e86f08357271c00889910162270c01289c5138203c4168867110d23634686886d0e0e294c4318b4f169a22fc18390ab085a076430b908b18ee196432d814b08ee0a0c48f887f00ae1d9c3e981ab1bae38f40d88f0f0a82157462183aa83b30c8417b8a2681e300944e38011132202c44e182d1117e19c4434886110da294c506870703b203c4194834906962f2c02b835f06c208bc498897f04fa194c0bc84511c7a29b443f889d239a026478440f183b202c44e1801113220b4433889c1138a0d0400889910162270c4e290ab085a0c7c4318b4f05a222fc15081ef1342375407841ef8466218c5a788611e1e20cc2fe8541034e07ba1a0c0b1138600444c882d10ce2176c35b83fb06810b5616a85d287f7176c00889910162270c3588861173628344348a5310c62d3c16888bf0c2e1b2c845807b239a0a844bf82330fae0fec4d782fb0cf2122c04c93cf00a90fee17583d518fa4a6a0ecc0b1138600444c882d10ce221ac40d8861141a21a46c685db1382271445f8309061607641f286172116052c4bf87d7113219841ae853e87cb0c1c35b83418ba6087c6ea89a105ab00444c880b113860884168867110c2283445f86db12fe3a843eb8a1f135d07660ec89c083df23ac42941d98696422c2ed927e804b02c44e18011190e2642008c0b1138600444e2870b0ce6218c58581ef004a26fc0ec81f1002202c44e1870b0ce63b9c4e3886115aa15a40588011138a270c773870b0ce6218456a89c710ce218c5858be119b221ac40d88bf0db107c61a18e5483b300944df81d900fe07c416a89c706820f9431c81d71ce50f9600889c50162270c4bf870b03b219cc1a0896b01fe)) (q (ReplayFast.packedGroup 6 0x1ea20cc42f08320bc403d85d90736129426f9120885f0bc47ce84bf0ba6281428d4419885e106425fc44d087e175220cc2f1085e3e7420c442f89b612a220cc07b1efe241428d84ac85e30bfc21784bf00f60bf41788ddf08d617641ce8421202a145429942f180f60bf417884bf085e000419480390ab24594127853123ae1a54361888f1012158420c86a72452174c2eb864f08160e742738487131e0ae47be81bb1529106612785310d2a1b0c44a881b111e2024448879f26b2052420c80a5221e0a8c15282310ad2176430b8127176d15a620584e7090e2eda2b0c15f1ede137c0c6455985fa12fc217800100861a442ac85d90bae185c23585db069614c435f8d69111d156603d82fd097e10bc000832908360e6c2108515121a14c4021869109be443c36185ad112a15dc40d85db0ba6185c5db8be1024d14561a5834901f113365b983da897f01ec1a185312272010c19f842105fa17642eb8617100111b62688df688d7422c84e442f885e113e19f8b45084640f428287a110f510be019800d213a47543c4903c824f121c34a9105112a201427384eb103622443a1864b24c614e429b81271d4e10bc3a48832888314c434a8086882742ac5178a650ba10fee91a896c87cb2d5414a43e189022e344ac89c923620e4ea01896e86c305e41998360853f005c00c829e8413129456884ac836f247c15c8365177a0c245d8418b8a62278a058c411081a2f4a008cdd503150006000809d14fe08244e2874710c62d3c00889910162270c16881b7137a17fc37491ef15660c1c85582a108920d760ce8f84836f00444c880b11386000410489c50e8e218c5a7809d14fe199c45f80ab0dd206dc1ae916513410d760d38846836f02c44e18011013a1ba44c88001041227143a38863169e2d34168866508d502ae1688bb8813b02744de874710da1c1c435881b10d236344318715169e2d3405889c30022264416880010cca22fc5dc80ab222617742af81a705aa0e4c1f088330b8a0d7438f81790a7a19540db43e18e8e02c44e1801113220b44889886b103647a21c9c74710d6206c0088fc513210d763c087e5043222b42e142d58c3e503a055c09d137a02c44e186bb04121d1c436870710d6206c008899105a2000445f878b015629d4185817f216502ae05589bf0022264400082090e8e02744de86bb0f1a21ac40d88691b1a2e24111908d10fd08ce18582a2815722fc05889c300222644000866505a208243a38863169e02744de86bb0f1603c4055896a81e306b448c8841054204c453a40ab92fe1aec00889910162270c10480010f1a1e2c4e0809d137a0b443a38863169e2ee4435881b0a6e1d1c43687070162270c008899105a222fc23b8479106615c402b814b065621fa04ec6bb04122714000809d0b6217fc3c5878d01e202ac4df40f1841227142ff80010cce02c44e180f112d6216c2d589a1182615b20dbcc0b12fd03c63a3886d0e0e21ac40d886914a636344318b4f0022264405889c305a2000433288bf0fea03c4185883308f235e4679902e81e30a1485b83650b4e05fc44c81b6813b270407889bf013a25ac3a3886914a649444bf409d938203c44df874710d2294c6c6886315ba02c44e1801113220b440008667117e33d430c8a1b03be08cc4d082d5013a178423c8932813b4c9404e88330dde0e2424a42d5839a25fa119c2330412271400889910162270c16882d5067b1adc1838b1121550b56104821d138908ce10489c50e8e21a45298d8d10c61c5405889c30022264416888bf0bb62c540928cf50c32088c4998a1b03be11e441987810fca40c493585c281e308244e280f1162a049400889910162270c30490ab0bb627044bf823312d6167c3a38861141a21a46c682d1117e0b5435a8283067a06ec0ea82b3221a055c19488990cb2185c6a5830500f604741f08034867b16542c88a7d0c2e052c44c903281e3270400889910162270c10489c512fe08cc4b5859f0e8e218c5a782d101e10b564e08011132202c44e18209138a25fc119896b0b3e1d1c4318b4f05a20cf42ed80f18ade06740d982a101e20c1c16a8a02867b27044bf823312d6167c3a388691b1a196c30b8c1d0b1e16e486e42338e8e21b438388691b1a218c5a780b1138600444c882d1000222fc3fa8285181608cc2da861f1af246bc44c4233802226443a388691b1a218c56e80010cce31dc2ed81f31af635d44d042238c463732104c2090022264418680010e1602c44e18dd70ce6218c5858d31046621b4383886b103621a45298b4f0d363b9c736868d0cca22fc30b8639211626fc0a585ef0bea42dc2c290b926b61c7c38c876510661efc0d88057038e0cf2104c01113220c34000870b0162270c6eb867310c62c2c69882330bb62d3c151886d0e0e21845068add0d363b9c45f820904460ca41a58b3300ae0d7c5e5897f126205e435a910d055a114485c889b06a71c7c761422380020044058869b27ee3b9a104c001210e39b20f6c77d11ed0006000801117de00043a38b2710c106ae8cc8d8a82eb133c7bd40a18cd21564598402587b200d2003d1e9075500064e380b1138600444c888bf05a200944e28007137e00040508671134221840ba81ed10a505d605889c300222644168867110c62d3c5dc886b10362d1c4308a0d10d236344e389bf12fe) (q (ReplayFast.packedGroup 6 0x224444781e5032e1e7c40484eb09ce027c0a983970dea1d3406f8233023101a603289e900a2305403a86dd0d623b34183842d0072214403a86dd17c601a44c689a3022a259a03ac579000214c407986951c82223c93a4069807215e4428800117c601a429880f30d2a0fec310854b15fd01a601c80691186264c4d8896d247e0ae40e38f4510ea02bc194832d0656336c34083cd11ee0b047e9406980721504087807501ca04dc4c7896500d2071c15d8c931aee39649dd85f307f2205449e4137857204544b493bb1e8a0fe43d487c70ffe21243eb8c0d154e1c7c48f8a7519c104562a090e922ad01d601c8579221e35dc23180b512a601d4874894a821f006c00c933b116502fe4d289b307ce41744ac4051940a0144555813b145e02fc2e5830504ea03d40878115010211c4237851c822b172c03289e90c9e2fec4fe410f80ca27a400080bf140a0144555813b145e172c18280f50a621a5413a83290c2e01ec1c38141040a181c2ff866d10a2043c364863b1122223c44a833f195a2e8c40d8f1b101213ac8878bb727563db47b48940821f27a442880010a621a5430b80390cda03cc327826705ca114469e86c9056e2fc44488f6d12263a3207ac63f0a2902fe03d838700a22aac032820513d202fc07a810f01e61b546e782fd25ce1452087c07b0d5a0bf419f84210bb103d605f807b145e01940288aab040a281409d80f913d216641ce85d904420bf457d8a0b01e902fe03d8a2f00ca01445558205140a04ec07c86d3234202fa07cd08104e20c1205fc07b07aa281409285ff0bb601944f480bf01f2052c66b8e8f022903e6299851c817f014403285ff0d0a0adc4f480010a621a5401c807b140a04942ed84210bb20bf426a8e8f0992045493a80c3066e32ba028ca05024a17fc2ed806513d2000401c86dd0dc614c434a807b017e014404180f5026e0f7c19b915124ea1354448888f1126225c2648cad1012363438380c3021e0c8a05fc07b070e01944f480010dba14c434a80390dc6281409285ff145e176c30b85cb027a2fec05f89fd255614741e286bf1122223c4498897195220246c68707021e3fd205fc06513d21b74371807b070e04f42e586a7145e2814079863d01f20474182815f029202fc1eb85a128063c1a09ec08108e211bc31d851d01e5014650281250bfe176c0328051044203e40a5807b026f1b8c36e89e901ea04541f19150822b14c40008695007249d4448888f1126225c6a68cad10123634383810f116e26344d189a505721f5c98d862111321962087cd710f3e3534000869509021d5408789c9118e26548ef8a190fee25ba087c0010d2a15345cc854113260cbc5bf82b9196213ac856809f045d03d61c380f307ae4542079c851000214c434a8039170e49d488788911ae21d0c6568ba323be498c60f813f096e3d743de405180ca27a400086dd0a621a5401c86a70dc617fc5028a2f151e2fec2ec840b073a01441828115023a49a401a8851049a13c4406880917461d5444786bf0d8648045d38627066e22cc4c6898f10fe3c4c06988e680a327a400085310d2a00e417f805100fe057c66b8149017e45445c34051800214c434a803900a2166428e8b87031a4a92032c07b01e60bc418180f50bae0e6c0328f9d1f190196079830301ea175c1cd841b0816043c08a82090002019430b851b049e14c434a84ed22521afa07ac2f101e60c0c07a8f9d140a11342ed80650c2e010c28d8cff094103d607983b1095a129409b8ad081e70194178807b01e6172c18282491de228bc07a83b50772185207ac4ad094a050c56840f380f603d4079813d09b612aa11ac24322c904f61da813d00c103ce178806500f6043c00080f5070e00e405280bd09be0f4c02180f30d22107c10f82210b9e018421683b5047a28cc20c846f078a185c11a87eb0b1a193a11ac5310072121c02186910cda1cfc448888f19fe34045d18755101208d492284bd09d6151c0f280d302562f4a20fc3050bae2a1c1cd84a481e70bc426f83d30086019401c800101e61a4420cc639064e13321e9d16518b6090e3558e1d1ba903ce00085310d2a03cc032861705e2010c68086bf060e223c1828b0b043e039c03089b1076a28ca09fcb3505664a844c740f589b610bc03d40f380ca03cc07a807b09a224241cd839915c2476426484c522d63a0c06d84710a6503d603d80f301ea0184236813f00ca0ed420d823d1456476477580bd07c600d406d8a830b761ff209fc07b08364c0207ac0f309a203d4252813da5a201ea07ac2f109a203cc07a831f043e017c03d8a150a3503d610f830500f620c450a839d083d03ce268806505e20f4c2e585c9228e01ec182813d00c2281412180f31b3213441cc84c509ea3082079c4d1094a35cc1cc8f8f0992131407a80f30b764de4343413d80b63e7409f40658832087c03d806509a204f41e98061085f0ec448443d3889a179209ec5d113d6106c484806080cb106403d821f00ca17444f5841b00c2136c484406588320c0c03d82f1085e08841e980f90ac20e642ac8a0b03b2281429684ad0ad204f4032455980f615841cc8419085e136c2ac456989be316a2b0c4190b9a350c03d43d38832173403d83d31a851566252890d089a2b2225fc48726ea12da217c221043e00cc81e80350606414a20cc4191526) (ReplayFast.packedGroup 6 0x35346c683151b92238a0a9c03301bb01ec06e84c9073246a20a0d06b064e14ac03d80dd0a6a1322081c045020504ee566813b243a268c03289a5008a269c45b89e9000212c40398039054e024c202848d091e161c5a6871519822a24257935e827727a40008065008a48748fd8073090204ec5ed87f712b504ee0158043040a413402282a713d2000490e806502760f844ca413b8056010c08a86bb20f104564f480010902026e490853080d31c0468a925080cb04542ed806900ca3b5c9714069813604542ed8069008a01cc01c866d122a010c4588c150d620a9c00086dd0a621afc4488d4d225604ea04dc5a1008a04540a089150086176c03290ab0a221abc01c86dd0a6201cc1538069182a1afc44b870711221e7c6a6830702a601dc8b3809b056e0cbc1af923f050a057e2ee897082a713446c94141822a176c034859b0ade09140da411580d201948ac8114827f033425f411580ca045409f86dd198504fe02281151162000489582a700d2019403980390cda14c435f88911a9a0a242d087eb02774e4c24380f301350456032804509b6045400691251292049e02d83e8822b01946618043008a01cc09386e10229049e000912b00860114153806900e64e4c2bb8d69090e220c42487550cb648fc2a18997217e25c208ac0870a61043626f93850fd5040e2208042813725946018996810b252c6a0896880d301945ef8069010a026c03285a3163d026e03285a3010a2c142c98102810b019466180692216026c032859300d2011403980390086000448a8577110e206c4418ba3000213845db8ba30109026e03485a300ca164c0228a2d25c638c4226875080d301942c98acd00d207cc03bc039221e1b742988045054e22c403986bf112232b409f88970e0e223c38a8ba30f3e00042708077010b121c6a087550a86256a03bcab7136a263c4a98a7b19560cbc85680571642095c207406999860196032802b008601a48798eb50dba01dc10282db148643bc35986af056e0c1c2ed89e9008a01cc01c8463000212046378001090234e41b489570a863d143a9938b148a1e5c2af407780d2019401580430dba43cc78d82e920e501a6032802b008627a4022807700d22bec371831d067e078c2cd8ac280d301dc032802b008627a40008481008a01cc034899712ca317c042899280d3019401c853113d201a203bc53100ca00ac021882500ee1d8c08a407780ca00ac0218825008a27a4000848100e601dc4cb89932806150c22d407780ca27a401c80698002120433680f280cb27a4000804500e600e445b89a700ca263415382b900d214c41978bc91efa2244447889703761e7c38a8707215a015c03b809b1346024c2a183f314f6457c20681950e061c5a04dc763127221444cf83c5174901de1538ed313e501a6022806900860a9c03286dd00ee3d1c4f94077807201a40218eb5133e1b744f48045134e000403982db21de268c7308543097d01a6032898d008a269c4f48073007201a415385df0e0222146c68c7712ce0bb4428899f1a7223c2034c06900cb0b0c07089e910a2259c02289a700e6317c76989a280a342042ec404580ca00e4028804300560114070896700ee026c07ac8f31345026e02880430056019402280e11da501de02880430056019402280e113d226941ca853100ee166c783809b0c2e33fc2ed8bb325c5026e2cd8d911be6420474b85d880ef0194028804300562694022839500ca0144021802b134a268c02280e100ee01fc0eb809b133e27a44b3803905764a1400086910a622df418985a11856164430b8126813701140288043224614c403d91a10c2e345a03bc06513d2168403b822121be33145e1404580ca0144021802b01ea026c4c688b713d20004348803917520c3415c8b73110621f4443888916fa32b465487cf10361c1c02289a50fae04ec0a0848f0219050615c81530282301c0c0847908ee06da0a0c1410171054e0bf81290a760d9427584770caa19a424687af0b090506397935b0e3d04f64c682b90646015c1568bcb01721cc406c413b84d20cb485e4045808a18e49428f8b1345026e0288043005601944c688b713d20004348803910a2267c5d4830d05722dcc441887d16fa32b43aa87cf181a064c27584e70136302406f40f580a2010c015806500d326344f480010d2200e4683853080a301944f4800100d203d4298869500a2305409e81530d6e08140a0889100f6057c86f813a82bf27a465680010a621a5401c866d02be474c4ca87550a8248745b4415f800203cc379848125ca41620a9c0511ac1050693a86bf21be185c03d81d7234104f603289e9000201a407a85310d2a014460a8be315561ac41028307027a1afc30b8412827b27a401c866d1122225c3cf8707027a25944c982bb11a904f6000832f05720d7c142905701e503d636e86d301ea16ec36b413b83ae0f8c745867b1e0d01a60328051182a01a41028aab0dba14c408ac9e910a2000401c866d01e6043e4c6940308c501a60288c1500ca27a401c8069021e1b7405f88e914ca3b32087c06513d2214400080390cda14c4079806513d200042988695007201a44288051182a26344c7899500ce437c08787ff111e3e9c35f83c50c2e4542087c8b30d2a2b746928c7107420e3c971899301f62502079c69505722e9c5bf915f1962)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8c5b789d68137475404d903d089e141c68e409b80f647544d5842515f201f419f809b2506021c4dc409b8442476422689f0810f00ac4f0807b13120afc28c8b3d078a29da03ecaf9218a00bc9ff407780564ae44f0407589ba3a7a039c0a501762c5435b84a31059019691189b0808b0fc41c1404380fa0d9a01cc00d013900ae01c8043008a01cc032807500ee14c47f8888f161600ac2328086807301d404d803900ca0374022807311621b8c87986ad054e000429883290d92224444a8d71195a2e8c654881b1c52121c71290891a7a3ab490d8ccb094d01d604d803900ea03740328045132e26541ed896500860aec9f4876914a60ca44498f4318c614c204dc07501ba026c087809b040a038482684928137136c01c807500ca03740228073017e010c458800101ea263c4cb89950a92026c173813f129d026e02288b1000201d406e80f5131e121c0328995132e1a1c36e809a81eb0b8c57540bf80ea019428083da805700ac02280730e02269a03bc0dd00ca0114370880680eb0d3c03280dd008a01cc01c80750aa603d44f480bf020600ac0218205021a042c2ed86af0dba2e1c03b410d808a040c15380f513d2000403a855300ca0f844e9410b81ea27a406e8851008a019403a8ccb00e60434085801b203d043602280bf01ea27a406e89b528060da2085c045020600ac02182a701ea27a400080dd10a2019403a8ccb0aa601cc01c81151e86283c36e832908a2078c855842d19221d5480f8d250ea60e2441e884b105e2e2453d81df143638f481887870fc21be4038871b079e034c08b817902b1040e07a89e90002037442880750aa6019402280730072269c4d282a70126101205fc0f500ea154c1a780bf008a0a9c4f940bf820603d44f4800101ba2144022806500ea154c1a780390056010c36e82a703c64e4c18390ab017e10b45bb8136820703d44f4800101ba0114032807519960d3c01c8531065e3e6c69340f580ea154c085834f021a037409d8045136a01d407a855302162ac408180010922019466580730086182c6b48883110a05345f588491a9a20fc1f2413b80ea01140858ab1020600040328ccb00e604ec98f8042827701d42a9810b069e0436a0180dd00ee0dc2081c0750aa6011491b810b01ea037433685dd136a040c868818a8217011415380f500ca01d46658553069e03740398039021648dc45880012726121c57f815e8217011415380f50922011403a80dd00e600e451b896912e2043402190170216059a086c04500ea03d406e8039146e25a44b8849100e622c4000810b890e101207ac07500ca01144e982a71f9619b407a818b001a019406e89b309b61d6c33f40f580ca037403a804513a626cc01c832f186645f41c9895880eb0d3c032866d00ea062c07a866d00ea062c006809d069e042c086804310be03740228039139626c448a8d690f4e20bc4ab925109b61d6c4b6410d81ba019402280391e861b7419490d313960ae43b4837112d9042e336807503160d3c06e8065008a01cc01c80f5021600ac0218f43065204348fd88c313620ae4487410d8056010c36e834f19d9042e032834f0cda01d40c580f501ba011401c89a71346042c7a186dd06520b6c15c876912cd042e06e800d133e01144d3885100e600e402180691a7224d44b340f58982272203ac34f00ca0374022807300721aec19780f5008622c436188911ae232b45d1810b10a2307c25b8b8700ea41b4730410b81ba0194022807300720cbc36188970e0e22446548cad054e19b453681e50572042c4d989b11c521f5c02b88c112a62f2c5908181061222645b0410b807203d402188b1000219b424380f2820701144588001090e01cc01c832f0d862244656866d221a29b40e681e5128903d61a7804500e63414032804500e63dca06ec0f509a2037402282a70276019401c810b0206265423989648207042c90e8045054e04ec08180431162000403280f509a247ec2588073007204347e589d2821b0ae42488473115625c42ee8405091a123c2c38b4d0e2a3bb42ae84af1141042e90e8045054e04ec06e8103008622c4000806501ea47ec03980391186264c4e5896d139237e491f82b9038e494436e8709105e20dc583801d033e1c8c3bf82e9091e1bbc0f580e51fc1040e022813b243a019403980390206272c4b680691391040e022807300ca48748fd80f5122a040c006809d09a2037401c8577110635342ae83a1095602942664103808a487448a80dd0276019403980390a622c046fc40f581ba0114153813b243a019401c8103021600ac02182e90d0a1b7407a410b934a259c4d1898d012628da081c13b00ca011403980390206010c01589a7134a01a44b3410381ba0114153813b243a27cc09d8065008a01cc4f480010902487426a80dd054e47ec01c80f50dba0f9c0f18687060e42ac15b842d15fe1d4c33588ab12e225b45228a53107e2bdc64085dd26360a8c71e8e6b07222fca07ac9e900021204032813b243a037402291fb007214c46fc915f1db1037626a813b243a011407a88b1250e0c7437186ad03c6377c06e40f5827648740328039008600ac08189a501ea259a081c065243a05042988045246e183402182a7027601cc01c81030002054c3f5810d13ee042c81e82bb207239a46c58225014a0cdc44188851b3a) (ReplayFast.packedGroup 6 0xac4c3414180561b9209fc02b13c104ee01586ea826f00ac4db4123805626a208bc02b12b9045601589d4821f00ac4e6410da43e219c38f410b890e3da43af880509d5040e36a816d1c210376205875f100a139a04ec5450a8e0e8a043ca4b044200d47508086801b00ac006809d136e121c00784e6810f1084233921680ff00f40dc4071805632a459f8671117900ce015800f13c2276c4e68c5512e5003e0078f21001a483a007c02b001e0004348898900f600cc4e789e10cce0afc03883a10772412c6c0867480e300ac03f800f00021a444f08989057e01ec77380710c7200cc4e7826b13ae02fc2ba802b001e000434889b91dce01c431c89d70c2e2784469808712ea0bec06e4087833a021a05fd08b0696190430b86650ce221a45298583078a0e7c8a785cf02c60c12043c02b001e000434889e1057e19d4015800f00021a444dc89e1057e3b9c0388639211600cc4e7826b13ae052c30b88d310c621a45a78a53054a01dc057885b135501fe015800f00021a444c483071dce01c4320863903b600cc4e789d713c2185c332807f010e441c120802321da25d40ce85ab0419021e03d800f00e23b9c00086910c72275c30b86670cca106c1cf83c507aa369c4dc407f805601ec00780010d2200cc4e789e10cce0e841dc8d83209501de33285850b0638f40e788f6806700cc03885c90bb6040c33280dd047a218c1d08c3e806701ec03b800f1dce01c40818641070e453c015800f00021a4477380710c72275c4f0861701ba262443082bf1736021c019867680ef01dc0078ee700e2040c845834b00021a44061816300f60c142e780dd073e218403f8b9b010d01de08180770216003c77380710c8201ec17b83870bae106c883810d229e02fa086c02b001e3b9c038908b069605ac8ad410b801e0004348898880ef003c000869100ed040e2a9800f00021a4477380710c72185c1e287b114a621a406e40f58536311a05fc02b001e000434889b91dce01c431c89d713c2185c46986670cca19d46d3867710c20f343de8c7880ff00ac00780010d2227841d08ee700e2422c32086670b76453c26280db12be4adc26789aa80e3037405f800f1dce01c403d85d304423a842e884690a5e05841a5839d00021a4403f89d70b1e43ac17b81d703fa07e41bd80f480ff00ac05f8071001e3b9c03d85d304423a8433380010d2227844dc8861173612dc5428a0d10d2294c43185d108d214bc0a58217070e01fc4e788d30cca2a944c480d30f7a464415f8c2311ee069c0cd40dd8056003c0008691062102262e980890ba102fe00780bf0db63b9a05fc07124fd01fe03885d305fa003c77386db00fe003c03885d30442174477384691d4214bc1a580f480ff003c03885d304423b9c05f8ea100fd02fe00788451dcd01fe015800f00021a444dc89e11dce01c42e985d113120afc1a184690a5e0a4c3398861173635044af82f70aea15b443b82031aa901c60078ee700021a44038826b00fe07c4190802b1312278475091c513720f14542878f10d633ba03fc02b001e3b9c05f802b001e000434889b91dce01c413589e11336306c95e802b00021a444f0867110c22e6c8e2807d878a2a12038c02b001e000434889e1139e176c4c480dd021601c401a8103057e00ac00780010d222784338802b0cca218c5a6855d001e000434889e10abe21ac40d88611736283456e8869029626e4333807d150a3a247d891e90972034c3898d3480fb294c6c6834f1d8e2e245af87190f7e0cec157807d056101c600780010d22176c4c4807105ea01fc1108a2721f9042e0158071001e000434889cf13c23b9c33286d3149600d411086eb069e048c98c89d7057e0a34338827710c206ec506867705660abc0ab880281bb176c00780010d2226240388ee70106037475086da81bb00ac2ed800f00021a444c489e1139e199406e8e230abd0376081802b001e000434889b9010602044c489e1139e3b9c333866f10d221845298b9b150a228c74483c501ba275c0f8858f0b4a384206ec9b91312234c14d80dc8207003c00086910bb626240388ee701eb00ac9fb40dd834e1b4205dc02b0d1101c6015800f00021a444f089cf1dce3b1c2d8866506520d241a58343006a266c22882c51c723144017886910c2063c6c68a0d20c20ac406e89b901aa02ec03886370ee62b3c0e940dd80563b9c05fc6eb0da502ee01589e11c72218450688d314b2246a043ce89137101f6000869113723ec4019c8d30cce26e455287bc805f0b1499a400f80f600ac00681bd09ca00cc0178087084a0484332868d00fa39fc38885db0136218c4348b4d14a615741d0839f1cea0f140078b6f04422f0c4eb409b80560c42043c9cf0d1a0f0a019c07b00662be421280868067003403d80330d1a062c212850302fa2744332903d1b1226b2019c4250066140a043d32908e2087c4188249060a2a4413a800e80fb01ec019c033005e13d404d802b13c219bc4308b9b1372199c25a83c5113e0ec464b4033813626e403e8033010e26aa03ecaf9192a23b403e852e8137109405d809b15f2148c941822123b21764778846b060902ee08f80bb005f048408f8425005e49f48ec8061082e00d205dc02b001a10944f2866513c2273c337886310d22d3452980bb113e0e84224855d00c2176c41840bb878a)) (q (ReplayFast.packedGroup 6 0x26ec4b0930b031e1b3c67a85e10a923b441cd83cd1d1243940b9422385ba063c882839a83c319cc4308ad513be0b748828e1504860e6c0c740cb843a07040f98e850ce621a46c68a5303c2277c4da89d312b625c416e8ed104463f4c32d8e4704f6032a0f0ce850ce6218456a81e113b21a4c7f841e19d0a0784315930a83c319c44358b4724c621a45298d8d0a92392c4bb89bb12c2088c7e985851da2196c85280cb03c22aea0e0c1f3043a059c0ac81b5022a045c09b816d0316186418c8e4918764bec44881c1038a07843a18ca91da2032c55d421d83e60efc2d5849909be10a410e84a518ce02942b9819d09ca13ac0ac8117026e13d432b818b0d262dec7f844f582c611b401c8487008e31ec7ff82f289d71394214821d18ce0efc2d58573033a029457844e589be3ef426f8117057a0532214c42903e628fc90584e182b213563a2813e885300e40f9800f0932137c26a84e109ca13d427584870852236a27ac1f309be274c4ac85df0aad13ae27284e103e6126426f84d50072003c2758c9f136a256c33880cd10c227bc5818a0d183113ae92f88da89cb07cc24c84df0072056408a8117026e121c0a680cd0bf21ffc74444e189be3ef408b82bd09b5137e2d5807489b716ac0238e9e89ab00e4007813f137227744eb895f090e0b5c89b44998b56404a22dc33f06fd0aee15d807a884f0af408b41b582b2176c213810f08b6062c0da81150a92108c09f86190932031c0b1814d077e045442d857502da06747ac44d18f9e1e6a260c31d0311126622d818b084e00e40ac81b5022a178c2f081230d2e1524240875f100a214c3f881672716125c237c4810d2e139c8018411075a04a466a41b5884e043c2ed84c1029a116c0c58423027e109c08780390bb607cc2ce8d7b024615bc1d087c30902067424a86df0ff6058c57b8c4f060e06d435b445b89a21264237812302b21a4c35d8427021e4b5c22d41b58ade15b422483e300b606d2268c4270932176c08784c18b3e3422257c167199a04da24cc46f084e176c24c802b021e1304257813f0d76078c266c1e5233d12be35d815f096d12662ed8427021e11bc25784c109320c7435b83bb073201840d984c58b5615ba260c159022a110409144b7a1321ac41cc90aa895f05b40ac81151c020532250c16d022a05340e3802b02b21a4c1068c2888df11bc24cc423027d11be2378427021e056434985db063a1adc6ea81f31fe22244654849303664b7c03d4493822a05640b68473a4a20532238c59f0d5111be211813f084e043c35d846d82be434a235c1f302291196183830d0d6e04fa226c3bb0899118e2f185e11065043656a8b2b0219116e09b818b089f2d44631444d87320182220c48112410b3e05a82cf1e1e32dc69988330ab623ac24c4437822e38840618c4c886b0e5c1c98034885f13745a1417f87c201ec1ea8d4282f305fc0bc8bb0884f154c213442b9916265a214c9b50bbe26e2213c1590bba043a212c9b50bba26c2211c5df02b104ce4dc813f0a3226aa04cca85090e026488e8d79205e29d47af919281332a14744847708f20f443ee86f1108602647b4817f1bb604ca210c69717d9107e0618e20883b27ac03d441b886a05e443f84e70fce3afa20ccb2f0fa6001c6798cc0882f0a9c26790ab098a16ec0f744138fba1f8c37881cb0df9103e15384cf2156004430381ee880b1204585880922e106462b685750b5621da043c5d3010e174204bc69719ea30c44178ca9169a1c54425855f0b7a29ec32d809703222a021fdc0790ae10fe623d803487e71f7406986f081ab035461c408d8902023204ec669013901a6348806885ef1a5c17b43f180b649f21f6c4e50a350f9e272853287c7139428b43e189ca10aa1efc4e5084d0006281800087b713ec00043d389fe00021ddc50f00010ed627b8000873f13e4000411f823e0002090c12100010e6e28480008733143400043978a4600021cac42300010e4e28f8000871310940004387883a00021c1c69b001e33621b8c69b001e347a07dc69b001e2ea200bc01716b5005624380fa800b00544944003800600121b4c3f91aed0d9626b8e3a858f1a541634019803210da0d2c33503490d2e1648bd686931594563433b8d22394a196c61b23610c9e2d28a1686470354368432192563b82188c69117c10c0e007842885ff16bc09f42fda63204fa17bc4810aa90bc602f8d2e85df005c5f942ed871234d2065c77b01950ba6301811485cf16ac51c42e58d2a192a00dc01b14a10b8e00d893e85b713744ff42c39de246da139c27320c50b062d593cc8577167450342b9977e059a153c51107750a4e54e813685134d9c0ac427797a2059a13ad149021d09c66f8812284cf2fb44cb425789fa0002127c5050001091616e811502b2043c7248693245e29ea121c00f027e2eb44eb402b80563dc2120c02b07d908f60158734846700ac285422f8056493a106c02b191106260158188841300ac51140b3805602ca020c02b008100ee015803a840b00ac7c9420380562e3a0fec02b117907e6015915a83d700ac9b741e5805643520f1c02b2265076e01592f483a700ac93741bd805649320dcc02b24e5063e01591ee831b00ac7ee417d805623420b6c02b12e5059e01588ce82c700ac4cc415f80561ba20acc02b13b5054e01582ee829b) (ReplayFast.packedGroup 6 0x1a84183845a848708ac09c81410d8a05ec11782b7067e0dfc18d904518c608ca115c17b04560cfc117422b82721b142ff8233045e009415e8117162a061c08383250bb60adc1bd82791ca2355a0b7c0db09ae0a2a09cc22f048608bc0bd8025057a045c2ed820d27a608ac09c8ea1051a16ac5ae856b05cd04e614985db056e08bc106817b004a0af408b81eb04564f4c09c828f051a0de401a80db02de0d4432383ee8273176c117820d02f6009415e811703d608ac1b98139006a44c41608612827306146aa80db049204e40b743738bb608340bd8025057a045c11593d306a3112c173c03d0b560f22149c5db056e08bc106817b004a0af408b81eb04561b5c750852b051a1b4c5a4803d1b4108ae09f80390aee221c40d8883174635c40078025057a045c2a9820d026e121c68584df094e09c20bdc5db004a08bc11582bf0486009415f813f001e009415f82bd022e08bc01c80830102154c10685ab00ea09c40bd864321b905ee240803d0aee221c40d88851b1a220c5d18d71010605ec6858279094e198c09b847507b2135c2034243962a0c940c4422b8aa6176c012820d045e0adc3628223057a045c2d5807504e208ac2ff8b150466041c0c3869304861a9c12b844f026d095e01e808300520f6426b811502f6385c2038e8104f21e9423a845f0cbe095c11e88488487061c192855306fe0ca484c8145095e135c70b422b8bb6003c09f81411b1621f456a84e1208a061c361832906360dfa100c13711460802111c2bf00490706194934c80c73e241ed838715e900c608f83d2804b05347de820d045e0adc01e80250062260c2d281c109760dcc03141c1829a3ef41068031130600a414985a5004a0c1c11586c505ae08bc1a78553058207cc1388095001e26248c28d0119f62d449e086290c4e43043ae4095864a280a018c025029a3ef411586c5041a08bc310803104ea16ac03a82711b5202541498351063a262204acfbd041a00f411782b709ae056c04a8143104d056e06d81852512056c1cb816e806315e42a9831d1bc500960a68fbd04561b14106803d045e00940b88185030e00c401484d71306188404a82750a8207041d08ad3078a088c20041c1845605347de820d006200a41178025030a061c4c186c50c4202546f18275048607044bd4243829a3ef410680310052260c2588242844711d466f41c1947a1cb452d40959f7a135c106803d045e0adc2d582e7201202541e28035051a084c7c1866e806308bc0a68fbd004a061c0c2820d007a0adc01882c10b560b9c03083f9038100c60a68fbd052608bc012818502e208ac362820d069e09d4337886910c221ac5298ad51036318c29e823308ee088c0a686211bca00c47234025829a08ac362822f069e12ec4c1862109b609d42a08025052619bc723886910c2294c56a8de50c6600c65b386c6804b08ac25d84db1bc6260c012814d1f7a083401e822f056e135c089803101823f046ea914b065209d40a6822b0d8a18847de822f092228f47e082330e5a0e6c349908f011e224444788931fde353438a8d8d07c900c615b814d1f7a083401e84d7022608bc145822b0976136c6f180250d8a00c4030914b0652030451e8233178a28a2018c3af0061136e25d8025029a3ef4106803d045e0adc2d582e71072070426b828b012a470a0e0c20d0b56053411586c5130618847de803d052601d45d69241038219946178da6897705347de820d00520a4c117866f10c22e6c26d83c5274e12ec26e860089b705347de820d0052169401e82b709b613748a080810885136e0a68fbd041a00a4337886117360a4c2d2803d056e09c492081c109ee3c4a012c14d1f7a083401e822f056e0b6c13880250cde21845cd84db0b4a00a41499241274e070478983c509ef100c06183a121220fba26dc22b029a3ef4117820d05b61b1413a866f10d6206c4308ad510d2294c6c68863169a049401e82d7115e0d3c15b89831bc634fc310931b16de37941dd8f0b078a136c1498e470d8e055c12d836e89b7135c08987a500022f9421d8400804b05347de822f041a08ac362803d056e16ac41c84db130605ec310866f04f221a46c6866108ea13dc14984d70516101c06d802489ef05347de822f041a0b6c138822b0d8a19bc4308ad50c4236a47248351046626241dd8f8889eb0e542e844db829a3ef4106803d03820aea265c4cb16d50fe642783f8845705347de822b02e2136a275c98309cb19bc62e8a5b10c621a40d387151b1a0a5226dcc6b029908ae0a680390456029427284db0072083411782b709ba031c9f0828b04ea08cc06185430d2e13ac25f829289d74a4c153828d068a2bd41bd44db829a08ac106800f131213ac26d87df04e913ae01c80a5029a139613884298902461424b422b841a0adc70b84dd09ae08ac14942439f7a0a4c26b820d007a0adc337886310d62b7440d824284f7125c24e8481074200e42008efd0d89090e29c81710226029424b866709022eb46af422b829a3ef4138820d056e11fc337886310c221ac56e8b9b1036125c7898539014a030c0b883ee844715c44c141e1823e00020e0c475045505ce2438695220a219c8c491351ebe3462065c1f3043a070474280cb0bb619cc434886110d636345298ad517362d1c40d926303c205cc58b8a3e82e7176c111897713b2))) (q (q (ReplayFast.packedGroup 6 0x3c0b380e5069e04dc09c90af05321a8c67d8b0b02e21ffc06041398fe22b746b88b9b102a12ca089c105041a137433e8223004a062c01c805d027e003c082820d007a059c00f822f056e09d42f780e71106221443e8d4d195236343e78113096200a49498115051a34b42a08cc116be06740d38d0b071a082c24781bb0995044e01c813f001e04e400682050a82102c4748114804b088c012823300ba135202cc257022500962d8822300ba04fc35d800f004a059c082820d00b212c401484d7037204542a9867d0c4209c435f8891111e32a45858be119b202b441987170f021f6c3ea820305320a5c03a8669090623ac0e6819b0b16086c03783ce80eb35c43aa933109350166111813700ba04fc082820d004a007c03a84df04ea17bc02c8cff0c2e0c0203ac223026e017409f800f020a0394012822f069e09c423f8abd092e4c9414c8cfb0d462ebc149405d845e007c02e8af50d6e01d4082820d007a08bc15b815b1baa0a3c0b48239076a16945ae4169845e0834082801f02b616dc3628dd505b601d413a805d04460adc178819d02d206140e08541040a3dfc6c281148383088c117820d020a007c0ad85b70d8a0e6c34a807504ea070409b84871f361d541bc8329101a339c11a41c1805228f40da8c691fe105a61cd86951baa0a3c26e8af5007a452c0e0828b02d21b0c8a08891147a35340da82050abd056e02e822f0446091c362827100ea09d4117805d0446083408282b705520eec19383af02e2083402e83bb00c2007c11782b7020a00f41478075064e00a41da82f1033a09d411181150c42135c0ad83c90cce1afc5b0889108ea35346b88ca91dfe09ea1e4c01f045e0de41e48aed00690c9e117820d00ba0eec030828f00ea2bd4082801f007a088c15b813708fe0de419383b507b32bb41b943c9877601840418372864f00f42d2884f049244b401a83271aa90aa634a848107c60aa40c38145022a0fbc01480c3026e00547444075845e017457a8223041a041400f80e5004a0d3c15b8553058216ac03a818900c209c43628125030e063c1dd81450d2a385c1f784d7018604dc7448b5117460a4c5c24379844608cc1028c630d263a7202ec379045e017400f86df031d0ed68329346875f135c01e917e86f308bc02e86df0d8a088c106801f0a220e64222844904e2120434a8379022a0aa4663810e86f3088c1388105041a00f42d28029080604dc1e280151f4d0176111822f041a041401e82b706f21444222844904e201742d28029109e100c23d8137078a00d45d08185014a0fbc0b4907680bb0de402e83af17b208ba1d7c223022a14441388399003e08bc1198d7d08821b121bcc22f003e32d21b9c21f10620cfc1da89f086a33f2424e4221844219042e94325920e3ff437a431b8c2e041c180c5d105eb0e2403d42d38c52117215fca131bb2117435f42ab855614ec5b08815102618a43138b0b15aa2f846c58dd90e390aae7e783828527284c6ec86bf0c4e1d72124c63b09e907ae2e8838700c1007e00f810482734c7c09b4105804a3ef42134059890e16c409f800f0d3e33fc685833b10fa185c31486270a8a102c56a88f51bb210b44fd401f844604e413a85db004a08bc02c8039003e08cc3068205020a12c402181eb02460a9c123caf5031107ae08a86190d2e059c2488481047a214c3af866b203e32444178821100a0ea41d38ce303fa38f42af87dd055633c476786f0820b016401c801f04661a5c1118139040a183415b822f041a04dc243875510a6349440b87f10ffe415401c8487007a030409184dd03120a2c57a80c3088e4c3c72640c1890e3c4c24b80c30601007e15b822f00b2030436f8a05003e061c8a240c184460adc117820d0272016401c816704ea176c007813f05ea039c441887d110e35346b88ba30f9e206c08280c109ba135c1388137001a16a46884105827e00e4073888710364152060c039007a385c14580c1026e4504243834702d6214c72a85410229030601e85db0052030408a8529252633049e981eb07421004261913080b31b14111813904ea176c012820d045e0adc02c8293049208cc0838de1040a0aec1238481090e04dc7f78c63005222444478893022a32a438a8d8d0209091e01e85db057a048c26e839b085e129403083a1051e091c7328215041620842d281bb1516379408a42bd82ce11fc2428483026e00a408a83190b0e2d3438a8cc10abe32ac0d382d311590aee692888f18c50926117820d004a04e413a82230d8a016450282db04e2090c14981670bb612041548115005204dc124806714e6005440484311a490aa62a086211d890a4e349869502b2090c50242498ffe223c63186c302b20aa45028f1305b6048a02cc1b90b4a00a409b813f202e003c2ed805918ea19a43ff888f165237643618c8f10de0aa45548fa109790166306813f001e00f42ed82b71a22048c26e82491092223c35f861700b2085413c828f0cc6185423a844b081109265a68b0b0e09090e1dd822b823e01ec1c480008273009415f813882f700f49e982ba8227135c01e816f022600d40608143107104e609c86c5004a0af408b817b0bb6083411782b7045605041218185030e00d4822828d04662e7c09f800f0d420c1c19f837c848708ac09c8141027e003c0bd85db045e0adc121888f1616) (ReplayFast.packedGroup 6 0x407a809882ef05e429e415d853629543eb40f5899e03d48b2840f0d9638ea07ac2a70a5205fc01c40e3834e0a5204cc01f0132000409b810f02c600e424880e3022a05dc0ae814d090e1ffc25a83cb154e3a2441788150f5245942a081670922295c60687d71a82034c191823901ea045c0d387d30c2e137456b80071fc607ba0aec4910002026409b80e302ee043c08a814d169a4c6c0b185410072121c0b3815d150a369c5d18625102e09d20aed1650a82058c01c83c518a6045c26e8ad71b1e343c776816d1baa144c28886ab033a00f410f828b0496101c2008207094605720bbc10f022a150401c8487036a056434b85f90ea6407c4178849148a20fc1f281fc81c7043c0bb8159040a00e434b8137090e053425f8c1118be03341e2816d022e1694071879c8133000401c8491045e19cc431886110d62d3c506881b0132263c4d880ab046605dc4d9897d11761f5c13ac5390a6e4d6c23c8178846726d434b80d082ef2b2c14c40d1936222ec5a68f27136a47946928c5d0e46001c24781a707490266000822f0ce621845cd8a0d10d2294c4318b4f007202643328697156e08cc06889931392272c4c09165090e12d42908d410b0a255c30b84dd15ae343c35581ee81a30a240008233045e19cc4318b4f01322adc3328861173600e424384b51d1221ac40d886914a62d3434d82a901a202444bc81a705360c8a068c22f0ce621845cd80010072121c25a83cb154e218c5a78ab70d2e1994744886b103628344348a5310122d3435d84910d363f140558275008e3bb40d380d10be229d437d87e50dde3da40bb42a9a2ca121c25a83c51d12030c96284dd15ae343c6c78eed1baa1aac154896e85130004119822f0ce6218c5a78099156e00e434b886117363a2424384b510d6206c506886914a62d34248899713a60f2c13a82888467000401c80990d2e1994117867310c22e6c24384b5078a21ac40d8a0d10c62d3c14c89cb132e02ac7e28985139600e42438b4d181a4b0c26e8d8f12e2169401e879d08860e84228855d046617c49184099800208bc01c867310c22e6c7448863169a02645ce82d9132627244308b9b090e283443189810fae303406986311a490b660008099045e19cc4318b4d173a00e44308b9b1d12121c25a8039090e202469285411306034c3cc84e6856f08bc33985b310c50a264c2872d09d50266117867310c22e6c0008039090e12d41e28e8910d6206c50688630af20a645e080991326272c7e284871012260460680d304cf292439187cd0dea13c43a68118813300e424382670ce6218c5a780ab007221ac40d8fc5090e40644308b9b1d122f042bc88691b1a01545f68545130a026403d83a312e210b414442a9833a14e429b821f007a05c423a824b0222081c2034299a57a18e48758bff03ad09d660680d3083203d20e7c389039d07b628983e8800302cc14c800080571afc30b81ee800307b415b816302b2081400082751122225c3cf8cad0e0e056434981b502c6059c00f81e5029a015c5bf86f311fa42b4061848f1582045401581cd0162289213ac69304bf2e9c0a64001899e0e6c13a800083db0a6415b813702b2081434982a9112240dc09b8163073609d408b8c33029902a612f8b9b15aa202434a8487150a461c595886f15520b4489a85790af64824054901903d90b461c884e680033f0400084a8856f0a6415b4275885e42ac13a42b7845e19cc4308ad5260a1a4c9838104855b04c4150408381060f9a154c1590d260794361429982be459202dcdeb05a24732008c05b063e004202dd35900b60042000cf8f00010a5e6f080bc851711f421d863f0ba90a260e785a526c60f8213dc95b05e626d2000c0011e060f4a13ac15f0d6509c64da897d04bb0cbc8474257972a131a123c6951dc508ce0da89cb0466024c2f885f311961c5c399834f0cde21b43838861141a2614144832b177a060412382ad0171091e168866f10da1c1c435881b10c228344348d8d0be617c44658841239a25c4185884326b608e41578b3904fa2ef43eb825d0cc24da44e9847509ba16941ff423986561a62119c66f10c62b746008038828718440a14097a3f6043c0ac81b5022a186404b414380c2375425481430d6d082e34981150b620b7410186bf111e08f41cc81150b6206d401c818b046622446548d4d0a92063c304810f19a6157c6f292fb02da06740dd8279007a0b8410542338072318c0c542239c92062a101c511085d05be15d818a82b713040c54105a19e041418e90cf020a0e6c35d84910d6e176c36186c7211e05bc3328667030a374c2bc81f316b237849328203067e0e4c0ad420387361adc0e0839f00f6073e1d88d3a838300045388304830b0e6c9ac81e107120b620b7d0cf07361adc2ed83d30d76124436186c7211e1994333811f162a4d6493282dd0af22d646db815b936a19bc431886110d62d345cd881b0aba12d4089d1e905d904161cd86bb02be1acc183822f207e473a047c117020a0daa02ec18b1f16185c0ac869322e64b4c08b879f033a45a40a64025866a18d40e7808e803f088c00f8105041a08bc02e800f027e00940c58039022609c4240815b005205a40c28d0b02de06d20c2c1150a9205640b7d08b010d05a60c2816e82b7017415b822f041a041411180250316044c01c813f04e2)) (q (ReplayFast.packedGroup 6 0x15c0f3c76112f5015e00089a312f60004059804700ae185c1628e3910d22c6400083dd22c605fe5ff805b83760c0202bc99f12f6185c71a866f10da1c1c43086290c4e22dc1978bc9058a2e9c2c0818d0cca199c169871f024a079c53a804b02fd011e02381fd022a06d4059815f02b2016c1118693111e1c5473580010246152485a8056821b3f147ca883280af035c00f805680b7011c0ac81fd022a02cc3498107036a00040b1810f06320434258805b1122223c4498d4d19521c546c68e6519ea286c97e81df14d21f743c19030821b056408a85491c92043444741fd808e02cc0fe829f020e016c4488cad112636340da816318ee05b455680291f1607940a681bb04e6443c20f82b4853f016c44a881b112636344488ba30166011c0ac8107036a00040918163026e11fc7e2816703be0b5432c8899114605320fec0b3008e056408380010246058c0b38205021e016c448888f112636347b1816d021a00a44938116821b1a4c0919311026d016e02381590166041c17c4047985a218456a805b0166011c0af80d702171a547f8405b8cde011c059886115aa016c6f58ff080b708bc059804705ba218c5a68b9d10c22b541d781a11396274c98d8b4f167e3c3c6e98333066222641ac404782be011c84c805b0d6242ac22482a880b7057c023822f213202cc0008b150776016c08680b280b74ce4123404780b602cc000869b045e042c023867310c22b541da8f35085619cc435881b10c22b544348b1910c62d3c56e8b4d0bba17c446582cf04e2256c3338fc506d21ee40fe404781660bcc085822f0ce6218456a804701660a7c0d08996853f21ac5a38863169e2b745a681dd0aca068448e802912b509c65a780ab15ba481490f8b29246621fc44e88ef2649016e05983af00b6043634a8481045e19cc5fa886310c221ac4048ad51036433c1c68f35016e0ccc79982c71572400a02dc15f00b6035e84c84b707762c5202dc3af0166000402d83bb07320184112822f0ce6218456a83b5045e19cc435881b10c62b742bc8271084a0c8c638853716464f041d3832d1066464c28c405b875e057c0598001078e1ae41178307215619cc216886115aa0ed4117867310c22b541c680b310c62d3c14f886d0e0e2e6c5068add0af209c4212836108fe3c4c9e0839f069a04340558a7505da016c39b80af01ad043634985e9021a20ca1a6c29f189e1bcc8d580d3035a069c1a643c7875e00042ed8270876b318c4e5438d81663ca46f586be84e302cc00f838d0ce6218c4348861169a2b745a78d8d15aa2834023827108fe3a449e080ab18c612e44c2858112150ebe059800102150e7e05a9025078e18ba1cec64910650e4e2409324871b26346f589971326263c293897886f3104402042e780f60ecc173436b89c639042a68ce50de90cf634a87ec865b115428c420788fe058c0b381e5029a29b48868a1911fa034c103432790fe1c7c4218a7507523302191c43918e10c7e1d388a48603259c9428dc2859f17c42f982ce85f307946d742f385e6058c0ac810f065a05b2179d2071d0e042c4318861169a2d3c56a8c63132e272c4b892b5015624640d68fdf074e151c17782a485db2b548dd9205243e48c2085c10b134d0b663378863169a2d3c055886115aa2b7490f82d318ae02dc05783488553359496e42998e6e1c7c19580d6850b308c31b427b88fe009a12ec71f0497247c53a865a83d7120474841e794ea210c83f8c50831b28140f5403180621adc17c83d2821708bc3dd403180622c52023c9931396274412e898080030004023816304960efc08585ff1f0a064442d819d0ba605b430b908b031a052c0a6885b02da0a140f9811502ce071c0f387770eea1de45a78a0d10960a843fa87d712461982085c1f3022a06d40ac821d02da43d44258ca908e5015e0c58e49112e1c1c4488cad0f3e058c0b381e5029a443402b81cd215a02c2023c001045e011c1df8671021617fc7c2885b032206744b285d30c2e25e44318b4f03e6265445982fb054a263c0aac0a502e9042e1178047000207cc4ca867110d2294c4cb821d27d101ce23391c4808f092c117800100e617fc42d83bf1f0a06743388869052a21845cd8d8d10c62d3c30b84590b6200e42a9869b051601ec6ea8155073a089455b82a50616105c0528f7b09ba011c042902f18ee11e42fe407384f60004125821d03e6434c01c822f0aa61a6c14c8dd50a261aac11280730ce621a452982d9021626d49b28e28821719cc435881b10c22e6c4348d8d1f8a4234553853708f2042c4658971246217f43128c76821719cc435881b0a6e11e44308b9b150a0f2c553908d1f8a21a452986970a920aa408588ab12850b664e9896f13661a5c154407382ea01cc05e42a98ce221ac40d8861173621a458c886310120a147448fc50a722a5c29b8c8d1d4e11e43a48004853300041df822f068109ee000824b21a608bc3538fc30ce621a4430886b14a62d1c5cd821d03e60efc01c8f6b095a137405280e9010a09ec92889b305e6256214ace351baa0a2e2ff833c851335945f340eb814e0314075424b88da0002103c54517d107f60148970800f12342478c5d2226069c37787d1000d05fe339886b1036218450688691b1a218c5a684b90aba47a448540f5982204da04ccb9b007203a421092c28003) (q (ReplayFast.packedGroup 6 0x8bc339886315ba0e4c2bc886916320ae40bf819713264f2407790971e6a12540f59019074e0da417786ef005208b40028964832f19cc4318add072621b4383886b10362184506880910d20ae42d881df130242346928f35092a4d6c142838f1b1a3f2448f81b70cc20b8c20d819703320cac13041df8ce6077c431417f8ce621ac40d88611736218c4048add13de07d40bf898f0b52139a0fac86b103621845cd886315ba129c4d8417f8ce6218c5a78add03d602ac80c854501430bbc05082a480b718e4117867310c22e6c4348b19131a268c0bf899f1496016a0f3c639254e00ba0bfc63900722a141e2817f21d5016e2b8805b22c5001e0f391fb045e008401c867310c621a44358add169e294c40d800709022a841c981f50d2e265c4c289cb13a63cd424a908d03a207ac1d3935b128507d6010803903ce001c24082b683cf08bc01080390d36079c003848103ea1a5c46589cb17ea3cd43398385016e02d443188691b0600a45a6836916320ea43dc897083eb008401c81e7000e12c4240822f0ce60ae44318d25163a19cc435881b10c228344318add090207d44e5898101de4f24846872314924d6c79a86f50de221bc39c8fbf201907d633988630902077e6928b4f15ba151c2a281eb01560bbc0774007845e008401c8001116e269c4d181df0ce621ac40d800683cf15e4117802100721aec0008bcd03be079c34b88cb132e272c4da8bf5167a3cd433980b707520e9c481886b0a32375c40d83090a6e1c5c19688a483cf00040108039045e1aec5e681df03ce3c9c11786730572218c430886b15ba2d3c5cd881b0726129c2a181eb130a265c055809c83cf000401086bb179a08bc4f741df934e268c34b854313dd07460d78309189d06361d0835c804726944b3921b27ae008a0afc9a5134e22dc9eb81df04e9051e16a908d10dd043656e8f6115ba120424a83a7203203ce5fe80508167102c6a7405189022b740284057969a011c2a1923311d63492028c809092e037c80140478bce0e72010c0010166057c01081630246011c06b848101e60532023c02100a2045400081230166043c91a804702be015c0a390ab021a0eec0f085c90d71051e1cc8aaa821b42ac023815f1b810146023815f031a011c00080210246058c0af80b300a222443a181470d2a07d431e8d8503ce00840b3816300a222445d18001026e048c44a881b03ca1e7c44b8707003e42b408687db1f4e15e40e8806f14b20f420e8c02102c6014444a881b02ce011c059814702be07d444881e50f3e225c383801f215a3f146c2814b0db1051e02888911ae2008408780010246058c0b380b303a212049e48147022e00a40b68a190299074602888910e860084000812302c6011c0af81d100ae18f46c281e7886a0bac21b41d180a2225c3838895103622445d1879f0042043c000812302c602cc09b8fc51f2a079423f8167029a007c47e90ad01390146010805101660794363414782461204447880909ce400c4488ba302ce04dc5428f690f321d52028c021021e02cc30b86210c52051c448888f101202cc0af8047004204540fa8001024607440f3848109ce102c1ee916317fe01420f3c04702be015a0e8ccad026e11fc80e8206828f02cc0af80470c2e07d401080b304be058a010c15f008e00840678617045e02cc12380d6819f17fc3578ab3028e174c2e8823b14ca0182010c0210166000434d80cf116626344c98f2d132a19bc431886910c22d3456e8b4f1b1a294c56a822f1bca4c6c77186c70cce024412d9325143a069c0d6876f0f260a1c0e88661066e2262067c02101660004117867110c621a44308b3f169a2d3c6c68ad5173a07f40f380cf13923c3c363835927660ccc111847710fe226448f80190612375a111c4791199033e0598021045e07f43388863169a2e74435881b10c22b544348d8d167e3c2c06741fd800202cc0238021045e19c44318b4d173a218456a815f0c2e3de431089c904e207d634a80568043011c0af8021031b16744084021800200844c68993008e057c059869b12f206346d4822f03ea015c090c63d0c7600d421a812105ea093a0fac66f10d23634785886b1036218456a8863169e2b745a688b3131e1afc647905d0b024f0404881af06dd063601089790cde21ac40d886115aa218c56e804702be02cc30b8001131a015c34a839302f34f240bbc2930a71015e71a818d07762aaa010cbc7016600840fa802100ae02ca067c6c706b23f14199833108ee097202bc66f10d6206c4318b4f167e0ae436383591f8a0ccc19880ab11310086059861700ae19bc431886110d621b40108a0d10361c1c0678981254e1bca067cb4f016618a431380cf115e08bc13880ab0d7a48540bc8b92819f18a4313832f058a033c2f985f10ca60d8c15c8178819f0b141978b4d0c52189c2b280ce804302cc314862700ae218c430886b10da2b745a7881b0e0e05dc4c089b1065e0b142c08f95004242b4915417790c62b74111886b103602cc314862703fa17cc2f8865102ed088e59188ba83fb21ac40d88611736218c5a78b4d0166189c2bc80010aca07f44be93a705b202ac332810d0aba1f6c75241fd90c62d342b2886d0e0e21ac40d8861141a18a4313832f058a033e1ad8ba71f8a1994755855d056241fc00d810d019e1c7a02bc0b30002) (ReplayFast.packedGroup 6 0x1ffc40a8f95074504f656e80511ec22ff2079c69709021d543af938b101a205c57780778902125c0b3820f08dd002e005897900020084117867310c62b7401c800b131a1204435881b26b6425c79a815d132a218450680070bf2265c2ff81d100ed02fe2a680878de2072a03bc67310c600e424085f9132e088456e88b310d6206c4308b9b141a21a4529855300ae263c750836480af2a14253906907962824401807680170084117867310c62b7401c813d090212541d080ef015e21ac40d908d27922d3c7878ab710c22e6c506886914a636340ae80070aa61aec07985b10bfe3e140ce82a1060e0c240af800b1a4a05fc02b897d00f602fc043417f861242343eb86d882bf19cc435881b26b6218c56e8481092a03bc05793c910c22e6c50688691b1a260c0fe828503963f2442140f38ce6218c56e8481092a03bc057886b103642344308a0d10124d6c07985f9130a1f5c0bf40f381e6274a09ec15d00022694010822f0ce6218c5a78ab710da1c1c435881b168e21845cd8a0d10d23634003803912f61f5c0af89a70bfe06fc8e682a10dee06749de820703263e142a580eb12a20724110813c83933f140e4413d92f6267c09e8ea106521b6c84580db07d60fd42644207800e00040ae822f0ce6218c4348d8d14a621ac40d8b4f12f6218450689a50fae057c4d381bf054206749de85ff149e081c30b841c840f16142d592e483932a9c6a08f7506a506fe000815d045e19cc431886b10362d3c55b8861141a26943eb830904e9057e2d8815e82bb008401c822f0ce6218c56e815d15421204435881b10c22e6c5068579000e154c0df897927923cd424a81fd26b60e840e489970d2e292439181e78de2077e0e581d184d214e20e5c7390b2d06fe0108039045e19cc4318add02ba2a841c9848110d6206c4348d8d000e154c35d80ef211a02bc24a83a1039206fc4c2935b0d2e1c8c69285510de21bbc43f846304fa187c32f847905c506fe07780af0ce6218c56e839310d6206c07981be8393001c01085ff0c720a247c241bf8ce6218c56e8481092a21ac40d908d1542218450688691b1a15e49ad828507423f2448f8d950cb503ce8468add1542120434b8723149203ca0dec67310c228344348d8d10c62b7425c82850a49066619185fd061233720c0c4810ce6218c524867310c61c8c56e8aa1072612044308a0d10d2363479a86ef0302118c25c415d8002001c4bd819902b9066e00380210c723e2a0ccc98d191a4b4c4a841818dea1bbc437846320c103ae0c080eb177a1bd443784770a7905760108001131a22dc117867310d6206c4308b9b141a218c40480070af200e435d8bcd133e3f146068e89096a034c1e2859d0b1e18e44d3869704cd011e11e8114800f001c0878047004200e40008163022a048c2408167029a007c0ae814703322054846935b0e3e066c419832715ce07aa0cdd31b15b607420ccc1230902051c0ae854102ce2d3456e823d14ce4c6c7b0849514ea006c481878100b7073410d819a808f007c01080070002048c02d87a90ffe20544248039024612040b18147008d065e240814d028e4d6c8468167026e4ec429b8e89096a045c23a847901a60f1401e8403074231c43f887fb0f9e2bdc0e8871710662aa43a483d1072204642744147816e0c2c6bb4047829a048c9ad908d028e15e4087816700721aec02385b10c720a14785824b0e3e458c1958b3a808f12040878167036a056410290610d2e1c7c4298821008d051e0a6803902464d6c8468579021e059c35d8137276214dc7448fa708f2034c1e281470b6243ac14281bb04960a64886414782464d6c08781b502b206f418f814680b700e4240816315ba0e4c7b08495021e240c5a78b4d029a074400d85470abe176c0da86390ba6085c0cd81bb037e16442d2816c80af4d6c24084951d123ec410789f503960b8a005c54b0a9a1bc40058b2f0fb24f0a017cadd07262a8434b80568033268c4d3809309c9001e01080010d36001c11780390ce60ae4431886110d62b744048a0d1036006402d8481005e264c4c089c901de42349ad87d71e6a12540bfc71910fe1d3c06f82750612375c0d186f1071613a2055ce4109e63492017c67310c62b7402d839309022d3c0f5802f132a03bc24a8a670f2e0422017c67310c62b740f58393090221ac40d886914a62d3c0ef86650156423479a8495108e0e9c9ad894311ba260c19581c9005d016e4c6897b134626943398861141a1f5c4318b4f03a221ac40d8274803308bc339886b1036218c5a78b4d10c20ae401c8639003212044c6897b13463f14246848f090219a49ad8f9503a2283441988430dde23ec11c8003034e03240cb835a803308bc3398863169e2b745a682b900721aec02d839302fe3cd424a80191326240c04840198ce6218c56e8039092a0e4c31c857910d6206c4308b9b057242340cc898126b607f44d886bb0b6219cc4308a0d0af20a14436870710d236347e481e7123e06dc11c83550032375a0fed35b092a2a147d8820f16110666339886b103642344318add092a3cd407793c90cca0e4c2bc886916322d3c5a68861057207ac1b483a7120602ac41982ef033207f49ab87b90052258a0fec19718a106663ed867310d6206c4308b9b26b631441e893a7032f176c2e9935b042e1c7c0e4872682ff))))) (q (q (q (ReplayFast.packedGroup 6 0x37640a1408b87360942036c67110c6218456a810b048e433c6318029015226d2025c06d130203444b682c91186004407291c110c621a44308add169e294c56a8a0d009603dc121815113462724090862117aa38f433286690a960d2c19a833717064c94043871f0f6603aa025c04b01e2268a025c6951dc6185c025406d803e0344000834f0d3619c44318b4d169e2adc0368963035a022c1218151130602445d6408b8ce2218456a8001069e01be34a90cf10ce1182036c01101a219c4435881b10c62d3c56e8b4d01ca00041a7869b156e041407b824302a203e4333808b242a0244992817f035e01b4037836e82ff199c338886115aa21a45298863169e2b745a68001069e1a6c0489325035a06bc4b7862105360c9c19b86c681f319c44318b4f156e218456a8b291426376407c81438e3e21fc3d9814282a32814000818f04920e641b9806082872d3c56e923311de4c9402a80eb11cd041633880e50d2a4b8412380f10c2e012c07cc00512cd012e0ec8250800b19c44308ad5142621a458c8001069e1a6c6ec81ad10821c7c87681310f660c5c116804b0009034600f813d0d2a0004008834f0ce2218456a8b9b25c2034469f90cf10ce0ce40ab80291d1225f2068c67110c204f4008800101e2034407040f190c22b54028886281a32b54000831d01ee1a5401582db1409014634a8dd9057e1d2c02840278ce2218456a8c6312e1004606891c110c62d340088027130202169798984804f03448e08863169a0044435881b10c2283456a8b4f0002009c0ae80de804f03448e08863169a00444308ad5169e39e41da81050652000418e8ab7004e0e6c35b8c630bb637840e089711e0a3e3c61a4027866e0cd434a92e1048e318c15f871f1c5a25c4420887301e1004600880d11cf219bc4358b4724c621845cd8863169e2d34000834f0d36050c04280f902a2254c4ab894b0d3a11fc56a8dd9004d05469d8896904b226c20a1c98112f625344b180b5108103e606880110cde218c5a78153028639e44358b4724c621a45298add169a000418e834f0d3602140bf86650cce03e40908ae90d3a252a090c9c90c4209b207cc001063a39e40a88afd01f20484480417f82a639e4337886115aa218c5a78ee30d862eb430b832901f2458c4b789c9035a45a44ac40f983ae099424f80f8810b19bc4308ad5191e21ac5a3926310c62d3c5a68001069e1a6c4d1896712a24a143d580911bb22ca404282be828703440088e7925c219bc4308ad50d2a219c361886b168e498c4318b4f0286268c4bd896712a24a1415f83370f56021638f88e701e1004607b800101a24704435881b10c22e6c56a8863169a124418e8e79069e1a5497086c310ce00ac2ed8011010a25344be90e50671021634a82bf010a1f4c0a389571a8226c20a3c1ad1e0a47a46f340d1828e03440afc01f0ce621ac40d8861141a2b544318b4f000203840aec2b9003e318c4c2895b23562a6c65b919704621c8203cce210ae2403c03c8389049d051e068800101c204f40a1c01f0ce6218456a88630d2a136402886bf0e960b4a09ec12700020eec1cc8a0500c2087c1ec412780020c741159358823b0e6c21e41198b4a0c82068c11901a20e6c0c78de1197201ea068c01f0ce621ac40d886115aa218c2488695023a1afc86780a901a1047626782a7024e050a08cc001063a061400f867310c22e6c56a869500221afc30b810d0c4226cc24392c4821b01ec1eb8bfe8023133c0f6801081ef000418e818481bf037c4d140f3a67236a2075c001069e1a6c05791e3054608c418b40df934e03848f3408b904625ec4d28f7915b1008633a8861173634840868862801712046f6400781a63a22000c0df000e17fc01080390002002c0918481029a058c00f814702ce08840758d77016a02bc08b813d0f521f1c3ff8815109242349ad80f30096089414181b706be05c4194832b047221bc3a587e70e7604640ae84b103363a8406c811522aa1b5c36d82b3006a071c06d80f702da0474045415d809600e49ad85b1029a12040b381371f4e0f140ae8115255a0f2c0d18415189e1344274415d8c7216745ff8864827b008401c80010016048c2408163000e2b745a78495031a313a075c0df003e002c0a680eb0f522054424800b02c60c24079c00b02c6008401c80010246001c2d88481028e154c34d81670a6e09d423c86b5184617f432d40eb800e0084005816301be17fc23280390002048c2408add092a0e8400385ff0ada008401c80010b5606442b38aed087e3af47ce83e281bf002c01080390002048c0a68163003e001c0ac86970902051c0b3855301d635dc05a80af01e615242a78551022a1bd4378874d02ba1ea440a908d26b6037c0e584b102790576240816715ba2d3c0af8495189e1fd41d0819d119205b209ec167026e2a5c09e880d0ffe20546b884a681e712040ac80eb1aee02bc34b81b502ce1d4c3aa866b01e620fc3e4881715ee42349ad8c4f215a08a40d1832b06f22c6a075c6970902051c0b3830901e6153c2a8815d0962057c3a087a90f8e2054846935b01d6021c7b087f10ff61f3c57b91e302fe11e4206853f09de0d5404f82b082ff210c38d823910fe1dac15781c30361057e34b848115ba20247b080b109cd0576240814702ce04dc0ae908d1a56228a0aec481027a) (ReplayFast.packedGroup 6 0xc7458a86a7030e047c0a44095854a067422b85728063018c02780050076277c00f898b00420004170867310d23634529803113b24c2c50d81bb058216ac01e844d0422084c0ce827921da22d432d40318002013c03180210b3e0b045018095089a1adc0bd81e108d200c2031c04f01ca001401d89df1316007c01085530172018c4bb867110d2294c92881f313b102e634b88d7135a12040778673015e218c430886b15ba1c8c5248d25141a2e6c40d86f1094e4d6c0ef404f800a00ec4ef898b004225846a8886914a602e44bb9251009e276205cc00512c235444348a531b1a218c5a78add0076262c010855311ae077403189ad0dfe02d48b48231009e27649858e3d06a206c43b2876b11d64c9438d406380760874010403b803e008400280010bfe018c33880cb031e218c56e803b135a120424a83a11f0a159c43b843f15da0f8c19f8f9c8077001400f806312ee008401d898b11ae000451e82951376185c0f9834b13b1018e01085ff000a007c02589ad019619cc4318add090212541d08cc6807700842ff801f000a262c00089611aa2218c56e8b4f00c626b405e804b02a60c741458dd50a22087c1f88aed067e0f7c11a92df026a08fc1bd4021800a274446b898b003e074c431886110d62d3456e8a0d103600844ef88e10bba35bc6b38977017204144d680eb00764f0401489ba820b27444ef80e50742235c082839b09ba1292082c5c5169a17746b381a70e461084243848f03cd02e600289d10042277c0e98863169a17746b381a71ade007c470886b168e2d3c56e898b11ae258405c89ad0dfe03ac9928a3511de43e2075cb4d0bce19245a786fb12061edc07540b9800a274401089df03a6218c5a685dd1ace069c00f88e1074221ac40d88d70922022c1cd8341052e12b2045c7231f2a108424786ef0fa20eaa010c00513a2022c010813c8147218450688691b1a12e4142865a8043039400281d310d22c644318b4f15ba2d3400f88d70d3600844bb81ad10820a8409880a3135a07ac8f187b88147001401089771082007c0e98863169e06b4150813101ca21845cd8b4d11ae00041a7869b092228f44dd8091090e3dd402a9019017215140514021800a074c435881b10c228344318b4f15ba2d344c5801f11ae00041a7869b020a26b41c98481085202bc6c181d126b6240c08489bb01220082084c0e511ae12c401481cb143a2762082c00105c200140e9886b103621845cd8a3d13763a2406184dd007a4154088408b811604f207cc0790b4a0f74078c3971bfd022e002896113a2074c435881b10c22e6c4318b4f15ba007c4c58d41279226ec4d6808b12ee133c57e8fed13b1022e00289bb11ae3e5408c803b0bb600041a7869b063a042435b819d1baa002e10f82f0800b007c57980f101f2022c002844d044a318c00f867310d6206c4308a0d057226144d385370a7246ac13483fd11310016000831d01e2041407c801f0116002c002834f0d36063c58a8c63024a061c08f88cb12e2269c0a48671014a218c8e68b4f054a3e1c0d483171e6a2fd43d687b4820b022c0058001000a0b04226803d0b560b8407c801f063a035c0c78b150ce6061c08f8863107205245a780a5054a067410a836d04a903e604580cb000903ce000830715ea0a841de835c819717fc065800081e3022c005800507363e0205ec39b0002012c7c48af507820e1c2b3408b811602f400f867310c22b54631898501e2269a045c0bd0116001400f80df0d2a19cc5d6898301e2269206fc5ff0b3a3f446bd93bd0c760ef41d9887707be175a045c0df017a002c002801f011600f42d580290ce603cc430879515aa318c4da40df800a03462ff85ab1a1102f600f80bd000a07cc04540bd817a1a5400280010bfe47044308ad50d7e185c2e988771f0a0f0457a81ee817b0014042c04b0439018e05a80bd22d1002e031800b1cf219cc435881b10c2283456a8863169e02140684023804625ea068cc6302ba269a042c005000217fc04280cb824e11341cc8373072a0fc205ec19d08ae3e12054c12707760542042c00500c6002c73c867310c22b5434a86bf0c2e3f4469f80f11ef1018e0028063010a032a045caf30215018e0058005000217fc04291c110c22b5404583bf0322174c30b8e5f220a0e6c031408b800a00042ce88f8810b00147e1801182ea144c05e400b8016057c005821d0009002e008801f000a19cc431886110122b54025813d0bfe1a5435f800b0c2e114a025c5ff10b50046008804b02bd01b6018806d03661132036c0d700621a9c262404b909a0012008c00500222134025819d0366007c339886b1036218456a8863169e2b740028001069e0a84152830702623e2422686951b5234fc0bc8f78809700142d593bc802317fc2cf8d6508e24ef40ce8ceb060e3e24224806107760a446d44005809600143f989ca800b012c00880e500da000400f91c110c62d345a7800501be022c054808481172adc000834f0d361a4c9088090804f00bc4c24005803e47044318b4d10c22b54000831d004e022c1cd86b718c6176c4c289190cca2ca4002408b803e1a549708d6f000a2612036c04b0022007c338806d03422612036c67110c62d340008b4f156e01b404580e1069e1a6c05486670122069c0d78846815319c44318b4f156e218456a8b291426)) (q (ReplayFast.packedGroup 6 0x960028031022a009c0ac81b5029a043c008813702ce0774000834f0d2630ec01292fb048a073411382870f22251c4904027800a004400080270f82062a013c011000a043c0188115026e009c07b84870d15009e0028031022a043c013812280630014000815b000a043c01881b502b2081401a85a5029a0004083869318c622444478d4d195a2e8c38a8cab0b7e010c170803d0406137416d8f9f00c20e841478b810ac5010e0088579026e059c08b80cd18f639ec24587cd003e065415940358b4a001400881370002048c23f8035031600e434b80f517b634943af938b078a045c3ff881515de0e84170803d1a6e030201ac12308fe1aec349816e80631694002814d0062062c01a8043007a080c26e8f9f07620fea021c011026e045c06680f7002204dc1728617021900d60188005031616940a68011021e04dc091847f006a3c4c9d884b501a6045c1e2803d1b8e04f401dc3c5000a059c34a803704de4e2a01bc6950f32239c2739129057d00d600281230ffe2e8c448805102790046002800109820044002818b0016041c0ac81b5000200d401b85ab00760b8410584d7058201840c38827028a016201dc00503161a4c08a85490246053408b802302ce01b421a8c63049a224444788950f3e1c5440d916925fa465c1148720806f0014091859f00ba24da01ac08500230014087818b0016041c0ac80110246081434981b5003e053401b8115246a0aec15e8485006a045a01bc0050246043c0c58693005216941ee8117016a008c07883dd1c42030c807824f0816371c6558037107a1d0c07640358d26318c7f7888f112a3c0440d91971205008e2408bda80231244002800b040a062c0ac86930962053400882bb023a06d40ac81150632059c04b848f091a0f3c61d87dd039a1bc2008c0292231002e0118005001605b4258818b02ce007c0a680110246032c34a848101be045431081c70d7e2bfc6148891111e152c19b8cad1952202415985892006338c19e809f082500460118001147a17fc008818e80470014005816d021e06b40c5816700020d3c00f814d0046048c01a8115038e37944178835106e2d345a7881b1b664c6c12c82a5056602dc49e4035800a062c00580230246007c0b6810f035a02a434a8481011e135c1ee80351b0a036c264403587ba458c0dd90810bb2102c21d8be509ce100440680370ef207a2011c005029a043c0b68001147a133c57e827f0229002e002800b0246008c0688005031604540878027a46a04f2011c00b00520014091818b022e04f4010c69527921fc47ea8374801716c4002818b000205f4025810f003e046408a86210a82133c21e839b0d4e375434a86bf111e3bb40ce800a8033239c42180a7035e0a92002c0050002006401080271d0a00ec339886b103621845cd8a0d10c62d3c56e80c70d762f342a98039069e010c01183931ec24f2401a4043800a009c742801900021b7c0798ab28077000400286df0076009c74280210032031c2a98039069e008c0778481016e02d4057867310c621844358add141a2e6c40d8035808a4d6c2408495041e010a013c0050032000406386bb004e2f3400f80210aa600e4339886310c221ac56e8a0d1736206c01a853708f24d6c1a780e127920e4c24a8f61008601164c28c9f1305010e29c81d10eba060c80687570eb21cdc3e98eaf01b100d63e08000804f000400286df003e19cc6ad8001000a1b7c7508345051a21ac40d80010a7205c461e40218002001488f8367004e38441a3801f0ce6001401c80010032031c02186bb179a0d9c010886b103614dc23c853926b60ae44308b9b10d236344318add0dbe447c013803501ca15e42a9834f0daa185c64a814b008a0e4c0fe8b6312d21b3c4da404592f6267c4d384b51d121a5c524872307e60f4201ac01f02a619cc435881b0a7216740b887f90089009e00f8001000a0d9c00c80c70d76010c5e6911f0cae1b7c01c859f0ff22cb401a8161004e0b0c778838103fe07dc2b9893907420f14339886310c22b745cd8495150a267a013c0010dbe202a010c0010dbe18e406740198042001400081650031008600280211d0a000401c86bb069e15e4021867510c621844358add1736206c01380630bb61cb421285b71a8209dc2438093264a3a2424381fd0be624f2031ce850cea218c5a68065090e218c5a68dc910c22e6c74280631302272c4d886970e46292425c8a851d12349406986f10fba3e82031c863169a3724435881b10c22e6c74292b5084247a44c28971136a076c4208919114604c404e82810145009e0008367223e1b7c31c8102804300840138019800a007c3388863169a2e7403191fb169e00e400c84810852360c692807f0d2e272a03fc001069e1a6c3cb8090803300644d2406380021b7c027c7c10077303c6028ea11e3d009e010801f000a000401c86bb00862f3401885a50ce6218c01d8981004e25ea01dc03b0d2e108402a81f5134500ee4308b9b134e26d4961803d0f2900c66b18000804300140008165000a0004021836700420b842d284dd00fd008600f80050002010c01c93e10ce621ac40d886110c6124411980e9173600e42438d410132255a002c021000a262c00f803b13be013c031803112ee19c4431886915ba2d3c529925113b207cc4d6859d012a029468480d70002) (ReplayFast.packedGroup 6 0x349472081a7120e1fa402c91cd025604bc02a4059800a0124096812900ab14ec77a84ec804f0d3c3388863169a2e744348a531b1a01540008b9d1b1a150491b92ef171224640134055800200141a78b4d2636150401c85b113120a6c692848f00aa11e42f8891906924e0c33140558a821c5c38d89070f0e069c02d405189560294407400b80020064005804b86e2275a005c001000a28fc00c800b27023b8a005c005000228fc338886115aa21a45298863169a2e74585901b0706002c6ec8de2808f0ab41524019800200140238019009618e401c89cf0ce22c3c46d8863248a176c5dd880903e2437c2058ea109ce121c4d8404b800200140238237139d011e00c80390ce2218c58580e70ce2218c5a78ab70032001c24880470096309400086390ce221845cd803913722a141e28bfe80970004338886b1036218c5a68039246e44044ee92210abe069c0454047800219c44318b4d10c2283400c8039000e12444ba8d6f13ba18e402382fd1e0a19a40258989009f2b041fb916280970004435881b10c22e6c2bc89b9150a12e4089404780022d344ba8d6f13ba18e401c85db11d2174c20580472102458a023c001000a202445489b880330064021c001147d00660038019008e010c1b892651c29011e00380190ce2218456a80430002318c4ee4043839e01ea00cc019000a19c44318b0b19b22f8407380050ce221ac40d886115aa218c01f88c31086091c6b482d30ca24c9a00cc0070ce2091c43188610c2e202456a8b9b008600042bc8375003226e2021c809000215e400c89b91b6e2b040b580831c210066002848700322a1201fc0050bea236a00dc32f023500661688172800f0004003810f003206e4000813f024600e408a85410bde00040028aaf027d006600f8001000a001c087813f0bde048c34f88871036220c5d18d710af2006401c93c9022e006c0b18a0102da169401481968037000400280070246043c09f85ef0d3e220c6b8801900724f241a78005000204fc00a81170bde1a7c443881b11062e8c0b3802f003605b40148b37026d00c60028123006e05da00cc001000a001c0c5810f027e17bc091869f10fa2b544428d8d110635c46a68167005e05346ec801880371e7c6a681ad0062006a01dc005040a214a00cca13002a0064421834907521214798401b835a3c148f1801a805f0c4c0d7883a8033001443f82d316a63fe2003c0010032001c4d189ab15be215c01c4007800a000400c80071186273c4e4866f029e2c344318add16163d840568717006a00e40174035800a1204055402f8002273c4308ad50e55001e017801f000d00be00080190136218c435881b003e0004469802f0072011200cc01f000200644d583711345006600c801f000200144e7867310c62c2c7178be1015a491c01a89d1078618e42024035800200144e7886115aa2ca426c93492455006600f8007003e000404d886b1036218c469802f00720062017c0052466202456e8481005e07ac9ad8f351b060e9c37a87e9007d006600280010136218c919886115aa2d3c56e88d3147e2ca401a89891bb2284c43f88ef1d224c946928019007500d6000809b10c200d4021400b800a002a022c001000a19c44308ad525d61afc4f24043800e007201dc00111a6257c338802910c621a44ba928d169a2d3c58c82a11fbe21048f180b70f7100de82e81368057003c43140078ce6218c56e8b4f215200ac55b8006806b000400289e515aa3764469827b1371001e002867310c648cc003402b8cd2151c2a28e91014100760008988802b001418a80b717b9004600288d8801f0014692400b97062882003c0050cde218c585901b169a2c34967883311d60152002c00f0003001400e8015000a062c00380110bfe02f40058137090e0002008c007000a062c00a801102da05340ac8c63112232a4928846a800f00140c5801509220534008816d021e00d4005813701ee121c01b80010bb604dc0b38006800303dc34a8001063a1adc0158dd5111e02cc41840078a8a151c34a803b057e1f4c47380070ffe2e8c5a68817028d00ee44888951a9a2e8c40d8007074a051a01bc0f70d2a000418e8c610eaa176c448802a802b001400a801d8982000200ac0150aa6001409181670022062c00e800b026e032c34a881f1a26037c08a401d800a05640c58015008600140a6818b02b21a4c008816d003e00ec08a8037003900ee00a801125ad00de0918483090a0534008816d02b21a4c0d281b5022a124c25081c7063220bc41b8337008221bc5a7877f033e1c3c8b48f4c802b00140918001002a00e436f8481009e00e4002810f002205b472d8158802b00140878123002205b40a68167031600d4005813708fe00541218a0502a20c6c08a81c71dde37943408335066e20bc1e68a1d10fd005623f8695002a019c542803b006e037201ac0050022062c0ac8693040a06d40b6810f035a041c57240318a8e157a012c137090e125c0914011800200140ad802500220014018803502b2010e3498005026e048c2a98167103e318a01ac0d1004900c60428024804f150498d86830ab90096002810f0062004409b8001004e06d40ac802503160594002814d003e00e434b8487022a18642a080010246011c64087530cd6407c41783cb148a2bdc1d48e3d0c920bbc15183070311))) (q (q (ReplayFast.packedGroup 6 0x1c5c42187e30fde1d3c679804f00a2026c02b8e3d01ea074448380830de902860d887ab0de9027e0e68e3d05660324597406f80de00e40228fbd013e0ae4339886310d221844358b0b1012294c5cd881b0706028c2bb8c9b26b617d402686fb0e2e1fbc3a7804f136625f46798e3d01ea241c20a80b8813f0ae40378039008a3ef40058671007e044c079886b0bee177c18a881b26b620cc3f2805109320382037c043008a3ef4339886310c22c2c56a8383014602dc077898322ee02549a188dc809f04b47448ea70a710116027806f0122016c0138e850ce2218c4308a0d173600740e3929f0566055c0228039013e01542438aa71872003a04fc06f003a013c742805b0ce20114005802710d2294c928807f04d6021a022ce85008901be1a780e5009e083403788c7130625bc338801110c221ac01f80ff141a206c0e88f18810f08841a18ea10db60bac845406f869e013c072804700720834338811301e600fc434886110d617dc18a8a531736206c04382b9009a1f8c679806f01374d6c4be8969038e1cf2043c04f041a19c4435881b10c228344348a5310c620240728047007203cc18a81130bee177c2ed803f09620ae49ad804d0e2e210c3f78cf300a2015c71e80f503a2241c0438083882a21fc041809f2019015e4c2804b12f5011e021820d008e260c4b786710242004443080ff15aa025405b803f11b9011e1068621008d013e072834f003e002c2a9804f0072026c048805b003a19c4431886910c221ac07a8add14a628345cd881b09be03842408f35001e4d6c0e88057017d00d679a80348137013c01c801f00160ae4339886310d62c2c40d83830aee0c4464d935b0bea01343f7805109be0382037c93d1d110146339886310122b7424084950172044420a404f803e010c0278105008d013e021801f01ca0d3c339886316160e0c435881b10c22b5405180b701de260c8bb80950eba06ac46e403b8072015403f805b090e00ea020c3d51be900ee2a4802a8067218456a806e805f303c3698ebd0b76036a011c00b00ce043c001803901ce21f40038023022a00bc01d8033090e309409b402f8016001c08780030046045403385ef0072039c441802f10fa1f3c6a68167092218e4020800d0816026c216804f035a40ac6f3831519a9013e31c810d02d9010608a863900ce043c01c80e7110632b4027814c8047019c01c80e7110615040118137090e0262011c03900ce17bc07388831a9a22146c68541171243c46608ca916be0e840d3802f110e206c656816700460c54059848f091a241c0a680410e2e09a478e402380ce133c02840038016043c00181630316019c713887d15aa024c0a640038016008c087800700ce17bc09b834f0316059c24880a11106221443e88871a9a1e7c6568ba3005e363456a881b01e202dc0a68133012a000c0d6902b0abe0a9418a866911ce22640538200800702dc04a886f0ee21c7c3c890170bde042c14e8663056611e406680d30006239c37a84890165028603390170bde0d3c0b3849101424bdc1c18833108601343b687d9017a22444498d4d195a36340a68119035a379a08cc7930232196c35a8286823318a4169829d066e0aba05ec0670142059c97b8383108604cc0a640238016043c05e80070046019c0c585ef02da06b467483150626059c6c58883110a21f46568d8d15aa053404a88e30c2e013a011c119017900160028022827f00140c0413d800a0daa09cc005027101d60028074827700141494133800a0afa098c005055504be0028324825b001454b412b800a12ba046c005011904a60028404800300041f64127800204ca006c001001900ce00080328177000405d412580020902090c0050349047e0008556823b0004104411b800a33ea089c00511b504460028c42821700147024017800a005a084c00516a1041e0028b82820b0004975410380024bba07bc00516f903d60028e4081e7001458740f1800a219a077c005175903b6000929881d7000452640e980020d5a056c0050159038e000830281bf001427140dd80020bfa06dc00103f103660028bdc81af001497e40d1800a2dca067c0051851032e0028f3a818f001468840c1800249e205ec001037102e600284e6816f001459440b3800a342a055c0051bf502a600290be814700145f040a1800a406a04ec005103d026e00088f4813300143aa4097800a214a04ac0051bb1024e0028ba681230004469408b800a1afa042c0050d81020e00284ee80ff00044ee406d80020502033c001027d0196000899a80c7000409d40618002257a02ec0011355016e00089d680b300044f24055800226e2024c0050d3d009e000897480170004002800b139e00640248039007e230c338886316162f8466c86fb0e9e21ac40d88611736202400380270bb62454025860b1d1214e47538a968097133c294804b0b7638ea025ca4b03f6174a024c00b003227244e8937f008f00147714027800215dc4e7400b800200640258001000a002c01c8019000e12442a0867110c62c2c1b88049004e04ec02384cf04ae16ec369402786e200640058027000d011e7d5860a804f124401c80490ce2218c5a68b9d008e009a024c0010ce2218c5a688691b1a1c542a09237244227740718c50808f001401c80490ce2218c435881b10122d3c2a085b1008e) (ReplayFast.packedGroup 6 0x3e001800100ca08bc4ca867110c62c2c0518861141a21a45298b4f12f2004401c80f5007e22cc0058553131e121c02b89650096137c4a7400d8002018c0174009812e21f2002c86914a6016c08180eb01d215fc01540038002010c001806703c6045431084cc8007010c000822f0ce2218456a80c08003007c00080030072006403380230aa6002421181590aee220c43e88871ae21f3c40d800502461204574892d1ec2045c969800d00ee0bdc208831305c6068c07b40098006000431c8023007200640338005024604a43ff859d1f16163c03e8136800b00040f980228003008c2a98019022a000c01c816700ce0d3c00081230902003c0028137001204e482e814c801304dc091848100ce059c6388025264a3d840048d6906761ffc40a85a9018d00262fa85f7009a1f641d680091f62357400b400f8026019a002c00309620d0c01c80190002048c2408067004604540b3800502da003c08b8ae90fe22b746b88a8b102a220c9ad8577008e176c3ee8cf304423a8436d908b029621fc0e2873c801f000c01c848100720064033807b0082021c20585db06750016001803900320004091848100ce008c2a9811503ba05340078117011e00140148ae90a9a0c4c3f88add0dda06c45068815018a1d940e8935b201a1c7a007c00300460d0c26b85ab007a05a484586db262a03f2000c003007200640338023022a003c09b84870002004e21181590a9202ca000c0230032000c01c8115001e04dc009816d0002045c0a693ed1a81000600c8003001e00e400984dd077e3e044848001208a017c0294013826e00e403384df10b6045c2ed814d1ad24012007c019022a000c01c8067029a003c0ac8069093205b2007c00300f60ee40078175099e3f040a282ca801f01ec1dc84d31212411404340038006154c00c818b02ce019c1a780130246003c010814d026600540238cf9006100860848136801f008400792d7000500a605a80d88043006403380130246000c2a9818b02ce0d3c0108137029a00dc0958015013a0cd419b813b0262046c18988988043003c0018019002600a40c581231f162ab40ea80210c9a0edc04083771c41008608b857100420e5c03c4013801e07cc001400f8032062c0b38067022a1884007816d002604dc6dc8891111e224c6568ca9161636347e983830146094c4198717128e026447f814c80270064007816d03160454310806d00ce004c08b8033024602d40a681c702a60364067830706520dfc1be8135059900ce0098019001e05b40c581150c4201b4001814d02a6071c06783290032019c0ba80a51f1e0364183830504c60df2009c4b10032003c08a816d03161884001855300da059c033814d038e04840678329066e004c0918015038e18840198891111e32a45858fd31966028c056854b05de0142019c621020e011443780471552220c654873c802700640b3806702ea0efc05280d9060e0c5418981011132098c06583050bb6108c0448575047e004a007c0190316045431080030aa6019c00781371b720424091880110b5003e00c80330246003c08b814d0032019c05a80d9062600540c581150c42000c2a98167009d0146310804f809e17d423c80ca809f188441988430e2e01143ea8891195201d471e88ea801f006403381670316000c08a80330246003c0a64045812a013a007c621001e223c045400f802a18842a98b0b0146011c05688330e2e1f54022804f112232a471e88eb001e01d42a582ee809f323c083887e808b07741a7806b012a24bc4498d8d0cc211d417340338932000a016c6710022218c4308b0b169e2b540518ab7191e02540374019808a00b400f80190aa6013c01c803300aa19cc243886310c221ac0078add1736206c25380508067013c01c8045003e0064016803300c204944318add279201460f9805c809f011400f8019005a0074021804f00aa19cc4308ad50b0202dc647886f155201542bc81f300ba049c7d080de809f00b40228033024a218456a8043003e026c00c4033808a007c041402d808a00b400f8019007207cc339886310c221ac56e8b0b101228345cd881b0aee00cc2ce8f8b07ba471c32285951d4206ec92f841f056500ce1c183110aee326c9ad85f500661ca445b4033809a20cc3f7874900a2013c4cf402d803e00cc0228043069e19cc4318b4f156e00640f9886115aa218c585809f12fa00b44bd4033803e011400c803325ad020e96980188067007c02180830ce6218c4308b0b169e2b5455b8033013f45dc04a80a3070602dc43f93431085026e7c58617011500ce4318b0b008a0d3c01980f90865020e014804480df4b8401f8bb080af071c431886105f6003c506862301aa0aca025c843013e015a023c0a3015a0e0c4214045808a011c02d80610cde0b5c431886910c2002c56e8a53141a00740258027038e494406e82b300fe030c13580ef00b200e49e4805d04423ba4750920c8097011c00e80450cde21845cd886315ba018416b800b009600e49e48d4100ba126402a40578e361c5c3b580a08097016c0778042808f01bc02280470072015c4c1895905d2047c43188610bb6177c56e8b9b13a64f246a089a5009626ca02bc04500de011c01c8fbd0ce200fc08980f310c621a4430886b0bb617dc2ef83151012294c5068b9b10360ae49ad804d0df6)) (q (ReplayFast.packedGroup 4 0x48c2a990a3011a220c442888901a203dc2a5854d195a363438380af0dde1bc43b2800d0a9a00440d88a41001e02a2008c30f22f6003e3118238801b17d42fb82ee8013000c002814d022a00040b18067045e00e40068137090e0024087800f11061e7c656809918b2067460687d702ce019c1df85730aea16ac2ed816d015223fc311886e801f0014001803900ce00048518162801315040048e26801b000c002814d022a019c00081e302c6059c1178039001a108c0ac811d1a62152430c8883013202ac6548071091e0a0c71e9031025e1e12002c001045e000c01c800f00260044048805b00ba00745e7848110c621845068b9b0fae001402a8aa705be04f443740058006004401c801300ba12040078bcf001a0012009c00f000208bc005800300720044048805b003a2f3c00980550076121c135805710b6009a009c011001e000c02d8bcf10d2294c00e803910c603d438a809100260c24185800d020601fc0028e3d091e02c4377846301c5004e000822f001605548e64011801e0c34000822f01e5003e000822f000600e40328995116619c401f886300222c2c0518717001e00d44c6400f800201944ca8979045e19c44318715000621a45298b0b014622cc008803f10661e040098997001a003a009c6190bbe035c3168e3d0431) (q (ReplayFast.packedGroup 3 0x8bc339886115aa019400e8093000208bc002800d00ba019400380550ce6218c5a7801d1e1e21845068c0d15ba03b4048800b0aa6000c2bc8059007204fc0cc81bc800f00041178005001a0174003805900721204001800b25a63274030400d800208bc005800983e6000a003c003000a0074000822f0ce221845068ad500ca0cbc379808503761f12002c001045e001418680f2800b0004001822f001619c44318b0b12f200140168049193626742ed899711d2088431c80bb00e63af2002c001045e19c44318b0b10c22b544598039133a027c4bc40038002000c01c822f000a019c0b3816303c604540a68009000e) (ReplayFast.packedGroup 2 0x7c000800500ce078c003818b0072002409190b1110e206c4418ba31ae2008c2a98003026e129c0464003800a00040048123029a019c0b180d1016a045c01192d3000500260048022800f1aec002800102c6019c0018579029a079401191430aa61e7c00d87c7161603ea002c0050002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314775 : (runProg 6 (evenMask 217) (s2314775,get4 s2314775 0) p2314775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h26 h44 h46 h47 h48 h52 h56 h58 h59 h64 h89 h93 h100
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u90 := (R u26 Z1269 26)
  have u29 := (R u93 Z1428 93)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2314775 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,Z989,(R u100 Z1847 100),Z2785⟩,⟨⟨(R u71 Z312 71),Z3875,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u56 Z1176 56),(R u57 Z2070 57),Z3098⟩,⟨⟨Z565,Z3966,Z565,Z565⟩,(R u93 Z1468 93),(R Z2326 u125 125),Z3333⟩,⟨⟨(R u48 Z758 48),(R Z4070 u91 91),(R u48 Z758 48),(R u48 Z758 48)⟩,Z1637,Z2613,Z3517⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3775,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u93 Z1045 93),Z1890,(R u56 Z2811 56)⟩,⟨⟨(R u1 Z383 1),Z3900,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),Z2156,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u93 Z622 93),(R Z3986 u91 91),(R u93 Z622 93),(R u93 Z622 93)⟩,(R u93 Z1517 93),Z2420,Z3384⟩,⟨⟨Z849,Z4114,Z849,Z849⟩,Z1693,(R u100 Z2681 100),Z3568⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3816,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1097 70),(R u70 Z1941 70),Z2847⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3922,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,Z1380,Z2205,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4010,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u93 Z1563 93),(R u57 Z2490 57),Z3433⟩,⟨⟨Z902,Z4135,Z902,Z902⟩,Z1736,Z2723,Z3611⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3858,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1132,(R u71 Z1991 71),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R Z525 u91 91),Z3942,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1418,(R u100 Z2269 100),Z3297⟩,⟨⟨(R u71 Z721 71),Z4031,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1610 u64 64),(R (R Z2565 u52 52) u58 58),Z3479⟩,⟨⟨Z957,Z4165,Z957,Z957⟩,Z1784,(R u56 Z2756 56),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R u1 Z17 1),(R u1 Z17 1)⟩,Z997,(R u100 Z1851 100),Z2796⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3879,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1190,(R u57 Z2078 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z574,Z3970,Z574,Z574⟩,(R u26 Z1492 26),Z2361,Z3341⟩,⟨⟨(R Z787 u112 112),(R Z4075 u91 91),(R Z787 u112 112),(R Z787 u112 112)⟩,(R u1 Z1644 1),(R (R Z2619 u52 52) u59 59),Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1063 6),(R Z1901 u69 69),(R u56 Z2815 56)⟩,⟨⟨Z425,Z3904,Z425,Z425⟩,Z1328,(R (R Z2166 u105 105) u122 122),Z3199⟩,⟨⟨(R u6 Z638 6),Z3994,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1534,Z2425,Z3390⟩,⟨⟨(R u26 Z856 26),Z4120,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1710,Z2688,Z3574⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3827,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1103 70),(R u70 Z1949 70),(R Z2854 u120 120)⟩,⟨⟨Z480,Z3928,Z480,Z480⟩,Z1384,(R (R Z2220 u105 105) u123 123),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z682,Z4014,Z682,Z682⟩,(R u93 Z1575 93),(R u57 Z2499 57),Z3441⟩,⟨⟨Z909,Z4147,Z909,Z909⟩,Z1758,Z2729,Z3616⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3862,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1146 71),(R u71 Z1999 71),(R u57 Z2926 57)⟩,⟨⟨Z532,Z3946,Z532,Z532⟩,(R (R Z1422 u90 90) u91 91),(R (R Z2298 u46 46) u47 47),(R (R Z3315 u112 112) u120 120)⟩,⟨⟨(R u71 Z729 71),Z4038,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1620,Z2583,Z3491⟩,⟨(R Z975 u52 52),(R u100 Z1827 100),Z2760,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3756,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,Z1001,Z1869,(R Z2802 u120 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3883,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1212 u120 120),Z2117,(R u57 Z3111 57)⟩,⟨⟨Z578,Z3976,Z578,Z578⟩,Z1497,Z2372,Z3359⟩,⟨⟨(R u1 Z798 1),Z4093,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1653 1),(R (R Z2642 u113 113) u123 123),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1074 6),(R u6 Z1912 6),Z2821⟩,⟨⟨(R u26 Z433 26),(R Z3910 u91 91),(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R Z1345 u25 25) u59 59),Z2170,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3998,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1543,(R Z2431 u112 112),Z3413⟩,⟨⟨Z868,Z4125,Z868,Z868⟩,(R u100 Z1721 100),Z2700,Z3579⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3831,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1116 7),Z1958,(R u56 Z2862 56)⟩,⟨⟨Z487,Z3934,Z487,Z487⟩,(R u26 Z1388 26),Z2252,Z3257⟩,⟨⟨(R u7 Z694 7),Z4021,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1588,(R u57 Z2506 57),Z3452⟩,⟨⟨Z919,Z4152,Z919,Z919⟩,(R Z1769 u36 36),(R (R Z2747 u113 113) u125 125),Z3632⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3866,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),(R u71 Z2004 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3954,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u93 (R u89 Z1455 89) 93),(R Z2302 u47 47),Z3319⟩,⟨⟨Z739,Z4043,Z739,Z739⟩,Z1626,(R Z2590 u113 113),Z3501⟩,⟨Z979,(R u100 Z1835 100),(R u56 Z2765 56),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3761,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1025 u5 5) u29 29),Z1883,(R u56 Z2807 56)⟩,⟨⟨(R u1 Z370 1),Z3895,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u26 Z1281 26),(R (R Z2141 u44 44) u58 58),(R Z3129 u29 29)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3980,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u93 Z1509 93),(R Z2378 u112 112),Z3376⟩,⟨⟨(R u1 Z811 1),Z4099,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u65 Z1670 65),(R (R Z2646 u113 113) u123 123),Z3551⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3801,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u70 Z1089 70),(R u6 Z1924 6),Z2843⟩,⟨⟨Z443,Z3918,Z443,Z443⟩,(R u26 Z1376 26),(R (R Z2194 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨(R u70 Z667 70),Z4004,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1555 u29 29),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3424⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z4130,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1727,Z2712,Z3603⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3839,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1124 7),(R u7 Z1971 7),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z496,Z3938,Z496,Z496⟩,Z1392,Z2259,(R Z3261 u125 125)⟩,⟨⟨(R Z709 u47 47),Z4026,(R Z709 u47 47),(R Z709 u47 47)⟩,Z1595,Z2551,Z3470⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z4157,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,(R u100 Z1777 100),(R (R Z2752 u113 113) u125 125),Z3641⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3871,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1163,(R u56 (R u48 Z2025 48) 56),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z560,Z3960,Z560,Z560⟩,(R u93 (R u89 Z1460 89) 93),Z2317,Z3325⟩,⟨⟨(R u48 Z749 48),(R Z4064 u91 91),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1633,Z2594,Z3510⟩,⟨Z984,(R u100 Z1841 100),Z2770,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3721,(R u1 Z6 1),(R u1 Z6 1)⟩,Z990,(R u100 Z1848 100),Z2786⟩,⟨⟨(R u71 Z313 71),Z3876,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u56 Z1178 56),(R u57 Z2072 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z566,Z3967,Z566,Z566⟩,(R u93 (R u89 Z1471 89) 93),(R (R Z2327 u105 105) u125 125),Z3335⟩,⟨⟨Z760,(R Z4071 u91 91),Z760,Z760⟩,Z1638,(R (R Z2615 u52 52) u59 59),Z3519⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3776,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1053 u69 69) u81 81),Z1892,(R u56 Z2812 56)⟩,⟨⟨(R Z391 u25 25),Z3901,(R Z391 u25 25),(R Z391 u25 25)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),Z2161,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3989,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1522,Z2421,Z3385⟩,⟨⟨(R u26 Z850 26),Z4116,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1698,Z2682,Z3569⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3823,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1099 70),(R u70 Z1944 70),Z2849⟩,⟨⟨Z474,Z3925,Z474,Z474⟩,Z1381,Z2214,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4011,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u93 Z1564 93),(R u57 Z2493 57),Z3434⟩,⟨⟨Z903,Z4137,Z903,Z903⟩,Z1744,Z2724,Z3613⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3859,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1139 71),(R u71 Z1993 71),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3943,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,Z1419,(R Z2272 u112 112),Z3303⟩,⟨⟨(R u71 Z723 71),(R Z4033 u91 91),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1612 u64 64),(R Z2566 u58 58),Z3486⟩,⟨⟨Z962,Z4166,Z962,Z962⟩,Z1786,(R u56 Z2757 56),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3735,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z998,Z1852,Z2797⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3880,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1191,(R u57 Z2080 57),(R Z3103 u123 123)⟩,⟨⟨Z575,Z3973,Z575,Z575⟩,(R u26 Z1493 26),Z2362,Z3351⟩,⟨⟨(R Z789 u112 112),(R Z4076 u91 91),(R Z789 u112 112),(R Z789 u112 112)⟩,(R u1 Z1647 1),(R Z2620 u59 59),Z3539⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1069 6),(R Z1902 u69 69),Z2817⟩,⟨⟨(R u26 Z427 26),Z3905,(R u26 Z427 26),(R u26 Z427 26)⟩,Z1330,(R (R Z2167 u105 105) u122 122),Z3200⟩,⟨⟨(R u6 Z641 6),Z3995,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1539,Z2427,Z3403⟩,⟨⟨Z858,Z4121,Z858,Z858⟩,(R Z1715 u36 36),(R u100 Z2689 100),Z3575⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3828,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,(R u70 Z1950 70),(R Z2855 u120 120)⟩,⟨⟨Z481,Z3929,Z481,Z481⟩,Z1385,(R Z2221 u123 123),Z3245⟩,⟨⟨Z686,Z4015,Z686,Z686⟩,(R u93 Z1576 93),(R u57 Z2502 57),Z3443⟩,⟨⟨Z911,Z4148,Z911,Z911⟩,Z1760,Z2730,Z3617⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3863,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1148 71),(R u71 Z2000 71),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R Z550 u44 44),(R Z3949 u91 91),(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1423 u90 90) u91 91),(R (R Z2299 u46 46) u47 47),(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R u71 Z730 71),Z4039,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1621,Z2586,Z3495⟩,⟨(R Z976 u52 52),(R u100 Z1828 100),Z2761,Z3666⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,Z1002,(R Z1874 u5 5),(R Z2803 u120 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3884,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1213 u120 120),Z2126,(R u57 Z3116 57)⟩,⟨⟨Z579,Z3977,Z579,Z579⟩,(R u26 Z1499 26),Z2374,Z3372⟩,⟨⟨(R u1 Z802 1),Z4095,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1655 1),(R Z2643 u113 113),Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1076 6),(R u6 Z1915 6),Z2823⟩,⟨⟨Z434,Z3913,Z434,Z434⟩,(R (R Z1346 u25 25) u59 59),Z2185,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z656 u46 46),Z4001,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1544,(R Z2432 u112 112),Z3415⟩,⟨⟨Z884,Z4126,Z884,Z884⟩,(R u100 Z1722 100),Z2701,Z3598⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3833,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1118 7),(R u7 Z1962 7),(R u56 Z2863 56)⟩,⟨⟨Z490,Z3935,Z490,Z490⟩,(R u26 Z1389 26),Z2253,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4022,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1589,Z2541,Z3456⟩,⟨⟨Z921,Z4153,Z921,Z921⟩,(R u100 Z1773 100),(R (R Z2748 u113 113) u125 125),Z3633⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3867,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1155 71),Z2005,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z554,Z3957,Z554,Z554⟩,(R u93 Z1456 93),Z2304,Z3320⟩,⟨⟨(R u48 Z743 48),Z4045,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1627,(R (R Z2591 u113 113) u122 122),Z3505⟩,⟨Z980,(R u100 Z1837 100),(R u56 Z2766 56),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3762,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1028 u5 5) u29 29),Z1884,(R u56 Z2808 56)⟩,⟨⟨(R u1 Z373 1),Z3896,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u26 Z1283 26),(R (R Z2142 u46 46) u58 58),Z3158⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3981,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,(R u93 Z1510 93),(R Z2379 u112 112),Z3378⟩,⟨⟨(R Z814 u25 25),Z4100,(R Z814 u25 25),(R Z814 u25 25)⟩,(R u65 Z1673 65),Z2675,Z3563⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3803,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u70 Z1091 70),(R u70 Z1935 70),Z2844⟩,⟨⟨Z460,Z3919,Z460,Z460⟩,(R u26 Z1377 26),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3211⟩,⟨⟨(R u70 Z668 70),Z4005,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1558 u29 29),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3425⟩,⟨⟨Z898,Z4131,Z898,Z898⟩,(R u100 Z1730 100),Z2719,Z3608⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3840,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),(R u7 Z1974 7),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z507,Z3939,Z507,Z507⟩,Z1393,(R u100 Z2263 100),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4027,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1599,Z2560,Z3471⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z4159,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,(R u100 Z1778 100),Z2753,Z3642⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3872,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u56 Z1170 56),(R u100 Z2038 100),Z3095⟩,⟨⟨Z561,Z3961,Z561,Z561⟩,(R u93 Z1462 93),(R (R Z2323 u105 105) u125 125),Z3327⟩,⟨⟨Z751,(R Z4066 u91 91),Z751,Z751⟩,Z1634,Z2606,Z3512⟩,⟨Z985,(R u100 Z1842 100),Z2771,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,Z992,(R u100 Z1849 100),Z2787⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3877,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u56 Z1181 56),(R u57 Z2074 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z567,Z3968,Z567,Z567⟩,(R (R u93 Z1478 93) u125 125),(R (R Z2328 u105 105) u125 125),Z3337⟩,⟨⟨Z771,(R Z4072 u91 91),Z771,Z771⟩,Z1639,(R (R Z2616 u52 52) u59 59),Z3521⟩⟩,⟨⟨⟨Z88,Z3778,Z88,Z88⟩,Z1057,Z1895,(R u56 Z2813 56)⟩,⟨⟨Z421,Z3902,Z421,Z421⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),(R (R Z2164 u105 105) u122 122),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z633,Z3990,Z633,Z633⟩,Z1523,Z2422,Z3386⟩,⟨⟨Z852,Z4117,Z852,Z852⟩,Z1699,(R u100 Z2683 100),Z3570⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3825,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1100 70),(R u70 Z1946 70),Z2850⟩,⟨⟨Z477,Z3926,Z477,Z477⟩,Z1382,(R (R Z2217 u105 105) u123 123),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4012,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1569,(R u57 Z2496 57),Z3437⟩,⟨⟨Z905,Z4138,Z905,Z905⟩,Z1746,Z2725,Z3614⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3860,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1142 71),(R u71 Z1994 71),(R u57 Z2923 57)⟩,⟨⟨Z527,Z3944,Z527,Z527⟩,Z1420,Z2276,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u71 Z726 71),Z4035,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1613 u64 64),(R (R Z2567 u52 52) u58 58),Z3488⟩,⟨⟨Z972,Z4167,Z972,Z972⟩,Z1789,Z2758,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,Z999,Z1860,(R Z2800 u120 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3881,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1194,(R u57 Z2081 57),(R u57 Z3106 57)⟩,⟨⟨Z576,Z3974,Z576,Z576⟩,(R u26 Z1494 26),Z2363,Z3352⟩,⟨⟨(R Z790 u112 112),Z4091,(R Z790 u112 112),(R Z790 u112 112)⟩,(R u1 Z1649 1),Z2626,Z3540⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1071 6),Z1905,Z2819⟩,⟨⟨Z428,Z3906,Z428,Z428⟩,Z1339,(R (R Z2168 u105 105) u122 122),Z3204⟩,⟨⟨(R u6 Z644 6),Z3996,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1540,(R Z2429 u112 112),Z3410⟩,⟨⟨(R u26 Z860 26),Z4122,(R u26 Z860 26),(R u26 Z860 26)⟩,(R Z1716 u36 36),(R u100 Z2693 100),Z3577⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3829,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,(R u70 Z1951 70),(R Z2856 u120 120)⟩,⟨⟨Z484,Z3930,Z484,Z484⟩,(R u26 Z1386 26),(R (R Z2222 u105 105) u123 123),Z3246⟩,⟨⟨(R u7 Z688 7),(R Z4017 u91 91),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1585 u91 91),(R u57 Z2503 57),Z3445⟩,⟨⟨Z913,Z4150,Z913,Z913⟩,Z1763,Z2736,Z3619⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3864,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1150 71),(R u71 Z2002 71),Z3052⟩,⟨⟨(R Z551 u44 44),(R Z3950 u91 91),(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1424 u90 90) u91 91),(R (R Z2300 u46 46) u47 47),Z3317⟩,⟨⟨(R u71 Z732 71),Z4041,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1622,(R (R Z2588 u113 113) u122 122),Z3498⟩,⟨(R Z977 u52 52),(R u100 Z1833 100),Z2762,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3759,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1003,(R Z1875 u5 5),(R Z2805 u120 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3885,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1214 u120 120),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z580,Z3978,Z580,Z580⟩,(R u26 Z1500 26),(R Z2376 u112 112),Z3373⟩,⟨⟨(R u1 Z804 1),Z4096,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1656 1),(R (R Z2644 u113 113) u123 123),Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3791,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1077 6),(R u6 Z1918 6),Z2824⟩,⟨⟨(R u26 Z437 26),Z3914,(R u26 Z437 26),(R u26 Z437 26)⟩,(R Z1347 u59 59),(R (R (R Z2191 u44 44) u47 47) u59 59),(R Z3208 u125 125)⟩,⟨⟨(R u70 Z661 70),Z4002,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1552,(R Z2433 u112 112),Z3417⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z4127,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1724,Z2702,Z3601⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3835,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1120 7),(R u7 Z1965 7),(R u56 Z2869 56)⟩,⟨⟨Z493,Z3936,Z493,Z493⟩,(R u26 Z1390 26),(R u100 Z2257 100),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4023,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1590,Z2547,Z3463⟩,⟨⟨Z931,Z4155,Z931,Z931⟩,(R u100 Z1774 100),(R Z2750 u125 125),Z3635⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3868,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1156 71),Z2011,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z556,Z3958,Z556,Z556⟩,(R u93 Z1457 93),Z2306,Z3321⟩,⟨⟨Z745,Z4046,Z745,Z745⟩,Z1628,(R (R Z2592 u113 113) u122 122),Z3508⟩,⟨Z981,(R u100 Z1839 100),(R u56 Z2767 56),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3763,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u93 Z1032 93),Z1886,(R u56 Z2809 56)⟩,⟨⟨(R u1 Z377 1),Z3897,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u26 Z1286 26),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3167⟩,⟨⟨(R u93 Z609 93),Z3982,(R u93 Z609 93),(R u93 Z609 93)⟩,(R u93 Z1511 93),(R Z2381 u112 112),Z3380⟩,⟨⟨Z845,Z4101,Z845,Z845⟩,(R u65 Z1679 65),(R u100 Z2676 100),Z3564⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3805,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1093 70),(R u70 Z1938 70),Z2845⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3920,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,(R u26 Z1378 26),(R (R Z2196 u47 47) u59 59),Z3226⟩,⟨⟨(R u70 Z670 70),Z4006,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1560 u29 29),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3427⟩,⟨⟨Z899,Z4133,Z899,Z899⟩,(R u100 Z1731 100),Z2721,Z3609⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3841,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),(R u7 Z1977 7),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3940,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,Z1394,(R u100 Z2264 100),Z3291⟩,⟨⟨(R u71 Z717 71),Z4029,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1601,(R (R Z2562 u52 52) u58 58),Z3472⟩,⟨⟨Z951,Z4160,Z951,Z951⟩,(R u100 Z1780 100),(R u56 Z2754 56),Z3644⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3873,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u56 Z1172 56),(R (R Z2061 u112 112) u120 120),Z3096⟩,⟨⟨Z562,Z3962,Z562,Z562⟩,(R u93 (R u89 Z1465 89) 93),(R Z2324 u105 105),Z3328⟩,⟨⟨(R u48 Z752 48),(R Z4067 u91 91),(R u48 Z752 48),(R u48 Z752 48)⟩,Z1635,Z2607,Z3514⟩,⟨Z986,(R u100 Z1845 100),Z2778,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3724,(R u1 Z16 1),(R u1 Z16 1)⟩,Z995,(R u100 Z1850 100),Z2788⟩,⟨⟨Z315,Z3878,Z315,Z315⟩,Z1184,(R u57 Z2076 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z569,Z3969,Z569,Z569⟩,Z1481,Z2360,Z3339⟩,⟨⟨Z777,(R Z4074 u91 91),Z777,Z777⟩,Z1640,(R (R Z2618 u52 52) u59 59),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1060 6),(R Z1900 u69 69),(R u56 Z2814 56)⟩,⟨⟨(R u26 Z424 26),Z3903,(R u26 Z424 26),(R u26 Z424 26)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R Z2165 u105 105),Z3198⟩,⟨⟨(R u6 Z635 6),Z3993,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1533 u90 90),Z2424,Z3388⟩,⟨⟨(R u26 Z854 26),Z4118,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1701,(R u100 Z2687 100),Z3572⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3826,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1102 70),(R u70 Z1947 70),(R Z2853 u120 120)⟩,⟨⟨Z478,Z3927,Z478,Z478⟩,Z1383,(R (R Z2219 u105 105) u123 123),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4013,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1570,(R u57 Z2497 57),Z3439⟩,⟨⟨Z907,Z4139,Z907,Z907⟩,Z1757,Z2726,Z3615⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3861,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1144 71),(R u71 Z1997 71),(R u57 Z2924 57)⟩,⟨⟨Z528,Z3945,Z528,Z528⟩,Z1421,(R (R Z2297 u46 46) u47 47),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R u71 Z727 71),Z4037,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1614,Z2579,Z3489⟩,⟨(R Z973 u52 52),Z1798,Z2759,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1000,Z1866,(R Z2801 u120 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3882,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1200,(R u57 Z2083 57),(R u57 Z3110 57)⟩,⟨⟨Z577,Z3975,Z577,Z577⟩,Z1496,Z2365,Z3353⟩,⟨⟨(R u1 Z795 1),Z4092,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1650 1),(R (R Z2641 u113 113) u123 123),Z3543⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1073 6),(R u6 Z1909 6),Z2820⟩,⟨⟨(R u26 Z431 26),(R Z3909 u91 91),(R u26 Z431 26),(R u26 Z431 26)⟩,(R (R Z1344 u25 25) u59 59),(R Z2169 u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3997,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1541,(R Z2430 u112 112),Z3412⟩,⟨⟨(R u26 Z863 26),Z4123,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u100 Z1720 100),(R Z2695 u120 120),Z3578⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3830,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1113 7),Z1952,(R Z2857 u120 120)⟩,⟨⟨Z486,Z3933,Z486,Z486⟩,(R u26 Z1387 26),(R u100 Z2251 100),Z3247⟩,⟨⟨(R u7 Z691 7),Z4019,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1587,(R u57 Z2505 57),Z3446⟩,⟨⟨Z916,Z4151,Z916,Z916⟩,(R Z1768 u36 36),Z2742,Z3620⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3865,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1152 71),(R u71 Z2003 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3953,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1425 u90 90) u91 91),(R Z2301 u46 46),Z3318⟩,⟨⟨Z735,Z4042,Z735,Z735⟩,Z1623,(R (R Z2589 u113 113) u122 122),Z3500⟩,⟨Z978,(R u100 Z1834 100),(R u56 Z2764 56),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3760,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1004,Z1879,Z2806⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3886,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u26 Z1280 26),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u57 Z3122 57)⟩,⟨⟨Z587,Z3979,Z587,Z587⟩,(R Z1505 u29 29),(R Z2377 u112 112),Z3375⟩,⟨⟨(R u1 Z808 1),Z4097,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u1 Z1659 1),(R Z2645 u123 123),Z3550⟩⟩,⟨⟨⟨Z141,Z3792,Z141,Z141⟩,(R u70 Z1086 70),(R u6 Z1921 6),Z2832⟩,⟨⟨(R u26 Z440 26),Z3917,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1375,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4003,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1553,(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3422⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z4129,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1725,Z2709,Z3602⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3837,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1122 7),(R u7 Z1968 7),(R u56 Z2875 56)⟩,⟨⟨Z495,Z3937,Z495,Z495⟩,(R u26 Z1391 26),(R u100 Z2258 100),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4025,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1593,Z2548,Z3469⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z4156,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,(R u100 Z1775 100),(R (R Z2751 u113 113) u125 125),Z3639⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3870,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1158,(R u56 (R u48 Z2019 48) 56),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z558,Z3959,Z558,Z558⟩,(R u93 (R u89 Z1459 89) 93),Z2311,Z3323⟩,⟨⟨(R u48 Z746 48),Z4047,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1631,(R Z2593 u122 122),Z3509⟩,⟨Z982,(R u100 Z1840 100),(R u56 Z2768 56),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3764,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u93 Z1039 93),Z1889,(R u56 Z2810 56)⟩,⟨⟨(R u1 Z379 1),Z3898,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u26 (R Z1290 u25 25) 26),Z2154,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u93 Z616 93),(R Z3985 u91 91),(R u93 Z616 93),(R u93 Z616 93)⟩,(R u93 Z1516 93),Z2419,Z3382⟩,⟨⟨(R u26 Z847 26),Z4113,(R u26 Z847 26),(R u26 Z847 26)⟩,(R (R Z1687 u105 105) u113 113),Z2677,Z3566⟩⟩,⟨⟨⟨Z188,Z3806,Z188,Z188⟩,(R u70 Z1095 70),(R u70 Z1940 70),Z2846⟩,⟨⟨(R (R Z471 u73 73) u90 90),Z3921,(R (R Z471 u73 73) u90 90),(R (R Z471 u73 73) u90 90)⟩,(R u26 Z1379 26),Z2201,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4009,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u93 Z1562 93),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3432⟩,⟨⟨Z900,Z4134,Z900,Z900⟩,(R u100 Z1733 100),Z2722,Z3610⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3854,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),(R u71 Z1988 71),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3941,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,Z1395,Z2265,Z3294⟩,⟨⟨(R u71 Z720 71),Z4030,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1609 u64 64),(R (R Z2563 u52 52) u58 58),Z3477⟩,⟨⟨Z952,Z4161,Z952,Z952⟩,Z1783,(R u56 Z2755 56),Z3645⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3874,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1174,(R u57 Z2067 57),Z3097⟩,⟨⟨Z563,Z3965,Z563,Z563⟩,(R u93 (R u89 Z1466 89) 93),(R (R Z2325 u105 105) u125 125),Z3331⟩,⟨⟨(R u48 Z755 48),(R Z4068 u91 91),(R u48 Z755 48),(R u48 Z755 48)⟩,Z1636,Z2610,Z3515⟩,⟨Z988,(R u100 Z1846 100),Z2784,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314775 ok2314775)
