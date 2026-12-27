import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2158521 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12080021521) (lf 286725) (lf 286725)) (lf 102816082665643) (lf 127007486189767) (lf 1071985919098699946)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 14027448523) (lf 1859795)) (node (node (lf 102265185861787) (lf 128657491050586) (lf 102265185861787) (lf 102265185861787)) (lf 101717107875993) (lf 136903761928345) (lf 3178765)) (node (lf 55528894341157) (lf 140200551866551) (lf 7248584740) (lf 3162443))) (node (node (node (lf 110512261243017) (lf 15302008932) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 43985364615176) (lf 62129856897103)) (node (node (lf 47830836371475) (lf 139650191573046) (lf 47830836371475) (lf 47830836371475)) (lf 34638307581975) (lf 62127843418185) (lf 16712130793)) (node (node (lf 2214846491) (lf 136355548954736) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 999919527894007962) (lf 3326229)) (node (lf 56628003282983) (lf 292768064666533936) (lf 60480052314150) (lf 3211631))) (node (node (node (lf 385055) (lf 109961363914776) (lf 385055) (lf 385055)) (lf 11745452199) (lf 1486237360290627659) (lf 140203907735783)) (node (node (lf 31337759301653) (lf 125357211287616) (lf 31337759301653) (lf 31337759301653)) (lf 9076653869361651925158) (lf 696388) (lf 8523735135)) (node (lf 14966579351) (lf 33539064504365) (lf 8523603999) (lf 3195173)) (node (lf 1384489) (lf 1728711) (lf 128108608659657) (lf 12482723845))) (node (node (node (lf 1187977) (lf 117659019165736) (lf 1187977) (lf 1187977)) (lf 91882494582086001678942224) (lf 486432745389113412) (lf 1974385)) (node (node (lf 119309428007061) (lf 119860995244116) (lf 119309428007061) (lf 119309428007061)) (lf 35737953542169) (lf 122609976533143) (lf 2040001)) (node (lf 864779649745649808) (lf 69823216705591) (lf 1144036915261587614) (lf 3195197)) (node (lf 128105521160357) (lf 15369674949) (lf 136904835670185) (lf 12214255623)))) (node (node (node (node (lf 172037) (lf 12482723857) (lf 172037) (lf 172037)) (lf 102266259734699) (lf 15503909063) (lf 59930565189709)) (node (node (lf 117110136316053) (lf 139650057355316) (lf 117110136316053) (lf 117110136316053)) (lf 270246767524872212) (lf 13893198023) (lf 17114800375)) (node (node (lf 1946378261) (lf 126459138850916) (lf 1946378261) (lf 1946378261)) (lf 106115288703129) (lf 1117012018962432152) (lf 3293453)) (node (lf 125905692598437) (lf 140200551833759) (lf 128108474425509) (lf 3211601))) (node (node (node (lf 368645) (lf 15704662122) (lf 368645) (lf 368645)) (lf 1433647) (lf 128106595147913) (lf 69826438324327)) (node (node (lf 84023517438318590189256710) (lf 117660227125306) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 279253966913847318) (lf 114912858317001) (lf 16712016057)) (node (lf 4228112407) (lf 105015911276715) (lf 1745101) (lf 3277079)) (node (lf 56628540137507) (lf 292766964886405152) (lf 135805324288199) (lf 3252619))) (node (node (node (lf 1302673) (lf 125354526933016) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 129207314784459) (lf 140203773485287)) (node (node (lf 252215324504653832) (lf 136352327729216) (lf 252215324504653832) (lf 252215324504653832)) (lf 9076653868811560468630) (lf 5704810516) (lf 69826371108926)) (node (lf 2214846493) (lf 11658630518499585654812) (lf 105785658223678075989245982) (lf 3162407)) (node (lf 252227970163589128) (lf 1017928978064261316) (lf 136904835915977) (lf 14362001413))) (node (node (node (lf 1543675923) (lf 128654135607336) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 14027432133) (lf 62129722499121)) (node (node (lf 7969822186296669536392) (lf 131955623329876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119897) (lf 9076770979996205891734) (lf 3187075)) (node (lf 2885984291) (lf 96114251527134608856825886) (lf 6308888608) (lf 3277119)) (node (lf 128105521160329) (lf 1630279) (lf 9150634525732254580904) (lf 14227767303)))) (node (node (node (node (lf 188423) (lf 13422960712) (lf 188423) (lf 188423)) (lf 3288703019) (lf 44535120453701) (lf 13429734148749316948012)) (node (node (lf 116560313417877) (lf 116560447045686) (lf 116560313417877) (lf 116560313417877)) (lf 101167217918116) (lf 16040714439) (lf 17114783975)) (node (node (lf 270233571774644244) (lf 139653278580836) (lf 270233571774644244) (lf 270233571774644244)) (lf 136901614280857) (lf 51683154018330) (lf 3244303)) (node (lf 125355869667493) (lf 9371810785588751483038) (lf 1044961022799544484) (lf 3244383))) (node (node (node (lf 9887797121271134814212) (lf 16644186232) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3154468903) (lf 128107668906121) (lf 69826438291503)) (node (node (lf 118209782210711) (lf 128655343566906) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 1080978823360118928) (lf 1040491)) (node (lf 10805829787) (lf 104466155454634) (lf 6376087639) (lf 3244315)) (node (lf 100617059377319) (lf 12953526449) (lf 9076870068535266394310) (lf 3219847))) (node (node (node (lf 1695903) (lf 136349643374616) (lf 1695903) (lf 1695903)) (lf 35737416622121) (lf 15772377291) (lf 140203773485231)) (node (node (lf 84122774184073) (lf 119860189937736) (lf 84122774184073) (lf 84122774184073)) (lf 31339772813337) (lf 972894631594852500) (lf 17114718399)) (node (lf 35736342732825) (lf 35738356244527) (lf 140202699612367) (lf 3162411)) (node (lf 92919941079177) (lf 55531042054213) (lf 132506789388489) (lf 15704342533))) (node (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 5436465223) (lf 62129655382064)) (node (node (lf 17044376608787) (lf 125358687682646) (lf 17044376608787) (lf 17044376608787)) (lf 66524279021593) (lf 136903762043093) (lf 3252619)) (node (lf 29139809902627) (lf 106115691405471) (lf 15772459235) (lf 3195205)) (node (lf 8560118005452542083208) (lf 56630687948871) (lf 7449976939) (lf 15435874311)))) (node (node (node (node (lf 40134926082057) (lf 14362484822) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 43985364631620) (lf 69826572574827)) (node (node (lf 30238650343447) (lf 126456051843126) (lf 30238650343447) (lf 30238650343447)) (lf 101167217803412) (lf 5436465229) (lf 16577781943)) (node (node (lf 10805813397) (lf 139653412798566) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594024) (lf 14698569931) (lf 3178773)) (node (lf 25841275035683) (lf 35738356260913) (lf 61029808136231) (lf 3178861))) (node (node (node (lf 1417373) (lf 98966247473176) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 8560262138234951729288) (lf 132507192090855)) (node (node (lf 117659959279767) (lf 109964048269376) (lf 117659959279767) (lf 117659959279767)) (lf 100617327796375) (lf 14698602707) (lf 876603)) (node (lf 10671579287) (lf 855786745484361882) (lf 6376054863) (lf 3211553)) (node (lf 100067236446375) (lf 1663173) (lf 9076870068535266164902) (lf 10200743941))) (node (node (node (lf 139273) (lf 102265856147496) (lf 139273) (lf 139273)) (lf 62125695672361) (lf 5167996997) (lf 9372026984762366017710)) (node (node (lf 119307280507017) (lf 131954818023496) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023607) (lf 6308945942) (lf 2089209)) (node (lf 87045020344130017658339344) (lf 35738356211743) (lf 1144036915530088654) (lf 3178801)) (node (lf 128105521160359) (lf 13758963909) (lf 128108474212521) (lf 1187847))) (node (node (node (lf 46732801122323) (lf 116560312827956) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 6375989323) (lf 1085498367650955440)) (node (node (lf 10404369013426501156891) (lf 136353804124246) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614297269) (lf 136903762043033) (lf 3178761)) (node (lf 55528894275619) (lf 140200686117047) (lf 1925347) (lf 3211591)) (node (lf 25841543503907) (lf 13893181639) (lf 130857656139978) (lf 17046683655))))) (node (node (node (node (node (lf 286739) (lf 12080783412) (lf 286739) (lf 286739)) (lf 129204361732267) (lf 127008023060679) (lf 62129722712165)) (node (node (lf 83417800140907063963435012) (lf 128654940913716) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 32989107363876) (lf 14027448519) (lf 1859763)) (node (node (lf 119857371906203) (lf 131956025983066) (lf 119857371906203) (lf 119857371906203)) (lf 136901614297257) (lf 1117012018962530504) (lf 3195149)) (node (lf 88253503491431971867082756) (lf 140200551866543) (lf 6778552356) (lf 3195211))) (node (node (node (lf 92369178460297) (lf 15435874321) (lf 92369178460297) (lf 92369178460297)) (lf 11611234469) (lf 128106595147973) (lf 62129856897071)) (node (node (lf 47832446984211) (lf 105565599039546) (lf 47832446984211) (lf 47832446984211)) (lf 34088619008038) (lf 7583965261) (lf 16712130745)) (node (node (lf 2214846487) (lf 139654083887216) (lf 2214846487) (lf 2214846487)) (lf 4228358203) (lf 1794261) (lf 3162391)) (node (lf 56628540153895) (lf 292768064666533920) (lf 135805726957799) (lf 3285391))) (node (node (node (lf 647199) (lf 116558433779736) (lf 647199) (lf 647199)) (lf 12819226795) (lf 1486246156383649867) (lf 132507192058063)) (node (node (lf 18143619768329) (lf 126456722931776) (lf 18143619768329) (lf 18143619768329)) (lf 9076653869361651925142) (lf 696340) (lf 8523735103)) (node (lf 14966841503) (lf 33539064504349) (lf 52232909938767) (lf 3227941)) (node (lf 26940786663461) (lf 1859783) (lf 128108608659625) (lf 12885426181))) (node (node (node (lf 1319057) (lf 119858042454056) (lf 1319057) (lf 1319057)) (lf 97318524526761) (lf 14027432139) (lf 62129856946257)) (node (node (lf 6789122479188201341064) (lf 125358553464916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023605) (lf 9076798002144061571270) (lf 1974465)) (node (lf 864779649745617040) (lf 69823216672815) (lf 6376005665) (lf 3277117)) (node (lf 128104447385737) (lf 125907840344261) (lf 9150666052579048063176) (lf 12482723847)))) (node (node (node (node (lf 303109) (lf 12483436602) (lf 303109) (lf 303109)) (lf 128654538801323) (lf 127008023109831) (lf 59930565189677)) (node (node (lf 117110136348821) (lf 102266795671606) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740197) (lf 14966972619) (lf 16712130791)) (node (node (lf 2214830101) (lf 128658162139236) (lf 2214830101) (lf 2214830101)) (lf 136902151184565) (lf 1117012018828214424) (lf 3326221)) (node (lf 125906229469349) (lf 7084410014100092207262) (lf 128108474179749) (lf 3260753))) (node (node (node (lf 368669) (lf 16107044881) (lf 368669) (lf 368669)) (lf 3288719399) (lf 128107132035269) (lf 61030076833871)) (node (node (lf 100615985504407) (lf 119859250413626) (lf 100615985504407) (lf 100615985504407)) (lf 34088551759894) (lf 132505178595529) (lf 16711884985)) (node (lf 6375596055) (lf 105015911276699) (lf 1745053) (lf 3326231)) (node (lf 56628540203047) (lf 12953575609) (lf 128108608413863) (lf 3162491))) (node (node (node (lf 1433745) (lf 126454038577176) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 14698537163) (lf 131407411994831)) (node (node (lf 252219172996694024) (lf 139650862661696) (lf 252219172996694024) (lf 252219172996694024)) (lf 1515577) (lf 14295916693) (lf 17114783983)) (node (lf 35736342749209) (lf 11658617006051033448476) (lf 122610245099727) (lf 3211559)) (node (lf 252227970163572744) (lf 1613893) (lf 136904835915945) (lf 14630469637))) (node (node (node (lf 1812111379) (lf 131952670539816) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 1712333) (lf 62129789829200)) (node (node (lf 7969822190145161576584) (lf 136353669906516) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953443865) (lf 9076798002144061472918) (lf 3195139)) (node (lf 2886000675) (lf 96114251522628260181950494) (lf 6308888608) (lf 3309887)) (node (lf 6789194545579406164104) (lf 47834058006599) (lf 9150666052579047833768) (lf 14362001415)))) (node (node (node (node (lf 319495) (lf 14227767313) (lf 319495) (lf 319495)) (lf 3020251173) (lf 40136939708425) (lf 13429720636300764741676)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (lf 101167217918100) (lf 16040845519) (lf 17114783959)) (node (node (lf 10805813403) (lf 128658296356966) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 14967070931) (lf 3260687)) (node (lf 125356406538405) (lf 9371810785588483047582) (lf 125909249589412) (lf 3277151))) (node (node (node (lf 1286289) (lf 17046683665) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 8560262142083443769540) (lf 110620845065368920025317422)) (node (node (lf 100066162573463) (lf 131953878499386) (lf 100066162573463) (lf 100066162573463)) (lf 135802505339063) (lf 1080978823225868432) (lf 1040475)) (node (lf 10805829783) (lf 104466155454618) (lf 6376087631) (lf 3277083)) (node (lf 127005338443943) (lf 12953460897) (lf 9076870068535266394278) (lf 3277179))) (node (node (node (lf 1695919) (lf 139648178307096) (lf 1695919) (lf 1695919)) (lf 62125695688745) (lf 1053962173398221003) (lf 140203773452495)) (node (node (lf 119307280507029) (lf 125357748158536) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136309) (lf 1761367) (lf 17114587327)) (node (lf 2214830105) (lf 35738356244511) (lf 140202699612319) (lf 3195179)) (node (lf 128104447402149) (lf 55531042086981) (lf 132506789388457) (lf 16107044869))) (node (node (node (lf 29138736029715) (lf 102266661453876) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497320592) (lf 6376005711) (lf 16175194345)) (node (node (lf 32437539397651) (lf 126458199326806) (lf 32437539397651) (lf 32437539397651)) (lf 106115288719541) (lf 119311441764505) (lf 3260675)) (node (lf 55528088969251) (lf 140200686117051) (lf 1876195) (lf 3227973)) (node (lf 8560118009301034123400) (lf 12027664488512367419398) (lf 7449960491) (lf 15704342535)))) (node (node (node (node (lf 79790579942186610048679940) (lf 14630469649) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094009381) (lf 360328107062231048) (lf 62129856929871)) (node (node (lf 47830836387863) (lf 128655075131446) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 5436465225) (lf 16577650871)) (node (node (lf 1319069) (lf 131957099724906) (lf 1319069) (lf 1319069)) (lf 9150418326558640242840) (lf 14698569883) (lf 3195157)) (node (lf 30239321546787) (lf 35738356260897) (lf 7382818886) (lf 3195245))) (node (node (node (lf 1679517) (lf 100065759117336) (lf 1679517) (lf 1679517)) (lf 11879702695) (lf 8560262142083443769480) (lf 140203907735787)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 1761491) (lf 745531)) (node (lf 12819095707) (lf 35738222026805) (lf 8523604055) (lf 3244321)) (node (lf 126455515512999) (lf 1728709) (lf 9076870067985174806694) (lf 11274616837))) (node (node (node (lf 270353) (lf 105564391079976) (lf 270353) (lf 270353)) (lf 62126769446957) (lf 5436448837) (lf 8855513644349823500462)) (node (node (lf 119309428007063) (lf 136352864600136) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136297) (lf 5839044630) (lf 2089201)) (node (lf 106113677910169) (lf 69823350956087) (lf 1004422578034032798) (lf 3211569)) (node (lf 128104447402121) (lf 14295834821) (lf 136905372803273) (lf 10200743943))) (node (node (node (lf 29139004497941) (lf 117659824472116) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 6375989319) (lf 2023651)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719529) (lf 136903762026697) (lf 3211529)) (node (lf 29140078370853) (lf 140200686117039) (lf 1876069) (lf 3227975)) (node (lf 10994520702001000833058) (lf 14430052551) (lf 130857656139946) (lf 10201735192))))) (node (node (node (node (node (lf 1161947396767268868) (lf 12214255633) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 129205167038635) (lf 14430101703) (lf 62129722712141)) (node (node (lf 83418980732527781374738436) (lf 131953475846196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 32989107363860) (lf 14966989007) (lf 1728691)) (node (node (lf 119859250954395) (lf 136354072559706) (lf 119859250954395) (lf 119859250954395)) (lf 136901614297241) (lf 977398781112287384) (lf 3244301)) (node (lf 88255274378863047984037892) (lf 140200551866527) (lf 59380406452260) (lf 3342667))) (node (node (node (lf 109961364504713) (lf 15436226662) (lf 109961364504713) (lf 109961364504713)) (lf 11879686309) (lf 128107668906183) (lf 69826572574799)) (node (node (lf 47832447049751) (lf 109963645616186) (lf 47832447049751) (lf 47832447049751)) (lf 34088619008022) (lf 7583965257) (lf 136905775456441)) (node (node (lf 4228128799) (lf 139654620758136) (lf 4228128799) (lf 4228128799)) (lf 4094124075) (lf 1794253) (lf 3211543)) (node (lf 30239724199971) (lf 292768064666468384) (lf 131407277777095) (lf 3309935))) (node (node (node (lf 647215) (lf 117657945423896) (lf 647215) (lf 647215)) (lf 16040452267) (lf 13893214411) (lf 132507192058031)) (node (node (lf 18143619751945) (lf 128655746220096) (lf 18143619751945) (lf 18143619751945)) (lf 9076626847213796245654) (lf 5704810516) (lf 8523604031)) (node (lf 8191210140627843104918) (lf 35738221977645) (lf 52232909938719) (lf 3309861)) (node (lf 252227970163589156) (lf 1728715) (lf 132506789404873) (lf 13422362629))) (node (node (node (lf 1450129) (lf 125355600674856) (lf 1450129) (lf 1450129)) (lf 106114751783085) (lf 13758980293) (lf 62129856946225)) (node (node (lf 7969714099905612644488) (lf 126458065109076) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638497305) (lf 8191327264458147414166) (lf 139654621692096)) (node (lf 864779649611399312) (lf 69823216672799) (lf 770128) (lf 3309885)) (node (lf 128105521225897) (lf 125908377215173) (lf 9150666052579048063144) (lf 12885426183)))) (node (node (node (node (lf 565253) (lf 12885426193) (lf 565253) (lf 565253)) (lf 128655344124075) (lf 1035945575865450695) (lf 62129722662989)) (node (node (lf 98966516727957) (lf 105565330604086) (lf 98966516727957) (lf 98966516727957)) (lf 101716973740181) (lf 16040714443) (lf 16712130775)) (node (node (lf 4093911069) (lf 131956697071716) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 1794139) (lf 3162383)) (node (lf 125906229502117) (lf 9371810785588751548590) (lf 127558718603460) (lf 3342673))) (node (node (node (lf 630813) (lf 16107315312) (lf 630813) (lf 630813)) (lf 4228259887) (lf 128107668906181) (lf 61030076833839)) (node (node (lf 118208171548823) (lf 125356808634426) (lf 118208171548823) (lf 118208171548823)) (lf 101717107957927) (lf 132505178579145) (lf 136904835801273)) (node (lf 6375858207) (lf 105015911211163) (lf 119860996178076) (lf 3162395)) (node (lf 88858040197222780681601030) (lf 12953575601) (lf 135805726941351) (lf 3187075))) (node (node (node (lf 1695889) (lf 128653061865496) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 15772278987) (lf 131407411994799)) (node (node (lf 252219172996677640) (lf 116561655005256) (lf 252219172996677640) (lf 252219172996677640)) (lf 35737953558581) (lf 14564368533) (lf 17114783967)) (node (lf 2214846489) (lf 1564735) (lf 140202699612375) (lf 3227943)) (node (lf 97318121824421) (lf 46734412161093) (lf 128108608430249) (lf 15301640197))) (node (node (node (lf 1812127763) (lf 136350717116456) (lf 1812127763) (lf 1812127763)) (lf 132503030833321) (lf 1679557) (lf 62129789829168)) (node (node (lf 7969822190145161560200) (lf 139652204838996) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023593) (lf 9076798001593970114710) (lf 3219847)) (node (lf 23092294615075) (lf 106115691405495) (lf 655392) (lf 3350935)) (node (lf 8560118009301034123428) (lf 56630151028807) (lf 9150666052578913616040) (lf 14630469639)))) (node (node (node (node (lf 581639) (lf 14228267092) (lf 581639) (lf 581639)) (lf 3288703013) (lf 44535120453641) (lf 1957999)) (node (node (lf 30238247673875) (lf 119858981978166) (lf 30238247673875) (lf 30238247673875)) (lf 828761849185206420) (lf 8781650092566125297862) (lf 17114783927)) (node (node (lf 10537361557) (lf 131956831289446) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 14967070923) (lf 3293455)) (node (lf 125356406571173) (lf 9371806279240076607646) (lf 127558718357668) (lf 3318163))) (node (node (node (lf 1417361) (lf 17046839422) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 7969930299079227113608) (lf 110621361578709332567638062)) (node (node (lf 117658348617879) (lf 136351925076026) (lf 117658348617879) (lf 117658348617879)) (lf 105015642841255) (lf 14430150867) (lf 1040443)) (node (lf 12819112095) (lf 104466155389082) (lf 8523604059) (lf 3326235)) (node (lf 127005875314855) (lf 869299194036617376) (lf 8781695141208057757862) (lf 3309947))) (node (node (node (lf 113261375897744) (lf 98967321215016) (lf 113261375897744) (lf 113261375897744)) (lf 62126769446959) (lf 1679437) (lf 140203773452463)) (node (node (lf 119307817394327) (lf 126457259802696) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558569) (lf 52232641372183) (lf 140203773386943)) (node (lf 4362346525) (lf 69823350956091) (lf 140202699579599) (lf 3244331)) (node (lf 128104984289447) (lf 11953868503918762827780) (lf 136904835899593) (lf 16643981317))) (node (node (node (lf 46730922074131) (lf 105565196386356) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827497287824) (lf 7449747535) (lf 16175145169)) (node (node (lf 10404224882845128286226) (lf 128657222615126) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974313) (lf 136903762043081) (lf 3326211)) (node (lf 29140078338083) (lf 106115691372719) (lf 15772475619) (lf 3342661)) (node (lf 8560118009301034107016) (lf 12027736546106405347334) (lf 495455339819909162) (lf 16107044871)))) (node (node (node (node (lf 79791760533807327459983364) (lf 14630920282) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315234853) (lf 40136872591368) (lf 62129856929839)) (node (node (lf 47832447000599) (lf 131953610063926) (lf 47832447000599) (lf 47832447000599)) (lf 34638441930791) (lf 7583965263) (lf 9372063017957162926262)) (node (node (lf 1286293) (lf 136355146301546) (lf 1286293) (lf 1286293)) (lf 9150449853405433495704) (lf 14698504347) (lf 3227925)) (node (lf 56627600613411) (lf 35738356162593) (lf 7382818854) (lf 3309933))) (node (node (node (lf 1679533) (lf 102264782405656) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 8560262142083443753096) (lf 132507192090831)) (node (node (lf 18143619768341) (lf 117660629778496) (lf 18143619768341) (lf 18143619768341)) (lf 135801968320663) (lf 1794259) (lf 1702429935492874298)) (node (lf 14966579355) (lf 35738222026797) (lf 6376054815) (lf 3277089)) (node (lf 126456052383911) (lf 1859781) (lf 132506789404901) (lf 12080021509))) (node (node (node (lf 401425) (lf 109962437656616) (lf 401425) (lf 401425)) (lf 62126769446953) (lf 7315529805) (lf 9372026984762365821102)) (node (node (lf 88520954912905) (lf 139651399532616) (lf 88520954912905) (lf 88520954912905)) (lf 66524279136281) (lf 51682885550102) (lf 2089153)) (node (lf 106113677893785) (lf 69823350956079) (lf 1144036915530088606) (lf 3244337)) (node (lf 128104984289445) (lf 15369576645) (lf 136905372803241) (lf 11274616839))) (node (node (node (lf 46731190542357) (lf 119858847760436) (lf 46731190542357) (lf 46731190542357)) (lf 102266796671155) (lf 7449731143) (lf 2023635)) (node (node (lf 120409073885339) (lf 125358956118106) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719513) (lf 119311307448473) (lf 3227913)) (node (lf 55528357437477) (lf 105015911309487) (lf 59930162274341) (lf 3293511)) (node (lf 10994736874783114616866) (lf 15503794375) (lf 130857655943338) (lf 11274616849))))) (node (node (node (node (node (lf 73733) (lf 12215001142) (lf 73733) (lf 73733)) (lf 129205167055019) (lf 15503843527) (lf 62129722712109)) (node (node (lf 99516339658901) (lf 136351522422836) (lf 99516339658901) (lf 99516339658901)) (lf 30789882642452) (lf 16040730831) (lf 135255098540210)) (node (node (lf 1286173) (lf 139652607492186) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 1117012018962530456) (lf 3260685)) (node (lf 99517413531813) (lf 140200551833775) (lf 128108474425541) (lf 3178833))) (node (node (node (lf 109962438246537) (lf 15704342545) (lf 109962438246537) (lf 109962438246537)) (lf 96768634470564) (lf 119310502125705) (lf 69826572574767)) (node (node (lf 84022336846697872777953286) (lf 116560715481146) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 30790016876566) (lf 101553901283135817486237712) (lf 16712016089)) (node (lf 6375612447) (lf 279256166205571098) (lf 1794205) (lf 3227927)) (node (lf 56628003266595) (lf 292768064398032928) (lf 131407277777063) (lf 3342703))) (node (node (node (lf 9961593105864873607174) (lf 119856968712216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 15772262603) (lf 140203907735759)) (node (node (lf 252219172996694036) (lf 131954281152576) (lf 252219172996694036) (lf 252219172996694036)) (lf 9076653869361651826838) (lf 5704810516) (lf 69826438225983)) (node (lf 1318945) (lf 35738221977629) (lf 69825364418591) (lf 3326245)) (node (lf 252224121671548936) (lf 1859787) (lf 132506789404841) (lf 14227767301))) (node (node (node (lf 1712273) (lf 126455112319016) (lf 1712273) (lf 1712273)) (lf 106114751783081) (lf 1679563) (lf 62129856716849)) (node (node (lf 7969822190145161576596) (lf 128657088397396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119913) (lf 9076798002144061571222) (lf 3162371)) (node (lf 2617548835) (lf 96111964126363120197550110) (lf 770080) (lf 3211583)) (node (lf 128104984289417) (lf 1026937276964864197) (lf 8855486620552901755048) (lf 13422362631)))) (node (node (node (node (lf 73735) (lf 12886089792) (lf 73735) (lf 73735)) (lf 1417261) (lf 1646665) (lf 62129722662957)) (node (node (lf 116558702772373) (lf 109963377180726) (lf 116558702772373) (lf 116558702772373)) (lf 99517816152213) (lf 14966972615) (lf 16712130743)) (node (node (lf 4093878293) (lf 136354743648356) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 6376087579) (lf 3211535)) (node (lf 98967590600869) (lf 9371810785588751548574) (lf 127558718603428) (lf 3211615))) (node (node (node (lf 630829) (lf 16643981329) (lf 630829) (lf 630829)) (lf 7449485359) (lf 128106595131529) (lf 69826438291535)) (node (node (lf 118209782161559) (lf 126456320278586) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091751) (lf 941365585509941392) (lf 1121531562716496056)) (node (lf 3468267126628559306774) (lf 102816351084699) (lf 1826911) (lf 3195163)) (node (lf 88859811084653856798556166) (lf 12953575585) (lf 131407143297191) (lf 3195259))) (node (node (node (lf 1433759) (lf 131951596797976) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 129207314800843) (lf 140203773485263)) (node (node (lf 88520954929301) (lf 117661166649416) (lf 88520954929301) (lf 88520954929301)) (lf 31339772813353) (lf 14295802005) (lf 17114718431)) (node (lf 4362346527) (lf 35738356244535) (lf 122610245099679) (lf 3309863)) (node (lf 101716168335525) (lf 55530505183301) (lf 136905372803301) (lf 15435874309))) (node (node (node (lf 14295127719955) (lf 139649252048936) (lf 14295127719955) (lf 14295127719955)) (lf 132504104607913) (lf 1695823) (lf 62129789599792)) (node (node (lf 1269787) (lf 119861129461846) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 119311441764553) (lf 3227907)) (node (lf 1351717) (lf 106115691405487) (lf 15504023779) (lf 3178821)) (node (lf 8560081976655523119240) (lf 56630687899719) (lf 1925227) (lf 15301640199)))) (node (node (node (node (lf 1122313) (lf 14362001425) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 44535120437257) (lf 62129856929895)) (node (node (lf 47830433718291) (lf 125356540198966) (lf 47830433718291) (lf 47830433718291)) (lf 99517749035156) (lf 1712209) (lf 16577781975)) (node (node (lf 1286299) (lf 136354877866086) (lf 1286299) (lf 1286299)) (lf 136901614182553) (lf 14967070875) (lf 3326223)) (node (lf 1368103) (lf 1581121) (lf 1892455) (lf 3342687))) (node (node (node (lf 1679505) (lf 92369177608216) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 8560226109437932765320) (lf 110621361574202983892762670)) (node (node (lf 117659959230615) (lf 139650460008506) (lf 117659959230615) (lf 117659959230615)) (lf 105015642841239) (lf 1745107) (lf 876635)) (node (lf 14966595743) (lf 102816283967642) (lf 6376087583) (lf 3178785)) (node (lf 127005875364007) (lf 1630405) (lf 9076843046387410583718) (lf 1187845))) (node (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (lf 35737416605737) (lf 5436448843) (lf 9372026984762366017742)) (node (node (lf 101715094462601) (lf 128656283091016) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558553) (lf 6308945990) (lf 1148553160883421374)) (node (lf 4362346521) (lf 35738356211759) (lf 140202699579551) (lf 3309867)) (node (lf 101716168335497) (lf 11953940561512800755716) (lf 136904835899561) (lf 17046683653))) (node (node (node (lf 46731190509587) (lf 109963242962996) (lf 46731190509587) (lf 46731190509587)) (lf 12282405043) (lf 5302214727) (lf 16175145137)) (node (node (lf 10404368998033204142098) (lf 131955757547606) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 119311441666201) (lf 3350935)) (node (lf 55528357404707) (lf 106115691372703) (lf 1892579) (lf 3162439)) (node (lf 1400875) (lf 12027736550504854511622) (lf 131407411765419) (lf 16643981319)))) (node (node (node (node (lf 79791760605864921497911300) (lf 15301640209) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315365933) (lf 43985364631560) (lf 69826572574823)) (node (node (lf 30238650327059) (lf 136351656640566) (lf 30238650327059) (lf 30238650327059)) (lf 34638441930775) (lf 5436448841) (lf 2039929)) (node (node (lf 1302559) (lf 139653681234026) (lf 1302559) (lf 1302559)) (lf 9150449853405299277976) (lf 122610245001371) (lf 3277077)) (node (lf 30239724216359) (lf 35738221944865) (lf 6912786470) (lf 3342701))) (node (node (node (lf 112161730035856) (lf 105563317338136) (lf 112161730035856) (lf 112161730035856)) (lf 16040468655) (lf 1663051) (lf 132507192090799)) (node (node (lf 13745439023113) (lf 119859653066816) (lf 13745439023113) (lf 13745439023113)) (lf 7010591510958326464662) (lf 1744981) (lf 2089087)) (node (lf 12819095703) (lf 35738222026781) (lf 8523604047) (lf 3178789)) (node (lf 126456052433063) (lf 1663175) (lf 136904835916005) (lf 12214255621))) (node (node (node (lf 663569) (lf 116559507521576) (lf 663569) (lf 663569)) (lf 91880723694654925561987088) (lf 7315497029) (lf 9372026984762097385646)) (node (node (lf 119307817394325) (lf 117661971955796) (lf 119307817394325) (lf 119307817394325)) (lf 35737953542185) (lf 135804250415255) (lf 2040049)) (node (lf 725166411895472272) (lf 69823350956063) (lf 1144036915530023070) (lf 3309873)) (node (lf 101716168319113) (lf 15369609413) (lf 132506789159081) (lf 12080021511))) (node (node (node (lf 46732801155093) (lf 125356405981236) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 7449862223) (lf 2023603)) (node (node (lf 120409073901723) (lf 126458467762266) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184567) (lf 136903762026649) (lf 3326217)) (node (lf 55528894308389) (lf 105015911309471) (lf 7248584772) (lf 3342663)) (node (lf 10994736881380318609451) (lf 118211393167559) (lf 129207784521898) (lf 11275477032))))))
set_option maxRecDepth 524288 in
private def p2158521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ac2e684bb09da2044376c52f073312942b2412f8afa20940b7806500c204bc53381f50b9a2044516881509e6298c3fd412f8afa20940e0816f0fb21edc032806100ae065c0b381ef03d617341658811145a0f3c25288150ce219ac2798215045e1fec0d787490dd21c0439f8031030601ec0a980c681e315f434f8825038205bc3ec87b700ca018402b88190732065c0b381ef03d617344088509079e129418986710cd6203c10a822f0c3606bc3a4874b0e9a1ba437686f10e021bac3888031000a011c0aa80a301e214f41ac812e8733206434f816f00ca018c0308a65012602743fd839905960b4c0fa80e3100617340448502873320640b7857d14ca02743fd80a3014a024c34f87d90f6e015c151834d14d60c341898803101e05e40c0835b06ae20d4348839914e20e744fe866b093a24fa4b6c6ed12d927f630a866713fa1b5a538c66d0ce20ea430d845b14df05544b2c965008d0e661a68399073619b430a86d714db14bc2b34a6b869a0194031806103ea038c2e680711022140c25280890ce2200c142839914d30ed44074a6590321364297853b106a2994533c2cb054d2996348806500c207ac0fa85a70dae0d341554a6385ba0a9a4a9c03112a61d22530c21b042a0ea252ec829148220b4301861702de15fc2ce866d02ce085452e4a5f894a19aa52ec1c10fb21edc032806100ae16742cd866b0cda065c22d841108e207ac1658a5d0dda1bac3818771000a00c41ea80770985297611587d900ae1c3c3a5875b0ef2011c0d6825f07e6296e1ac80a505492906520882894b3053c1ac83a694af01ec1424a5580fe1312529c1570ad5294619d83a2949f1854526c1970b39292e171833b0505292603380610b02160c4cd86030796204441685df086d291e4c48806948b1ac44144a43905a290636d8a32947f1b6c4164a3d8c0628b251dc5cd0b6128e63808030946f05fc4cd4a358dba20d2519c6b1106928c60f981b5100d28be03f84c2945b0f442bf495d8dd22572515c3ef09ad28a603f82848f031eb43c04a2785f628960da81f294471024510c5b10b6e19140dc4a1f8972287629085270201259e2938966943710042d849c789e6271a50cc5310acd285e25a84e9076e134250ac1970545284e2ba85b0940309040df49db89f21aba4dec25d039526a604980bb137a1f544d4809d0f7e280416582e905de1ef43e1827713e61f5c4ed86b50d661f043e580fd0526148c0474a01935202743df809314261f5c34a8009000e28044ff87c294271acc3e589c90a461f1a508c04706ce1da638987a30ed128061bc89c513b326b43de47618f621d824ebc5710d0d26a64de87d501261f244d482cb05ba0bbc3df87c30d3627444ec49a98f92275c00680090d261f5c35987cb0a4626a24ebc7c914021f0c006800b00120a1c26287bd0f8e12d44eb86b50d621f043e8827912d5283e0c585d3141b15c42c74a0b84ce0ed24dfc00d000e26fa38bc27905211bde02386f70e2d26f64de809d0f7e002c00486e10f86282c3de82e1050d282e34782770db21f5c35986b10f961f44504c4bd12d5281e1d386670ad52816252856a94071a0c2fd49bd8f92280c4de87bf0d1a1b843e182e10f7a1b6413b87d70d6212ec4b587d094071b843e18a018012001c4ffc157019927f6297856a93f70be435749f9848a0cc24dec2d7137927de29f86c893eb0f942c649f38d2a0de44e249f18c3e166a4f7c9c90f8d27b630f859c93a30db44e849eb836a16ca4f4c27b07020cca4f3c4030b612796123805493c71a344cc472d8f5a1cb24f0c5e11375277e0a1839293bb155402a472f8f621cba4edc9db06f20db43eb86b50f81276e4ea89d98f821ad44ebc6dd0fad275613d833293a711141e449d184f60b0a4e7c68f04ee0be416149cd881213b24e5c2470375272600680090989271e25a84e8938b09dc17982c29387153c27649c184ee0bd416249bf894a10824dec6e10f8526ee18786ae93730c1c0c581ec936f1f344dac00d0016160a4d9c54d09d926c61f6859a935f1ea43a649ad8016002414349ab880626724d4c4c50f8d269e1f884d708fe166a4d2c4030b6d268e38889a18f521dea2a1c54307e2135a4cfc3e90b35267625a84ef09d1266e1e88582933312d427884e6932712444c949978caa124402a49958d161a1a4c9c24b00a926460d1859c931f080419a498d879613024c5c4c107d20f2c1e44989814a028c4a049878c2e19aa4c2c0710985260e141898182de164a4bfc693070a155c36b497d80e20a1a4bdc09d054925e61e884c092ef068c15149758d961a1a4b9c5790bf125c62a9855100a925be34885750d0d25b6375800492d715e434349698b2616342eb818e92ab00140c0895492cf149401f49658e1e258e01889618dda1c0a4afc6170b392576373800492b715e422885fe92b302044abc00512ab00c437389538f5a1c024a8c70d0f5a1e1a4a7c3e909ad25361f7859a929709e419949498d0619fc49a49478806138a4a2c3f91287112c1e44941835206ac49fc005008e1bac3d8870e927b1c3c023493b877a0ee42fc4939860203aa49bc0af09d124d60da85b6925b24b4494493385c62232496c92b125a062c498c88d125f0bb442b492d92560b6c16c818b10b524ae16582911253249c44682e310e1249e16982d910e9) (q (ReplayFast.packedGroup 6 0x2b6c3598835096a2bcc15b8a898812209215bc98b15b62074571883115be20b43598835096a2bcc1f4869309ce166c30a86170dae20a436e880f15120adc4b54ad78d2e2b5a582c17f050d2c0e033806107b610f256fcadf10392c0613e868695c72b8c40e4aff81ca1fea57ec01908392b7e36d8ade95f70fbc57cc4a508312bde350868695eb14c41cc4af38d26138a578c69315df12d42714aed8ade062c2e18590958f2b1c4144aeb8b861632574c2a513120a8a573c711008d2b9604e83ef09b52b762de858c95b7207401980370a5a2b7427984fd1032204429886b315b620d2571c6d915bd2b7635988350ff62ae440c84ef15ba204255cc53115712b86371880e95bf1acc41a4add8db61b7441685ab101d28c61788a310ffd2b6e1cc8a3e9513201c16c834d13162a2456d881915a2139a56dc06700c601842988a9b09b2135c1cc87fb01260fa455f88109513132c25a8a8910321fec56cc53115352b5e25a894695ab15e44144ad38ae62082547c4351021103636c86db009600d4206867f06622a3c1054ac781e22abe3018580951f103433f83330cf61b2c547851d0bf110364c586d7081a0ccc547851b158d10364188279100609ec40382d30d0a1a0c4c586d70c2a20b4026804b009200dc01a80330dba203c569852d02060cd410585f70c9206fc56a83e10792164c2c6816f031e0a1c2ec80711022103426884a509e62abc2b64ad5904a01940308035032a16742cd81a307d21ffc1e481ef07b6178a569c6850d0620b44c5804d009600d42918815159e20a432d820b066a147456988210dd20f2c1e883c907fa2042569c98d15992b4604982a4959f1a14228895b065e1482566c58d0b4a0f22563c687009a012c2bb8ac695971a4c2734ac988a217e2563c5790cb52b160b7858094ef29dc1524abf957e0392560ca8b05852ade0d182a693172adc4c5804d0092148c2ad4ab7956e2b02561c30501d52b064c5804d0092148c2af4abf899e10d255ec8291577185c2cd4ab78db620b44c5852f073220442778ab695732a6c5494ab78a5e1b6c416898b07322044033806107f62ad61ed8434955301c45544ab3815e271a558c31901120c72557c1570ff52aa61e584d0954f05fc2c0498b806e00cc4c58aa70a9a14b2553c52f006e00cc41a852d0a2a145c553882d14fe2aa4339897295532aa430a86e3101e2ab636486b5069a0d6c40589d5100d2aa603380650cf12a9e41a898b006e00cc29684b90a2a2a9c40386b110521a6c41a8aa90aea1a1c13d8aab8d6a202a554c69b0cc20134025865f009600d42bc86010d0e09ec1044aa7906a2054297839910221ac441484d30fb2015c26085650796127455388250c3e1b242ce859b04660d941f989a39346011a553c57508060f22552c4f50d5d2a8e03f82869543018c03080af05fa03aa548c5750bf1292605780ea9317013402485610d9a0124026855b0a2a205440c8a9114921a0c297898a95271b74407498b9316135a540c1a90b3929265488a930a5e1a1c5248a80953f068c3ff4a9d87860ef421b4a49902a206434f85030d3e019c03084d709820fa41e584370af220a42bb8573104203c452486db0bc92a4e40a8a930a5e018c030804d0092158436e880f15361fec4c280e49537055c2b34a9982fe160a54bc25d03912a561f48434952714bc5458818952300dc01985130a592a3e024803302052a3604e84d89517024c26c4a8980c6018402480e501da0ac405c4a8784ba19b2542c6150b3528ce41486d914652a0e1e884c49463019403082cb05ba28c2540c6d9106129fe519882894fb055c50249b38d2626ca53cc6290b3529de04e87fa94bb1294338430b8c2a1672078c0f10ffe05fc401816f10520c2c52e4a73879e15fa185c4cd0615290e04e8a6a86170c2c53980f10ffe05fc401882909a605bc2838a4301c30a44070829694e7206453b84f314e620542be84c094ef05bc07887ff02fe29e4019808f01e21ffc0b7817f14f2205453e898d14ed29f60bf880302de1a1414b4a7781e21ffc0b7817f103229e407887ff02fe200c0b78049006e00cc2968a770a2a0efc14b867f04ee29ee05984ec94f3200c2668a5d105129de3ff82970d0609dc40383c907d210244128a758346167a539c4f709e62044516881494e301c42624a6b869e0a92533c60914cb0f4c2bf49fd811e0a62185c30b105215fc30189fc861703c43ff817f100605bc41480330616204427d8501011e2976521829693fb1b7c416430b81e21ffc1e8881509fe1fec00c86f1103205fc401816f1052290c148830b13fa055c4074a4384f2290635c880a93fb0b2c17c8807013a032a078c16f00ca018452e882501e220c42e586ab03e91bc627a84f110220f4440a40f181e220a452186e98c0615fa078ca5d104a05bc414806500c2290441680f1100e06d40f781eb0b9a0bec18088110dd2203a0a8c15100f6031a374c7fb0b571294097c1570ad903c62be83cb104a07043ec87b701e21a5c09785ab05961bc44088a2d094a2054338866b09e61ba430e87fb02ce06bc04a86eb800a1d2c3d886ea8de3019c03085cd080610da374c2150afa1f643db8057145a0f3c25288150cd613cc30d86190c3a1fec41a82a301320d34023870d0dd21c04018815313f916ae049869702de019403081eb03ea) (ReplayFast.packedGroup 6 0x3c401b8523102a134c378898b0fb2015c3db8abd0a0e02ec0fc84c30b36269c2cf84db09ae08d44c480690a7a0ae602380a70e261e8c39441f981e20fa401b85230de2134c4c58abd0a06141c410881500ce018456b880f09820f2c1e98437098607e441a86db01e21bc401b852309a620544c58831157a141c28183e915ae203c41084c107a6018403383cb086e130c0fc883500e20fc42cb87d900ca015c3db882d0bca2b1c37384d90a7a0ae42ce8197074a291c0f5816f0b02183c01887010f5a1c3402382550cde158c3874a478fb2015c3db8301061a201c401807912811c3e0cb87d900ca018402b87b703d605bc2c0860f0cd200c438087ad0e1a011c11981ab074e201c1718aab10050e963ec80570f6e020403b88031282201c15ec2770d2a282215cc0710fb20194031806100ae1edc30a8623008e1c3c3d88703148e15b433186670b0205bc15e8031021e02041d4880305960b6407181eb100e0ae414a42bd82de0194031806114c2086c16582d9074a038c0f58807069a0af436b4a4780ae1edc2b181550062183c12d86708dcf01c407883f10fb2018c03080570f6e024c26a806901c6159c1658301029e201c4a08adb054507e6038882107e202ec2cb87d900c6018402b87b70a7613642b28567012601a40a7815501c607e441685e50c3e0c04523859c83f3103c3ec80570f6e19842ef84a70ffe1e1c3c487ad0f621b9c38687030e3600140238031010606740bc81f902d92b5e01b85230de203c4269898b157a140c2838597102a019c03180610dba20d429d84c109b20f2c0498437098601c407183130dc6179255ec821102a2b5c55e883495c3024c26d4abd8fb2019c0308057009200cc3db84c107960f445478811086a269c2cf84db032e024c4c484bd077e201c2908abd0d2a04041c082c895af14ec26083cb151e135a556c6d9106928ce05c80ea8de31b6437886df1466012c02688350cbe1b8440786f1104a1b7c416861f006e03c429d8aad0a3a25ca56ac25d0ce12a3e033806107d20fbc5474aab84ee0a4a53fc27b05911bc601b84bd006e28cc2ba868b13161a1c2288521159e2c52206c3dd10210ade25e868681e300dc40c82b710622aac27c868d09721bc4343898b081a13b402480b3161e03c4024898b006e206415b88310d1a12e43788687081a13b455584f9016609ec50f83b904ee00d44b446f190320adc4188aab0af215cc078c8210de203c42c1440d87860adc418803710321a3425c898b0d0e0efc2908b1506560cbc206895b14fd2b4e35a883495570adc41886d915552af65888abc9557262c01b8819056e20c425c868d09c61b7c5554abd877e1482555c8350096013456a84090cbe2b245224a8984ba0e9a520c4ef15ad28fe1a68ad0856f206451f8835056e20b401b804b0092148c40a8a410cf619fc34b869b104a201c55e86e3101e0e4c1ad86b110520a9401b8a890c2a17e428e833315552a263ec80570f6e1b242a0853f09860a8c0348940948320645208a88957b0b645704a89856e20b451f8835006e201c25c898b1512138c2768093157a1b8c40782d905492a2651f8409104a0fa441a8a85006e1ac44148a698af22b22520c819147e29fc01b84b9131601242bc8b16947f0adc51f44df812613b215bc0370a460adc33087d900c6018402b804b0f6e013440a8a41100e29a433d867f0d2e137c34988250cbe20d430f86b110522a2436485410a7e16742618071128201a403a82a50ff60b2c0714a89806e0d341b08a89101529a615b8a6915c62b4a58dc6dd07152b8e2bc8a6895ab1ac456a4abd869a201c032806306b6203c1da80db15c529a601b84b9157a1a1c4c58037097213b40498a41100e0adc0328063009202cc06d8b1b04f2200c16982a5069a103441a835b14d12c6e40384b909da024c02480b301b60194030880b143e09f42288ac710422c6415282ab05b6065c3ff818b03d52c661b0834f152620d255ec40915792c56024803302012af61f480370972262c0248033104a1a1c1df852102022b3c55e4a41931600dc25c82b7162a1a6c58c88290d0e09ec5204b198d3612e40248b17961e1a1a58ac57915a72b1c5694b138cce0e9a588c049006609ec0804b0f84f6114450f4b0d8ade2c22585c697081229ea584c2770d0d2c1e13d868695731a5c20484e2953f0c4c1da4a898bf2147419942b7806e12e44c582b7106a2a2427284e707d21a5c55c4a89856e20d44c5803709722a7c34d84e307d227c45444ab993e2209254fc093056e20d401b8523102a0194031880715721a5c4128b07054a0d341ad880f076a2b8c1898a9f054d2c1e031806105960b743fd8adf930a03b255cc807056e20d44c5803709720194031804b0092138c56f82cb05b20b4c4078803076a0e5413c8ab895bf201c04982a5100e024c0328063069a0d6c40783b515c62b7c1534ae3809202ca56fc3130ffe068c54442b7931600dc25c8523102a1a4c57984e701260adc05788070dba203c16c82a515b70d341a78abf881a202a55cc3c30d0d0ade25c80490ff602cc04983e90d261b74407815705de15b406384a500fe2044401840304ee20943438579157900de01980370a5a2b6c40e806700c6018456f882d0d6620d415b88190a620e6455c88110ff6135c26c83e901262afa15bc98b103a))) (q (ReplayFast.packedGroup 6 0x2cec4ad4a138c2a187c30c88e511ce100c5094b59845a08ac1514b5183ce0b2c18588910626210c5a8809d054a1b7447686c509b12d462ef88e90b9a23940f381e106162244183887907620c4c20783970382204c3f488df16a223b44f689f10c3e06ac1f486b311c212e4570860311ce2d6459384ed016604e4567833296bb081c1984ae18b0219b4335818104be12745704b59902a180c4738967040e089a5a8c39715c51dc63d887709683180c473475d822a02420f3cb5907660c2c44881e70eba2d045a88b5b8042038a5a0cb410cfe2d64198833304d6099c18581e70dc2134c33e867b102a045401f820b07b2111c1e483fd0dba1a725acc1e70dba23b429d83b516af051c2b34b5587fa16da5a8c843154b02745524b41968209ac40a86dd16a12d4e010850101d52d2e04e8b16968b02744214b41968a0c2c44881e7076a051c37088eb168207cc36e88ed1622065c4f688e503662d2c421809d14c52d2e40a815b00aa100435888e70aea192c2d84b45861622440f385df11d2173447288130f8e1fa436e88ed13e227b41f88989162d2d0600b80211086027416e80ca954b2c5c4be475d8eba25f636e88ec8ebb024c58b81e68863205415380930861079e46f81e711ca100c25d8697102a1d74133897d086313b42188b2711d910c6367843092fb1d7413388df03ce239434b85cd08060c2c448809312fa23ac552884305ba02cc09c83330d0616dc0cb82a6954b205427b8021015a10ec02a84850976138a3aec8df03ce23942e68403102a1b74476875d154a1a5c40a8b4b0d061a142db84ed03662c9a552c81511be079c472875d06162d041da497d8d2e1734552475d8d2e173420184f7004207cc21d81b3097613a427180ad090a01520f3c8df12fa079c40a875d04d62d145a8cb4f11d92d1613388150d2612ec21886cf07f613b2218c69308611d762ec8b3d10f20c2c4488b4511d60b4c3ae8815168e2d2a5a4c6b111cd0da63108623008e1da41b4475d89ee008407480eb00e20ecc143816f03e9079e3ae897d11be079c36e88ed16922c424a8c4a712a2011a5a4c81513da065c5a888e3102a07b40b785810c06239c5a583b504f22cbc0ca89dd840a0cd2218c97f13ba1b5a0f3c8150bbe23a436e88ed0c3e27b44f8819707d2079c2188b4916a309ac5a7c96716452c9e40a8b270d6601542a788e0969307ac1da8b4b165e09e419a84e5844606520f3c5df11d2238c40a8b4916960ccc127826703ce19b43378603092e239c21a83b9097613a4272867b027a17e42498054969319fc5a44b4d8cfa13925a5c333165e0ed25a4c68516670fec274475d91c625f446f84f7004203ac1d9875d0bbe07cc0fa819702de2cca59fc27906612cce2cf83e9167d1d7627b802101d60ecc1858891072e204c3e388e90dba23b430f840f03822ccc306860f13da27c40cb81ab07d207ac0b7858307960f5421a8773092e1ea4337875d04bd2cde2f086ae92fb237c59b85d906162244049897d016604e41998b478d062d0a5a2c68d154925f659e88790bb213dc0108b4511d60b4c153819703e607c41d9816f12fa03b25a2c68d0d5d2d0e1ee858c967b062c38b4b378dba2cdc59e4b41826602ca59ec8ed061602cc09c8b3d06692cde47188df09ee008459b88e904de177c0fa816f07f62cfe21c83cb0b052cde46f8021015a238c36e88ed102a2cdc33f833106662cfc30188e7022e08144b38102967f187c5994b3d902a1ac435988e711c22cee1028966966f1b7447688df09ee02b459b4b3987f6138a59bc8150d621acc47388e109720fec271854b00aa081c4ad4b338b0219b42ce816f16652cd62a686d69667093c0cb81ea966312e43434b2f8262044c0af4b2d8c3e2c42595ca4d057d0c2e1858b118dc623a2185c30b0d2a23b434c88e50c3e0bec34d88df0a762c42594c66d02de093c0f54b278a962c8e35988e0963f238435988ec86170bec13d82c1036a239458f88df102a06c44e880b100aa065c18588ed16461672592c44d07912c8e17d827b058212ec0da88e50c5225ac473430b8aaa0c2a58fcb1f11da0bec13d82c1036a23940cb89d101262c84185c30b0dad2c8629784d8963f0bec4e88b1d81262c5e29d84d8962b0f8c2c64b118b3a13640cb8093057d2c3e12f8047074a1d62571c6dd11752b861f989998eb21dde3d68776871f06d4160438d827e050c4cc42c7871e013c1c642bf858e19fc15f49eb8d3227aa56dc157018d2b5e19b837f02052b1e1bf8992957b14ac294803e83bf07840ef843c951314e42b58a4788e2135a4c5c14307211dee1bb80ab05851c3e1a782a28e1b0e0453f4703827e13b22d4c6890d2623e21d2c7ad0e1907e648284fb11a1030641081f913161bc401b882501e2148c40a84d300ce018426083a507960f443fd8507102210d421e83e90b4a16a42e685c50986136c26b87ff105a02f4060853b106a1b7436b880f069a2a221d2c82501e200dc291881500ce018c03084c107960f4c1e88811098601c4381853b106a0e9421a80e507d22b82381c071102202ec41287d900ce018c03080570f6e135c26c85650ace0fa4049806908e2048c085843701c60fd42e682cb0ef21dec3ff87b10f521c0c38d873b0062020c0ac870182f61b9e1a28282874b00dc36d882d158e15d43248ac883f3) (q (ReplayFast.packedGroup 6 0x16325f1c25d07410d0605782c282f70d040bd828297c31ddc3b74bdf84ba1eba5eec91b094a235a5edc3d701061c843ba4bd984ba0b7c1d04bd7951a22725eac25d14b92f4e303896297a315bc2c64bcf84a619ba5e6c68305852f2e04286f30e3d2f2604982c2978f1c743824bc5894a107a5e1c05f00b615aa5e0c8f10a6223f240ec81d00a92efe1eb80050ee92ef635a8bbb8d76241a5dcc72715cd2ede0ac8bb58dea1cf25d9c3d309812ec643e853110f52ebe3c18442975b2eb417682e310a92eb642d82e710e92eae5d582db05ce21c25d5c85505a6215a511c33b14452ea635a86b311552e965d28ba78a6a14ec4774ba591f614c44834ba3840617f25d0c3b709d1155e2aa855700a92e7e242848f08752e761e184e89737128c24e89649733022c1494b97813a13725cacb9510ae0bc441d4b9585ba0b6c41b4b93827a040a5c8c2f10032072a5c7c48b0bf12e36247848b07912e2e4278ad5106d2e261aa836111192e1e027855e970b21bc48c8b8394ea22825c0c5590926157c02781410cbe1694274455d809e15822acc55d00a215625bfc6730bf12df625b896a96f7050405c4b798aee16c25bbc061004d2dd6423809d11292dce08e84d096e316cc2dd84250bd92dbe2fd87ad0b252d9627d8b0b8b921aba511c2df13ab05fc14147b5869e0b541d047b388a20f223d8c5d50d5d1ebe0ab82eb07511eb6111818e8f570d3c16a89768f5305f42c047a38aee288a3cac4bb16151db61b689d480b308e45b2401d80b2007200dc0590035007e02c801e803b003c00e401b801e006a00fc00f003d00c63b68030800b1db400247478eda1d1a395c76d0e551bfe3b686fe8e431db439047358eda1cd2023c795008d1df63ca877c8e0f1e8c38346f58f461bd2379c7a30de51e2e3d1878a8ddf1ea437747438f521d0a393c7a90e4d1c763d4871c8dfb1ea437e47158f621c523cdc7b10f351e0e3d887828ea71ec43a947418f621d0238dc7b10e351c4e3d687128ea31eb43a847498f5a1d22391c7ad0e451af63d986bc8e2b1ebc35e47138f561af2385c7b50d79011e38a80468e0f1c4c02340318e1600c2382c70500611bd63838030800b1bd400246f38de60012377c6ef00090da630f8368959b15dc5664989802226224a0c01312810546170815096db185c4a64b53862e2d4a5b1c69916c50e3e34c838e8ef70bf43bd4b0d8d322c325b5c2d3135902a600880a884c30174130415980b60562042c0090109097e02e825e8307002c0c1418580160612053c011014d06be00981ae835b004c0d643f3802a0fca1fbc01507ed0fd600a83f487af00341eb43d5801a0f5200ec0070039006e003801a894f017c253401f800e007a041c00901050e36346838c96cb01945b24b3d860e2cf24d5c697135512ce03384b2895f019c25744b180ce12c2138c06504e109d6032827482c7018c0b1416580c605920afc06302bd09ce032827282c3018c0b04b2f80c62cba5b4c5d70d5d2d9e0c3820a96cb08841394b6384f60e3a5a7c15705c20e8a53dc02101d507560ea837314f619ec476881506de0dc402a86b10d662d3c47388e1040a113c2ff4b61895210d25a7c815169d2d7e20585ba96a3113c2fc4a7b83aa29ec1b988ed102a0dbc1b880550d661ac447088e71677113c2ba864b0bf129ee37188e503aa0db4448837311da20541b7837100aa11bc1a683970382204c3f488e914f6233430f84a50cde19ac4f686c9043206ac587c541161d29ee47281d506e623b4474861f06da20541b7837100aa0d343648b3b0d6614bc29d88e111be12e427b83ff14f52cee36486b30a5e14ec47088df07fe12e42714b2d804203b24f3c69713cd2c9e34b8686962306242c74aa587ba0f224bec13d06651d361028330874b0e940234711892e15aa0eac1d516210c2e2cc82a283cf08dc11a82a283ab0c2c44881d50626210c4be81e71696237a0f3c97d03ce23340ea831310860c2c448830710f20ec440a84a50e221acc33588e11676238c4b38189044e08145a44711894a0b2c40987e90c2a189c30f86250c32239447386970aea15b40a680470e221ea43a68aa50b6616c40cb83e9054e030c20f4aa591ca0b2c0e087e903b2170c2dd88e307d2107c06180c5054e0a1c0bc81ae83ab1b7447681e7119a2a9436e88ed03aa079c46684a5164e185430f861911ca239c34b8575081216c20eac1e7119a1b7447684a503aa2c9e337824f076a2b860a3856c83ab079c46681d5154b237c509c53b0731075630f88e50c32239c2ba861503ce233425286970ada051c1da81d5140710242dd470980621e5438447698ed2011a0f3c1e711c6176436e88ed11c62d24218c5711685079e0f3830b11220c4c4218aa50862079c1858891060e21e420781c111be1a5c34988e514062c44476839710261fa459d8ae0940710c434988ed0d2e2cb4472443183ce0c2c448831310862a94218496184be00c44b0875a886310c458849f994060cc23b9c7a90ee510c646f8b5103ce0b2c1858891060e21e4189840f072e070440987e90dba23b450986b311c212e459d89f9164e2b844728403086213b40cb85b701660f1c09c852095c327b40d58ae093f3237c509840f0382204c3f4822915c2239420181b30b6e16e434189f895c32b844f84b3b8d66238440a860311ce) (ReplayFast.packedGroup 6 0x8a40dd4d31837609246984d65869a1b5a6b1c497086d35860cb81f09abf09545cd4d5d8a6213626adc44f0c7a17e26acc4930bf1355e11e82729aab19cc36b4d5385fa02bc4e84d5187021b5a6a6c2331a99353e0b3828292a7254c0d64d4d84560e826a5c56d08e6129a6a4c6690751351e12e8d45894a19ba6a1c6eb035d35061a282831a7f08541d04d3d80f201ba69dc02b068e0ea468382609a730d1c69bc1550745313e2798c4e9a6b0c9400d4d3388f6166a698c2410bf534be12583929a5b082c19b4a5b859a296a604c34718112946166834f14a134ae2e586ae9a5314c45464d2780fe2c12692c1b90b75348e1a48d218dea1d8a68fc9a107e934761f8859a9a37029426c4d198a5e1b5a607c353181d27de31289f69a2f0e9c08683a09a2b116c2604d139a220e8c08584c29a23043c2614d0f89ee139a686c66f073a15b2685c6150d91342612a81e70cd9341e252856c9a0b06c41ba82be8dcf06043734d03840e17ea680c35b054533fe143857d099133f60a9856c99f7050c09e833499f3051c0714cf7815a058267ac25d038933ce12e8cf1834607123dac25d0f6933be07680e90266058263fc43918fe10f215ac2b50b7533b660b818102f233ae0408ce987a6255a673c13702c133960c0858099c70c44670c0890525337e1f8893e846314bc26b416b846205ac0fd4cdd8316163a66dc25d0cdd33661528cc906b20e9266bc381066125560bc8954980315d46004cd5802a258c6664cd386121c5a668c6930aaa194c36b4ccf827202ca666c47b199704b449e4cc9854a08cc1534cc78bb23316010843899871a0c2fc49d585ce2752660c6390b65084e37188ba83fb05a410981fc997f01fc0644cbd80f21bba65dc2e1145132e61df85f8996f05fc5574cb5879629c2659c00f00261fbc0bf81c69963017c02e866e995f0f3420c4cad802a004426d4cab80621e32631c56f18c532a617382df1191329e51188fc994b09643384027804e328e35a8888993f0bac0ab83a6992713dc5f84c778c1e19b262cc19d0b3931462ba85c117ef31dc2fd40e78b823142013c6b5004e039a5f7c13902011cf61f78418804f21bc37088cb004e288c48843258dfa1c12013c86f0dc2232c16f833b050605bc14280710dbe248c12e86b9123e15c42c786a710de20d43da87af07522fdc4508853028e1a3c07687b1004d066646e8a2b1231039e35a886f10661fe43eb892505ce324c4768bff18b2039c488817f13aa288c1438325119601fc03c899b0b02160c371845f12461c1437a86fd0dde1cf400e816d039606643348bef18c31594093856c81cf1ad44928c9f0d6a324c073852f0af621bc49288ed18b22ffc17388330ff21f5c49186b9177a28bc260891f10a60f2c2b88c0702de1eb414185fb0bfe0c8c30a8ca10e121e743098c110a7a04ac47d82a518c22282650c4a308be19aa073c6b5124a039c64fc6e31196292c0b786b9123e326e2b885930b1e19cc49d40e790de24944768a2f18b22ffc17386e51246039c64d4c9d8bfe17e4122820881cf0e5c42988330fae0e645da85670aca23740a384a309ee1bd439e8159024a0a9445082fd015e26140734c9b8dca0e5c491886f124a23b45178c5917fe20cc3eb88fb176a136264cc5231749325e0aa8566992b1ae448f4c938d6a1aec648c523120d323e03480a8991b15bc2f547b18a021ec2645c4a510b932261f284d09737017c5cd4c878d161a3c44c4c8581d203ac08c8160990717244f34c818ef20fca585c50116152b0e05784f91585251e27a894696cb1a2c5b24bd986762f6263fc483096131f638e808498f7164c63cc7ad0bfd31de3d6858e98eb02042614c7389461592559c69b156531c62de8c6f8ade163a5dac5670aca048c0ac84a3176931b625086050cd531ae0ac87070e7931a6371890298cf00540078bc50fcd3196371889c98c717044f34c6189721a6c0578c5f877e13b252bc3e9083d0d0e1a18a5698bb139c27683fb0a15316e0cb85a098b30b9c6054bef97362fba62bc627179d12be23184ae98ab055c1d1480390060152629cbed0b3902f605e856698a315bc4fa4c4f896a1342626c11b01d9312e057869b0585312609481250195311e096853912792dae5b587be978f2f1c0424c458e46029a621c06909b1310624d856a987f1cf40ac49a98012001c4d480c8987b0f942ca4bf38d362fca036c06d09b130ee0ac8a88987311f426b4c378d1616ea61ac8850c3e2202619c8830c322212618c157107130be1d2893d098613041e98a3900ee25b220ec3d1083930b609582a498570674614c01d038d309e19d8b4e984b232c1a788a098471a640578c20983f1a6c25c8c1f09da152c02a4c2189ee100c2744c1f8816015260ec22f046a071260dc3a514720f4c2644c1995ce1bbc60bc07909852ee615281e7177202a25f8c69b17e1305603c84c49827187c4614c118cda19ac1298b9a981f0cec606c14f0745302e1a18c0981020a12603c5710b25301600c842098071834251866a980318e42d84bff85ce05ea5fec61100621e7a49bc69b126d2fee41187f112c92fe60bf8aa897ef1ebc3da8853060a22825fac4110ac92aa62c18aa9050d2fce25a84f317e302bc2734bef82b215b25f6c1a1033a24fa5f5c33b05092fa61d2876e97cf127c2b24be58796)))) (q (q (ReplayFast.packedGroup 6 0x314e0608821006e20442e085d10bb21ffc6298825105a20d430f883100ca018c6fa88190a76015c3648507069a0c241da4df5904a20b441a861f132237d44034deb86c20a8a65ac3fb086d1da60ab8d7680cf019c206c0c1104232ac2c680c1104200dc206406780ce201c0608821006e204465585d90ba217043ff882d104a09740d181c502de164c1e583e50fb1019e13b80671c060304410803710220f940608821006e2044655858d0ba21da258cc4bb13ad019e40a80c1104200dc4088cab163217443b48e3300ce38e465a85928ed30e5c34a8dea80cf206437880c1104200dc40885c1104a17643ff85d1105a097413b804b0b1606ec3b482f71396019c555476990321fec2838c9f151e0d343b484da9c7309dc14b4e33995612ec5844b19902a03044108cab155b2f942604a77859a0a0a537c14f14dd29d634984b50d0d00de6298815131a00da145c073050d00de01b80c1104232ac2c64037806e20c471a8819018220842e7882d0b7e20946ea8aac806f38d440c80c1104200dc2e185bd105a29d4145882914ee284c41a4a7781822084655804b006a1a4432485fb0bf21eb41048279078a275a145c7ff006a063c40c8cab00c601840258049009a1ac441a8691073214c440e8e41097a201c34382db04f20a3c145880b0172038c58c8a7694eb03044108cab0b2500de06088211956164c53a869f081e17ac4128e3510320304410818b006e38cc71f88349c670134025804910060b8c54940379c6a206441283ef14ea20b425280c110421a7c20785eb0316107c0b78036818b1a5413d8381058100de026804b0092200c34f8287006e148c2b68e33018a1fea53ace35103220941f780c11042174c71c880714ea1ffa71cc0c11042174c6558e391c6a20644128e3f106a012c024804d1c8235c440e4e418d2a32ac25e8b089c7f14ec5154e3d815e272a71dc2770d3602bc17b82c49c7300d471bc18f0b2538d626980f09c6703044108cab0b1a164c2ec81e10a0600ca718c4bb0d0d38be060882100ca01842e18a269c5b1a443434a958436085c0e2406780ce018404980d3152a136a690cd21069538ae4cf84349c5301c414c4e2781120a5a712c093136712e44d94e238e121c2a710c30d09fa02245964e1f87460ea411682609c3b0fec21a4e1b897625ba70cc6491c2f17e470ac3bf0b61384e53085809b83059c2c046379b8218da708c4a51c1f180c33546eb8dd606b2706c34d0702309c4054e0b8c0619b2704c49d0c4a19aa703c45f1a4537161798dc49c0b1b844074e03995637da700c219043e0ea26ffc45d0ad937f622f834717f937ee10b82609bf30e740e24c418a7e31026fbc4b70d0d37d6655804b0092013435a86b3101620746f9c27b1be312e434d86869bdf183c51c42b784f20ada6f6c19503e903062bd80c09bd71bc43724de995a213b26f3c35b05ae25ea6f2c1bf03d52c1e34d8b069b8b0db46e244c78796131a019c06300c200cc04880ec9bc70b641544da584aa36926f0c58d0b2607842f54c3988fe30e24dec01905d626f26efc47308fe19aa49ac5c31269377612e83a89bb70eec3434dd98b7616c40ec85ec9baf01fc3fd4dd587de27c26e9c14d0acd374604983c309d9373e10c83a09b9b0b240ec82c29b97065c0f74cab8ae60302629c523006d28c60858cab094d1ede3c484a680af1edc02b8825018216f44168a311426204257fc27b16f929161b186270d911ede02b88250f6e15d452247b7818228c402b8825162e024c0258049009a16341e587b710062bfc40a804b009201342918dca95ff018c03084c500e201fc57f47b78b1e05bc2c683cb01261edc408806300c233743ff83e1102a13141db807101ca1fec04e8019100e071c34c81970b6d1ede03180610f6d16e633d85b896071a643434a318a76019c030894f086a0f2c1ed87d9898220523dbc2cb01d628c43fd40578fb2019c03080570f6e14ec0608a2b10222c0c40a84d909ae0fa41f88a8f08760f2c2ec85d1098a1ffc4168c430c3e1b240948c5296072c0c2e883e5105a2a3c4f84dcb8d6620726e4c43b076e10f26e3c3c3197137160328063076930a615380a3013a0a8c094859d07de079c66f83a502e61be461449cb858a272c1614dc3823a023a6e0c6f70f4d36fe33f83329b7b0c3c18880229b7709e46704db98226040a6dbc1b30b6526ae52089ab1b6b05040594585801a002c2c24db387fa16c26d8c08b020536be16682a29b5b128c6c24dab8c2e220a6d4c8f711522f6445e4da792ee23ca356c1ef0d5a07aa6d2c25b12c9368e13b8b7c9b43185449d4d9f822e0cd2676cced098531561778c549b3b08341134d9b823a14b426784cd0869366611182089b2f045c0814d9585a60a0a665c4731995364e2ba86990b7536462ba86910b75363e1498297061e06426c6c5751b171a5c2dd4d898a8e0d7c3644d858a7615924aac3d312a935fe6c08d7f1b0636126c3c4db08f613626bfc5810f5235fa6c2cbed127a071410c89629b07068460e859c9b0305f46bfc17312ad28a61748a289afb0bec1b68b629af705e41434d7985f60afa6bbc09d018d35d62ba864d1a0535ce09c80b49ae30fbc6b7c53109ad35b62a784e68ed3024c16447118e2210d22a2c76906d5026e04d854509b135ae12b817d038935a605882c89acf) (q (ReplayFast.packedGroup 6 0x10247384ec7870e0e2436884090aee3aac15d85ba9d8b0d1c1d44ec3815e3b0617e82be999713bc6654ebf8db6245275ec75f1c3d3aee0d882c89d730e1c75bc38900913ad62688b7301193ace36e88c29d6306c415f4eaf8b9a0ff44a44ead86023a9a723c5cd1c8d3aae02484051ce1391e3298e469d5317340da840312923a82753c3891d4b02ac15f4ea3816239ca750cd691ce63a7e2bb8a029ad30e246b44e9d86fa0dfc02449358ade24d274dc9a10e093a6617d8b4c9d2f050c249824b0091095e69f825703950dd61bb837500913a562bb85ba9d2701d44104e918c9a192c0244e8f8e861c122d7c0b1009e16bc7384e8d8db623da745c45119393a2613b82f5071d3a1e13b82f516993a1619f8b9a9d071be400f4e8183e607c411282729cff193c36b4e7d84ee0bd450d4e7b8072064273cc2f10032032273bc2f10032071a73ac5cd0b6939ce3298655009139c62ab8e6f897613b2736cb770a0603a2735c4d711e1082610485fc995f34546574e6985fa27425a6c1b50d320b12275cb4d09d519de33b82269ccf1a342788aee9ccb178427d83030d5d398e731883f05b220ea731c2ef05ba2232730c84d05de231272fc6b90d6e22aa72ec25d193d396e01184349cb30cdc72bc13b020539562e0804a9ca71acc47d4e518d6e23d204fc09f19b12ac61488ab1052d373e1b682c09b7b087c6e74d3f843634fa682cd05110500ce0198dbc983f00cc60f4ac780662b1a4cbc033132d008e0198022804b00cc012403f806600fa727c3370662365e09d8d969c9b0a0c1438583021e117c3824e4b8302160410f82829c9317143218e47880216d2524c30114910d06180834092e300cc4b84e458e02258a721c82d05912af60198abc9c83248c1ad88c69c7f138c2768e3789ee02ca4b3c03312cd20d60198699058a16dc41a85b29c6b1234719c4b90a4226cc717c11717dd38361c18331048a1b5a4bec14312f9381633f86831c0716dc5bc82490371375e1ad86c89b8b2b644784c7784b631da6c0cd810bf936ae1a78d9185b22ba26c0c243041134ae3458d2a9a4f113410540f392c625b403b80f300dd26962e689a49a13195436b4d058d62222266fc5bd0b65335e3598888999b17042d94ccb87fe138a655c2dd10e131ae358888298a7060c0d687490e7d308635c887297f7068c0d48182894312841e7841897ef28e468483a497db10cc21b8bb58042141a257c481095d0d8635a887285570d841554b0b804e21ca57cc14f17352b4e2988564957f22b40bf885895430b3416f885695272354547c3d115f128fe4428dab110128d624084630961286e0d882c093cb01fc1708ada82c705840b18119004203a24c9c2cd12f5255611e81f2906b04fc4c94831804207d2416c2490091155e019855685cb0b94693482985a225ea3d1c60b19c9196633d87a28b7300cc08a803e8b6b16e42da46578cae014c32c482597862ed2410c00b1b0120660058954902b005466f481180262fb2403c05b18d51ffe3e78bfa8e030b7c38047fb89262e3a3d1c6811739120e34b87a2881b017c66540c1802a3332033c6971841018e3458b0a80c319246c8405785f6341202ac27b19ad013621c84830879012e50d80498066015201bc86d036a245a01ac9e50067015c1cb8067006e20440608821195610342ea85d90ba2170441887ff175a20b4412825d006a201c0d181c502de164c1e583e5085a00ca01ac829106a015c0608821006e204420685d1105a17643ff825d009a012c0248067100600d43fd87af1c1a0cec55f40358182208401b8811081a17640338cab006a018440a83e51c6d01860608821006e204420685d900ce32ac01a8061085a38da030ce35103203044108037102210342e0882500c60184261807101ca024c26d898d151d20a602b80c1104200dc408840d0baa17441cb86bf0dc9203e25e89d68de31a5434340f1873a19c2019c057009a012c0248067100620541cb8319098a00cc6eb40658d1e0c143d8405780ae38144184057806e2044060882100ae1ffc2ec806501e22052032c0c1104200dc40880570ffe1764407804d00960124033880300ca0184371882d0de20b2c16986dd03e6201c41a8197036a27b441246f1901e015c3ff80c1104200dc40885d90dc620b403280610de2201c71782fb104a1b740f98835032e27b2378c0c1104200dc40885d9009a012c0248067100632ac03280610de205bc0fa859106260f2c52a87fa8de30134025804900ce200c01b881100ca018c37882870ff601c41898b5b147e0ed2405c3cb0b291f660df81f28de30134025804900ce2a8c40140f1806e20440608821195627d202bc80f0dc620b440786dd00ae03c40608821006e2044655858d01ce0f2c3ec40f18cc220d402b81c100ce03044108cab0096013432f86b117ee20a202bc04d0096070401b8811018220842e885c1152620d432f80f10182208401b881100ce32ac3588057105210b45b7406780ce1bc44188c530ffe202c176880e9017202c0498c530ffe2a8440c8a3509b1202e378883100ce314c3ff82db100e371440589f315a5314e03382cb006e2044060882100ca01840c585d903e92a86378883100ce00dc40882db05e2201c3fd84f7154128d629d8a3480cf019c40786e100ce203c20686dd18a537d617983790581) (ReplayFast.packedGroup 6 0x222417188ca9827304c463501584ee0bd4148501391661ae448d4afb90f621dc57d8880a02323cc546884aa01f23d4546884ca01b1ae4454500b8cde08643355009918637744335007911e227444c889b16da224a801c88f112612948014da79152224c45e834f1b4d40164478a2b1131400e447873d1131400647288df145623327ffc8e511222adc42f4ffd9f1e0c9c2608ff29ff7160c2bf860f1d1f3a3c0c14ff39fe622427a0cf4110c93fe605188149fef23ec7fac8a1151a214a7b3cf6711153fce1a788ba9fe32a3441f4fef863a0a4a7f6c6b111353fae2fc82450bfd3fa616982e910753f9e35a88ac9fcb1ad44594fe38d6a22ba5d1c65117453f86027865e9fbf19447eec2030bf53b863488ee09fb701240d882c105920c0405a4fd98caa06cc2dd4fd7830e0a427eac29303c20a5a7e9c8a306b6222a7e7c8a5115228ac4574fc78d6a22d27c2c1b705913dfe34d84e89eef249c49988709ec722b41aa88c09e930d3c46042b39e920acc25e83b9077a3dfc7bb858b0c8e3d8c4b38fcb0dc20e4a7c1cf830c3e18644894f83922a18a448d4f778a463d2425e8f7f077a0ee4159846d07ce178425e8f6312ce191c37083931f960cb457b4f63897a3e143448fc68c8f09ec3478686865b09e40c942b39e9211b41e584bd07720edc7bb8f7f0c8e162c1ee83e112ce3f2c02482b309663ec47c28f8285673d2425e8f771efe191c2c589671f96012429383e107ba0ef41dc83cb0ba616f437186db065a2ddc1c981610a960acc28180911ec63dcc7df4fcb848608f4113432d897a148419686769a5b0df413d8d2c8c8f3d247bb85230c8d3dde1de83b9097a17fc79c893b065a14840a18f768c8f10ac32383b7077212f47a483cb1efe3f2c2f28fcf0dca3f4626081d49f9f0e0c02485511f053f3626088e311d21ba44734fcb9f620e0c02485510ca612527e4c69709c53e161c18f849f8f148419586869f8b225c169887e8c8f148c3234fc384f62c0a323c3bd07723d244b386471f8308142ff46479e9210ac1db83b90796191c7d84fbf898223b27dec4950091191e1c183850092154432384949f7714ec47a4f7f82863dfa7dcc91310d225dc44d4f738d623dca7dbcccf09d53ca62a68f289f6b3ce410285fb0bfe113c32f4fb3865a14827d8c4c11df93ebe19482269eeb3dd47bc4fad8a2a17e4249865e9ef312f47bc4fab85b625da7d4c69516113de62288f789f4f23341cc88e89f4b23b47d1c8891f4328bc4294f9f82861a5c2a580350092092c2dd4f9d8d6223b27cdc6b51f1d3e6614b829105ee023a7cbc11d052d3e5617a82949e6b3cd44424f93820214827c8c0271f1f13044534f2784ee3c9a7c6c8a71f171ad44764f8985ee0a427c3c2f705293e0e36884949e933d247c181430a2a36047bb893a9f0b15440244f83877212f47bc4f81836a16ea7bccf790a413dfe09d8f7d877214827a4c3b9097a3de47a485209ef713044714f79822e04ec0804f77892601227bac1430ff601226c0c24b17463602159c27b097a1a1c159871693532374437891911f626a44294f7391ae21a448988f5135221327b8c4ed09c613e46674f6f89661252619cc3311113db6457861f11653dae45a8f698d6a24926d3c8931b4e218257ec6b5115126a61f78afc8f7326a43dc4f6791522a3441e4f65917a22e44618b6d118d3d8e07282b101d93d8601388b69ebf1ac44624f5d80a60e2a14ac27705293d6e55f88729eb3228416988889eaf22b435a89109eab22c445686e911653d4e18682929ea31ac4792c8d71e4a244a7a7c5cb0d1634927a6cc0917f924ce499889f059a2322499c92712653d2e15288a09e931b4c64acc951e8f1ad47a2c6b11161325664a88b69e871a5c74a442b885611a41f34f4184ba230279fc911123e1ba44914f3d8d62246a79dc8e7112223a4472885f0c32264279cc24b048617ea79bc86f124a2224173886f123225dc4504f35910221ec4418b6d10ed3cce25c869b09c53cc645a8f2f8d722472796c0e901d604640484f2b8c2e2642794c4b915e53c9e1798290884710b421184e29e4b28ac47a4f2382fe21a2790c30919c13c7e358891c9e373c6c4444f1d8b06244278dc86f1532244278cc30f05213c5e29d88f09e2b14ec4794f13924614ec47b4199833223ea788c9191e1f1ac44894f0d922a0fbc46c4f0b8d62242a784c53b11f13c1e435890d154e2212782c26b044d3c0e48e86b112493c0634e86869dff0a4414b830d011d3bf65a488ec9df732dc42f4ef991e223dc37488f49def221444186e910fd3bd634b84e89de725041514ef1807e11242fc4339827e04e419c4eef827202e2776c0ed16d22dda775c5d113e93ba60c5830705313b9e0d08ee58c5a1672614c279052d268e0d1859d08fa30a415382a303ce0fcc09489a28c7b18f431f80489dc70f6421b846307913b8632486d69dbf15bc2d885bb0b8606e276ec5750c92279a76dc089157a3b660c382989a6b2bcc273840b015a01223b5c15502ae34d21b5c76b06d53b5e0448c4e95f32be41d34ed58b7616d42b785ec9da715bc2e185b297c70bb45f14e75880639d2768c24703713b3e1dc84369d9b155c5204e558ade3952765cd47119d3b2613d897c9d8f3b1c750c6cf0aae06dc750868314053a860db8ea09d8f3b1c36b8d091d46))) (q (ReplayFast.packedGroup 6 0x3dee79c8b5c9d830db47604f7382e206740b64f1b889601226aacf971f3119de4a583370486082a159c2cf15450666106819905660f2c33b8ee10d2235542918fcd0cee0664159820d0d221b744b38ee10dae0ee43298d551a12162c2e182751b3a2bee25e804901fe148233bc5231f36148c4b3820d08da0f2c33b83b9077a0f9c7e085c51f9919de4b385230796161c1dc8fc11f6110be0cd8c18841b10bc36c842f0332148c23684bd041a0ee42908527077a19dc57d49759e16244233bc52308da19dc1f384bd085e08342f083b912ce0ef41e58fc10c8e2bdc13c8f1a885f148c33b83b908da12f40cc852101de259c107852707ce10bc21683bd079625d47b98bef020204c436d85e51f9a24ec4ad81f70442088c36e8615038241e4829827f202a3dec83c86151f1e409c80189b50afe16742c1860d02ce32c47fd833f1ff9414e7bd809101ca3e3c8138cb11806400c4da859b0b3a065c0f582cb098221e4421833b15362d3c1a18d4d19a9400e26088e49ee73f0436d8fcc92eb148c33b83b9097a06642908527077a0f2c4ba810100a23dcc81e8fcc9ee70ee44ba83bd16fe32524bac5230cee0ee425e81990a42259c21583bd076e0acc7e080ff12ea179432b84950092098c82249758a4619dc1dc846d097a066429080ff12ce0f9c21583b70566177c3398f7320a519de4ba86d90ced3e4683781ba8cef11b40cc85230cee12f41dc8975041a161c290811715f70404028903d192925d633b83dd076e0ee425e85870a46066415983cb0a4e1484077810100a2013c83e8e330dba1b6c4ba86d70c2a196c83c895b03ee2bec7d48f8f204e400c1a7832720ea13041cf8f9095f73e3c8138afb06760c9c83a84c1073a3e46830856c92eb41f425e85870cfe3e444ba893a9f2341f433b83dd0332148c1dc83b71c661b6c1e58f90a0fb19dc29383b9097a06642908101009e01444b383dd0b16161c83e86e50cee162c64d8c94a0fb1b8c2f5903d04d636725c4cb89184941ee43088f31322224a83bc3b91f812b96342851b066519de1ee896715ca19dc2c585870a46066423682b307960ee425984bd076e148407f90770cfe0cbc36b82270c2a093c83a9079898223a283bc9751ee60cc283ac4c10cde418625288cc95cb19dc2c3819908da41842eb85d516ee0ee425e83b70c8e148408b80ff007e3f0437081610d421a9c3548f7114664144572507384f240aa830c6770b16161c0cc846d12ce149c372906107ba0ee42598fc1097a0edc32b8521092a03fc02446778b16066423683b9097a0edc290811701fe00fc33a86731ee619da838c85f03462242836c4c111cd40d6102895a9f7b30a413c822306613dce1008fbc841b173c2ed83e68333083428b8515056641b40cc854d0a96153c81a85c9077a3dca81ac5230332153c2a5854d041a41b428b851508da0acc1f385870b7e3dce024903d1ee6259a811c3991199066610686d903313eb642f88e711c632dc43c4199a0da083428b851308da0acc1e585230aba0ef40cc83e70bc217247d690730dc2408c57b82771e2241c4465886f206a22da811d0231ec141ce199894b04f63c6e78d907189823cea0ccd06d041a16fc29785d5077a15747d6819920a31ac4828506d841a173c23685db0a460f9a6acc8a510ba235444787ab117108366ac820d0a9a0acc28b906d12cd26a612282411b15083629189a91ab20f2c7e689a912ce148c6ac83bd076e0f2c2c583dd041a15442a980491f221a4432a85bb20df090482a4fd192420e6446d4f91898223a447388cd11be0ec65b688e4841b26a43728d591352157483283cb05660edc29183dd1fa208342c589670a26089c13583b10bd63e441488b0d0cfe3b7a7e8c9670a2e36fc199898f04f641943728edf1fa217aa4d4cd590db60acc28b8967135241b68338f73931e32524d4c6db0a4e148c6ac851708da0acc1e589a907ce177c7b98c94a09f09dc7cc4f739296413c78d49a987960f742e985bd0dc6140c6738c9516ee0ccc4a5827b01220c640768f73135141ae34d8b089ab30ef428a895b1ab23fac02485530a4641a47cdc3cb1f363efa834c20512cd419e2a5854f00914196249865ca0c709e43434f659eca231251bc8d710d2220c51b88e6a0c3406c01f505f8db632527a4cf491159417643c817f10bd416e3828cbd050941664f2884aa0af220c47388c513ca21327ecc6911fb1414e8298676a0ab08ec1135053865a0cc280dc201203541161009045044d24c649882d905b6216a828c913123e235c47a8f83129918a63148866a09f1ac44858883153221a2314c62910d1413644d835b1189412e48e890b110621a444d817f1b29412624784930b75411e65b885695cb246446e88fb11422b94429504583a60932720ce411139410e461835b1131410680288929bbb246c4628ddd10d140fe13c8f20a07b17e47f5865ea047009c8118fe5115a216465b88728abb014c2ae503b8c3e264281cc1b7058140de45b891910de232c81ac7ab114140ce4c88870a0631eac438502f84ee0be4149502d91860d3c44c502b852e0a44188808ea0531ae44735027898222ea812c859115e264444550238d6a22c2612cc25116d270e25c89c29e133c2449250218d6a229a80fc11302014076101901b84ca089a6acc44f1ab1406629d88a8a02f) (q (ReplayFast.packedGroup 6 0x3f477f419d8dc6067410942898a4a42aa0cec28912ce145428b90d303390a2637182888bd30fa42cf42898512084e10988b7119606f44888919124a148c4b388ed041e42d42f48a671aaa1fe43eb88330cc2103c2ef886f05da3b9c86090a502aa0cfc2b6863f0745429651c8963074a1e240a790a4a16b23b445b88cb11120cec86c45e9924a23b410788b71196244448c85e91aab25e446e45e991da24443fc87d71066198420785df10de0bb43d588a10bd20f4c8538f1d0992214c0b780711f0d17a62f48c9702aa0cfc2b683a308e60d4431fc35312a117a613b87090f3a18442c0816f1aa90a2631f819d8426247c46581bd1222246449287f90fae20cc330852312ce149c476820f14ce17a44449017182e25e446e85df10de05fc77390c1051228e44b18d7f0eee25743c490b50a7a06722f4c21311da09e42f483370446430e4c28c288bd3084c48c81bd12220c84476820f124a299c13f90db04f203bc86e90c30bd1437613f820f06421fe43eb88330cc2103c2ef886f05da3b9c86090dd02aa04441d18071069a3ef286eca3912c6427c1d28789025a42d2860c62b0b3611ec86050db8fae20cc6888d20a1b3222480b8979050623740bf85df10dd435e1218332a19b080419850cb860e061c0f54213837a084c2ef90cb0a463c2c86686b112f2239a866c6b111ad432e10981bd219a432c7f390d592ce145428b90d2a197177c4b385230a2a145c86590d3840a3f043418336a19b084c0de90d30bbe148c86650d39f323f9a868c33b05c60e82867c53b119d433631f90cb8d6a432645290c792f2229a862c1870e2d430e0c38efe9c5305bc7144e8b8af23a2a7e3c01b084118fe2bc84511ab618fc57d4f1f84da08140c382268427084c7e38f1ea183325c85fc56512c611c43c490b49f8f084c7cc8fc6a17b41a42fe50bb897206647cd50b980fa031a7d9cfb30bf934763178d1ca16f129c2b250b5927a129c856c14f0ad13e6e2bc84511f35084e2918212a1431a6c6a94d83803a072a3ccc20f007d017602d805d074d084e3cc85ef037a198410988230f9e219c48488e50d6a2ecc45790ad110205fc1738aa70506087c6c14213a14206f43cc85e9081e198410987cd103e238c859c4c10aca116c8598a308ffb009c45642138426217c35a8bb310b242b442a87fd0dc6216a3fec7fd0fba1eec2f78661192e0b8c72587090f3a18446fec57f0b02305c40c42138bde103c33086b5216a204c3e388a7215a21e482e8213154e0bb414187011bfa160a856c27912ce19cc10290ad0bf942d633089b517662f0c5188565216718bc858c4710b3528c64b384c30ace15941078a30a15f11c42b250ad8a3a0cda33ac675086942ae199833101fa426a850c1bd0f3217a48508f991fc542868508f9921531ad442c50a782ae37fc2b6845b0afd4286850805f80be016c2b650a1a1463ec4207853b0a7e150457389a107e64282852c4a70ad91ece2bc87b2a1470684318859ca1431b042cd509b840a00fa7d8c0150026167a7ccd03512cd3d3607c8d3c8f3306f43cc86b11e9a148c434891312161f443f9882704fe239c37188c505da1ad464b88b11f321b2431786311f62426c84f4fb187a63ec284fc9631a42303449e4f9984f20d348268b3f129603f47cc909d844606427a6c6b110d2244c0de890b0fa21fcc41385e9081e1b8c462853f0a820bb429188e71e9a1b042ce8c59034230bc84dcdbd0f513d3617685410a7e1b1c1ae8c591e9a2b9c3d4817d0432087c37e81cb0f5e00727a6c541185d06760ce83f30b3d39360aa856c88f311e42204799837a198435888270fe61f444858913110621a429188e70f321b8c4624d8385ce18443ce8709197b0204143479982fe0b9c2c18aa708be360c65e862f0f320d7c6de8f4c8f330b9c1d287991c96184265ec17f05ce2a9c62c87011c9a32f4143428981020d1c144509990ca264444b509786ea0b0a7fdc2ed05de20da7ddc66b094a23720dec20d037a15c47dd8ffaa12b246c52f88d6a12721a444d90919322244a7ddc20d1f7606f42b8908fa0a6164a0dec1bd19293eee0de820d192a15c47dd8592a11b15cc2c9508b810e0a62844c4ed084a139a843c87705a6223a842c87905a62242841c4b920d5420617382f1107141fe34d8573161141f642c82db111541e61c19075870a0122837c32b089614820dec199037a15c42c990531ff63eee2b885d30ce61eb42fd41bd8ae606642c981bd1f7306244b345138d6223d20dec1990a2617ac2c990530cae1b9425e8945037a3d461b8836f0091144e2b985129e6f130c47645138a26174c0cc859320a622242e888dd10de246429186750ce623b425e8c171e6e2e347a84f37837a0d3474e8f369ea31f5c419846f089612541f484050b3e23ec408853d1455144e2898f1e9a073d4453cc6b11f75144e2e981990b26414c3718bad0f5a29e467d85130a2e2e340248d0306fa0d347dc5053831a259a53cc1990b261b8c2e885d30cea19cc5d687ad14f206f41a690530a3a0cdc13d8fb8a0a70d345d68afb06fa3ee63588fb8837b063c11287ad0662340c13d80ff037929e6225849507d210147a88f1514f23eea801c5711ff712f47fd4ffd88a240f27fdc451079217e4248903c9f370fec1e441bd837a09340244d038f5a0cd231fc63f1a05) (ReplayFast.packedGroup 6 0xc8c81888831102221443d83f11575437e34990df166944e645687e31166202445388b110e6228c3018c17181231aa89bc69507121b5a89ac5271f2542ee46388c10fca203445d88c519da21d2818d031001a0c8c44088010fbe21c46d5887a864740c419d828521763fcc1a98322a177292c19d805d07461ae4085890b0fe638ac4735031801a22b43f188b31012229c458887319db33b45574f9380a2112c7c94e0b90fe28fc70588849863434461883a68dd722b43e087e3115e22cc45388b110e6185c3018aaf21c205e42ce8c170dd5371e62f8dc70bca15c4106859320a61eb44ad4f9b949640c44404dc79b8e083488d8e8a9b8f067436e84bd033a371c328864f18be148c4b3820f217644bc89a819d0ca206fc0c38c5f0bc63e6c1658e63004207ac02c895a9f37317c2f1819d0ca206647cd81bf030e18540de895b07d210a402c859b03d623cc44c830d1096290c46151358c2a22b43e087e3115e22cc40488a70092222c08f859d035206ac2cd8c2f093a11ec2b250bba176371a191cc17064542ee291819d0332149c328864f0c2a317c2f18091226a01240cc8451037a14841f48425085204e4098859b01ca42ea89ad115110144ce4488871145e20ea6e3c1991b8e06f25fbcfcb07150c8e191887510e20d3c5fb432393b20c8c5fb8a4b1fe60d3c60484c1112e1f8440288188647230446187e5101a223419188ba97ef083c4ec805d226605bc89a887f110222143ef887910f621c42608bb3134e344c2be8bf6a26b017410790d10676093c1d18285044e042c0fb832701ee1cc4399871d0dea44d44848bb311c944d67d8913509820f4c379889703520a8a89ac8e3214e0212813c9a71b550c8e45e9027134e0c8a899c05d149622043ef887b10e2269c6c8513184ee25aa897c967225b061c80a512b84aa3062894c6951ef21b5a893c91b10d2336c462512585ee02d2891c491091a0f22890c051009e196a88fc8af116622944548b6d116138d62488e349cb7141c72d511d8446256a88dc189180d44664a0859e9e530ffc7945025a04a22bc4598617116116263418589052136766038d9ca22b44542cd5117826a04fc07540f381e6183c2c082150cd944561f481bc95d30c1c149432399da0b4c141832315d1444e32d86d6a2230fec794510f84d60ed2886c6931995440e8818916a03f04c480f5031a0622152885d07105462242884c85503462202883c2ed1496303c0b88c18a20b15c479c85fb1b32164a881c7ab113d44063498b34a1ff182c3d450fba1f6234a87ec3ff1c7d354634a8d50a1f7242451588f0a1f333b45254fcf8d723f3a87ac8e511be253446650df8a9a1c4609f813b0e22148262fc6db03391ece484886511821eac44b47118d26317a31fc67f052506f625e87b2833b067438881bd123217940e090df072e18fc87a90f78a4623b287ac923123e185c48886030ff21f5c55790e10cda257c10a825f02ce1d643ad895d0e82305c0c150e18c461674115866c8c7f148c38890e10c7e3e92879c85321e328bc476463fa1c2437c0de8711033a178c491891912ce083c4768889182e02ec0cc839712221fe43eb88330986020431f88fb134e20945d98c6b12c628e429e8c6112ba24f4873c1a70b39209641284d898c3188c3318c61127942ce3a483a514b606b2715c07910311c460de87111e161c440de819d0bca38ac859884910fe148c871ca2f11c542ce87186e49c571c440de819d0bc62434372839701761f34291896711c6083c0cc90b30c7e23c2635c581103215fa388ce2b0e22439c2918c6b21e228bc5a450f18d62213285dc84b0a4628bc4724e2b8e22439c0de819d0bca148c4b386e521e240d435a8b2990e62c3e517883c92a328d425884870bf11c460de819d0bca178c86f89511e1e24541cb80bb0e2213dc58788f28e230c4c01090bb1e2a23cc10684d90126135c07583e9028e1c42587c7cf0a46259c472820f2165254687989510c3e06f40ce85e50bc6437c1898021161e26d465889ed032e2ca430188f50a762c5c68e86c9012626241a68d7911352c3e01084f70c3e0e5c0e0852512ce083c6588fb113da38ac24b84b10cde1594237822b161d43ce4a881bd033a17942f190df0042439c4f6819721e52ca630f8b290b0143ce189896704d607ac272895aa1e3075481050b38a762c5c2618567021620924a8c1bd033a17942f190df21ce3cf43e9882b12a242cc27b8f1311ee13642cd83f10d6a024c459859d032e2624760889ca16725441898021033214944b3826b0b3a166c0cb83e903d610d42728a350962121c2fe49518fa620ac207895109fa13dc4748f1321652546318862f062600843fa882b081e148c474819912a2024c58b863f11ed254607480eb00e2051c26485670ada0f4c2a08950a1df23d429d8d851b12325c364835d173543b629d8dd69c57187c1068e2aa1d7230c1718880a1d3016413185fb0bfe123432f50e7837a06742f185e521be438c0108967030e09ac8658f2721cb06fc1208226a1c3437c0de819d0bca178c87090e3860e148c4b3852713fb061c4fe50e18042259c0c3826b2196407479381bea1bf06743724df19be23cce1e18f32a1bb061c01f50db87b63b5a86cc4e503d5430616982a4a16b046414950ab8cfe2ce2852c6b5107918fe25c8f9a8427))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad43fc8833228624428d7cbb31c96269c51c83a5235b18b48c9c1ab0b39462635888caa2ab1ff479751439766392c5fe8c6a8ffb1b6436f91930ffa12e42bc84510a4e45523fec6df23261b648c487fd0bb62c2c8ae8fe30e7b1cf47f34b0b8ae216348c3858e8ffb1ff48c486e10dbe3f9458586b5115e22a4451888b0c3e43b2585d14323251ff68c486d923261b8436f85db0ffa15c42c78b0b22ae1eb42fd861500ca009c45488a321da222a585c5710b1a0f2c35a88a7107a295443947fd881e1b648c986df0bb646b48ab87fd161645728d6d18923571ad48d4cb29114d46965178872a3131b648c986df0bb646248d391910bb6464c8c491a50622140435789670cfe447414851a78ae2414c2c751a58db2214c8c9918911f61b848a19199919622dc52188a0a3131b648c985db1ec246642b89188a3331b6436f85db23261b847b091992322455e18b85010d5e19ec8ab91a39f72163a8abc3170a021abc347867b00421b84292896712a2455c21e91a1877217fa8cfc909233b24544898e1111a9466e5b688dc9ac70fa46b14bd791ee213c7898bd6a023404444c519991da465445b519191da46444915197918a384445c519590a622248c588ca93b71a344ed51938db232528c8c91111f624648b988dc9e773cec47642e585ca24425a2cb4511bd463e2b88b08a31b0ee463c514d8ae645328c5c33b197546262c6858f0772062464e5187877246167f58d990bfd460667686d6a2f70ee42c651758ae616328b8c83f069e20ea521c2d7148545961f48497086535860b78d60a2a30454047514b862e1aba8a4c9850525422640a84d68bb7148c191c3230db2176a801d15111092bf6478887b10c232dc47a49fd90fe180c44145dd90aa2a1c43a45db8646176c106c5cf041a400c64a45db8646452c2ed42e5911221bc17288528bb70c8c2ed85e10bba45e48b8915c8bb72bf44fe83230bb64604370916495fb0c8c34791491eae0c8c84485e122f645e48ba873d8c3e43d489e83d1094a1cf457e513d8d6a2292844d17b0cc227f419185e7081e460c34784b9211213d489e518396163d5a8c0c027115d2c2e7c686e11616009c7b087c1101222a442c8f5b1146097416f853b12ce13045178c97041e45fe1e9917d8e0a1bf46c1517b8646176c2ee915c8bb70c8c8bd85db22b945ee19191678dbe179a4fec32322ce17844fe916922f1459e8b39179915e45de35a8918a2d345a48b8cf5722e245d647d88dd11da45ce1f78a8ea2e3187c35a88a9129a22924fec323061e1a3489f852712ce13e44fe516f8c3e22e44a688bca2cf459c64a516d962e23d28b5c603150d45a636f915ca2cf0c8c36f86e122ba450c8b2d163116e216481d888aa2c71ad481b51618d6a22828afc3d111b145767f28922a2b7091c0df5159921a187c488515789ca080c02c8de4a2ab14842fc915382023f860288fe0a2a323a4517884ea29f3e0c30b891ea29b12f47d4514b8d1a4526353913ea28f0fec579514587a223728a1c4bd22810a560b78071052945063479130a27f12e4273913d89c60efc7175137859e221a717ce2f0a4144560c48226a1f3245c30b894d11f129a63028a3886470c8c798832314d2245c0cc8615222929a61918a691e613e6e35c88b49f27130c715c0811c551d1e3a381829f1f028c1524323897a0c8a6e3c6b91189317e4598859150e228a5f7d05712b31ae4812432398be3e6c0ce8dc70dba3e4c0ce832312b215cc7d44959833a317c6e38323041a2fbc29186dd1f36259c10786151f1e164c0b789590d72437e4418a4b118925664538873182e25627c7c573064525663e087e3115e22cc4048859114e21cc7c78c2f18b232844ac4c3184ba30c2812c8a710e6228c4f2883c9f371bac1914f93a04a1ae47c94f95922a231c44e87ab10d53e4e48988c511361eac4344e3791ea25ec4264d9d82ae21325fbc18b1f292fbe191820d12ce2fbc0c6908c97df067462f8dc7064608345f78bf71b3a1b748128e370cf6164c0b78f9b118e230c42d888d1e56231271bc573160136762939137226a3e4c0244bf792ce1b7410685d90312164c33d86d7069a3f2c6ce824f03ca162488f8f3521a23d925f7c19d21be1a4c29386eb0bd642245f785211c6e44d478d46eb92ce08340c4908c864712f40ce86dd0645044e089816086471bac62f8dc7064644842f1819d0a46259c1078e3717ed1bae14d8c5f0bca07046e3852312ce3f3489686eb0d72003448588270fe6220c47390f9118944ee42489e5118144e647488c7110a2794427511187f638fa85dc8ad155e22ca191c19d0dba0c8a818c8c505b2226a59ac8f30c2e23da3b4c8a3111622a43b4883c86470c8c62f85e512ce061c80a820f0a46371c0ce8b3517ef2fdc7e64c2f8986229a5fbcbf70d72003448988270fe6231447a902711352fde00688ad0fc622bc4598809114e22c444588a90c06185c54090e112be269c61789890a7a136259ac9670d262cd486f8bf69eef0d3c7aec6b9113533b60288f5c8647067436e89670a46317c6e385e3033a143485d804f226a3ddc4ec91391c6e3f348188323118e23043f2880d117633b44624e378d26422471b9110a26b1a541c386d6a177148c62f8dc7033a44d402491371eee276486f8fcd2176148c4b3850d064540c635c88828647) (q (ReplayFast.packedGroup 6 0x20fc5469169111910c60a9856682d71b7c36c816b0f92205c3f588f311f623dc30f8431094a297c306866f0c4a150429f8e4d1b4918968e5856a88631b7c0b588f711e61b6447d861f22c61a7c106862515fa21844c884308c4b233c31290ef02aa15b424b9183239b28bc42251838bc200842808dc8a1df23ec29f854111ee23cc30f8c030fd6205c3e48da50cde19b42b186030c1e43bc5cd915706ba211417083a68c4b23dc47988fb0c3e1a7c10686b11bae23d4218cca3112505ae8b186df0db2460c0b5843110ce05fc48c853b192e1fc43e78dad239a189c31285810c1e198c85687fea39b097429d8d890d9219bc543835d0c1e2e6a218c9190a76325c21884a51b5a15ac0a791cb0c4e18943ff825b0c1e29728e5c6c9073a19ba218c9190d3e083446a86b11226455c42589e5013a2264643843082d7460c8b186d90d3e05ac10651c9978631da0b5c3210a1a3e640b551998e2a24f28cace4d12c505ae6569051196205ac29d86b1192e1f4463b416ba0a232c46018cad0fae247c301816aa3071b6436f869f041a460c43582df1e26325c41587d312461ac448d8e41154e36f45fe845d1b0939066518e40a3071b7c36c8f1312461ac448d91831e1a135a8c1c6df0db23c4c8ab91779536213a8abc5e122ad45a613d8288a2c71b7c36c869f041a237c472916311d93b160aa8ec4a2c723a430f853b1176455635888e71bae328c448514b80fa130a220c2550cd905ae336866b04b6095424e914b0a7a325c38480310eae1e1422085f502d616728a5cc751735440e28085e1229542ce2288afa9fbf1944103857908a218027b4c59b0b3a3cbc1f890b30edd3cbe4a68c0307a931de26b83f11b5a18c46c483a518ee28e2651c68f086309ec50442bd9c560a0a106c20d116a3da436e820d116a0af47b443238316273a15ec20d116a0af44b886b9161e247215ec20d0862221c45a82bd0646469c79749cf83ea07c411d81be857b0834218888711d622d436d88f9121e1ae448e82bd0a5e0c8c4e788c9116a328c881886c9947232445a889f19460c3452188509947227c49088c9116a245c5218851194600848b988da9947259c4c5c18703ea07c413181be857b08342188887116a1ae448e82bd1315273e1068431110e44bc4e7498b841a23e42188887116a232444f9103131621b2587c5151746259a4c5c8eb151a214418689851315273e1068431110e149c827909d12b5262e76c896692af15c42c6420d8dc22c3c3fe8431041a22a443989570db2157445b898b163a273a4abc8a30ffa14bc44586df11661b6445b861f1bad083621886d9041a255c8e64b218bf632524abc6d90ffa15744c58ca3139e024c590420d8db2473410686d922c5083621886d91946255c187820d03160a443418cdc92af1ff436c916923921ad48cc88528e7b26244af44318e7a22d48aa873d116a10c47b4897112ae1ae448e8eb18ae23f7c7454ac986023ac24abc73d116a23242188f690db614bc64b89710d7224744ab865105960b7c499886d0d2a0e1c0d882c10d062b2265dc8cb1976214a7c5ca0d1b3217ea39ec73d161f22bc36c91768e7b1b84218827f0dbe3e2c58786d90e7a08345858c948e7b22dc45988a90a5e1cf451591c923052c3e58788a69f1710c47c5852f04fe1b6401391952392472c8e6c6b511f5472e35a8a2b11b9472628080210bc22e7c2b08141026e2d4a8cac27f0d6a46528e3c6171c213e2e36c8f8a97970b3453b828502f22f2a8e2c61711cd470e19d8cbb144620da8e0c26b031246e21f1c3e3007d10c63fe88b50862455636e8f68a29f2ecc84f8c7512c5427e3078ce488631ff448b88f9116a09fc21888db07de23ac191909f124245545478b0b121d427e3fe88b50db63da2763c6971d8d1dae02d876a9eeb10247ba4edb861a3b6a828c661229d3bce15280a501463bca7cfc05d213d34ee0aa8d3a982332c46084c31a10230c2776c6bf20a119de13c86768ed7001c3b54d358d2e34d23d8c7b11dd9251625e89449eeb15dc7cf4f718af23dd22d7c68d1ee116b62d685ae9c67153471951bf85c634e260fc1b7183d42ae34290aaa19709ac865514f8b2e453a81cc699207139c63498e709d571a4c7554ea98d2a3aa2665c4b5199533362b78ccc9ad31a4c6b443418d360d02684c6911a11269634b89a497130c845c4447988b211e2499c27f12652aae1798aaa926b1a6449a4e658d1e3992693c0531a4d46f622c84409b73133c6e14131826236e28ddc963147224f4873895ca3730c4c418505f99420f5a80fc215043a29842b186709953306c57381770ddd30361a98c0c8b2315cc2c84431a0be1ff42ed88eb110e23248c5885122aa32a463a84309953221c1658ca910da12f422885270a4238bc048901f16b546de29e91b5829e159a873c62321cd10c6218895792420cec475882f0fee1f54487895700f20a128d9c6231a9a16724abc33b050606040bc89570c1a31aa8d8c6211279450e490882f0fee243c3018c6aa0bf1ff42ed866120be1b6c8d888af116a229c45488a310e622dc29d82e3162e135c64b83f10c621f8c40487c10bde450c45685711559450e8a1800301423062318c35d0c621b228d8c7fd20be1b6c33085db1ed23e2c8d886b5119546c665185ef06760b8c52589ad050a302c0b78079141a) (ReplayFast.packedGroup 6 0xf1c5ce84b312ea40bc4c890d510d6471c42e44b3901e12ca1e3ca09047a05ac13184f50eba3e0c27c8657078e41140b584b9160e3e0c8cf868d1be21ab46e88f8321aa41cc46c884f10d645ae0ab82eb0032032a86ac91b11ae351c43450738c06471c543885c9be3230448688651a8e234a259c16b09ea13e425c852712ce37c404783e9096537c67c18f0b0b364672356d197118d12ce27c84f5004a1a342d784ed0166013c09f83351f7a139402c81bf0d590f1e34684b9160e0c0c50d83c320ce1a341818a1b09722c1c27a84ed016201241e38495892a14942594263941205ac34684b904c637c478c852f0a9e02cc27483e920d2246449190510b3537ce4258a2f110137c6131823d141205ac25c8b071be237cc32c84e120e643528abcfad11d1435648c88cb21aa2442839c16b20ce008c25c8b0720e6455c3549169877a10e28abc37d22d2065c3588f830b3a244a839cf83208b14bc81786b11e67246c46b8a7d109937ce25c8f33160d37c60b5827b0d1a0c0c50d90671be1286e13d837d1435098e504823d02d612e41318df312ea41148ab90731232232c86ac92310de247c828916aa0e737cc86a851720e543564ba8f8321aa1ac4489899110d1455e3468b38a2130b3416a8854a1ab21c444d90471139411634685e70eba1abc7c182cb062240bc5ce880f06b6139c0498f4b22120aa25ced0451135098e504823d02d60c5c4ed85e10eba2e7434686570972098c1e1880f09c5411644b8899113a471c447502f918e465c4604faf93fa22127a5c2cd05493bf644b889b0c062272131c16b062e276c5ce868d09721a1c131880f8a5e41a23aec9191222248c46e91c7123d098e25c84e309ce0efc20280ad0092259c29082630656411211ec57304790ace358904c847b282477e816b09722c1c4078a09205e08f427c875d20ce14bc35389670a2e163c4c7816f069a0aca3aec4b90d4e16341dc8521076e16ba11ed02f02d612e4583868d0d0e203c504875d0a5e419c4b38517131e3d2c1a6823d1f5e05bc159d1551112228443782b310a52a86438888d10762a845514f4b9e96428e2ea83dd22e941a67c18fed1bae3d7a7a5d02f16ee05ac25c868d101e2c1c3ae90670a5e282429389670a2e02446738201066a1ec4072834d0596024c8aa8f4a8ebb1a3425c84e309ce3c641db83bf015a163429085270eba058435487b0a05f175c8d14f91876e163278cc4b909c6139c1df8ccf0a413bb611f81f29c9b0df47404df384f61a340578305139528260b5868d141243545674b9d89f21a3425c80af173a37ca63bcc771f8105ae370816a9b13062c78c416b8dbe1b647c88d890d3e08340b582791c9a0f0c834907301fe03f4815909d03222cfc01e8efd205e0e4c02984b1229200cc35586a908763bb48c8502f9f2205ac77e8985205d41a634f820d20d205aa79dc34d0d91393634f820d02d63e446c490a31c9a3cec839851b04f21a1c3519148a2ab3e0c364507384f219dc19b8039213a41ca851c69f041a41a613c8f0f1e313e4636f8f909f6b232c0ab88529f231a7c106816b04f23e443448a089f2315e46c4869f041a05ac13c8f9105221a8c5044f9184f23c3c0c88fb50e993c3e0c38966895b12b421b4e419e5620da6c4c16b0d3e203c1064c8784f21c5c149818d010e00fa407c2790a4e414c81545138b2606642c7416b8db2203c47d816b0d3e083436f85130ae2259c1028fc11f6a31de28e8334901f05ac63b86d911861a7c1068919101e185436f8f830ae241a42fd480f923243b444c8c8704f6203c7874c778d3e08340b58c770c2a1b7c36c8e41124636247c14e418db218548288d898ae217e42fd83b9040a25a263bc16b18ee1b6446586b10a7623146c48a2b117136262b885d5168531de36c8c76994715cc2c74c778d3e083463b88890d6243b44418ca310e131de4a690a318ee05ac34f820d1c82362487688dd0baa26348ba4d899b12455429d886f1142214c72e868f04f60d3419983311ae61eb44b38f9105914556517885310761ac4364827b109a0d341444d89996215ec8aa9157150e097429d86b11b1218c46d6866f093a32b4023879d0e02184a851c6d9214545be1ab8255074d428e851816b0d3e0834444853b0d621b24441835b0ae239344384e418dbe248c78986b10d92390448d50a3929a428a8b1c4a522c5456639980f8a1471a7c106816b18ee456485151698d1e09ec16051598db232b405d81c122b2455c29d8b171b12135c5e1863107e2011c383859d0e9e1ca40d68003014d45662bd8a810dbe13046569158a2c7369433751599392305c5df8d151942361449150a38db228bc429853b1bae428a8abc8dd00ca2282851d0a310753a0e74180caa2ab21740328856a14712f42b9864698ef1a7c10688e518ee455445d90a321dd455630f90ef8db223b2851c53b22a9393625e864698ef1b7c474416b8dbe1b640b588010fbe1ef4440887b10ea21fc4428889186a14ec64b8c7682d71b7c36c869f041a05ac488890911823c5c8ac86b11bae242c651889682d7458c36f86d902d6230c45e88cb0f861f9440688c7182614ec726885b1b5a1b24553860f18ea14ec26b83f112c643bc851893ca1df04a458b4e4d82d622f446186df118e1b644658c130a7645bc34f820d0d621b24462834d22ae))) (q (ReplayFast.packedGroup 6 0x12f4916424d897a1a0c1fe92310b76147c1208334836f1534297924d036e3f3c79241b7a49a148c2a6852f17ea15bc34884bd0a5e259c2938ce70d0e06dc1268fd0836f15bc32a869123a216cc2c681b723c50936291854d0aa615bc32a85030a5e06642e1859316ee05bc3d682250da609340db83191466400c8118f671fe22a841a78c3123f12fd67e68bc30aca2f749278bf5240e49425fac8d917ea30da903c603240d4946929839924a221da929c8d9145a2432928d20718ce3e4c2c0524fa0c223a223bc5f508ee15fa926c383131f259c28b898e8763237c47483b11199331627e8cc4a49700840f75249860200841344afd95fa21fa8f0c04f23c13fa64998929110d3aee1c38eba99573fa46558838a48f2cbc1da5245831207b25e8c5c117a1490e890813b0dad29ee1898a7aa4830e0c866523f8ae6164c0b78286a47b09ec8ec4d7782ae35da91dc56f1c5948e60a68b9a9aef0b5c6bb5237870e0b2223bc477237948c62bb9230a46b116c2b252338b9a3efa918c3fd07912bf644b8f4915f948be2f28023086d48b62bb8e2c97f7185c4af866d042a2fea915cf79220148a60c68c069b471a546d152278ae248961f0858ca44712948058d450b3a300c2cd822b14720fb41d2522185ee0b0a90fc18703dd487648488d3129a23c290dc26d030e07d290cc18d1015485e46a921587322452909c14f1b4948460448298a41f13cc3ca51fd8d2247f2645cc8b1e0d4836348813b071214842bb83bf1a49474634886550366474224ac577092a01224a2c0490d2215dc4a24a9f82b62a7a905cbd510d148261cc88d6a40f0e644694db38aea19246d95171a2e220f2902cf791dc1480e2bb8686a40306cc2da51ff84f230a41118336a3fb1b5c09d8521077e2de28fdc653230147be8f78a32a12b0e1c7c24c8ba12a19ac33685dd1e8232dc64551f9873221726b9cd73059147d613c91d8a3df046c0b051ed84fa2df2776c049105a3bb24aacced071600d44aa51e989f627828f3c30f218936de3268db6928f1a2c4a351e5836a0c0c41a838ea3c312f42288a1ca3a315dc2d9506f8622018a82ac30f23e93efe32a83fd16f13df685a81609eeb1b641724f4f870634225b1c46b09612516329894485cb46442bb82e496a71a04345840309ea45a427486af01ae008a1f3c46d07cd0b9636f82e48cbb135c4494647891e124c2d842e5897a46445a982e50c8e2d8c027814318ee19747be8f4f0b7e17241f48f751f77473c4764f7d8c8e0b945a98b6323221a2c027852f0cba2bec2d983e907fa06e48d186ad1eeb1ac478dc5af11cd30de26b88f696c7464417280490ac210247ba8b630a2e0cd25b1c241048a30da5a9c2e523221a2c0299049091e124c2d885cb097a191c0dc4afd91e2225c414884895cb2bf447b4acf840a17ea172c6df232215dc172432b8c0621aa172c2e50656464434584bd20de1a1a195d1910aee0b941959190946f092c32e432b897a1a2c57286870c8e0cac2908acf077e28dc1258247186d2b9634584bd0d0e0cac2908acf077e2bea172c6df05c9251620385b08b5f246c8f6890a85cb1b841724495880e250a172d19105ca12e48f085af08163f2427a8577092916be2bb84b90d1631dc58385af08123df482a8afa8b5f191c20485ae85cb46442bb919105ca1a2c02980511e361724025864b23ca47a429391e702c22b945b186870a423bbc13c8b53128a0f2c7df86b111ea2314826889b1106264c4264f1b85ca478424ad19100a6014429283e715ca448c2038f1b09292bee2db85b104921972196c64d00910b968c885771f7646443458ae51f861a1c17285c907fa3812172cc7723222b94293852523c23eec8e880911f862ddc1f3832d20aa0efc57d8521009e3bbc0b086a701ca0b9282ac96715ca31dc1e4851d131e28de32e8f4e865b31dc8c8868b12ce2b9434391e11f760cb48f78afb040228dc2d9823f044d28de100905485cb455c51b86b105c93eee8c885771f7646442e5868b18ee0ff48f785b703662bea63bc967040a31da8fbcfed114147d6357842703e52d8e1818b629f7746442bb91910b9647843458ae51f861a1c56791ef1f7547c6517883ea3df259c1df851d0b62263c32e4fbba322172c3458afb036616cc30a902f1f7623dc49190ed11393eee8f891f323de1ac47dd51f394be223a8f8cefd23e223dc8768922a3e325d430191ef91ea43b448f51ed951e235a8f5c5b7105a16c28f4c48d091216c28f3cae51f8606e28f2c5b3092216da8f0d1e1232216fc2b7868b15ca3f0c343858d23c70edc702518d941a46342c651e1a322477e2df91dd8ade468a8edc521065647662b9868694370c0c50d4ff1917a3fc444651d78ae647561ee8944a3a706fc7404a37946e242a8e8c27912960cc407e909d2055473e6aa8910a39715c47e0519d862e2da28cbc0b31d55464636c91838dc208f286bc7d10fe6209c4b2481f8f9a1fbc40f8964a1ab0b4455150458d1a13d459b426984d23ff60d881f2847b1b7c11e4f95a1ae0cda599c0b3166537c621d843908d212c26e8cf951165276e18889da830b1cfc0c24a098bc2203e18b89da8ffb3ccc46246ad924612ce1cc88dc878f22946a38858847b08f464a816b047a1ff42a585791ff9098e35a88a2847b28240b5823d04c613d43ae8f83233e) (q (ReplayFast.packedGroup 6 0x1636e86db00091b364528f5b1335154647588bb114e238c43c885f06762752002c6d9000915365cd8ad482f732dc46040058a9a00140bd85230a5e154451888f30f92205c3f588df11ea23dc59a88bd12be2aec0cb90950da61b34405827705820bdc54d88449017233c47a907b0316176440584c500e230a48065095992e12945f38d4507da4252518c17b0aa215ec002827f0a4608a42978a3111ce1fcc41388c51226136426b8a2b192e0fc438d914d113528c62a8857b000a05ec13f8523045214bc51888e910561fd44638915134e13645158c9701261c6c44e869504ee0e1c16182f722ed1c6e54680a5014624f438d87710106131491a83d6946300140bd852f1462481e26c80930d2a09dc1c382c305920bdc0cb895f11862a6c4254a318a9a0014518852f178627242a8817b04523c9439e86b911161b3413c8831897a476239ec4d913921cf420788c32022401c24e861b19b619bc433824f031617641868830a00f13640528cad1e5f135c68f8ae69e4b32b426b84d91eca401c052873d1d77325c46a8be707d6481c30387fe946300140bd85230a5e239430b859b07e2204c3e3895f032e136404989891d7622422a8c54d000a14bc5e1855111e61f2447a88f7166a22f447891c7192e2aec7078c030c06127433683f304b63a6a2a8c5230a5e00142a68bc302f609fc1148551036e154c4e484d709b232b41f480931462246c46289131216325c4d38bb31862226c34a8277070e0b0c73e82f70bca141c0118df09863029405191bb102a183c0bbc1770b0128c600285230a9a14bc0bd827f0aa6272411481b7081e2f0c6188915121a269c5338a3098630014291852f02f609fc2a984d9012627245e18c311212269c4af8989032e225c75dc69504ee48da618c0050a461534297817b04fe154c26c809309ae0fa44e48229036e2f0c37483cb249a254c34a8277070e0b0c75d82f70bca141c011843892a71ae43a3c8af11161cf64d3873c8aa7239c45d88e911ca238c3018aaf0dd2185c4af8f2f150e19b46e0877504b61d1a0dbcbc31eca43ec90b8f25136a0ec426b84d9192e299c4d38f0d0c06185c4af8a870cda37044c4825b12a500160bd81b71e6205ec0db86550d221534297800511ea231445884d709b20fa40498c312062226c1a782a3032e3a52002c17b036e2a840bd81b70a9a40340bd81b7000a147e35c88a2800b05ec0db80050a5e1a4426b83e91786154c2a8851f0ade47ac0cc908ea40f12941f58a5d212b484c2b54f85914a2f5442c451f89b2135c1f48cad1392195464b86b90a3d30c634882772129147e11488ad2176180c51e8a67114a30c442c882115aa05f40508b9a800b148c297854d0d22154c2a888df1176229c00288e30a3e1bb4466451f8ade17041fe91ea800b1fa43e386910c061ba491a839907aa1dd426c80050a3e0e1c448451f8fd21f1c0498005112209dc7c2400585b20d3c05182a31b8200120dbc2790a3d05ee291854d02f606dc48e88871192083425e83211242245c29188eb0a5e153447c8c970452143426b905b0d9a481c26c4c1587e20b3466c81a914b61dbc40a905f1829481e26b83f1105e1f5491e873d113d416e490890f0c06245c30b882f0faa450c3d18a67000600c438487850eae07ec23b41b78a9a05ec0db840f0a4614bc286824d20b623dc48d88c7110a245435c84d709b222cc25e854d11ee0fc429187d30fea20ac47482290a5e1b3491e889d131248042f9859ca4030fc464b8a5b0146205449e816d02ea47e64b191e39a2a159282dc54d249a416c8e8d00d11e942fe8118912a0b749340bd85230a9a3f44286852f036e103c12689c909ae32b45e18ff10a5e1364114905b118a244c45882e306760fc48c58c0d050a36ac03c82b8a0b714bc26c809307d2408c4af83f10d72065c4c4888b0d2a0e1c16484bd0d060f7428a83c8a0471ae44574fd1a052229a7dfd05f098129fe04988c312be0fc40cb898914fe22325f5c3f1032e1364049898914fe2242126c229186e404c7f88bc3049a3f44473424d978609348018aaf0dd23efc3f588a9117a38ac1718bea9f7f32b47c94c37978608a41c18c371c172f0c7df88830fbe1ef451f89fd10ea220443f887b1c161674601859b192e0fc426c825b1b4a370451c80a112b93efe1908bc30d7e3efc4738e238fa2242c63a909f1766388a7dfcbc3049a3efc3e688f11212135c26c895f07e2024c4c48197112e29fe34a8a7e9f7f180c3d18a670b0a306c4798b35117a2aec7078c97093a28e43bb83f298372abc0bc86030b0a299c3d186e9064232b426b84d91c5631d440c8a3901421d443c08c1b03f6186c23b424d8fd2237c45d88e311ca180c5538aaf0dd2185c0bc8f6882f70934798824d0d2206dc291854d1f7e05ea801c6b9115905ee0bd901295431ae4459417b8a5e2f0c32a8aa102f63fc6610888282f705ec7e8c7d10fe6231448588b121be31d4171833b02f206045d9905a82f708a40bd85cd036616d41f484d7201905ee5d68fcf0f9a1fbc45688c110ca325c607817b220e2e6c30d8cda9f9f2abc35c8abe849b06dc12686911f7f17047df4c3791d21fd43e9891b118e22144868c37176631d43d190be986317349004aa18d22239c43c88e3196e48cc42f424d836e1a4432a83830a463f341e5824d0a3f) (ReplayFast.packedGroup 6 0x15ec00285db0452202488f88b1081e185c4af89a7032e48cc26c80930e8e0e1c34a8b470591016e5f591f909a6148c0db820d000a2724656824d0ca244d402d882b122a22cc813889c80b7017c28682290a46134c8fc8beb036e00142ed820d049a194489a86bf0bde016c5288cad13920e5c02787a90a7a14e4023870b17da225c5d99173111e350c1a6880505960bb4731885712ab00844aa4d4388a2499a5f6c5391b551ea628686bf0452148c26991f917d608340028651226a17bc65689c90bb6135c64b917707d20fc46d58897200a2ecc8db893d1b4a258c307857f0f5219c41e58857092e2fb2528ccad104622bc484889917660b641a78a430e1e0a944258197014a028c92c84d7100a12741f5847d19b619bc46a8867049e008418681f2900b272492e893c80b727244a98d431c86016c400880514a22022721c5390a7a0e5c4948cad1392011c49e870b1c8621fc7ed88709c8724f48a78897183206a43874d43995a0e5c2698bc309ae484c8bb4953872e24a4457889911020d3c3878f8f24b2350c26b424d836e404c8fc852309a62fac0db820d195a0e5c114804f00a6001428690bf134e254c41388b112162ecc8b9824d1c8614f449e92070d2a44d44168387224b09dc16091250591481e4e483972062226c7edc34f24bd390e13f8827195a2724114804f00a6136464b92370126226c34a9135070e09dc721424d89a6269c65689c9045249c4126495397d6148c26991f9036e08342868397217e269c65682290c2e257c6588fdb04fe254c29e80470e8a1d3c35c88ad2176180c6e08a8717f606b24a9c617196227241cb84d9240e254a7edc4d30c2e32c45b689a7195a2724114824d0a7a24f435c88ad229e21ca0dbcbeb23f208a4002850d1fbe06dc490891d20b6221c75d8fdb048a15cc48b8fdf123a134c90e891d234643e446d521d90da3cac02a889e9d77248441787f70faa243c75d853d0a7249ba75dc3211d76135a82dc27924c93aee63a905a836f06dc1c180051fb609142b98b3f0c2a2fac7ef832123f208a428689c9195a3aec90e926b1056221429e85390b3a253463a87070b36236439984d5234603e469e881110d549ae6588cad0af608a44a689a7246714f437b8fbf8eea3efa90ec2291046244c48a88810a7a14e463a8f2511aa468c4338ff9950e336c3038b9a9e4b31b48b14ebba3f22fac65689c9036e0e0c0028fdb048a15cc59f86cb0c2a3f7c11484d909ae2f0c90e8ebb1ff21674792926311393fe644d888314b62a047fc4f2589a62fac8fc8fdf0706272426b8bc3192e00140db83971fb618543658245167e15cc656921d1d7608a42ce8f2524c6468c42b8a8719b6181c8db8b9a9d772f0c48a88811132296c75d521d897a48f275dcc97122627241148ebb2346219c3808b9b19b53f6e1c19232836f2fac1c18fdf072e134c8fc85230452013c029850d139232b49358615105a091459f81b7186e269c2cd83e924e246bc34a827b018a0b2405a8fdb01b6035c2f28df11e1a41cc90e5271904e246c48588830a7a49be8a7893ca35f0e5c49489c9195a30dc2ce894d0b36269c29e926f105646ba937c53d072e24a465689c91962011c49e874524de225c8a78870a4df32c426a8cad13923cac540926d182a21fa936caaf229e407c0c14c379046244c4848a67186d49ae1c1800524671b5c33f9264a35f22744868885234f31d48d74c3792262424440853d0a721e8c63a8964836f134c11481b7081e30da5f5c52315c61b6c291923323f200142ed88eb17d649a429188a70ca2469c506913510f205bc448833b1b2949a62918fd097d7148c47591f92466229c0028beb0a72204c11487e911ca1f1c7b48651226a36ac44852678dae19ec2fc4ecf946a3b3a919c2290a4647e447280051fbe1b6c9198f68a4cb49044b352338a463f7c47386db11d2185c5b688cd0b3a48cc12285732346015483852338706148c89a86d720e219ec8d1c5d923453da647288e711d2185c1cb87e91026238c2a98aaf0c0632dc0bc8f690afd2fae2918ae317d647e429188e511d6134c1148005072e48cc89a86511fa12fae8fc852311ca1b6c4748fdf11ce185c2cd83830db623a440987c717d6257a931c3f124c3262426c525f97664976689925aa4b314e429e82d9139232b4689805d127a49641518a4324b9084619e83a104220c9a92ec7070e3e130c49f808302ce292a92dc05d1b4a258c19e83a0a4b322cc4568bb312c6407c92bc60f0b01495619e8962a4a715dc2dd8971897a25c28fcc005097a47e2928c25d1b0547e632a8d09048e1a442bb85bb1e9e013c4b8c3bf14390016002897098630e6426092350986136426b8a8d1886159c05283f10216201c61890e7177d0ae664b82e306763034514828509b2135c03c83f10572029c1a887251a8247e2618c0a307e202944a08bb31862188c2ce524d80220ae291bc4d7134e1364618871aa467237c84488a6a4270fc46d59212985705c46155217941a06642c9521389b224a4438833b14520a146078c430571350e00a833b17b2353c6a151778fc622bc454888b09ae13641f880a52331422645d88130f8e22447f982d905460a940d480a3014a4222587ca8f11b500165878004a29b0cf45cd4a3193aa1c3c44b88711446215a4eac8591eb633d2405c2d90545)))) (q (q (ReplayFast.packedGroup 6 0x201208cc00500b604646a8838104f6194c02480ff0665046636d869100b6148c2d4834d070a249c2b786d1009239542378945056e0c6408c8cdf085e23dc463889d110a264c427411996ee140c5198161023202e4736442f8a0624a418c8ef9105201743dd87d10fe623d444d88691106296c6d7819f085d20a618c8b770a0622f444688751052430441f80931e591eee494832100ba1eec43b87bd10aa344c6928bd48f7724a45bb87bb0c3a095433783a7028e28cc252885d82ae21023ddc92900ba2ddc63387bb04ba39745f183a71a2e0d140a3814f146624f43dc884112c618145ea47bb80ba218442b885d0f76344c52d893d1a82258c7c7c3cd09813be63e388130fd2237c47388bb11224184466887910be336c8df8a5b17aa1874380860512c925162e191dc924f16a41c2805b124e2512692cbe3176b18143038d20928b16a41c28bb5128a016c34880490aee10046924eb39a7e16024a2c05b0b9a251273ec3d1133613140b78e2580e230a269dcc29052201c41868d7710852ed625e8bb499bf23e4464889f110e264c4284bb580b62ed42d44bf5879a25925dac3851687148c1f384948b5312f42d445dd996226fc1e88a8f22c60fac77c45a98b521774572c5c10ade2d0a2eec5a90d22001436b861506421b6c291805b0d7e143449380ff0aee14844a583bf12ce1a1c19a820f03ee2b942e685dd1f9a455c41587f50fa62274486886b110a130c1e98e2b182e020451c895d033605b2572cbb51c09177620785cd1f9a2b948ab800d098632c46508cad0bba305c040803114721dd44ae83d702f22abc38945dd93fa1772493c653009116a634880050dae194c30a86db00b616a42b7804901fe14844b383b90b26088c19a45a9800a016c291804901fe252c4b3820f1f9a16a4474915f121916a67e6800d023e027c81785a917ea20b411f81470ac605143358d0d012643047d7482d9dfa47ca2d4c8db07a2243a11fc92718ce15b48b784a5173631d443b409f91ce418470788e280b70014027852300b6464432a8f750d123acc684405b813e001402d88f9047e337c04f8f31047f027c002805b11f2148c47585a9009e014c1c1905b0dba1b5c44388c9105a08fc13d82c9012602bc4f28850847f00147a7809f113e016c2d483830dae08fc12289171fbe247436e88f90db6248469d8f2b10da44544b34cdf8ca248aa4acc56f19bd027e002809f0db647844ac4bb5877228d47678bb5086530b643b8a8f10fd25c645388ad151e22924acc04f000a027c61684b912e228741dc8a351f1e1b742ed8959116238942c88573210605bc86f4e25922644d430a83870d2612e4291859b07d226cc2718093015e415c2858e7d245d25660278005013e30b425c8971070e44d450e83b9146a18547c786dd0bb61a4c29190230b360fa44d984e3012602bc2858437004639f44ac4971813e404c04f8c2d000a1b740278e2511622314818889b069e0a9404989711365389604f8c2d1f1e001436e8fdb0d7222bc451888b05b238927edc693069a1b5c35c86150bb61a4c25c804f00a622bc4458abb13220fa442c89b309c602cc06c80db1dd9389655d82a507d238927c7cc2d0d26027c02780051a121954759c24724a53ac635c8c309c8722e451e88c09863229451e88ac985b027c02d91d0813f027c13d9264813f027c61880051e9e1b6c36e8383009e30b425c86932202091411f8d3b0ae644444b38227031217ac5564d3b8706440430a8053000a3f7c25c86931e9e013c2cd83e91366138c71f80b3173a40bc2f180d901b626447768869213241cc4354c2d800a416c36e89291862016c7a786db013e3f7c11487c9102e1fac47a887b117a23dc4498b350b3641ec6048d3b11e215cc8d188cf094a425463683ed201633546168f249a77180c6fe409f9862001482d8f4f0db61b741c18fdf00b6013c02988f3118622048758693220218544168245047e027c13d82c9012602bc82c409f8972244c48a8229009e2264604809f222223544b38d47044e0624433409f922a1fc441187cf12122abc37487a31c1e300c40c8a39093a027c5cd4c318a46001482d8f4f0db61b741c18fdf00b6237c47288e710f222ec47484b90d26440430b82450b360fa44d9809300aa185c2cd83e905c61fa440987c70452013c4488e3f13220a94466835907da0e9479287591a750c8e010832297d7136c2cc82a68f4b1e9431a4a7fa466498a4aac58f031200fa497c53d1a351d1e16c892e80b71b6c02d8a7f0e8e1b7475887a99b8e228a3a3c6db00b61d1c36e88c68e8f148c26991f917d629fc10680050db627242ed805b009e1d1c32886dd226a230c40688c1111a45cc4d388b91a860d347d5885b0f5230c415282cb12aa398a618c53d09aa028c88c47a9995a272461847478f52272411487471d6529fe8fc86db00b62fac114850d1fbe0e0c82d86dd118620343f287c3118e23145f6861716da15ec4d38abb14fe30de91984d897db06dc3ad87a98dba23123adc9c90e8f185c4af824d0dba2302126ccb1155e180c53381670cda070c10a825f12c21d6c63a8741030506de65689c91046244c4848881186e306a02dc1b700b63ac4809852309a647e40db820d00b600142ed8397217e093435c874702de414c86f474797d626342c8424d89a647e45f58cad1392) (q (ReplayFast.packedGroup 6 0x15ec190805b0d7e249c237823f1962264c518888110e22db455d895f035629fa518cd13196211bc4e48a31113246dc15b86050c0e2bf660b91ba9463344c65889c9125e3c9415b8d41132f18140188fbe932732c44e48545125e1d0c63a84c3110201dc4a0895e8a8b32c444c8b6d12be08cc91984d9025215123a1ccb1139224bc1ab854d927a0adc3028bd2856f32c44e4866d0cd634546d2423f800a016c08c892902c206dc2d4892708de272433086150c2e187451f88231132296c63a8ae7135e17c42a6823f11aa0adc36b834d1b5e35040d78b9b1a9e15b41cf8670847f31d452d89c914ba08fc6d290c117ce1354657454d8e02153215bc67b23a908fe2078a5d04b60e7411f41b78cc2148c47288911e560ec442f85732345058629181190a1a1d0c0db88c317da058444641b78a4624a42d4850d13de016c002892708de0adc1a681b71962264c484889710fe2db455d895f06ae262460a49938cc2180c51e866d04aa46bc70541b7846e185c0db42b780ba0adc4848d91112d0ade02e8d1306422abc53382b71a7e010429e8c1b1f3d249e330882d8cb601243ddc0ff070a36fc36b47438cc2239445d88911ed2058630b919282331b7436d8119202604640b08f308d032e6c33745dd84ee28c20b0c11902c21ea21e3c61d179d0c6629e84d9024615aa0b0c16106321a041e382ef05c62eb42ee88388d03058425e8b0c878f0c640b081190db6148c1e388e70fa21fcc41388f51162220c86f8c752316303c42685dd10d22f645ff817106a230645cd8c39224d17763488935036a1d0c7568996878f148c18c856f02c2046400286db0d22016c4c9811f0712251436b8615105a0f1c34088551a8e177443b468180ba16a408f829b124e09746d48cdb0f760e9c68b89c90ac6055c34084d9182e31121e3cc210b52249c66d87bb078e26b4605835117350f1e12e856f0f8231d41e38b9b0b8208cc2c78a6982de0712416c7c70fd2229c43c885f105a0cec12e8bff19b60d441d48b9b0ac6325a4c9c691009211bc32986d71caa0d3402e8743105a16a44c9887310ee21545ea8d4704ba181430e83a7029e20124c9c5a900ba249c12e8bd917c60e9c68b89c9068a053c7c283c70c0a18744b249278d722162416c8a710f22f6442f4743836a3b4a18cc16100b6001418c82ef05c60bb441683890e86220c414d12f10d11d0e165852310521d0c13b912f10ca2abc401c16f05211d0e5d6880310fe1d0c51e8876905b0b2c34886d70ca6012441682771d120b0c0558836905b2eb441688389053238c43c885f155e05bc80a43198a46058408c80050db61a4402d83190092047c1c486d70c2a20a481489930d72242c49388831d1209dc4348e5d109a28c60559220932716a434883890dae185408f83510d721f44485892711063a244349127150e183c5cd81551a223772493ca23231621a4426882d836a3ab2414c8a70f821f8c40488b1115a180c5338e0f18be19b424e8e891b4a31d443943198a46058408c80050db61a442cb846f0ca61b5c1a6805d063240a44148277225e16a435c88690fa2242c12e8be31cba344c5d983a7067a21343828a39029e0bdc37e83a5052205bc0e58c1d22c60072414c05d08de1ae43e887f31216220c86f8179181e44ac8684743836a391a18cc05d114e1f043f188a9116222b485d8bb31a260adc51e8d3f006214f43bf83f509ad058608c86db2026058448e81191f3505860b08319128a24c218cc7430632371a3ddc60704b219b2340ca691821147e1d2895d0146361a18cc7431eba04640b0800500b61b6c34891fb0092147c3a18f770e1e065c18c8615023e25143878d130d721a023a1c1191146016c08c80050d2247ec024811f111622c43f187c10a3e05843a18d130546065c4a28859033e0c6430a8ff8863312f418c47438ade1a441a686d70c2a25141e385dd8b822ab228fc52302323f4218cc69100b6001436b8ed32419058608c86db2026046479885230232001434891fb0db6016c0b08fd10092047c18c87f3104e23d445888c51136242c818834f17660a8c71b8d13032e147c2ee88d70d0200842e6830d1d011a06462834f0fe61f44434912717c6067c8a6451f869e079c61c88048633147c18c82d90b5f1ae4445431980b6001434891fb0092047c0b0827f0a1a0c6430a90030c062abc3748e0f196216a43368a87093a085412a8ae70dee1d0c3c28183237a05a42fa431980b6001434891fb00921b5c801834d023e16a480682b7955e34fc301858514ce0174689838b12c6187461c893c82c3148c002869123f6016c49489d91fa20c6430a81610092047c7f882b71162231419d904b0b9a1a0215bc51f18120adc6a085ae8d031ea449489d918120adc6a085af1162226c71b90df21a20a8c010816f049e372a2d7c5a920060e2e3018e0f1abe19b215bc38b0b520adc458834f113516a600a801109b61faa1c5cf49112d0ade3018e0f0f4619b41168b9a82c33f4415b882d0092047c0b0834f186222c218cc5231fa21a4402d80050dae0d341c5811f02c216a490686810f523fc418c89291462065c2d985bb16e210a488b8afd23863f3c45845a98b9a12f48fe41619fa20adc0b0842f90ee3bdc1e8887e856f390c46241619252319c02e8eb111ea22c42d7890b11ae43441f58bb304aa) (ReplayFast.packedGroup 6 0x36aa1d8c34f06ae4662108c9c91046230c4578899205a242416c8d1317660a9405186f302321ccc07b82108633193c18c42b9857201ba18cc44f21790ae602d8005056f0adc32790b2856f016c00287bb056e012433d8b50856f001402d87bb0dae012422784bd1f6506de44982d310f5058644e82d3110904663828a390dde147c0518cc880df1b74037852300b6058434a8119041a1b6c1c085f3110e09ec475850d1062248448b891d11f2243c3a08eba80df01bc746806f0db6404c0378161000a04640db86db1d7e148c02d8d510702185424884870be609ec1c086950a4625342ce88d9032e031416480930e7a44e20dbc00500b61b6c0db40b59aa21b6c32d406f80de02d48e842139a2e2be205ac06f0f52148c08c816100de42fc14d800500b6176c109846f07620adc45882b901ae0584291800502320a6c03785db217e016c109846f07620adc45882b904ee16a40288661121645cc5d988d706320d3405a859d032e164416582ed1cc221a40108e808b232ecc41389c91a2646dc6d28805074e06846ce84c310d201c47a940b5904e11bc31180b505da20a218cc6950dae293c89242b9904e27242d4888321be0b8c19d82b902de0c642c883cb20d90c6633091b324e10ade30b86b9056e0c6433088ad2176180c0b7901518bd0ade35c887308de185c11f8cb1139216a463a91b7056e181457e43b18a4601bc7e843198a46259c293818d209d084e33081b78d2a196c75c86d681af259c90c84c0816b20140a78b13063101be33081610d2a046402d80050a4635441c0827b0c2a196c24884870be601bc43d88df117a23cc2ce8197018a0b2404989e5108a0c0406b80db10c21c6c765406f8a46016c0b08381023219840028d510be6196c109806f117623147b291d70eb61d04460406f8a46058402d8695070200146a885f30c2a32c413d83210d7e143403788e7110620c4711406f8a4604640b0805b0d2a0e0433080051aa244842f982130c2a196c2378487092209ec190850d12be065c06282c90596024c4f780b5236e13640378f3523ae3ec44af8cb113fa21fc54390e11b8206dc49e406f9f6208fc6588c75056e181403791ba816b148c33083b10e7a02d23a0c60321c11cf606b80db0e3710ec0cc84348427198402d80051aa2196c23786150a46239448988c3110246dc10945f3967e252c07e904f0a9b088c105421398ea1fc441187cf047e0adc792838b132d05860b082130db62482109c1190a460584106889f1192084c165893305aa221c43682791e1e0a42109c00500b604640b08523041a1984416889f123a11bc291820d11f2084c2a689168b5f062c18682908a9b221c29188eb105e1f540028927121e15341a68ef28a9b148c475894b12561b2c28d91f4842723e429188eb18ea0834190850d125e084c87c91d711b5084e330882f0faa243c8a1909f14ce028c037c0790dea4564037416182c2084c36d891a84270584746816104261b6c550421382c2084c36d889c8427058410982d90b5d084e02d811902c23afc2a685a9235a084c2d7c6db118d084e4d3892f1392148c2d7859d13221b6c190850d105621ac49e898912821cbc152834d0be6221413c8b3f12962d9c10945f398ea3d322d7c6db105616bc4d3892f13922fac2f98989014602741d287191392167c1f784d5102a325c0b6808319521c6a2d7c9a7125e27245f585f30b5e06a460c45af9392167c26a92008a9b148c126c6db11d1058608c81610fa21fcc41388f5118a226c8188913134e09346d588b0849b0c8448988c50d7e1434126854583560d5c151424d925e209c3f9919882c304642918161201a09342d490230b5e095e30b8cb1134e257c5b689c9125e06ac4c4893d09b21d049198603155e453c5fd424d8f8e204c3f488e5114e22ec4488dab008a14e484441618cc20464291805b000a058446f8893166a23cc4c8886112be06ac416846f049a21ec12b818b2185095e55d88f10c062abc51e8bfb07e61df43a2424d917a198459a88f30a46237c54087eb102e1f2460c814f06b243040958566847f096c303866c82c3058433081190a4608fc2bd824d0b52095c461880d1eca223430b894d12be269c0d592330e79095e13c892d0a4627bc126857b04fe0c8435f82570c2e25344d38cb114621514689854d008246cc5da82b68a9b344c65892330ace053c2a6425784f224b429189ef049a09fc190866100b600144118899105a24bc23782570e86344c15b86050c0e34846d283a08e8709e43a1810702aa3444804818b1dfd095e497882304f209fc19080050c2a187449e8ae70ec21bf4495834d1a26264c5f18e5d0696087c12b8bd50039264e433818b052225ec186884a92571b5c33d8553931a423a126c27911ca22ec448895f20e2062c69d423f82c209fc33081190a46154c2d489c9047e230c44688c10c2e257c0d5824c847f148c13f86610aa609e411f846f13260b644958efd158a225a4c9c9c90cc209fc4c98b6d0c2e257c5188efd112e16048708a870cda370412d8c529463185c658895f157624bc7958a810356498c49e81b72465264e4848927955e05bc861423f8cc2016c002882c836f1d049364161823205842bd81b7139216a411f88c3101a22345b6861712be269c0d58989186d08fe08c8929000a05840db85a91392))) (q (ReplayFast.packedGroup 6 0x32522d6cc751031164648d80050a3f1ac44914489800a3c0a23bc54b0d2e100c57d444b800a0cac7a3800507631ae445b432b9e8e247a18cc8ed228a244215ecf3d12450ae600286e4856f0b5c428420d831a163a06dc651226902d62e18cdc80df216c178883e80bb377c523866a80b70b4c7258c751766269c497896480b33e5c81540058db202d400280db00ba036c05a806f00b2016c002859107d2083448b8a852455083602486db1242148c4758ee10c9215d409f82bd13660fa42018b0e81b701bc48e8f9b016b01bc02c805b000a036c1c08d510a4623ac25c82b7016a123424885211366259c057885122a23ef45178886816b09ec6a88049016a06662d68d6881b701bc02c805b000a0adc36e891d0db6248415c820d0632245c30b844b09721a4c18c89170762138c4d9889f0a42476c8ec8ccf22021a0c06c80db224606648e9899110d9083602c84b90d26001402d86db056e148c024882d01fe102429089b309c60ee4056820c85730adc48e890f0d2612e4490832b136611dc15c8917238e38fc46d42b98572012223bc0930dba232429188eb070a03fc056894b10a22794443432b92420adc48e8409122e20b48e383ff11b5027e2b785bd0b6101be002805900de027c195847700a2112c50f44778d2612e491e432b8dba01bc02c8005065638d46769100865701bc02c8693000a014425c911100b2001425c869300de027c1d884e31366024c02d83190dba1b6c291832b01b2036c2b99063128624a41e5819923a613047ff442f918623546a3886687631a4c25c84910912476c88043198d26102c3298ede813f01bc002809f0632017204fc52300de016434980050db6014425c83b1013e1b742178a1d091212041dc89b309c6024c057850b245e44bc5f7442f800a027c36e83b100de016434986db0a4611bc25c84d30a1a0e046a88615092226cc27189670a4e024c057850b041e023c02a8fbd081e07dc82b9139196210bc6f9859b07e61de43b887830982417c3018476885f1f1c45d88e31086147c43c90a707e6054474d409f80de0164002805100b6027c71a8b1b2201027e037805100b21a4c25c8005013e43f4195c6930a46142c78c409f80de016404f84f71e51027e00280590d261b6c1d8852309722e7404f832b069a17cc4d984e30126036c06990c1085e09e414945f38a461b6c1f48f1b0be62aec1c5432b80de016434980050db60ec42f186dd0972016c88086150922467c2ce89b309c626440cb896701b2036c0698fbd1d02322c434832b10c9027e47388e511d2185c04f43b180de0164668840b0ca626cc1d882bb1e850ec602c800500de102c4d9805100b60ae605984b90d26102c271805109ee2d0a037c06f000a3e647bc800500de3e641d885db1616016402d8049057202c44d983fb00b601641d891010c2a1b6c02482b9016226cc1f485230a3e166c2f9c9151526242215cc06f00b23e6415c859188a238ca15cc05907f60ae22a8c0ad1a1d0ae61d8806f0a4601648808615000a1b6c1f4851f0dba1a4c02d8f990bb644fc1e1850b0572259c0df895b16623664110827d0aa237446ac8a8f0f65154618681ec8a3f166c47243b1800a01bc7cc9204871723644bc890c857325c4459406f800a016402d804900de12e4388406f80b6016488086db0cb601bc7518409136501be15c805b00b2440400286930db6196c36e861500de12e4024811f0a46102471989c309c60ee404980ad0a16398c4b38bd1041e0e2c7ae8a6b1b8d0e2e3dc87e3116222cc451883d115a055c85c838a857349a4037c05b20ea016434984b900b6001402480ff0a420efc4e180b1000a016c02c91010d261b6c32d804901fe12e42bb85210772259c19a82230b2607dc1df89c3015a024c21f85231296185436e806f20ae44e42fa8603227627f2106cbd10a1501be002805909721a4c02d91010db6196c2bb86dd0a46224402488bb11d20b6407f894b0a420efc4b383b91386138c19a8093015a088c153850b0b26065c4d28fac80b301bc15c80050a460164902820c857b17cc4874211857a13020dec623232503ce0dc806080b301bc15c8059000a0176327844f1ef2499a02cc2b900de00147bc8059000a01bc15c8523240a23cc46f845124ce1854079405980de001415c805b00ba01640de85db16150166037805d0572084430a80590b520ec4079c59b07d203ca1d8c00500b606f445789090dba230c41184bd0af213047d488811f26292a02cc52300de001436d805b00ba06f415c82110c2a176c474804911ca238c1c4859d180643d40cb859b0a461b7445d86db11d2229c40987c7097a11442bc8e2f12ce14842ff82bf041e3ea407781f71b32016416588790aa2492c19d8843064e46cc1a18cd5153508460029128837b3adc770405d80de001415c85910c92176c58586dd00de001436d85910c920ae437985a90bb618542f786bf0a1a017444c859b07d201bc079c98d037901764e4892f0762017440688c7118623044d38a810b3a06ac4c48bb301e624f202ec9c9076224bc16c834f0e1e017428f871b034a084238dc91514a2254a1d8c92f101222bc45189a707623642379c5230c9218543e388130fd2229c44888e50b360fc46d58ae28b230ae403780051ef216422f9d10503323e2a2c8c06f000a350a28fc9a71392) (q (ReplayFast.packedGroup 6 0x67436b4469839a11a40df448181720c4c043815d16b511a61bb8a9e88570c4c01087d888030f6421b426f830e09ac8dc419d8ab600142b040d380420c4c05c80e9011229ec0ad80d307fa0fe4024805704de00148c18967033a262a137c0b914f60ebc05c8a7b00420c4c074815b07f2012402b83c307820fec1fe86dd0dc21a74137828f0d0d09be0108313017229ec0ad83f90092099c36e813112960f0c1df81eb049209043008c9481a700842408469007e061c865826b1e4e46e42e690e481730c4c01080d304de10042ec85e1105202e486d80af015a12041fd84bb105e42ac71f8293052219ec067818703ba00fc1da83d90bb610ac21a482f81a609bc20085e1105202e424083fb0dba02b405780210abe014c24281bf086a432c1ec803e8bb702e4056826f0802178441480d30902040c0578021105e12ec4938247219600fc1ec844707f6176c1e4492780920e541ff8279066e081401f83d916c120be1bd804907fe12ec2aa8af289030c4c043815d165910ae21583c908c6120422945db817212ec1fd80ad015e09bc20085e11052034c010867b077a444421a848500920dec2af40b98802034c1898021017209dc2ed882f010e033c827818703ba00fc1da83d906ea0fe45b0482f955602e22edc08915d102e62ed8e2102b602e22edc5db017120a6002819c8bb7100413780d301260c4c0ad8141165a01c426188df03aa176c6ae88e088d30f6423584348803034c189840102b62cb4043826f015600846e489cf030e11ac01f440181a61004495892701a624ac13783130042099c0f981b107f620ba200c26f01a60c4c0108087019e100421c83f907f6012405c82671ff910061ec803f04d624ca137c0d3062600842e6894304de0124200843b090e45a44f589e7017109be2e683130042034c09f815b165a0ff4043843b087211a406ad10f007d034e069805101a9034e010831304de17344a180d3105213dc024840112a60a640e685b70d062ba24a9c5cd144e02e24a1c1b304ce07ca06ac0d304de173441483130042035414c8035009204fc2bb83b507fa07342db44a9895210da137c6dd04dd20ae298882684df0c4c06982990626034c27b895312862aac05c813f153e0774415826e92a71a0c149494389ee034c189802105262aac34280b9027e2a7c0ee882b1dc509be27b8eef030e062c06980d509fa0c4c0108035126609bc7678943086e0f2c05c8051027e197c7e6894b0411250e27b84b100a202e413b8ae8926700d40f983b5057606fa01ac053009e099c0f98035076924ae1898021165a10ec21c815d08d220c676c803e90570fec4148313004220ac0f98831105e1dec0d8892787f20122418c277105f06fc02780b890570fa4189826f04ce0a64774816f10561a1413b827916f60efc1fc8e2f0cbe2e94661832b1cd620b6557901290570c4c1494829862618fa145c2e90515209e2608d6f0aca0f2c6b1482382de160a40bc08b062213fc6264805a11e24642ea85cf11ba248c25288130ada055c402885290272e941cc480d9ae223ea402c9230d1a12ec27c83990a5e138c5f883e917051fce2b785bf0b191eee18c84c08f671ea469591908f530c3c18b8fa482d71b94269852302d51df644488b70dc2232c19d8cbb21ed1d6e45088cb10a61d0c3a2ca43116d1d0e29182e48e8315c458587410922169432f83bf1fd51d062b88cb88e7b19fc3418f808e7313cc49b4711800a22aa2c8c6cf0da205122aec5710b26063464e8467007d12262918535115511de88e8e8a857b15bc59342b9857221bc48c905113210ae67c186b5115e264442c425781a213aa06bc4890b22148c15e82b9000a47dc29783990aba035c7a386b1167a235c43484771f06424206bc55d0a5e0e6400287f9123e23b446e871101ae067448c89910b3a095c437819711f626e42a7854b04ce012206bc00511da170406b4711800a237448f88330c2a414430d861d1232318c80388fa8abb1c4429783991e8e1ac45e187d111ae11dc7c1915512260d342f988f50a9e152c4c7804888ef14bc002856f0b8211dc2ae88f520ca135c1f485b10cfe1ce2388c52f07320e5c00287f9123e23b47ac888911ba1cf448c91ad0aca159c24e8a2f0e211cf6002891f0a5e15bc2e084770aba23ec83284d707d216c433f86b9116e1ce64be91d50ac111de00284768e3724bc47d47118b5a201c379c081021a0a12340c6b1241116b6092812305490af615c80050b5a0af400289750a4600140ce83970a5e1bcc7c186b111ce1f443f9882711360cac48989910be621a447a854f0a9606f42ce91550092065c1a6836504ce1a04441830704f2252c1da81f30526037459746819806427c63a89610d011bce00289190ff2228448f875d11da41444c88603081e166c12b8aaf1c1e1274870866d042a097c4cc83f28be7166c1f892610b3916b615c80050a460af42f980050b2e16b42a5854f0d620cac024836f131d17ce00285970b5a152c2a7891f12220124557816f12ce406c64a45ad872e14bc5e185ad1e8e1ac4473889b121623d48b68a45151a029480785f311060c2413c897d05261584038846f098a0f4480345f39b5a1f4463a85f30c1e258c86b8739187517ce7048ce521ad16b63fc88a1123e244447688fb1e7e2abc26c8ff502de028c2d6888919a6) (ReplayFast.packedGroup 6 0x2e9426c48278072008447d8abd12ce23b44838ba5104d2bf64bc88ec8c8b1a640da85c715f9190e322864300912bf62ba8cc095f31ad435d88fb000a23ba57bc22104e12ba648a889d132221aa571c2f718952b5e0bc80031af60a0c0878bc6956f0bd48628abc95271ad435d8a499196001445f416380422fc40578a49026e058a4fac27b04c51aa60088013054e1f82352c5d913e91a8645f8ca710c5176e8e288e880671b6425b86a1157a00f467184b100663f5c0118dc90bb62ad2019cabd007a12c401986a91b920f0c35286868d43016467183db07f22af43548fd7004610e43508b7d19291aa61ed80330d5210e2547c3db09a1293e1e888408d571acc44a46a3974a19f636486b30c3e240a32cc6d9099719f448381358d6e247a02cc6df0db21b8409a82790e86393c02c8abd0a56479c29482050446008c148829713860be435586a309962a3c343805112fa293c1e185770962399c21a8ba51e223ccc33e8923233623ea02cc05904462a4c08e8659052615cc35486a31543376c2c64a93811e00fc1498d8f08da1aa48ba4a51800a1d0a32cc039023a363a09ac27906220a4c1488dbb1eea021c5428223007e1b8436c813514a219645d28a8f009e082c22385790bf2185436486b310592a3e13c81031f2a0e4c4a5465984f20c4414980871b763dd434684f904f212ec34386590af202b40818676950b09e45424a518db20c44402cdbb11da1fce13c9148826b1b7c36c86e104f20c4414980871b763dd4148868f026a2a3c111803f14a223ec48388cb12462a4c84e886f0ae60f7c2c687f310092a4e8818af511b9294613c83110526021c1488dbb1eea2a3c111803f0d1e1b643708135174a294484e8a1b041615e422385f90c2a2a4c79d894a9527365c2ee8102951f09e456b8b3e94a31a3c13c83110526021c6dd8f750522321c6c4818d0ae60f7c233858d0b7e272c0558103129634b41a68d0b0bf104d64ed84f9026a02bc0f1837b09763dfa527c6e10db2232c5288a4e950b396459f4a518dc21b64465852314a129fe5cf8df094a33dd4527c6b3117d291e469860311ad29165a088e294630a1c141810f043e348a513c2830b02160c143810f043e381a510c2db034637aa50fc57118f528762e1856f0b6d27f6221851093e715d431c8ace93df37c4243843a89c31a5c270814123d5278e3038ca4902f13c41888817011203a407686e119ed04d618882771586312c09a8f7c93a7102449a49c388da0a5c7cb84cf0a59270634789fa937701c40448f369373203448349b38d1e0c0c5b4481b9036001441949998a7614c44cbc8a1000a22524c9c6b31141263e19f92549317367446249759c9201224a9c263119524ce2bb83b7144124ae19b8331027634ba493cc2517123f4a417cb7511dd20b644a835b117d1f664228a9b11791d765c482a28e7311b401f471780a202ca31fc4b5071b13a46da84e283b7076c407868d09e226ec35783030719120635a8469916627c4457438d89e2111424084a883b71b8436c86df09e212d42eb85e10d52172c2348edb0c7e02bc5f987390952123c5b9852319ce157c561838d03b60afa31fcabd0db21b8427884b50d1a18fc27484e3015a14bc38b90690eb91c5e29180391726157c24590d323d918fe36c83bf0a4618fc38b867d0eb91c5e1e18fc08cfb1ac435989008c7f148c36c8561975215822edc3c315ed15865dd88b688d31aa436c86df09e212d43468469088a148c55e91e71fae1a0c2b089e309d22e041df85f9192915862348abd0b9613c42f084450d523f5c3418187202a00948f386e10db21b7c059804f037e07ac8748c948ab73f5c01f446988d212d427885230952120436c86df0d1a2e041de893b160e3252254c4f1096a1a345d0448181660504234c3b71ccd111625a8eb4885718346f7442991422adc48c4425831a00fa200c1b513490f8e1f6893e875b16043368dc1042a070c74743958d66240a1bdc42916ed0cae298891514562364881868904dd0a562ba85cb23c909be3598922849334ac0da8b4d0b9603647404243852a1312104d1c107c5038626288ec817300841898943006a0eb41d791b90092445c09f84fd01c602e40ca80df87fa03561ee843681a72c5401f40b98072024201ac481017200fc01a80210b9a11ac1fe8400817300d42e6826e806b120406984f709fa140405c831300421b8c01a85d9085a10940708831007e037c0c390cb01aa40548ad40e186260384149846707b1038618980df01c2099c1da82470496090c1b7837b03d605bc19581dd8af217ea070c0df10520c4c12481bf01c21b742ac81dd0e2e07ac08283ad0289077636e80510cbe00f40b781dd076a0dc4195844704110cae195882d1ead038606f8313009211141ec80e103ba0e541da43d98d061a141e4439580e21b741ca84c303a9092682781dd03a60ed44e083770cf619f44e98048806b120406984f70a0202e41898021006a09ac133803f049211ac1ec8a9d095210dc1e0842b01c2073436e8f0106ee0afa215c277051e273a124c0b9062600845ad815b095100d605c8313004207cc01a8aab05262d6c31f842b0d0609e40ad855b049209045904035890246e40c3803f062600840f980d301be00d423484a987b201241fc84a88ab7034c27b80b913e610ac0298249048e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148c1ca42e5897e1b644918fe505ca09225f2c5c90aee251a5f1c4bb09f2102449b4bd382aa15aa2dac6430b692f3e43a835b111126664cc889289ff13fc18b8d2a978f12e427c80ad1ad9251e4a389e6976b1a0c5da4b8f804e3d147b04b79907a222c5a588a88e8710245bc46598cb200143a18c94970346244624b3386b60e82584c25317ea3012580ca2f0982293c4244afd86c2222250dd0a510a5203e35b891a8ef747c445d46a78c9e1944024455d910a1dec43f438d82261a3436f8571098a16fc2ae9191071a1b643538741901e12ec3a0480f877e0edc50f474189c613a40a08b81171e157a1c6c4c50ae21a3436f80590db21a9c3a084bb16120e322aec4f1096a0f842228b7300b215722ebc5710b1a283458583b900b231e2262c5710b1a28341f083b91616016450d411383b6175c4078573098a044c5e38a0d0b1a0ee450d44c589761a3482284f507f60c0c27184e902822cca089c1db15fa175c40781db0dc21b7c08991910ae62f1c5808b43098a1adc42344c580fe2f942624bc78bae33725e1c6b712252bf657e88e696032134517888282272c040ed8112960315bc3468409126a12ec05a8b0097772a4c4514bb584ee2ec62048e02974336d42744b9f917e0d544554a3d9cbe22c435d8900928f13d42e48403128e124c270411584f230a419b811515091dee43b8a3d10f10a2634b82771c7602bc3bd8c1e82632eb43718bad17560b2c5cf8131000a009c42c827b0512001443782718d6221a2098cb9f0dba009c42c876d026209ec1da827104420cc2138c27b04e208e41984b9f86f20db4854886e973b1a640dd4a4f949e210a5ccc35106a60cf47424b038aea2c0a5c9c571180e485c4e14ac78072301c5638f9697130c348454b838ace48e42b24b7b90f62ec429d8005111102d62b780b48e2f29fc6f8871709d5217642e88b8954315cc5504add8ade2b725b6c4bb160d2d7e1a68e5c96a7021c17b829296a300142964b1fa2a20a4a587c49303392bf635890ee884b10941484ac784f20ee464e4a1b8ae217fc8c281130f5928262e5880e93df123c0a080488763171c34c81b50aee16dc2d986430c8a0ec24edc3011d490ec648f83b104f62b1c16481390665252616f8b04857b12ec15e48138c4242c4335477d84f20cda3adc5fb091a17fa356c64b16bd147e13c84bb12d5116601985048497092c47d439191121a2c330839111ba00cc2e4906f09ea100c0118b5313de16c21c8c889097e103c1c889db0b7e3eea1c8c8cb0b56214a125cff70eb62e9211ed191102505ae46e89190a4626e2019c5e1006623b40ed8e6509f61b7c370824b02d600848f780510a3d05ae01988ed04962d9437086df1cca22840ed88fb10a605ac11e424b806623b473288a103b60c5c4298523047b2c3c47d4033897e1ea425f8033047a464417280630ef908f68228033174a0e4209fc6e1119500ce36f813f11da47a427d867f006504fe370830f208a23ec02c84bf04962e9411e8063027e1d6a125c30f0dc2016445b824b097e0eb68c88bbc872312fc82288fb1f462a2c28080211e59092e031904500b23fdc09fc6df0d16178413b8e871d1206d4148813f030e0e446ab824b20aa16d2195c949169909be84f860f0759044e7ba80590db209bc1958f7500b2044c5a8832b02261b643598fa082270cac089868d1eea1b6436f86e1062e282427c8b691a56116457e8d550a6a18964bc88d088b33dd435686b3117e240c46888ff0c3e0e4e252862486573dd436c8b1e82273dd436c805902263e9459186b316a1044e7ba86d900b2044c137ccd710f909261378902822711641248f750db21b7c370832b220619fc089413b866e0cc409d839282270c5c2f080210a02147c0288053072628cc08983328a3f2d8c6e4445984923dd436c86df0d1e440c195cba50a3e0e6435888dc84933dd436c86df0dc21164347827b1436440c1248b6d1eea1b7c481832b11ed092618b824896db2e945b68b75873223425b6c3990d6623725b3c6b3123111667ba86d9163e3dd436c845912d3264c44a44599eea1b8436f86d9174a116445f8907120213041e5831706b619f447f85cb00c615d42c688d112f223f222cc6d91ca61b8436c84590d66232a22cc3211eea1b7c36c84c1079631d460b89c9174a016435988331246247c5b3834508b2144438d80f50e661bd422a8bb30a5a244401c857112d1116622c8a390f02110c24e8ad296cf20cc3fc82cd0986084453b891102de175c5064b618d66247a5a8c87d145e211a5a1c885107221d42d588769683232c2d5892282bf42d40af4b319d02013c7764b2787fa2c861ed843289c33bd42708fc8963715bc2e086478c8e47aa58ac68505212c4e29a88dc95fb244429a88fc929f1aec453482786e20cc23a2c4ed09ce100c285470382861c0a30cc619124112be47e8901155e240a232c3071732156a231c5c70c7215d42fc8e150aea18e42fc85c708c6237423284af12220ee44ab44af8a562bf2232c6390b8e15d42fc8463095e19e41368447888e00fa231c69711f6191445089250dc6232c16c85750c7217ec2e388270e8a214c010846304da2b3c1118927142a492a231c8fb0bf200fc778846508c62e944a78436961f34a448347458bf2119c01f8acf0e89209e47d88a10072209c429809d12ce) (q (ReplayFast.packedGroup 6 0x196411e87bb0b7e175a1c6c3cb180d0c465bb838d09f20c4447684b5088a2f8c254830515662b0c0578bf116e6272c2478ce706ea3b0c6988658888b22845bb838d062223b440b8889096a13e4437865917d62444291844486230e3434684bf11ba1b7c49184a50cb213e48e784c50b7e46441888445898a15c436f868d0e810e36222886f0dbe214c46e89230cb212941c683191809111643788dd10a6006427884b5174211147bf80930dc2173c4654445876e11122e7c15705d6032a222c40909e22e844fd844522ce13c44fd84b50b9e179a5d0cbc5096a13c43468ba11ccd2f16437885311ba00641f486df178a248a32fcf7b0cbd265617c8277132933b630a8e170cb12da674e8330861f0c3c5b44ceb80a6013c0ce8f4e99c307e44238a7d117d335e5d2856a9907231446b85ab1099318e2d5884898a301645c742438486160a60dc9091216185c4864be59a52223a5e6d051123112062408b84968309ec71e4a4996822372512c5cd144908563358671042a08bc4b049c18a6214ec52445e78d1e27042f3918f0cb12d7e55e818d16be0a5c3418bc787c2164a5afcabd031a133c8464a9584f22af4291818d1386423205ec531017a357224cc53309321592528c857111e351c44649cd8d2e019c27b80ad16363f22400c9cd10fa335c4e6887d10aa2004440883910e240cc30a887510aa2f1c54d86930a5e1b6c36b8b5f11092736400888114a2221c42a8005179e3eac4384801939a20e44388bc7107221c443a910910aa20043de87df179a221412e8be502ae39741ac8357069e1ebc5a18a951836043c218852f1482130c43c4c1b9a422e6c6ff8ad4952b100c54a821f0436065c54380610c2a220c6318aaf10fd2f9666b89cc979b273436d8cd6939b21f44e68871107200144448de710e9273643e8a51110e215443888752212001444489cd10fa21ec0028d050c2a21d400288890aea34040cb84091b15294636c8a5111112f1e694887a939b21c435f8bcf1f56220441c86b310fa0a94364897b012614bc43d869709722732528c6b30d6a21f452881d6962b188c8d84995932a0a4c58a8e7b011d2f06423807f11c12e3e35a81d68aa31a4c2ab8c790aa20122590c3fb16412de62cf82350b352cee17b8ce093f713c434686af13f60c1422244df8816137a15dc69905763a5215ac6990d060ad22dac37f0b690cae180832a8c8f1a5c25d8ef509c602b42bb8646865702bc204832a94df2f0487d4a3d84ee425a504c1390205269633d8bcc92e315942b3845d14dd20d63108663232a3182404c83505811c5e2e6882889eb130c2608c1719d50e561f48d6e83af33b40eb888b072a018c41e8d0f114e13d44558659097a2c0c13b91a489eb13d46878ced03ae222c1ca806305f246a227ac50d19da075c445839500c620f42e4868b0d5e1b8427a86d911462e9454d4063860a018a1cac8a50e2e0e5445647178db222dc67685bf16163d12388c5c917c613d42018c830046306a1cacd0f218d075e67681d70b92229468788a70b7e31420ebc6e1072a20f40eb87111151075e404839505361b7c676897109ea100c38b802303ae28f44d24971872a228c36f88b31a4620f2404c395107a228c14d86df116633b434586af0db222dc5bc84f51a450e5668788a719da2024439906f07292026370880919da1b6445b897117ca12e45d4497199da1a2c36c88b7141209fc36f88b31a1e2e3c2ba84c50d6622ac5e38b3b23d60fa44b848099a1e229c4048501072b22941ca8c5192f222b2404cced0d1622a4451827f01761abc18b86d9116e14ec64b86591a4a2024628861521d9202620787c11a1e229c36c88b70dbe22cc42c825d059a09fc40488ad1eb62ccc260834522fd349636f88a5116622a436c8a13116d343e6718d0e9a4716ac4524711969634a43884ae18a8242b24a3c5c90972251a3d8ceaf05290c46261807106222b843d84d0f8db222da676c6d919da342e67c8523115533e635988b699db464436c8cec99ef22946b888a899db2ea445b4a3d8aea112e2258a3c99c7148c5d44cdf836a1a6475782c88e231c4445b4cdd894a297c3388ddf045e0e92660c4f50d1a278401185c90806270438b4cbb8a82374a0b1c30109ee058a65cc079050d32c62c0817912d932a612e8a591a2e084c1d2842b15a9329e35a888a994b05047484c9d8822130264acfb1237509be017826e8573198415c4b33859a2cca3aec29b0eb9322e09e9242984312ec61047b3800a1eca63dc4bb22212d4e13b8b52892b12f424a4c79896a4432571c27715c52a463248a9098bf219c42588d5122a26f44614c53870e3aaa626c3ff09ee13aa625c381000a28f2622c4bb09d130ee029804f033a036a49cc02112711e163958784986f1bbc618c35715cd309635a88aa979f2f3c4384c218aae138a2c8c6510c9e164402440bf817e0a9a60fc1971b1530466db8c109837192c6f84c158d6a3d9a608c0490c96012a542c11d157a148c1118a8497eb134c2988bf51e250d8e1b181e70d91303e26b85670aca0564238873718131ddc1fa49cb8cf61a0c4e54bff80e233e2086c10d0acd2fee46c891509a635c448180051e2628aa5fac00512052fbe0448f86895302bc2544bed8d7622ca5f5c2cf17f1010e02080430c650e56585865885cb0b9436c88e91246) (ReplayFast.packedGroup 6 0x21843a288628e83130400684c30bde1d0405d86af00be24a42d487730f0a22f443d889311ee305c5408553128230dc1514785934e1d142988d5d0a22310c053878508851dce02f88bf112a21f44778a81182e269c3778c311b211d06260800d0986141c3a08e5b0866373489987730e8a2f0443e4773a39a21ea3a2c05f0a62269c62189410b391d065a18a2f1782213c4228af5108117ce1c283330662111c2bc80fb0bf225f436586d90c76185410281391dc200144828917124200fc2bc8abd08d611b434384bb078223e457a88db0be6227c35782c90586141c72d81d9086517ce02f85310faa17ca223c20501f6111a375c04f00a22da409d46af85920b0c1808d308cbb240c36f89048bc3266432e44e589ca17ea192c5571a690a5613d8294800f017c0038325003d175e02f8007001e25922eac2810199172e20189cc86170c2c364450584f6373a27cc69504ee37d218ac3110aea16345068059230d0c3e35a803285cb15d420485bb09c63294274423d809211342fc42158d661fb209fcd4b0acd00ce09f82e50dbe248c11e821509fe34ac42981db062a232c0ab803311ba12942918cd6842b0c3c48c813f0066237410a89b8861f08f40ed813e847b0b9409f88ed061e08f4346919d122200cc6aa423d847a04fc187831705ca34aa187c4f90d1643cc18744f990a613e411ec13f0dbe248c11e803311b913e627c868d05ca04fc3d486ae89f31b7c09f85e10dc22922187c8ed05ca04fc44489e1061e1eea172c13f00661b8446e850509f223ec10a890715ea1b7c172450590a61b7c52445018fee1f5449f445983ee46821f3c3d717c20fd21c8c4bb1845085629186e1042a001409f91910f663dd445b86df07ce249c465885311da248c09f8c270722116210ac005027e1ecc10a88ed0a021eea1f3c005027e0f9c2e584958a4646421f3c6590a461a3c002813f042a46447ba87b30aea36dc0da87b10b6e0f9c20484951ee2276c2824215842a001425e85d50bae15bc58685c31f863d8210ac2150bae17562b985d48baf001441486eb027d144e3158990842b00142b782150a261b942de85d58bae1632289c00523be04fa10ac56f042a175c84742158a460014289821510a5144e00288891142251443780bb072e15bc3a087d70ff2143440d86e312463d8429189670bae23b41078bd10a2640d446e816f123e0e642528287078e15b404085ad100e175430d8c6c8e8300143a088890e8a1dcc7dc85128ee700142b887730cb224923b9c56f0d0619ec34f882915411d1609f886f05ce24923a0d05305960a4434185128bcf29c414b45d7800a148c4c688ec8aa712742998564842b3cdc476807f111215bc2a941c38862025c64a408d811a2a3a0a4c9230af61b942c0857f02de0f2c0e185d7092e129424e88dd0292222410a885302a6159c2978741193213bc2f347418dca0854429914b11d91c4634b87448bcf42ac1488307004610d421e84030bc905260b788330ff205fc7c9886f04fe237408383cb11da32442868149096a13bc2688abd0a5209ac04685e700420fa46cd41498a1a00b441987f911f62e946b785670b9e0f540a490e117d1175e491866b0ce208bc015858102de0e5c41987f90ada15940a981491bbe214c023875f04be2a9c4448215861226ec14c41c3924624942c0816f0afe1b941cb88330fae1fe410a802f08b6300c91a856d0ce2377c093822f100e2b9c023875f04be2a9c0b982f1038622243778f27114202541534215924615fc2c086e5072e20cc3eb87f90bae05fc0c082150e223e4c4764711894a1f5c41987050ee612fc1ea45e7862600848dc81eb0b9a065c2cf89188baf248c49285810afe1b9444485d702de3c9c45084bf10661f5c3fc85e705960c1c184886f10a605f44108705012a1dcc15383d5038629722f3c16f1e4e228425f839710661f5c3fc829900e202242f388530e0a1dcc1ea84a5042a208404a8e788bcf083c55e45d78dca22242c088ed098605bc41987f900e20a64183830910de3a4c42945d58dea049c61f45cf87ea2f841ea45c98a6e46d227dc49d0c36383a278c683130513160bf82e724ae12a638487050eca1bf49288348888b213c463889d148623da125c5d504961964188c5712319092e628813f8622428c188813f09f62444437824b1112196422281d7075a228425b8bea888b092c01343ad84f61a3c5be413f875a46444768911123221bc12588890622103c41987d70dbe248c09f8f611f4628bc37088cb088a1a3c1828b41174a130464b83d3154e09740bf860f22f9123e37d8d82888b21bc12e8911111205fc67888a0827f0b7c09f43ad8cb20c442e4868b075a0ff460043ad8622172434586590aea11145b2848f0d0e0eb41568b54891f12dc222c6590aea0c442e4868b088a100c3888e02888b23b4370892304962224488831111f63e9403188a11ec23dd44838ba5119621bc12e82df02fe1f5c3fc856715a611141a2839b0426067c67a444590de232c16f88330ff2084426143ad87fa380a125c311075a1114370824a888b41bc36f8cc084970c441d6906f04960be45b284450cb1092e1d6831120de092a1d6c3ad0dc2016481b43ad8cb2450425b8059075a075a222c57513290c4636f8923088a0c4447d88dd0a462bd4483444591da0c4446e86df1246))) (q (ReplayFast.packedGroup 6 0x3c923f6c05f1de51fae02f924c8fd3017c8a747e7801e017c8b147e5801e2f2a3f1c05f19291f860078bbe8fbf017c4b047dd80be2ff23edc00f23911eee007805f234d1ece007805f1b491ec602f800f1c551ea6007805f18c11e1602f800f18d51dce02f800f1b551d16007805f220d1d06007805f13451c2602f8d208e0f017c7224705801e017c41046ff801e017c40c46f780be003c6bf440d801e103237ac05f001e3362060c05f01811bbe02f88148d5f017c66a46ab801e017c60c46a9801e201a347c00f00be24fa31dc00f17351806007805f177117ce007805f188d16a6007896c8b13003c3774515801e2572270c00f00be24f224ac00f00be2b9a1d2c05f001e0e92240c00f00be1bda23bc00f00be1c1a023c00f00be011a22ac05f0de910ce02f87088063017c018441d80be1c12200c05f12c50f0602f8a38875f017c4084369801e017c1b4432d80be2622178c05f128109964e088bc83b31a2c24a41498d1e1a24019868b092a1aaa06ec2770b761d0c0dc81d903a60a6206bc149122103462ac80d1135206e2068c6010916157c02781b8806b17342ba8c10802b1a5c356832c80272824274401185e213dc01a83090d3e034400284b90dc6004400980dd019e019c4148015215613ac14883e920a60ebc84e8b3f0901005627b83fb14fd004e37182990526414c855909d12b6035a008c2f10026004434f8015061213dc855829112ce08941da834d07f62b4427540158dc60c2406b9067002a259c28a82651b020ed2068c6e301a10ae636e84ca81a300d417890db0dba004c008830905720a4c14880870a5a00f4235846d08ce03441e084010ae60642200d03d09950f0627b803507820642068c4f707fe10cc21a80d1189a06442c484bb17190ae627b86830d0a19fc13c90ab07f613a404980ad054e157c0cb87fb20920ae48ae42f18dba0bc211cc23915ed0bc610a82f086f3042c60742f185e20de405d83970dc610044b3820f206a1ad43e088a9114e14ec261856702162094459440185e20de4184840111ce1ad43f988b088030bc4358837986120de4402844a86f30c244dd8293053209e423b42f1842a0bc2195c6b112010bc6184856104f20a4c03889bb05bb130c59142ab8d7622da10ac30909fa022410a8292802b0dbc59f82390769004e184801305263c8403884c31121004e0098279002a222a144c6dd1141005635d8894802700d400288a1002609e465340138dc62274184829102de414c44b909d155e256c44d4011802a3c8400982db1122005400840c98d0a13f4064401580260b6c01a827920fa1b748b04013806a004c13c8859002a21bc00286bb10c5005601a8014842b1a14064c089151d005613c90a8802700d4790885f00230c248a4400f801e00443f286dd0a4608543fc401188aa1fdc00887e105b21aa2008c4550fee003c0098cad0fd62acc00887da80273ec43f884090b51003e22a87f7002a1f6c00787e500230bbc31d400f801e0a243f7400f8fd211543fb80150fb603243ee8fb10fe2004c00885a9001e1f9c1558a630fc10aae2bb8400851303243ee8fb10fe20a244e985a8802b03243ee82dd0ff21fa422a87f71f621fc400980110b52191c3f3800f0fde170c00a832b0fca1f841ad8de2802b1fa47d887f101921f742d486470fce003c3f789d30511003e007801508390a263f086a901921f7416e87f908aa1fdc009801105560b4c3f18b3d0fbd03262d482dd0ff211543fb8fb10fe2032416d82f105ce0bb43f087db0fbe1f94144821481931fa47d887f10026003c0e3816f09c21f8406487df19660de43ed85f30fca2a5c63887f48be73ec43f886971aa61f8c16e86b50ff10de60078011197d032616e87f90be613843f0800f0026071c0b782dd0ff200441bc8ae30fb6389406443799f621fc434b8013001e0db41be837f0fca012454b840b0fea190c15d84bb09da152c10a42dd88aa1fdc16e87dd06f21f8416d84e180260044153437980260b743ee800f195a1fac35787df06f21fa40e3816f098601c471c437988aa1fdc27082ed06f21f92357c2dd0fba32b43f584550fee3ec43f882e71d8e1aa216ec6af0fd211543fb82dd0fbe32b43f58fb10fe228bc3ed832b0fc20b4c35446af9f621fc42e385cd18ce1fd216ecfb10fe232b43f586af1d521f8422a87f70c8e1f6c16e863b0dba1f92323c5cd080613dc32346af8fd21f9c2608fb10fe20f2c1e88aed0fdd11562d486df0fea3ec43f884550fda19642ba894718cd18ee007801102ae032a270c2f105b613822f9c6b50fc513863ed8ae30fc1121e61e81891579115636c86b30ff10f062e0856f0806279c2198487097613820efc4d711dd03ee1c28331040a0ccc07d803f08aa15e4223813901de25f47708005023e17bc2fc86150c761b6436e86cb0be62af4235846d0d0e12ec1e081df122a23fc4798af50aa614c46b783f50a222ebc3bc41df80be1a1c25d81df11761f1c47088df0a6235bc54d88430d5e1674931889083bf1a1c25d8331040a0ccc07785a90982130c038874118520a4c37f81df05920bd469841df8a0e0c740c581df14de0f4452788d117ca233a37fc07105260b2c0b7800d0d0e12ec05d86af1ea606442bd8de1081e0f5c3b787750dfe00743a28c59038e25740d180691126357444a474590ae) (q (ReplayFast.packedGroup 6 0x3d2254c4810f19122620484b515de0eb66da8ef4872715dc83143438aea3f0a0a8c4e1012605442004241848206e218bc4070d223b7a18ac573062312ec3499062861f15cc8bd430592c2233a181c0790102251a17fc57f21c248d41ea89830edd05ae0b582490dba0a2e291856084eb0c24908424984f2148c55e82050e9a04541d58a85052505ae37186e10dba05ac13a82ff0a462af412482050d66234447f88470f960a2c252861f197619bc3fb824f11fa282c91381890bd50bfe671827485f3211c45582e906850a2e29188d1108e129467e427582d61b7444488530a46241c12b86e10dba246446e86e3124612943eb8abd0732154c2b6820f040a14dc0a982750bd621bc9138c051222035c1e787f708021ea213ac20f124a246449187d71e0a05bc0c4828b1222035c30687e282d71b7437181ed05f209d40b542f997f623da13ac6e303da09d446a8f15073109d61cb861f04ea433c46787c509b21ad44d389ed0d920cb4167c233025220a213acdd50d66148c47742578dba15820f6c6dd09e6095c2bc8abd0a4609d40f68f611fca009c4528489073109d625a82051f822b3c1df844d149e2bbc7e4867f0cbd095e36e8275157a14a4291820509e612d41ed83fb0af20a546278951149e095c21a427584ea1b7468541ed862612d42bc85230dba1b8455e826b03da133c14a82cf0092157c79c8feb221e0efc06784ea859f02b454f8377028647b4275869704950a562028b2483db09ac18984b5189e0f841db83b9126e17fc8c291ed0d2e178c50081ec84eb148c13a80210af214a44a8829507b6313a14ac3fb1b3509d636e802683f315cc77541db85ce2c120c9cc8f0e4e12520a4c1f1044a07ca032c3011659018e4a08cda80b31b6401981db10c61a7c03188e10cb22ea432e805911fe40ec1d6889480b32ea402c86df0cb21b840ed8065157a08146ba82750326282a031c0330d3e197403281db00c6225447e88630f962ea45de80590dc221f445f8a2f12f209740bf8b33068e0d1416784c107a612a2031c03318a201940ed806311fa12fc431887d0dc222fc0a48bc11291052601981db02922f8c1828b411849018e03288fd0066076c431806311a20f446288a9910f9018e5d288ef0066018c37088ff0d3e197403288fd0f9622fc30f8c970fb5018e03288fd03b6218c0a4869f00c6211c18182cb05fe0be445f887d004e07e40bf81d70126197413d830f069a0a54164430f83b63974431430380c6211c01981db10c6019447e81490d3e07e4049865d0dc222fc1758b8f00b209ec43e82c502fe0a560cb8cf483f300cc42384bf03b6019437086b1117e24044f28575132a21f20edc6df061e238448181db0db223bc0198295108e0c5c27f81f91baa23fa14ac30f11c22d2c44a830303f2375435886b511fe240414a81d683f3052434f88d103f22cda187c30f108e019447e814922061892187ca2f10fa01640eb86d9061d092e1df8ac280cb019437088be80cb019436c80328227185468c40d98f5a0cc2032c06500b22ea2032c69f0cba1afc032811310c603641258d4711a1092e089824a81b31a7c32e86590c3e23fc2df831080cb052403288ff0ade16fc676806511fe16fc2b786bf174a23bc36f839702920c541c98317233a26cc4f58935036a253424880d9166126ce6eb8894929b16fc2b786df23ca27ac49a81b504f6124415f8b0b146d0e4e2df856f0dbe0e5c4238b4b112a47944f58935060606d47578491004a2cc218ac06511fe16fc18a865880cb1afc477887d0d3e197430f8065129a092c46840658d3e197435f8ba50dbe0e5c0a48ad1112a0c0c4d98065108e338433e8ba911c20d3413d8bc913c9019656888950d3e197430f86bf174a01941c988d095a31a7c32e861f0d7e2e946eb4ac3880a40f2550c053009e067208ec11d052526be24a89af035929fe6de82128c2710cc3ce861294df180c4604a638136070a527ccfb0abd1fbe0aa814f0fdd292611587de890f17642434a398aaa31e2518c2771675289e1868ed894230e046b989e89417089c55e49fb97ea23da4f3c4f3064927867e590cc93a71bd474145958b2632342ca49cb8ae246142c949c187ca15c43528a1e937728144c48a5c93732a6c42449a3874e263e10b87089313053c3d94983874a028428a497190fa2cfc45546198cb218624b6c05305f60dd45054965923a220c169889a92c718243fc468d8b3a246230cc61912391a2e47c8f090a6200144824689975621b489b889e83b32a04377859a82931b7c0ec868900661acc481868d0d1623fc5d281490dc2187c6eb88be92c316ac422495d8d6600ca4a3c515078114061d283c080bf017c28041c380be070a41ac05f176d131602f84c48953017c254400f80be003c41a4945801e017c4b844f580be003c27a4941801e017c58a493f801e017c66e493d80be003c5844929801e32c2419c05f001e32a2414c00f00be2842137c05f04dd208602f898e9037003c5cc442b80be10aa40cc00f00be37f240bc05f15ad20560078b8287c7003c02f83e29023017c513463780be003c31b4807801e017c7974805801e017c67447f980be28c23fbc05f001e488a3fac05f1d1d1fce02f92628233003c02f81188fe3003c92d421180be003c1084213801e084a02dc00f00be016a3f7c00f00be) (ReplayFast.packedGroup 6 0x12ec3b781fc85e70ab417986dd120e1b8c48188ef174a0b7447f869909b2024c4e8856085bb187c33e84d9069a024c59542ad89f2240436e82dd04920ab216ec39709f2240437189030dba225416e85750b2e241c1bc86971c6209e4612437991c223bc5d284c3125e2a341cc83790acd0b7644a86dd120e1b8c48188ff0c3e0b744c8886285bb141403884f912021b744838ba904920b72282c3070dba241c1498279175113e635884598dba241a203c69b05e6141427c82ac85f301546a882070aad0ab65d4890681bf116406f86911d422a8420382ad05f222ac13d82c9028227bc7398e9485f30ab420380df0d223a84477852f00ca21f413b8a8b05910ab632082ad05ee211c0ab8a6d01bd0ab632082ad036a218c0cb840705f221f403288ab01b21b5447086db120609740e2817f11fa15bc4c685928dab12dc91d896f11fa05fc350c6db095d190620380df0d223a84477852f0c8221f403288ab04f62b02320c4070d22037c75088ef0a5e09dc56044078da6037a17cc0df0c82218c0da86dd117e0be436a84068c830164320890481bf016448286a1036a218c06f864185da116206fc6a1036a218c0cb80df11561a4436e86db117e240c032825d10fa09dc32086d7038a0abc40146a192c2116406f88ab0d22190436b84078d2215dc75c84070b751906032887d0d221f2c30a86530caa3ae40248e890bba218c4238cdb1cba206c5ef40df8d223d3c13d83811aa2194c02480df059204e44f440df84f635447a786530092190448183811dc2240430a8691032e06d42d38863066604e416182cb0d4221f44e288bf150e037c30188fc8d4335443208903036a218c13d8f4f0ca6012434883811dc20ccc09c82c30596169c0cb89010c2a32dc47e80df08b31b7445f40df99b62a5c6a38497002e037c46844478d362c620a5c14b0132031a193c1290fb5084610884c286470bdc4a5915118510be602c890505b20bb4171889510c63a2443e41fd93da23fa0afc207040a111c693804882670bcc13b8375076a057c099804f147a2e7415f412181461bba083c35909c103de6e082a281b70c342ec832280d705a4337859b08e21382032c321072e01945cf8907069e0d441a9834d00b22414525816f05c60cec4b487cb089601ac1d48a6104ba218c07b88fd02f2036c297810681b73b8406d88fe820f325c4a440db90c6225434a8059120a1f2c36b80db1cfe1854024859d032e26bc0d689db10261d2417c842a81ef28342ec8d0711a101ae032839d00b22414171833b050a042c1908397173e241c1a788950d2a112c1a88353069a292c0b789690f9601ac46880f710c61a843808a0d180e18ec2e083e50cde23fc47086210e8903de190839700ca0d3c44a8157108e051c02c890505c60cec14280710602058c5ad88ef0126041c26c406b894a19bc30a86ed0dad019602c8905149605bc171833b050a25a41908d4107460e845ec886304aa1ae4225806511fa15c45068c070b86176447f88d100d61164193406b8216048403580f70e661cbc23b8941136101960a3810b06761f2c0bc806503fa0c9c090806b01ee1624398406580b2241403882e30f961d5c3aa8751086610ac2bf83d3079e23842c488d100d201cc5358847112a13f40324969864225842b041698cde19b410e845d0801041e269852f11560cec02c890505c62e94606853912d2240c0b4834d069e225434a86d70c2a041c1d485631a19041e455834f112a0d4402c890505c60cec142807112d2240c606839704ba096c1ce8863132a041c63a82f911c215b418084a511a2008427e8cee932b240c3e5863b0ad905a602c890505c60cec1428a4b1a720e846138255008e1d5c0b4806b064e1ae40fe416988ee1ccc1d287190f96021407b86ab02d20c9a4c1c64711fd25a645586b50db6241a4b0c6db1205017661c805c929b029415287db825a136235ec9fd0d791f162018e6e86d7011c1b545c78c3a13821d7c6b71135025e04b82539136001435b8894812f025c42b825309fa13cc4cc888f000a22544498d6f20820fa434886490aea16c42e38af51139094e41d83af04a513c653a86930dae17ec19483e122090ebe2778005112620ec44a86dd15b22232129c88f0db6227425286dd025e2232061c3e109e1025e36d8005112a1f6c44b889d012e223c3e2889f0ae2070425280c30d2613cc41d8019180a107c1e583e90b1a16542f5816f0c923b540cb8e76818707044cc8005112622543e28d6f20820fa434886490fee3b5204bc7c5113e15c40e087bf09fa0f94277883b172a224c4cc809b1aba10c404b80e70b2622640b78543075e07140e3825304b2030c4a4c63b0ad51f6e36e888d0fb613f4277883b13322a6a3edc7c50db622740e086dd111a15ec0028895111e1f6c44c8d71112616ac279883a8fb71a4432485750fee2dc23e2c7db0db21f144b447db8a461f6a3fbc2410bf51f6e44a86d913251f160028f75194e22823b7c277160501be7fd806e8ccb19944a086e1874204941d446df893e158c41083a28cbf0b641428d4121822d3c20e806918f91976425816311a908be3288556805f00bc24c8c030c1a128c33885650ada08bc29b815704be011c3af41638976058a32ccdbd1d651896441807f109916fe03482a48abb157444144ff82fe4352084c06b0212)))) (q (q (ReplayFast.packedGroup 6 0x2d7c19e886303162e242c983df16a10cf602c890511c2005445f834f05b21f2c12e8fab11fe1c3c3da8a591a2e065c0cf819b067a18ec66d8615199a280c2dd88d111de0fa465781188707016448289070db6240c1c188470b5e218c00a88bf04ba0bb43e583d511de0fdc44a834f14b21c3c53587b51a2e067c0cd80a3067a18ec66d8c390d1d0fde59d82f7229223821eac9070706211c2d78863002a22fc1ea88d1057a23fc3d5889515c63ae4057855518990f56483869309a6016448286db1206005445f82ed0f9612946a3861516be15b42b288e1029e0554297847f0dae15241a6878f0f2e1e443f8848113420f3431183f708310e0e36d890300b2241400a88bf0f960bbc0ab811310c6062c14b9015172601c444a8901069e1c3c53580cd029645bc1d38197012a005c12781ef0b86176447f88d103520f8c55d4113802a22fc0ab87cb1cba2f7c1a6834f103622542b58cdb0d2a044a1bac197062a28421b9c3e91dbe0184368820b12e1007600a88bf04ba29640b781c50396067c0d188ff057a23bc29c83a50df200745ea84a51a8e0dcc31b86050ada05542eb437384b629644f18cdb203e11fc0e281a30c6d0dc623984f886cb09e434a82f707022d4c4f48a0905850cb63068960865720142604257829e0c9c1d1424b87fe012211cc979027e00741cf81ca83fb037c34a82770db601544f48ab7213a30a46d880fb1915073e00a88bf00e2022456d8846839b48d41ea418f9b3e0e0c3688691062e01241c28cfb0dad050636d89030ade037c0e6820b031e00f401c861502822d420e6cceb081226a20c7c56f0d223b7c1058223076e164a0a1c6910c922a446ba83bf1dbd05062b78015117e039c1f088d10b1a351c2e18862826f15cc5e340d193f2081455e409f992e1e12035c6970b61005600a86dd00d6014c5c3406b80d623fc00a818f11de034404f81410dc6170c09b814300a215bc36e86970812287457d8a0d039a073c1da4141802a034404f8137028604f403588ff031e23bc36e824b00b207f401388ab19f61db44be87ad04721a14638831b0812240c4e68b74813f01ac47f8015031e23bc36e86970496157c2058493013e2c6c5ba890281a331a447e806b11fe00540c788ef0dba241c34b81fd10fa095c4318c25196e24042ba81410abe102c249904916da03420a0c06b11fe07f443e88fd04ae218c02c8cb7120215d400a818f11de1b744838661184a1a5c1b8813d026e05044be8cfb0eda1a140dc8239081216dc18d80670bd9095e47e806b11fe005436e89070d62240412b818f11de01ac47f80150dba0164482890703fa21f43588901016222541698561177a0e5c3e58cfb040a20440bc8181157a13d447042578aea1fec2af418f802a134c36e8558824b31d4412401580d623fc02c890503fa21f436e8907024a0054173825710c500560fe887d00d623fc0928699002a23bc36e890704960e5c3e586b1120215d45d4832106da09ec6be876d06621d34431818f02be17e426c80930592169c50688fd057305fc4084125912a1b8c0fe887d00b2241412586dd120e005447787cb1206049415c88fd05a60d8c4978d850ace12741d2832b0c7610ac672432b821a042c14242b9849601ac47f80e716e9049612581fd10fa01ac00a88ef125e0e5c4708a8d18ea0e6460740158dba241c09288950d6a22ac00a832a824b01ac47f81fd0dba241c15c802711561ac4092890084730ed43718238857301ac47f82579afa2ea2125c6dd09961b74483824b184902c634b8575036a1ab41ba8d7901623a44501424b80d623fc5d3852f002a2254092c27b09762c0a00ac06b11fe016448281fd10fa0b4c077840909760b4c34b85751f9213b404982a7032e16ec2db8015027202b41998335040a17dc1ec8abd0846142a077c6970aea0d347a88a150d5901ae02c890503fa21f43e582570daa2384035834d06e60db47a88907112a11bc16982a3035206ac07785410d5503be1a686e30cf901ae19686d511c2095c2cb81fd10fa01ac33d867f0d361a4c371833306622254483890301de187c09286b10d9224041b2859d02be0a8469e824b08de40f2125c7cb05e10496483861f15021f2c2a0853f0b3a06ac355406b85721b544708059120a1b8c481832d04ae0c840fe887d072e1f2c36e89070976187c125867d0b3a31d4119812511fa427c60184330eca0d2451488471aa622541b289911b2a1f7c03541258f9615c458385670aca305c44a8125093a0bc2125c90711c2016448289030b2e1f2c29785410a7e116447e857104962c1c60b84ed112a024c169840688b314bc30f88e100b224144bc89f111a20fa427184ed09ee024c4238bc105d2031c2b18cff0cd50cb63718903065a1b743518906865b11644778397064e095c1908369134e1f2c58b859d04660cb441446d584ae1b8c48186dd120e187c19083970f9616742cd83e90daa23bc5d28d1d09b20cb4167867c8dab0ae425b859702d6095c36e89070dc607f443e81ed09de141433e834d0c8219fc271899d028209ec05946418e9a2af2282c059120a14bc3628aef09d61a6c04990c11129016e0de805a89f3152423b879284bf402c12f440785e20a9a1bcc6210f510bce34d8b7c855b09e414b8293060e06420fec4f912021b8c48186dd120e0ab41798407032e) (q (ReplayFast.packedGroup 6 0x23fc09d842b068e34e40aa91b307521994334859b018215a209dc11311fe005445f801d10fa1afc03287151202438440984e1023e053c3538567022b007443e8015117e0194455852f025604b46a88f4b1129044e3e58059120a005445f801d10fa0b8c07288fd0d7e0194389811510c62404089843f152104560bf8aa703b60a0c087842a8227037c44a86910d7e005445f8059120a007443e80650e2a1c4c48080e511fa0b8c84f87cb0226045446885650a5e3b841a68d39078210ac1e78460822b15d43248691003a21f400a88bf00ca22ac2e680351dba16c41c288ef07d208c47704113803a21f402c8905002a22fc17187cb093a129425188d1078200d469c811f06ae1382072c6bf002a22fc00e887d00ca22ac07285ef0db61c4c38a8903022623fc06f8142822715c40898863022a129446886a50bb22ab44704115802a22fc08a85650ada09540a784e1128234ca08ac67106f219ba089c01d10fa005445f8059120a0b8c3e5870100c60d1c1e084a315aa0de466d406384ba46cc1d486e102aa18ec03140e59202039447f8113022a218c4b0801d10fa005445f806511563cac4af8895032e09ec34a8381059228244f441158db6240c48080e511fe007443e8015117e1f2c30b895f047e0454470813b028218142518986828331d460b89468277065c00e887d002a22fc02c890500ca22ac171816703520a1c44a8bc10602031208ac6171576005445f87cb090e234425283ed0fde15b2089c01d10fa005445f806511561f2c01c86db12062af408b861711c227a411f84c1112a130c6508a81060503964808015117e007443e806511561b6c48180df112a039443185c30ade16342c781890282063c39c40e5803a21f402c8905002a22fc17187cb0e02097452c80e50be2187456a8ec50c75039600a88bf1a8e23440738bd1131a238200ec015117e0164482827f039e04ec35f811510c60bb4196890304ba096c44a80e5064209e4614829302de0c740e280bb032e068c47f8691022648ec00e818d0976077c67583728227096c44a811510c6005445f832d1206097402c890505da073c0728c2902de07140d188ff0276427425785750c9217ea072c13b022a218c12d8895002a22fc196890304ba016448282ed0d7e073c455844b067a1c3c535834f02261eac0cb8093074e211c47f81470d2215d4324806116e216cc1bd80e484b704544318015117e0cb4481825d00b22414176813b0d7e073c12d88fd06ea0cf445543758d2a09dc614836502de0dd40e2432d8db604ea12dc25b108e15ec08a88630276073c08988ab1852427402a425b84ee0fda08ac1cf022a09dc17a8292822b04544708895065a096c260432d8276073c13f8015117e0d341a7835706b225c44558279185205bc0c586a111561afc2f780fb040e1c5440e846f09c1096e02c8905112a04544708015117e0b64152809302761afc0e787cb065a22ac19e88fd0db62ecc1e8890311a2116c342867f04b60c340108b5b01d2051c27b83a322de23bc4108a89129a138222dc11511c204ec35f8895065a22ac19e88fd07a2234422586db120601644828015117e0b6415282a3039e1f2c14b8fd51ea605bc423882f24ae055c04a8edd074623fc19f81a910090cb602c8905022a238400a88bf05b2073c13f87cb064209e46148f530316211c47e815717660e8c1d382171a221c2209dc1cf00b204544708015117e1f2c483856104f230a437282930cc20b2c26184c107960cb4416813b1ea6062c42388fd02ae01f454d8979176615b41d183a70a7e085c2ad413b802a241c41688950996158402c890510c63eac47f8d750276155484e432d822a23842b08015120e22fc0e7827905260b2c26084c3177a09fc3e582f505ee218c423815700fa2a6c2b686c508b6327c4c783a2839f01c40e741fd894a261a0e7c1150986238208ac059120a005445f84b716be0cb404484cd108e0bbc54d852f039e024c08a8acb105e07f42b14115865a2af42b084cb150a081408a432d957a14ac19685611f7a395c8ff432d96be23f436d8903065a24042258603158a30a2196cabd16be12dc02c8905065a22ac13c8c291f7a07f44b78187069a225447f8fab10c50cb62f786db12062af400a88bf0b6e23bc19688470226290c431912d11290cb602c8905002a22fc36d91b716be240c35f8abd041e23f425b87cb144e218c176832d0796134427e88d1079e0e646a38bd50a72003c2be8c1d0c6d0cb636d8903002a22fc55e8a2710c6097402c890505da2d7c47e85830afe05bc1968bef112a29ac1a780a31a2e1c122dbc69300b224145af88fd002a22fc2db88471db613cc76b83cb0b0605bc5f78895142e024c4988a6a8b6f1b6c4818abd002a22fc54d85ab022614bc468886309de061c85582968ac709dc2b0844b0abf1a545be455b88021eda2aac5bd12ad152634a8afe88b3159426b84711289109617181791b82392c64b858308be1f72211c577160d0aa615487190b7e020c0878d3685531c8c1d28c8f046a0aa2203c27716a6156a1eac2f704ee2d4c212438389de322219ec9070db6240c1c186830d0a19fc13b8895067a211c0898863031604dc12dc015117e211c0ab8059120a22541a782d90f9629ac1d3916f0746024c417809904b60cfc31d856b0a5e317219ec6db1206) (ReplayFast.packedGroup 6 0x43ac34d86151d2e267c27647158d3606d45a682bf0d0610245018e9709d90ad62698b7b145622045d686d90596135c26c83e901260afc5a6827b056a2bf43298eb88713134c5bd8bad0db206d48758389145621da1c4cbad0db206d4875819710ea0bbc41c83610712405c61a859c8713001406f86d90d2a2eb443a82ef107200841658d5d01261c4c1618389190a13f443c84c317fe2862389c00501be09ec35d88728e231b6417182ef107202ac1658ea7057e0b8c36c837f15f9148629080148df31b6c36c82e305d220fc055804f0596405c35980150d6a228c358837f118a269437c436186c21b6c44443618d7e341436c8bad0bbe49241b086b3002a15e437ccd5b00920dfc63b438f836a3abc51281491aae0e3a377c69b015e0c0416246e78d6217da372c6b51eda1b22370c0af159101ae2ba806a827704ec4b246d982763fa2344c13b0d111a2e09d868a8b2b04ec2ca46d582763fba369c13b0e2d1a8e09d871080bf04ec02f40d78276035a231c13b08c51a8609d8ab08d3f04ec7b54037827600da34ec13b1bb119f609d8b708a0704ec281431d82760c7218fc13b063d19ae09d886c8ccb04ec3ea46358276232230ec13b0dc9141e09d85068bef04ec48e431b82760c6a2fac13b113d17b609d89208bd704ec46d4509827614222f2c13b11f1142e09d850a8bc704ec47545bb8276221a2dbc13b10a115f609d869c8ac704ec2f545618276245a2aac13b0bc5141609d890e899704ec2f644af8276179224fcdbd0fb911e62ab86d316b90ade09d8e63113e0adc464444192fe081c22041e18ae60eec2c941d383a6078406241398d4e0e142bc86510c2a166c1f483c91ce217dc09c833488c316742cd8a8103561bba0ecc1bd03b1116e2fd815f0bf11106226804887ef18d41bdc4810f4d0de625a885306f60de4450437b86f6248c37188cb10a600cc16c83f712221104444845b00e2076c143886f02de148c55e801d0995116e4298abd0a46313c1de9077099511061fb891104f23b5c29183cb1046270a1fbca9500661b8c46582d911120eb41f08c4e86f704ec429866106f61b940f6891f07a3148c35b8014875b01c4267923e86f704ec81f86e486f32acc1e18b0686eb291c46c4373800a037a1a7d0ab07f636d44ce428f851e2df219ec15513110cb64de88cc859b0eb47e4413b8d3e04ec36c803284b72194424916b11a504ee09d8b8e847f001435d80de84631adc462417b90b605ec4624227917a34a441f41fb906e34a443041f58aca159c252885c83bf06e4501414384823b4419a413b8276050a0ebc9dd1579073e4788af511a5004e1028331066a1a0c7e0895b077e004a0c7c4670bf904ee36c85230275059e10381ba82871b647ba813b92ba0052096c6b3002904563d982cd075245bc1a2850081cb075c45a405990ea2d7c45d40338066249200ec2050229005606f801500b20074372406582de301a00ec0df0996005445f801d10fa019445580e511fa04b41028571157a238464d84c10f5a0f2c2e9858c825b037c265857100b200542ff85fb0772163433986e481cb005402c80df0dca01644828015117e007443e814101ca234409d8bb311c22af4096814301be005445f84ef09fa2e9454d88468287007443e8059120a005445f82e3096e2aa2096c0df0996005445f801d10fa0194455820502de05fc096414185c61b9a09dc66101ca234400a88bf00b2241400e887d05c6037c48381130d621f2c3ee83c1086600c4553875f0f1a218c09d8167108e05040a1835f105a0e6c1d28163151223ba0b3c157027d050e00a88bf00b2241400e887d05c6037c48381130f960f0433088d10282050c2ad8ae10749050e06f89070a7e1b2461c862f130623ba0a0c0df0996241c00a88bf02822254322816311fe2e94318414181be241c00e887d00b2241400a88bf05c60d8c2a28983174904ee43185df0cc2007443e8059120a005445f82e30506387c0b78157108e008409d83a1049e09840fa8b590602225209dc015117e055c423814f01be132c483882d06ba19140b183a511fe347447741139a721b1464b40e581be241c358801d10fa005445f8059120a0b8c3e5897911c21b943308113079e2af409d820f01c904ee06f84cb002a22fc02c801d10fa0194455897911c21b9455e82050b022a9c0b7812d90c6045613682268227005406f80590f96241445f801d10fa241c358897911c21b9433082e30b0615fc0c080e5093e04bc6c285650832211c47783e909e61412072c7dd0c2234e40aa879d06be0d74620804681bf258407288fd003a21f402c8905002a22fc17180650f96427c08986e90c0616040bc813b022a05040a183c109f604b41d28617029e23fc2b580df0cce296444a4143a46a1ba20a0c015192e22fa096c7510f0207ec8de85f4822b005445f801d10fa039447e81130c0604ec2c081790dd2427c0328141022a04b430a87510f0207ec23c85f48283039447e8015117e007443e81130c06377c297813b0b0205e465b86e9213e019445584e1008e1d4c3c1874f03f611e42fa86150c2e354447f81af112a1a446b28dae82771874220412d81ca23f402c8905002a22fc00e887d05c6427c3e5812d022a34e430a8c030781044e07288fd00b2241435f801d10fa005445f82e300ca1f2c38987150226))) (q (ReplayFast.packedGroup 6 0x1b5c6a8834d054a21c23a4c3730d7621cc43b874907d2141c36d8885039221fc44086dd10ea1ef443d807710f228e483c822e80ef130c2e483f30e8e1dfc3bb8077090210ac87047498db622142a98372845f1a4c2778aef045e03423a3c3f30ef21dfc2d490e709011d1651c907901a11d0e1d2873b885629720eec69314723ae455e86d70aae080c0ee473389da26744e3852f10ee29f441c4507880a0dca096c6dd025a16ea235cd4d1dc910f631589b083931b6c0e443ed8b1a164c2ec87ac83931b7443a888511021ef41b981c910ee35c443d833d0c2a28fc37685710bf617e434986d707721104882433d894a336c3378255087a0fb42138537092a1bf42b6833d02ae32847e3443d894a402c66d841f083232843b5856c884f12942b58be70679072636e85bb003a21d444288810f7a0dcc21e8017084e11ac42a825d0a0e21ec5bd81c9039635bc0d08599150e087422c4507887a16ec36e8875110a109c235802310aa005c00e8881152e1a4c0d18871015e0fec622446b802e0dcc39986dd0b76007443a80210bb220e40ab80cb012611ac54d852f09762b2a235c87b16f635bc8b2856a884f10f400b83730b761b7443a801d084e11ac010883902ae032c0498507143221ea283c6dd10ea1a4c54d852f1cdd10f61b986dd10ea1ccc21e846b0bb2141c27b883902ae15b424b8cb48a0f21ec5bd8d6f10560fa443c843709fa125c529883888d71b7443a840f0af60dcc2358b7b0a0e13f454d88388a0f21ec5bd88790a0e130c56984c1192e345405d873998862f6a235c6dd10ea221442a825d06e61ccc3de86bf09ee1ce44008839063e127414d8e5d0f5e172440d887306d6359c062443d8e6610f42358739092e387239cc8550dba21d44428cdb0c2a28fc2b88b6e88d70dcc399887b1ade0fa421a849715a510f62ec8c7f08d610f2399c3cb07ca130443c42d58e8e17d416a866a84b319b422e866e848f38ec1238ae28057096449e4029805600a206ec67f01b91cc615b8768869f13bc1a743658d2a0d9218bcc23062d014e329805285cb1a5c17247198cfe2ed2356c571158d156634b8e9e8a5b1a5c356450d8a1a14b2082c50d0209040e286810288a7143422945278a1a156200ac5270029147628e80148a2f145c00a40fd81fa005207fc0ff0029146e28d80148a33146400a45238a460052292c5250029153e2a78014889f113c00a454b8a960052228c451002911262248014897b12f400a44b98972005238bc5770d2e2ec238ac9b50f7509be16a8832805300a413740dd8d060372000c001102d1c4e27b8b3882d3002c0b445858b0a24a2241c4bf160102e62e680b8869f03241a74121814a04821b2c27b14210c5e3238482811b12dc04642d78ba62552002c00506c9052e16b814a80a7014c18b43038d2236ca004c00906050b9625d82e48dd7209c37542098bb20822006c00d10091c4600587f48e0700343f0440785ee101a14ac5790529154625a85508df313bc59046e58d263082356c5750d591b4e2ec91c089bb0c1c41840df8602037a1c1c4b50705118e5b58664871f1a5c3a143898db6118a0dbc1b70bc90d8681885f685bb421c2f542b59f8a1412134d0850bc507c67ac80328363405c01941498d223a82098ce610bed049e098866a803b2eb436c82cb025a0b8c174883f003a230c0da80df04ca049c46580c51775049e06f88bd036a1ac44628127012602ac74884dd07d2364a093c9f51699037e05784bb0e29035601085cd071d007606a812d05c62eb436d901717761ac446286b3002a259c88e801c81ab04b417180d511720ba441f8bad03821b6446384a501be1a6c05784bb029214bc5f984ed11760fa420f801b0dfa1cec2b6812718ea05620a4c12d05c60354092c8b90732231a06fc2650731035609682e305d220fc5d686d902c622f413280d50bbe176446388c1213e136404980df09fa2d5c49c40df8f86049445d40d5975a1b6409682e305d220fc0b182b501aa065c09682e3175a1b64174883f02c622f401082cb0292014464284fd117606c40f888cb000a20ac06f41b1829204b45d686d909560b8c174883f02c622f401082cb00a2321427e88bb04ca135c1f48195931a10da0a4c0d5175a1b640d88049032e04b417182e9107e058c1328597059605240ca81f111961a54161827b177507c62cb8c130b39065636c834d1d720dfc372901682931be409640d5825a0b8c5d686d905d220fc16582692492035437c804881ab0b2c36c8bad025a0b8c174883f04d200840b18265117a12ac0a484d707d203520a4c12d05c60ba441f82cb175a00840f8814903290ad6049826509b222f2134c021029207cc0b18265117a3a046ab8a8b159104b65d686d9059621d41778839025a21ec5bd83890e220ad443b80210e06405c13490eb06c2221426c82dd0d6a024c36988731c9a0afa134c5cd071e09a44ba4703825a1b6434a887b07122dec16584d901261c4c16244058d6e220a15ac12d10f60e2415a412d880a2eb436c8197059621d41778839015e12ec38a90eb0bd22eb436c81b1015e12ec34d84ed0aae419c0969016880b0b2c36c8bad10ea0bbc41c80af09761a6c37782bf04f61c5c202870318a62bf2202c6d9080a0efc75c90170d62330c441471785961b645d6887505de20e405784bb0e2a) (q (ReplayFast.packedGroup 6 0x2e5c4d588fa8e9314bc52088fb0a62148a0e1c53103851d0e359852285cf09fc17381268e772f3449147338d6600ca395c2f7190d1c862bb840909760f2237ac1b51af10b4616885b68dcf158435289910cd5196e1b986b70bed194e2fb86e70066186e35b837283330aec0cc458f8ade170c7c88934827b1a441b9852b0a5212dc029813707c241e422987ad066a2b34081813d0dad10462b785bd12661632187c5d3061e03f42b9858d08da0b5a187c5d3061e1482197c32f0cf636fc2c7859301fe14742ec83b71ede0122197c32f0d061044199432f8d0e164c19783b90a4118262b98aa48c0f15cc91245d78d6a03922e3c56f0b862c422a7c0150809152e54a850185260a448a8839288af1a542b98df6884f12ec59c44118a364762202c525007d0e4e3be8f950a990e2e027854d0dd50bd659f894b22a20a4c14b82f521390e1e25c869707250c5e2e28316858b153c2a5804884b71b9c01941d18d6200ca094c3a3023b05540a7850081c70bdc13b84c309b201c40498f87058a038c0e881ba80b3016408e806704ee0dcc36e840b048a1014298838704b60b2c17a8d5d0f720e2c301860f0c1a109c2d38913109a04a454481c2871735bc6ae85311216242442486070c0a0fc4531438784ee0bdc12dc69506e635740498c4b058509164078372823b1b6c033811d070e0cb412d8245167e112a181c0750019096e1968695070e1b5c36e852f048e102c4dc85a70acd047636d805900ce155c269869506e61b7419684570c2a196c23784910bae0c0c25a8ccb15de13b40498375081609dc08e84cd052e05bc62f859b04b6169c2c184110ad90c0e1608303081626dc1c5840f0bba169c2e38e010c36246c42786090ada130c03e855a8c37180c48980770b35177635b890a87170b041ba897918c60e2a2ebc6d115c5115e2ab832d08ad047617a8277202a0a4c08e8187157a023a2e3c13105de180c42745a79316180c281c157109d115e6a8844a884f180c4268e5d10d1102e4638a6f11890cb625d8695226104b61ff84ec80b304b4625805885773ae432986950292102c15d8e6e860717dc2f686030a090166033812d00b20c0c13b8695096e480a181c6db04ee06642cb83730dba0b0413b829b098601c414982f706060cb4202c8f50c0623c2196c531017a13646b78af514322b4c41f814f08850c0e47b80bd109d0b0652288e880b3019c13b81991d121a5458684b70db61b7402c82f70bba40e47be8e730dae39542978b770a0603b403884c31f4d01660338b0d00b20eec5e840598dba1b6c34a80590dae14bc16088b915362102160c399109e2a6c463405980ce1a54586856f04ee06641b984b706061b7436d8e890b4e0b0416482cb012607840b780590bda179410ccaf50bd501663dc805909860cb403e821911b2233c29881f48433086442d85ab10d5086673b8b9122d608ac10c88c704ca2052196cd5d1089016602c884310be0cb44744303877616320ccc6950292334436b8d0903320122096c067021b15d4548869504ee0f143434067825a165c36e88750b761ef41b9801d084e21dc181887f080a17142e6888510aa171c033887b1ade0fa435b888300c2065c6b58cf502e635bc0868bd315aa336c2158c39181104366b78d5d093a128c1fa87790b521004034806d02aa04340884067825a109c43b84050dba16ec00e85cd08063b1c43888010aee115c25d80668b8f04b42138877080a1b742dd801d0b9a14bc5bd84031d8e21c440084f70aee13ac22bc093015a0a9c7398c1e880b0dcc202812d084e21dc34883730aea192476e85b1072a21ea221c47107ea1de43bf87830e56029c03685110d6e115c221430386e604b421388770b820c0c2024507894a2f4c283442786e6109c20245079376186c52f44a18c0e18140aa87ef0802171a213c5bb081e1b7400e8875025a165c3de83730d7e17bc36d8885094a109c29785370a662dec770834d094236f4283887912f23e3c2b681550c25141e09685751e721b6c36e84b513ce2d0a250ca5d14be095431b44278db60e6444241c987ea020c390877e83271294502842717a6053c3a1412d8a0e1b6c44281c910fe1b7443a812d11021ef41b986bb10e6064c19e89791ae2129430a862110f221ec34984a101262bfc3a788710a5e1bd42138bd30e75128636d8885039221fc36e887506e622040c98d7110f61a4c4bc8879096e1ef419e86230c421294207873307d2128420f85d70a5e2b2c2798b428baf1294502842717a6053c52e860f0bad064e3aa80930e9218540c9474986e61aec43988810f7a16742cd81970e9214c43f988710ecb1a54386419390ee0dcc35d88730a0e1b6c442812d11021ef43108623032614bc29b8b7b0a62354424a87450e9221c443c859f054206a426185bf0b11064e43b83730d7621cc36d8885039221fc36e8875025a22043de819302ee07340918129140d07364a08771039a15fc331856482ef188c2618ad30b92325c62186630c7625040bb85a88327141c36d88851102188c31086dd10ea0dcc43d874510f2130c2e48a9b03251d5643b83730d7621cc28386db110a072443f86dd10ea17bc44086bf1aba21ec3a4859b16f21854310874510f2130c3a784c107a61724297894108ee1cbc3c181090d791d3e1b9812d1aba21ec34986bb10e6) (ReplayFast.packedGroup 6 0xbbc5dd42c191960bb443742b5856a0ade518829e856b0a7c31a85b705d619ac8968abc853f0adc76d825585aa24c431a42358c4226c20cfc5c71579021646287d10cc2127a005c08504aa0164005825512160d341a88233046e3d542ce866f04f6244c5ee819911ea14c426c80930b06337c791400b8ca6016417186951216130416083a721a236747aa827b096e1a1c2bb800a810b194c48584c10582183430787d108aa1d8c20e871d04aa0e5c44d836106ae45bc1d081571b3a021411a806706963b6c387819f10d102162df8084846b0b8c307860d0fa2076c1428869068e10042a9810705460a7c020825522de151411a87e70cde36744898375092e13f42e68b26853f251414ec53709c1041e1ab810685130b8c69c865e8017160c37484c10582244c0b787d10c1e18341b986dd08160a241f4800b067a16741ba84fd053a127414f852f0a622bc447a429f832e1b7420589130fa2183c14f88f50fe613642258efd01261d9214fc5510452251214ec4fd032e0fa43e883730cde336c1278869004207ac180889b043a23d43498aef0a5e159210ec5310fe5002e10e800b001d0a2636e840b04d3003c2cd425f86e609a412f824484d3234c1ba857e84bf097c48986e91211097e3dc833d0c2e320a0f8c1871db60094349863f078629d414689ce83d328e429484b103d212bc37c41e989de1a4c0f88187069e1be41fd8ab503d20a420f8c03907f602340108ab482c30f6c91841598ade17042018e028277160447140b988a225ca026c6d90dc60132052c5fb088217e2035c15b02b1013636c86dd03e21acc36c868900d6005401f826b0d7e097c052813b00420134165877101721a7c0b082678af21d6c10340b9804217344a1857502ba254402480b9153d097e36c806b0d12029409d86d30dba1e1401f416194024362035c6d90dba01ac0f8413b8eaa07c402685ed02c217ac34486b3002a149401f825f0276186470885c70a09097e36c804d0d660054292803f0aea05742eb8207840a3f047a8851d066905863aa81f1009a17ac2f686b501ca081c134804d0d121b6435885f7073214d400a8525007e05844bc82b4840f1b640b5877083e715bc57541b7840e19442fd4195950216742cd81ab07c505861358205222905762ba864b0ef101ae3598524809b01ac02682d300ce03b63a1888880d70134169876b02c209a434480671112029407681950c2a30cc61a85750bf20574323806b07720fa42c68c2c832b07cc02682d300ce222413480ed02ba1acc29280150db21a24165825f007e0ad436c804d05a61a2405282cb04d606dc0ca425f8a4a00fc135910f0b8e456c92241f38ed603b40ae86d905961a24052804d05a60ecc0a38161036e341c16e41b78042191c0f98a4d110103b63b5826902ba134c0b0804d05a6019c44481b7186a013416981b711021a24033888903821b641cb80ed13ee1b242a0859d0b3606ac24a804713421d7c1f98209894a097c6a241b78d12170c2e682b5032b25e416e40ed809a0b4c344806711120a742ce88810b9a03b416e415d809a0b4c03388890ed621ec5bd8b17032a0a7c36440a5809a32ac16885ba80bf0294051805e82b302b427b8a7a809b013463286d8809b013416e839902ba1b641cb88710bea0ba402682dd036e19843aa81f10d6204ec35984a50af632ac3df8689133207b413480150a4a15b40ac803f0216131c88d41598a8227dc35884a50ada056435487370c4e24fc805861308be13020dbc04d05ba1b641cc86c5051105762fa804d05ba1dac0b0875503e20ad465586d90d6204ec1cc899903da25e413440ed8d8a0e62067c88b0d761ad44cb40918a2a10aa026c5f50ed20584655875503e21a2401080ed0c8e13dc44c861f019e01341e5859b07d22d8c21a404d8ed21d542fa8cab0d1203b432381610db202440ad815d113207c430f804d04120ad2067c7690eaa17d4655868901da191c0b086d90122056c0ae889903e2187c02682b509ee134c01083ff04ce10d424284eb019e313c0db42678ed21d542fa8cab0d1203b432381610db202440ad815d113207c430f804d056a0f2c104c20903da3bf42bf42098db217d4655809102ba1d540f880ed0d12191c44c876902c2056c30f804d056a134c0dbc74f04d1013665584f70d12008436c82cb0bb20824663804d07d201241338c5b03e503b64cc8b57012317d43b481610eaa07c436c8397086e226430f8091036e266426c86b513da347416786c881231e3c2fa8cab0d12008416584f701da02442fa87690eaa07c465586d903da1dc221bc5f519561a24323843707d2178221bc5f519561a2432385cd0ed20084165843709fa28cc0288df0886f1d542fa8cab0d12191c0f881b70b9a008416582690e922c5c21b8093079629c45ad478f8eaa264c00a478583e21dfe35980148ef3113c2fc47718d6204ea3b5c6e30db11da636c866118c91d5636e86d88e9f32ac0db84f70d12008420787bf10e20b2c84f87550e9e15b423984a30986020440c80310cc61dfc1f9859a8e9f32ac165874e8eab159c3a7c14715bd0656655868902c209a450982dd0042135c1f487490c3e30e43138807125e22642e681948e93125c56983731b0a07c227dc5ef097e103c35889111112187479f8aaf09f605bc10a8f2710a622843a492350b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x9944fd85310a6e073c46788f5028212942b68155041223cc19e8941080208863068a728413008c36d8ceb12de19242ba8ee1159e13941948273141502462a1809105fd080e0aa8a1883d3296c08c404f809e0a2a066c6b52031013e06680230e86013c277837901760236295808c809f008c3a189110c3a19844658889019a013c29141b182ae429c218855b0ad5013e1a588fb006635bc3eb840f02822864027815508e2156c91a845d0afd033614581e90046148c3a1888903620de41e8891f019a1a6c57f41df8a5e14dc27683e90b362de41fb40cd923e00cc46e88cb02ae016430e89110fae22840a081df123215148538567017614dc270840100f603320efc6390d2e15d41c48d7503bd07d6119868c83d30a2c30e8523157a0f0c3a188dd11f635c44f98918830f02e407f863c81ab0c0406a41658ade3f0a0a2c3b9077a17fa097c401020d037635d88a281171aa441a81e7201502261b9853111660e644524059893614cc2b54025844e2232011c0250046022427e84b7151d008e011805904ee157c04540c9896228d432785fc8167213c4fd8a9a8117008c02c852305c602ca02cc023096e2af4291802500b20e840c3867f069e0f6c0a284d1012e1aec41e8d29115101660118abd0a460094038857900b201bc0458693069e29d2045c6bb0e6101be13c80fb0d4e2b3a02cc023099a133c0388523004a01bc30e814507f6016400b86750871016635988cb13fe214a011c02501160dcc5af8023011213f40648e2702de12dc26883cb0b061772011c08b16be1b6c1b9802504fe008c06e827700b20a5c0b78abd0a5212dc37882dd0b0221246e288c081bb008c21b40b7825e0dca011c08b16be1b6c0128abd0a5212dc26784cd004605940f480b680471b6c13b912d0de2008c2bb80dc82cb0dcc34885771c5a09e40b0812f88a6122c2469180816f022c129807106e6089c35b884d1aee23d2045c0250116022427e80c91c4e2d7c0b78523096e02dc2684105869a2cfc49340b787961acc78e408b804a022c25b80b709de2a3a045c0b701161a6c13b84b505621a1a06ec4af18fd022e01280b70c3a112c2678523011614a401f84ef096a09e454289e10d42177c1fd86f90956114c02483c912fa19ec57740b78a4602ce35980519196214c1a58a9a809f0d2c2b2402580de148c55e8b5f00a204bc36d8025011228c451382d50996013c341867f04f23864179404f80de04bc36d8051157a009416a8089144e28c425b852312de0bcc55e8025025e0144044852b0a4603ec08191fe804b04bc0288da303ea01bc5af812f0db61ee42958165004a014455e84b70a4610540c38683020a02dc06e85550166013c08f81bf0406487c18e8dd1053205bc1118c5f0bf618546ac8a510aa606f41d2833d13221d641044203849e08842ff85fb077218542c884d10126025c1529171040622e453588a48407080c6a288c6840729ac2d588b281671a0c05986a71fba3aaa06ec6830c9210242fd820301b902de28480b709a2164449d41f596be04bc36d802500a212dc26685791f5207d43498a75051e18fc14683e9077e10242fc85550c2a273c574859b085d04be55e80510a56148c0978089058e1acc15542c784f208148ff86eb020504be02882c7059e0b8c02882c7059e187455e852300de10540c38927056a013c08f83050d661ee446e88cb10a6228448c88b7153604bc2a285330dbe1382182c63908120372167cabd096e142426883bd077205147e091851c710b1e02884b70af20b1c8358051058e1334038852300de0ecc06686b31f6a159a163c4b70a460d2c0a2827716061f6435988dd1ae224620a2c5230a4e2af4295861d056a059416780b7058e04140a242b58af218f42fc85fb089a080c0244051878601440448abd0a56148c15a844a85e737446d38af51ab10ad68ff83851f7901465af83c30db609fc02882b504ee016414b816f0b020bae42488c111a616ac48642b580a210da0f8c8b9118a231c20582ea80a301bc5af83c30db612dc55e827f00e2133415a805104ee0164896819905e607c445c88c705d707f446141f183e22e2c42084a5109d07c654d8adb0a5e07be0498aca80a30f0c15a8693099a36e45af86db004a14a455e852303de18fc1f480510aaa07c46e88d5919062aec252884b025e230a15acb5f07861b6c55e852304fe07d402c912d0d6e0bca0fac6db004a148c0f782eb03ea14c4182826483df1b6c5af84b70a562af4291827924822a1415a86a10aaa06fc0f782210efa2cfc1c2c38502050f0e29186b302690ac6225869b099a09dc25b852b0a462a1414883c315de13a476482b10206252a21bc41508950146390845300a2122c3ca441587422af21d9c697091103363dc85350a6e14cc58988cb10a6228448c8157025e031c0668095082a0bc6178859e830f061c14b43a184f230a40c3c1870da90d2e298853511f50bce46b88c52416246a175c44511650b8e13b82f285bb28c4896802304ee28e40cc84b1095e2a720e8c65b0c3a17dc36d81d085ab3b5c27983b9076e2e8c37242d386e60b4635d80e4859f2af413c8f1f0d422a1436a42b79472490483c85571d9a444a15ac27924590a7e7ec84ca80df0a7c13b82b700de0dcc34a8b7d0d6e04c2037c2cf056a0adc0378ab7053d0b3e15a82b71436) (q (ReplayFast.packedGroup 6 0x22a42988d5d040635c4048403980162eec0058023009e022434991ed007103462528221046a0792044c00b004601ec027806706e6118c36d8bed0d760dcc25f88a91116022445785311aba103c129407b8016013c1b9807b01931aec456407b809e00e4011801d001601ec5dd80c9096a004a064c06706e6032435d864906e622a46b784b707d225bc030873d032e2752064c6db06e622cc47b8a231ade21ac1f481b500c101ee01c80230016013c34891ec8073002c22540138d22052415d86d708123a8c276400b896e013c005869300f613bc51c80c920f22af401c801280f7013c0058151028a013c36d800b02a2053403d85ed0bd618d4011806706e616dc08885f50a0a1584110909f02ae12943328cfd00b210040688107035636ba0a6c6db033219244bf838f0ab2132c0d9814d232d054603d865b009d053627983250caa0582068ccfd0ad6100414e407b809e002c03d84ef01921d143679146819314a451c86930db60dcc55e8453056e0f6c1fd83d880f701ec02786db019226dc00583731182234c484890d067a306c0a282ea80f7013c36d8023019226dc005806706e601ec45c88c7118607c42528235213e0514110883f022222340de8cfd0802138429b814d140901ee06480230016013c36d806706e601ec0a280d1024905162798693157a14ac1028013028a0a5483c40d1936e203c84f8221094a2f0c19e82350c46079203dc04f00160dcc03d80d1022309ec3498b7c80f7013c36d8023003a03244db800b00ce0dcc0d885ef02a22364447884111aa427c0ab90a7037a048429b8533022a0d1c03d850f022105464db869306e61afc0a881df0b5620ea0efc4a5213e077c11a81bd0442079608e856c83bf16ac4254151913a140c42789150a8a01648538e4b0ace14dc0a881de8363013c1b980d1824a008c0278067003a1b6c1b980c9136e050412f800b0d260f3c40780d10a5e14dc2998bc3067a185430b86d7069a34e431190d68193013c36d800b0192234c48682eb09e61bb455c40c9809e002c0cc8023003a1b6c1b980c9111a08c43248409071e1564265819703660a9c0498e70833309ec0cc40c98016013c36d80c90c9225fc204838f0ab2132c0d98557241e1b92064c023009e019c23186db00160dcc06484f315720c942978229028206c409088d883630e64407416183661562064c3730192049635b88d681930dcc231880f0442034406483ae81a31ff4301850681931294349852f01921b5c30a8a5f0b4e15b2064c693069a41e426f90c08017013c011800b0192013413d83810c82196a064c04f024a002c2f2865b0a0a1a2c06485490be903261b98d6f0046019c36d83e9151a16dc27e8bf9155219ac55e852b0a5205bc01082050192282c21d843503ca133c677400b824a013c36d802300ce0dcc00e8161001622f447888f7213e394406888f30362152444941b18f921514090c5670aca154c251811c81a30ff4113400b8046013c00e816106e6357404986b713b2002c09088c11212242c068889704f61a541c082c918760b0c0dd83011371034626b85430fe61fb42ce834d0c2a0342090c04f0016008c00e89d90362019c092816106e6357404984d7081e12fc146812104f61a541c082c918760b0c0cb81bb03820c041398543213e16740e6883f013600bc0e141cd839a0c9c0a78a0684e7230c4258203213e055c04d802f15121ecc2e78007075217542c14121851a013c0058023003a27640d8837302c2135c03381251aba0c84139828f102222340bc81bd02410a3e011801d009e0dcc2a189d90d6e3574207832100ce1afc25f8203213e094c04b8aa902f20bfc306842b08aa1e0428a806d0d7909ce26b83e91aba024c80884fd17f22aa455e827310cd0a36027800b004600744ec83730d6e06c4033812502c23574049840f097e23144898253075e09ec34a838105920b0c0cb859d0c2a07346a8809b1542213418081ba8017013c1b986b70362008c00e816109ae0fa403381251aba024c36d8691044e242c46281410406002c44d827b0702337c161831f10d213f45fc400b92160dcc52d900f09fa2fe443485cd004233146f883cb08de15fc005860d21ad06c6011801d009e0dcc0b084d707d2019c0928d5d0126103c36d87d3121a231c35b81411236089c48a85430362213c27e8bf915522af4435827382de28642b282050042051c24b8a0b01d6079421d422799d61a441a186490aea018451d81b882c3049402786db06e614bc4fd85310a6e14cc35b88f502c223cc11381bd112609ec6a880fb0d4d089e207849513420fcc2cd86150af207a2104c42b0c1a003c69c8155068e352468641619dc205842269078824b013c1b981250bd617946b8856106e61adc2fb85750c9207a65678abc806f019c165804d05be00dc0624125809e1b6c10481250412013c36d81e911a60e6448641e98412008c00e804f0db627641b986b700ce07a4467839911ed07a60a086db06e612fc6b78d5d04060fa404981e90732235c11388d504a6223c13d869507020b2461d82c3032e06ec2ce8301039a026c420425394b6028c0e681d8844f0dcc1a18061111e065c6948a5b014636bc3f28357073625220f4c8d912363c345f383eb068610043ee889d020e03dc0f442098046007402786db13b20dcc35b80670a5e) (ReplayFast.packedGroup 6 0x9fc04b801306fa0b140ee81311316028632c87090745027e0d98059000218743308b490d62244c31887d1192e23d48b689a71766049444181410fba435c050809e824b000430e8661036601640428b4908961ac4489863122da23d45d98093192e09ec35a81250d9216741a6819705ea0bdc15f412584fe244c361812505da04c431481df8a4a101a092c9a70fa2196486b870904ad02165a486b1192e1f444858361209a226c4898bb30d9219641b1862f1f5610cc0ef405997023c2c0d9812500b21ad404284b90d62108c45840858366325c30e866113921ac447a844b22da135c0498bb307d2021444189790282235c3ee85c5154e21a40da85b519bd02160d986b1176600048b68093089609ec64b861d1d0e0254434834d06fa0dfc1768085009228b42c088d702de3924157829080b3016430e86610d6a325c35887d106c2413444d88b10d920e1c30a88831766050468089790fba065c46b8aa71cea21a202cc5970c3a198402c41ef84f219dc29285b90525016635888f506c2413444d84d70d9211f402c409584f602520d9c6b317023c2c00081b303de00745a4853b0d821ac43e888830226244a0f7cf0b0a7e15040d980010a5e29e425c8b490d8207bc362869b04fe1ac43e889130b360fa427681dd0d6a024c098884d13162ecc0638659074601f438441ef8c3a19841598f0b0d621f441b0889b122619644c88545176607a602381df823a1d7c07641dd8d3638ec05781970bd213b20d9cf0b14f212e4297861d000206c400e81250d6a06cc358904d11360a944bc809311ae0c5c35141b3884606cc06f8c230d9906ce351809320490516533814483630e1c22541ad8c163aca0c2d09f0d6a05a6408817909e9059655381ac8227166c29f8bb312f2044c7258401190105862fd85f90f5a0ee4603415388c61ef20a8cc9718e60f020a6c32706d608dc0fa41458f460f0209ec4b90ae62c1a092c0011691038603880e08223100c6c640ed874e37ec1d140d188e211cc26b40c38aea1a642e681b51d5e2022059c4e1074a10042158a648133217c82e8cf4812f00041a6904d002709e40094095967e3a2417a909d1f1102260b4828280f70b64387407383ce18da036c5471a3501664a681e700470dec319401395c60bd2007c4bd02c9002e2c0899b06e9000600783730016000401180130cb615c41f283ed0bf61a9c36586a501ce19440dd86d10c2a01642fa808905a1016607386e68027008c000800f0db6004c03d80588027002c32d800f80161d0c019400b8002008c005800f00da0f9407380130ae21a941f6885b0bf6185436586a70ca21b440dd8073111a02245dd407381ce2644461406d801e00040058073012a01b44624095801e01cc461800b117210f41b98d71117a12dc3e186db118e129430b895f15763514636900b07d208ac1cc856d0a5e14dc57984e109e610040a9883e80e7002c00780010026192401c823f1145004e00788c50c36002a007c0230016019c35f801d0002003c00983e501ce1b6c0398571180e1a941f6816f0bf61854353811f135a292c45788b310b209745438cdb038a12740d081a306d629fa009c00f0046002c033801d000201cc04a8013012e08fc2b889ad06e622bc452833d0c2a1bb4278409786e61aec67b88ae8027002c11f801280f715c432485fb0d2238642e187ad026d004e011800b001e01cc04a88a500f612dc454896f002609f204ac00b0db6003c5f6837280f72bd41b940738896003e011800b003a0004007807b00721a9c03986db01ce15c435283e5180e05bc03383ed00721b2c35386d1036e06ec0448615138217bc1b9857b13ae2af406183bf041e27641438347045e01c464484fd012e02cc0fd8cdb150e128c309408984f60ce4164407b8002002c36d800f090e039c0118373003a15ec55e820f01122f0c04a88f5166a01ec83d40958a62080c8db85430aca203c25186b70fa221a486b86130c462a1a044c067075a0e0a03dc27b08ad003e000800b001e00e4324806c80e71a1407d40398ae207a2007c4b700160dcc09280230016019c01c8abd041e1b6c0398373001e1a4c03d8089137e0cf41cc86150c2e14bc6a886d71136320c1a684f303de3d2a03dc3730f9e245448984a5073216ac2a9856d0a5e14dc42584a109e62fc452e8acb11320e740498f4a801f01ec3e488f311ee23d4302800f0679022636d824480f723cc47b81fd11e901ce1b985311ae2485201cc00b0046000425b803880db1b6c02cc04f0ac6489a027cabd07c2446a01cc16507c207cc09e400b80161d0c465400b8516000430e81f90a4600e430e86610016008c00e8001009e12d43a187d711ba24641bc815700b20f4448f8571160e22842a2806300da0d6404c8f4a80db011c3d2819480c701cc04a80c6809f2d9c359880d11b900e601180ec8017000430e85bd0c0d0006027800100160b4a000c00b009e0dcc00080c8800f16a428a8063030900060058bbb009e0dcc35d8023009e0dcc033800b003a01ec01c844b0bde1b6c4db86bf097e22bc459909f0122229404488a900da14c41018543039a000c0bc90e7180631642c0800703ca00043f18c490cd2084a044c4ef03ba0fec32886e480db12fc45480890a6235741018d710a8601b417f842b0c1a1e0422a86bc81230cf431180d08113))) (q (ReplayFast.packedGroup 6 0x323c26140a7801e18740c38001014e031e36480ad8c2a02e2053c52f0a76237c25c809f88a2148204ac00f0c3a021c131861d001e021c49380010cc201b4810827f0d6a222c45687c1115e0b647d5880b03562ecc32c80950d92325c317811d0359025629f854103d1021e0c3877d002a149484d406d8c3a003c009c6390171003e12d800f16c21adc007c44b00da004c09e832100da021c00088e7118a247c3e8861d002623d4007853b1226025444184d707e20fbc46b8631236e02b427088690ea61c040ff8f730d5502562928a9b0e562132036c44b010e1874330891f209a226c1b0802311ea004c0368913021e3eac434406d8d2e043c20840238a7601b436484d71872079c1858022810f004c04a86b1010e04f404f80c71ec1027e0098095014e021e22586b1010e025407c891911f6232c3eb861d0026027c00e888918ea269c0928a2b11ba02b44378ee7236e138438091e3080102b62e880ad1d92067458784ab0cf209b42a74125934e31d43eb852f0a7a02b44378ee709c2125437e870108021aac2608a2f079a30aa07cc013001e112a063c61d0026174c06386830b1a0f7c00a82d6818f12e4009869b23b1029e25c907e812b021c009861d0d62232c04a80a71112031c22584d31232228416c85450fae03e4087886f08523eac4c883590c56125435587271536000e00180a8821f12e418782c50a2e3e5400a85250d060b5a07cc919114214bc056886f08522644095847f09f1031e48c88a105b223ec2be844b018e28ac46e85d1097a2d1c8ec40c79232228429780ad10de068c21484d50b3d02b625e830e814f112c009809f84f20054292803f031a179c04bc3cb2119025630e8013131a2b72043c0011f3901f634b895880c71e2c2534059802a149426084c3007e083c181404b858a02b4276401384b6016448f86b7002501160aa810f027e0ea41d18787045a0e92009c00100b223b4488891f11961f5c30e86610026325c025801d1112011448c8a670f4610cc200875f00c6112c04a886f145e214c03e88a104f6058c37788dd032e28b42f8868c80fb21bc33091ad04c22964270862b087a166c54088dd07d2177c27b80210012131c21c406391da1f5c64b81450e46299c3d1866111f6136451589a711ba156c2b5814f02ae047404a871510a618b443788a1014e00842ce85df0602358465c404580b2012c444801d0002232c0098c970c3a011447689110fae0504330809510de0ec4450806310a6191c6aa406382ae018c55186ff14a9011602c804b1112007400088cb0026187447689111766325c3eb88fb02820f043bb84d70b2e198404a886f0762228438d807d02f2266c2c083f5008a116203ec8fb0fae050408c404b8026000402c88ed1222247c46587d70c3a198407c844b0d722ecc73e804b1232025c47d808702ae214c03e80c710de228487f8ee7132218ac08e4097922224645d9827f192e1f5c4d3809710a601f443790ff1dce0f0438482570749025e48c89a712222ecc64b87d7151a053404b404b800201644768911123e004c07c8bb30896232c64b87d70c3a0e1c47d84d9009622847fa80a30e3601f404f886f15121c1409282a11bf103e600088ed1222232c30e82cb05820bbc16c885311420ec42038919018e23ec12184d707960c641f485df004212b2063c4b903ba091c1624087864223b44888a6704fe325c3eb856b026202840d6855b0a262282009c00100b223b4488891f11961f5c30e8661025e2464533844b0d72004c00e8d0518ea1e8c0a28433012a1d7c437897911ba28bc429808711f6058c45091ad04c229641d2862b1a65021e63a81450e5a1e8c533841d0a7a021c07c862d16f2167426a81a71a7a1622009c8cb0c3a000400982c105de01f4429401391da244473e86b91232299c29787d70cc2004c429807d10de43fc773808711f612e40ee88a10e822e12043c53d134e120408e878d027d004e13f88ed1222246453387d702ae452c00981310e12100447d846b0be6315203ec279061a3d4c14880870a4a4372009c32104fe12e426988ed1222299c29787d702ae052c34d801301420dfc1be807d009213240638319012604b20a5c9111232055c0988a670fae22848d6814b035a10040e08fab01822e120a5c15700fa15b40a58370835b1c242198ebc814309fc1908013069a0282098c60b1c2504be02c8911123e000447688cb0fae1874330844b025e0ec4160886f21fe02540258888812b2ecc63a81db02fe00c420e807f05061e3437e823880971a644768911012a39f41bf837d11ba190c2e28577009504be000805911da2444225861d025e12e41c38d0512f22374517831710a504be02c88cb1142000447689111766112c3eb88fb0e3614e404f8b7b18ea05041e08401074a041c6d781a509e9027e02c88cb11420b6400088ed12222ecc48f87d70c3a198473e809f10de04bc0aa8d13027e0d5c254412fa1fe04bc092c2d9054a0a8c0d680a303360caa04fc8dd0b8a070404f885300420c3490d81ee813f055c04e89d2812f055c4d18c5480b31acc02c408592f242da02ccf5f1e1600040d980591692325c30e8661010a1ac43e8809f1766025c44189790282235c3ee8aa704e228bc0b1884c812f00040d9805916921874330808508961ac44898bb3013e12e43e88c970d6a) (q (ReplayFast.packedGroup 6 0x130c03882930596009434984791c1a1b5c024834d07fe12ec6f44025808e018c001800f0db60dcc46384c300e2154c6148979117222340128265117a014405d8567125e230c08581bd0d51018e001800f00c61a4c28f4063808e000c00786db06e625e413c827f1766272426185c900e230a4149816f00da018c44e8999112622642a98c971886495c3f14063898627245d989790b0201bc03188f70aa6183c03b826880c714c46948d6f15a6080c4d38c43043a020c2ce871f0cc6018a037c979122a23cc2a9860f0a6235bc604815080db000c13c80fb0d4e1b6c1b986910aea014446783950d390146001827901f61a442ba803500de0642023c003001e09e407d80011176224402380010006003c36d88e906e6154c45d82d90f8e09e407d86a704fe1a4c23c86d7069a00f447281bd0cb204841378537074a1cfc028860d085607943348d1680a304ec07b8182808f1b6c44882d911d21f1c1b988df0a6224bc1cc8d6f1aba3e9c1f480a3008623940e681d880871a44675803501e500f613c8e1a801f003c225802384ee000c0008381000a0bd2007c0030db6003a009c6db0005003e00183730bba000c1b98001101e112c35b8279118a239c44d83610b922ecc26180710aa630a40b7839324ae045c5a8803d03223d4c426898b229645bc86b400380061ccc011861d001e000400988ed09820f2c02385710085011e47688890982130c63a88cb0fae17bc330891117661ec42c081410fb900b613d845b0665008e00187330046000c007861d0002004c46588ed005a0b041778a0f10a624444bc88dd0042177c0b18045905623ea016c0030002004c476802304ee187400784c1079600b42b8858d15ba174448c88dd1ae2111c47d402d8006004c15580010026000c47688cb12222ecc26180710fae008c13b829305ee0144429815722960282011c02d001e008c2b8861d0002004c47684c10796010e4ab85d30ce60582016c61d001e008c5078255000617bc33080010026232c47688a110de13042e483cb180e2b744ab816f123217440d188dd038e0714209841704a2168406385648047000c30e800f000200b435d8022805b01342f786610d661f5c46588ed12222224261808100f2084426086ff068a0f4c04a402380061ccc0018cf90006003c00082790046004c46588ed1536130c429807118523d4c84e83371256045c0c7850c804718740078279000617bc330800100261f5c46588ed12222284299853705b21304261897907a601c46148293008a05bc2c087dd0cb238040828157213a0c3442940138d66000e30e800f0006004c0878571017211448c286731419004e009869f0c3a003c0018013005a008c023802680470074493800f0bde187433088b71116228c6808023032e22a402188af1f562164023c5d31615010e31c807c805b15c45858b7f08920ee4914806c8007003c30e8003006600b408785d6805b000c01985d700271494007861d030e12f4009802d13be15e479c402d810e0cd2009c187013d000e007861d0006043c4a9861d001e000c0878001002623b448888b7005a007407c8888805b004c00088ed001e244430e8003021e22dc0928919008e010c1a98351005a325c09581290aca11d42cd402d821e22dc1a88353122224642f78661002a149401f820f018e166c23d80c1074a04a43cd8787005a05543088a2d027d031e23f83f6808f004c00182c105de077c429404384ee23b40218a9b10a60bdc8a440439222246432c810f116e03b413f87d70bde1984056868d0b3611ec00a8525007e010c09481a1034e031a021c11f0569004e30e800f0006043c14d85ef0cc2000402383551ec60d743e088a7025a00744398013115e31d408986c3176605042ce84010fba109402141138a761b1c089412d821e0d544538355021e04b4457835f06ba04c4361859b0257325c8578129802a14943cc813c808f18740078003021e17bc330812b0252007435a88ad10e61f040234129825e04ac30e800f000604a417682ef0d6a043c42c81df107904a608786b5025104f61d289b517660f02094c27f115a1f0432c8bb3026218c43648c970c5e1c24094413184ee406425c869b12d504be30e800f0006043c0098fe2825b18e42ba876f0a3217e2095c61d001e000c08780012041049631c85750c8a17e401385190edd043e0c3852504f60cdc043c20500db005401f4003801e17bc30e86610002000c3eb88cb11da244445082d900da24640438927116e19643ae87ab035203b406380f986760842063cbb3018d03b60aa833f0745031e38880958fba1602043c2d90fae17bc1908087111231d4725870b176610ca001c001012a01b4001892720422eec00e81530d6a222c4568873115e0a8c32c81a909e9000e0008095003a054c19080031176230443a80a79c9605a2001c06d0002025400e8153001e17bc30e866100061b0c362904306ba0d6c5e78891112e31d472591e30b3a10043ee8dc100871d2c0b24003801e18740368095003a054c2f78661014e000c021889710e2011e5d9865918ea1f7440c4043801e18742f78661004625dc1528545018e14fc2a08477008e1ca43af80ed02ae03e2001c153121222644408bb300460a8c1528c751a8210043ee87250e961e845538a2f021e1b241b18043000606ba087c54101f3) (ReplayFast.packedGroup 6 0x167a03dc345050605d42d4403180be31d45d9803100df130c26088190f622a4c3fc4031976631d40a084c30b9200c460b84c109ea1ec43cf85810c22154c3f187ff11320d5c0d2880a80bf22ec44888e311ca23a4011809100be15140aa82031a720d1c2b683a90aa60d6433384950b3626841f9405f8a8a008c2a981210a6e004c1d2863b041215b43388585073a0e7c2df8284808f0e741cf8288806b00740a9806706e600d463a86bb182e130402388c10dfe2042023c3730982019c63a86490b2e054c36d85c9008e225c486855300ca23c435f85ef0b2e01cc650805f0f660454083839b011101962a984c10a6235bc57a91e307cd011e2e484c1182e130c51786bb18ea15d42cb8153176625e410886ff02820f04200803100121e243cf8065008e2274899888f098a191c42b4047808e1602032c777176601942a9858107ea011c2f0406593f623dc04280d10ac9011e2f786110bf6154c0fb83a5034a05b201ac5750c921a4400e86db02a60dcc45d889111c623a435d88a7008e237c4bf803500be0d347708557071e102414f405f8c92202c0cb8558808f1b6c47485750c921a441b985311ade0fa403085b1032e026440585cd06ae23341f58192806b00d408881970131010e02180050006019c1b9803d139231d435b86db118a226c4858913182e246c2e480231766154c3f14043800a0074001806706e6010c01e86bb0d6e1b6c3e8890b123625e426188d70c4a020403f84c10c8e08441e984c510d1010e2cb8005003a000c03383730002014435b87d1118a242c47a89790986130460b853101020f4c37f84d705060d14569841d01a2347a011c181068a29da007c3cb00c90016007800305a6008c00180050d2609e458c807a80470014001800f00460cb432d402380060dcc00782d1000601ec36d800f0bda141400085e3000a1a4c13c80fb0d4e11e436b834d004625e42f5804309ee109a021c66b0c6a39742db4023800601ec13c80fb000a1a4c23c86db001e17b431a807d0b6e16ac63d85ea802714cc14e40058002003c2f18003008609dc0118047002601ec61d81bb0009004e00980030086003c2f28373004618d42f682190ade1a2c2e0820d01a600ec1ea8a9b0b6d011e4c28bf68047000c1b9800f0086008c1684043801e000c1b9804305a2003c00185f50bca18d43458a8d0b6e09e400985af0bda0954335825d00f62e4c023816f19e21582021c00f00060dcc2fa86350d161414041866b0db617b402185610cca06f402f860f0241017e2b081bd0bca2a1c31084d900be05cc2c04043801e000c03d837305a2000c007806f0bd609e407d83fd0085020e00785e500060dcc2fa868b151a16dc168807d801e00042f18279130a3d4a03dc00f03a101be007800306e6179456984a50db617b2012c8e510be176c4c8400f8006003c012869504ee01bc2b889d7065a043403d8d31000b0014585807d0b162e4a03ec2770d2a275c1e289ca800b00141b2407b8316078203bc8c311e61724031406f801e0094225827700061a540008381000a01542a583230a9a383418a8aa080db099445e84d90ace048c03140698b923944031c4c30a6235bc6ae8ad3017a32742214053914622a445985c90a6235bc6ae8ad315ea02f422140258006003c1b980250db615c4023805300c60c4426083cb180e05bc0c58dd10d760954451888b115e33cc42c406380060dcc029800f004a011c36d857b00c62c2c26184c10796272c603843f031609542b18da7081e357456985311432048c0348d150a22042c1eb86bb01ea1cd43ba40638006003c012857104f206dc07d86a70479014e0008003001e009402386db0ae20dcc3e388bb112223a447282d900a60c4458588a71fe601ec885818b0bb2301c92788cd079610642cc833c80a70004001800f004a011c47286db1176224416c88e90f8e0dcc46f8d6f1aba14c42a1821d168a40043b980db114e217c13c825d14d22e4a023c5710c922a4405a85fb04820efc03040258896014c023803d001e0094001869309820f2c3908467016d011e225804700a700f4007800306e609e436d892d098601c4614816f03162f0c35b891b113621a40d181c504ba2312023c03d001e112c001898519d630a42a68047167d014635b88e6808f014c83c403d8002239c30d8002804b09e415e400f804a000c007832d007a000c1b9800f004a008c34a8c3b008e1aec26188a90a62286405e814701c620f2023c10d000500f6000800306e60094011894e804b000c1b9802501920094001800f04fe0dcc000803d01ba000c1b980470d76222a023c00306e61b6c2e484c313922ecc4bc85ef0d7e011c269869300c62fb42a9806d037a01dc27084770b36014435d872f0f0618541a681090dae14bc35e406d8d7622ba031c00312f215d432483730d76229476e81110b9a1fda023c5c91392011c5f686bb115214c46ae80a302ee0762023c4c312f22fb42a9804715f222a2023cd291ade357410180a3039100f64a78372804b000c00786db04fe0dcc000827901f61a9c01287cd11822434471889705b2130c2e48553008e134c3498479007a1b5c484834d0b7e01443a385ab05520652028c2d90b7e0bc2023c4c11182130c0e788f1081e14c4694820323c61ce2012c00f000609e407d86a7008e25e4031888d1172)))) (q (q (ReplayFast.packedGroup 6 0x7fc020894114bd007600385710b1a00140018373000217641f68a1f0eb6119c83c8d9f0a19006e0e8801380061b6c0028003000e0dcc0008013117613041e5801b111a1adc4628571180e163401180dc80370004002800300ce00741b98013117613041e588c70aa61dec60b801f1186001c35b88c5180e05bc141803500360372016c5a90061006e1b986b7118a15c40db832118ea28bc3e1801b117a00c434984bb0aae1d8438983491172087c10b8a5c80371fb41b4846080270004002800300ce001c2bd83730026130c51785c900f213041e5801b053600dc2f78571180e16340b78a4b005a00f402880231152272c41e80af08ce143408b811b0b2244142fd87ad0dc23662011c27b0702008a01ec003000a019c0038373002613041e58037180e05bc525857100360a6c00f807716da22ba016c02d04f622ca01bc00300361a5414d800500ce00741b980130982130c03c85c9145e2764003857b101e154c01b86b700a2189447a844b015e09ec1c082c90682065c434859f152e104c3a3403780060dcc00f8bc2803700140018067003a0dcc00984c10796130c03c85c9145e31d44ec801f000e15ec35f801b0bde15c4603816f14960a0c1a28037007a010c028888b112612ec09c80a48087154c1a284c300f217242a2863b0d562b4c2b68a810736180201ec5530982130c03c8a2f1132019403980311942100201bc003000a019c00e800706e6004c26083cb003e276400d8c0702de0a0c1a285ef098601e42e486bf113a24542a2803715021a3c24c8008806f031c8f185670aca11d408e401b8982130c03c85c9145e31d4407855317861adc44d854509c20e9403d81510c76435c298856d1942117c078860080270014000800300ce00741b98013007a006c141816f129e001c2b880030d2a09ec0f086868037000c002806706e6000419d88a704f627a407d81170205004e003800100060dcc0028067003e00744ec889111ca1adc47388e900260a0c0b78c07141a36842ce833d20e2176446640138002000c1b9800500ce007c00e89d911ca15144748347068a154c090852f0a6214dc46f863b0026125434984bb0ada1bf40ab839f0736210c12c86711f560a8c389845f0036166420d88cc805b000c00380051166246c1c08571180e1634011c1d301b1007e00186db0b2e000c003857b06e6008c0168ec7003e231c03288bc803f00b400f80031d8e0a6c1b980230b2e01a2016c00306e6008c01684c10796003411840358a6e16b42b340318e4a13840548cc8805b000c1b9800500ce007401180070d7e13041e5800d075e31d435b802c801b001c2b7800500061924006402d898217244e485971236154c03983cb19421f9c5e888d6804700040018035003f001c2b780050006192454883b9001b07cc0b0400780061b6c0038003000a019c31a802305c216dc165800106e6141400f85ed001a1a5432986bb01ca09ec1c082c301561a9c2bc802c8047000c0008373000a019c00386350a0a007c2f6800d0bc631d460b84c10dfe194c141833b01ca09ec4f4805501f6057c3538972801b15842fa804d0bc631d40de86650d6e084440c909f182e130419d842b001a1bfc3a881a903fe05b200fc00306e6001c31a80050b2e007c01b82d0803f000c0038001000a019c36d85e30bda141431a866518ea2ecc5178979182e13042db85eb0dfe007c06a866b04ba1c1c247401f8a0a1bfc2fa8023001a1a4432986490aea17ec0fb816d032e066c2d985cd0cd5001e002801d0006019c00f89c918ea001c4608bb300dd001e0018005003a010c00f803100ce011c36d8373145e212460b85c9098624244e486950536243435d88ad04f60e0402888f1015e0d0416488651e82065c38081c502e20a0400340518aa613042988d5d1456478c3f590e70e05011e00f8005003a010c018800300ce0dcc5d98c7513920a6c51785c912f2305c26086ff14961adc0a082110b021f742a984c50fc6219c32e8076803f000c36d80010086239445d8005003a00c414d800300ce0dcc35f88e9003e055469c83470ace154c8d985370d760daa00fc00100060014033801d0062010c45d88e911c60dcc3e388e5213e024402388df00a2253c0298401003e047c35382f880a7300c30a82f8803f0e0413d88bb0d2a1bec4a0859d032e03141648093015e210c18f81570196070400f404791c6239434a83730a6235740e680930b3a065c386894e808700c414d800306e6165c0218047118217240318ec711e1011e0218001000600c400286db0b2e0a6c0338373008e014c3bd897911720e4403640538c9217bc033837318ea2ecc4e4859705361afc02f909f0782115439687810d76130c2e4855302121af42978d511dc20aec029405f8b2e0a6c1b985c900c63b1c47b4047808e23144638e4302f603543bd404786e6165c14d8047145e130c2e484c10f62018c557800b11ea0e4442640478b2e0a6c1b990130b92066403188f68087000401888e30002001400e88bb000609341b98035008601841f48d6f11be0aec0a48ee08087065c0da8098806b01441b94031800a000c00080310085004e31d8401002625042b480470cdd00c636d85ef003a019c1b98153006a017c63a80311182225c48689090b92154c2a28c1709c201ec40f86ab02423e3c0d485310e8e) (q (ReplayFast.packedGroup 6 0x2479e8743001222744278bd711d2000c0078885003621ac3598051002622cc5108914801f01fc00f90d480131d0c004800f0d66112c000803104f20eac19991511f7a153a009c4b900c1003e00080090e86004c00186b300a2153c5859229031a40740dc83dd0a16158c172801c80131d0c004804114f21d0c009800900c60094033800f10e1019e8998a2f109a39044254025804a2242020c6b10082239a031c6b309721d0c009800300c31a5c20481590a160b32004c0130e86009c00080030d662e542a7803f10b2222c0048059a0763f8a01fc571040e113c8e54009804e00247c68873107a2a8c03f801f82de131c6034009802a0022009c0030002004c0c58ee9026e370a00dc0011dd2062c02786ad011d004e009801b003e29e4030401f8036004c00184871a06067c001401b803e004e3598003007e004c3a180610a5e016435986570006112c25c8001003617642a7852504d6406c78281bf065e0eac922401b8972142c00d867b0b260ee41db8fb70a410186030800080b3004c000874300b214d4030cf470082075202cc00300ab170c637803f8312153a009c003007e004c0c480468027000c02a8571180e28342ec850b077240f42fc849309221acc27584b900250156000848702d500fe0f985c708da1dfc01f4005804e0ae2001c0051e7a001400186b500aa22ca029c0010162014c0b540058d6a000c00080051e4e2aac038827700b2427402f86b30a4630ba02fc00106da0cc202cd12d008f1acc2a7400580b23c2c35a8059000a34141738046800b0164000800300be112c02c80050006000485086b1122645b44f68093032e3b0202fcd7d1e89016602c8fe700aa000a02cc6b500b1015e057806100d6015c125405980b2000c002805500020bf41cb87c110e6017c1738f5b1021017e45387c10536017c23488af07d2187c4bc89ed114a1fa43b38061203222a4364832704660d9a030c4f7097624da02fc0df018622a450988a480b3000c67180558d6600da002c743000a2124871887e806f00041b6876d04f61d3402a4005806e01640028027008d016601b80030d66112c00082fb06da1db459780fd221e101202ac0fd0809014e277808c801709ec000836d0c81000e001800b1fcd008e0008f2104ea15e40b58edb213a132c70283bf0bfd000e000800300460c24008800b19c61ad445388a5133638a45414023801601344da802300020e5c35a8873014e229a011cce30017002c0118f3c8017008c78580230006000400580530022334c81f816f155e235c4cd88e680a70c840268047936a00041cb86b11a0a3c8c408400b8046000c00080470022334c81f816f00160752023c023009a0c8400089b50d66148c0ea8397014e3412007c04710a90026000857502ba1494103803e8007000c22580031fca000c067800f0006002400e86b510b21acc021903b22f1010e25c85750d2e1a1c38c84510812132c390842d059900265ca8001072e009c45687c110e62afc408400380123fb40018009001e1ac4426803d0d660e1c5a588f4807b3e0c849400380120c840078b9500020e5c00187d3121a246c43588851e0e05fc4b14003801e002400188971136411c4384003801e0024000874300063c2c68286b110d213fc42640098e86002435980508013003c3a18053001e1d0c021803d001e1d0c29d800916f63c5c46f886109fe211201ec00f0e861acc028803d00a7243444e886b11d2221427f884e80a3000413c80150a4a00fc102874d0efa0eac58f403d8e86003c5ca87b9064200041cb8043007a0024028805310910146546886110f613fc4784043912e2244438883b10ae01fc0ed4009801e1d0c18d86b3172a1ee40008321072e00f400480510086014e41c82b9106d0146484861f2131010e02184ff008f30d44c88880808728bc42a4009897200045ca857501de002434b80430cfa193474882c501fe027a021c1b90476491c0a1403d8f7200041cb88e310f241744084029800209e44a5874d22a20ab2007c00f00863d1a007c0431fca010c00e800f0086011c3a18535007a14fc2a090210d6a26dc456888b107a22bc30f81bd0b3a00a48a580b2808f010c7f28043003a010c3a1800f0d66408435a88ad111620f4218803d22f2187c5408058807b02e401e864d0589010e0008043060e1d0c0118030808700dc7a380371e7a1d0c0268037000207540a986b11a0a00041cb8185121501060a9804d0d62226c426888306c628a455184310436205201ec4b90d2e1f14667809e806f008c3a191aa80471acc006400f8e8600040078023060e3d1c018c2790a01008e007844b00021d0c007855d0906075200fc6b3001a00760668c14803712e427184e7077e004e6678520801f1d0c359800d0d6a4324456400d80020054292803f040a099a004c4b908120b32003c0010a52119433f834e800b4204093400391c6239c43c81d51df5000600186db0026000c1b9800100360b440038571000609ec4f480fb0d4e116a000c013000618d400280670bea006c00480e506760002004c01b002617d400480018006000400985e30c6a001c00280670982003c53b4009800e000c0028067002618d400d8345064217bc00085e30bea31d42f686650af6130426183cb050200342b0801d0bd60f3420084330c2600243ab81a902da) (ReplayFast.packedGroup 6 0x247c694816b000e23ea007c00500020c1c005c2151b76008c22540099142214c69488fb000212dc294852b0812137426682cc800b002c00480031ec209ec02f87ad000a003c47680970981003e005800900063d8413d805f0f5a04dc002400b80060014004800b1112163c291800f0062006c225400f91da24640e089230fae00041cb88dd0036129448f873b0cde257c115801e8017000c0008889000a002400588dd0bb2121c4768a2f10a6008402b80448017000c0008889000a00242c789191ae223ec005885321420aaa005c923094a24640e087d700020e5c5178cfd11da013c48f873b12be402c3378c6d14910026002800312462284004891f001e21bc795891915ca000c0028009002e002c0078923123e21bc450804d1112148c476800101761f5c1cb88dd094a0f1c4f183990ada16b400e83cb079a165441a816f1979007620c84c908f60204354400f8016005c0018009123e2284002888912461f5c00083970382003c476801d12321cec8d6801f004a237200fc4a51a8a31b48058c750fbd007600580550009005e001888910a6002c29190f0801f148c005c003026a00260028003000215c40058f61006e002447684c10796301c50f87ad08ce1d6c2868f511b3d00260018923001621bc0028f61006e0024450800103da00e400e861501ce264448c400b801202ec002857100062224450804d00020e5c02788ed0016009401b80031246237458585c30a9e00541cc911b0a5e0ee449d83bb22a61482005c9230fae31d426184c100f2154c01a83cb03e6163448c85d911ba129457a856d005a439c3544009800a15c400188a111120004429800f11da013c7b0831b157a08143ad8f5103ae04dc597822507690016001892312220024001891111121f5c0008397000a21bc01382e70571001600189231222005c4768001000a002c17e80bb11121f5c1cb897911ba015c06188fb1232269c84f8bb318ea305c412853d0fc5005e00189231222002429180030002002c0f688fb000a35bc6ae83e90126005c7b0827b1cd2017c760869902cd005e000801f02d613f449c81471431002e001888910a6002c47682e9002e2442005c003124624440048003000a2444491800b1ec2148c444885305d21f5c00081c100a600bc47d809b1ade35741f48093003e246472589a70385007e74c873d0dea0ddc74840058006248c48880050013247c30180d6800b000c4888889009a1f5c000839700120014437400980062444004803d11da007c05d85ef12462224450804d0fae00041cb8313001a22dc605897911ba008401f88fb0e36016c5d989190b9a250c02080470c1e10ac0ae883519fe0124544807102b60e945ad80931991011e02e80730cd901060e0824f16b237b410787de807f008445b8c0b0626248c48887d709ee191c48c80d71c9606f4306840119fe01c459680e9028e024c8608567081a15b201ec523003f000c444801f10de01340bf80270fae00041cb8810803f000c444804d0fae00041cb801f11da31d4261807909821bfc35d8810803f00041898003124607b447d834b1aba024c00e84fd00422d5c075401d869612ca004c00310a62444444804d001223b400bc0d700fe33fa004c5230006214c4888889009a22846948a2f11f623b425a800910de005c2778bea802f0004265871702d50026001892312221f5c0e0802f01ae0aac000839706421fe40b78abd040a3c12001c0030012005c00e801f1e8e00ee00083090a4a321a00fc00106123d1c13c8cd3190e0e4c1c5803b020500760048001002e0c240018b5f0d6600dc2a79229031a0f2c14c80710992408200bc0030d66005c79e80371fc9005e00b86b30012000c000801d006200f4013801f007e2b947f1401f8a5e007c80c403f8c3e0bf4364834d0b3a065c76182bf163a22a201ec0030d66007400480250001007e25c8c92803b005c35980090006007c013801d007e112a00fc0170d66000c00d844b00020db43b6827b1afa017c32b854f0a4a145c28d818920360cba00bc01f1e7a01043a18017003e1acc00480030a9e083c358804d02a6226c44188e7008e14ec47a84b90b9600f2023c5650ace0d8c2d686f30c7501060008397002e1d0c00f8681001202ec2a0853f0d620134441886911ce2f7462b856d0de61aa200bc6b3001200040018025003e3d1c026874302a600040048313003e1acc00181d50a9e171c0c4826b1e0a28040f580170d62220c60b8f831136235c5ee8913073219bc20f8a810a822d641f1401f8d66000c01b8fe500061acc01b87430012007c0138f8d10b2222c01f8059131a2f4201fc0370ae205844528b0b1426158c454864d0b4a168c74884b9009500de000803f0a9d007e0008313003e0096369854e803f00340008b0b0b8644f4252801f0a9e0624135901d1bc9007e00b81e3071a108200ec03100490026004800300020074793818d008d00760048003003a1acc00f8f47006300043b6827b00be03fc2a7851d0a36080402483f90c11007e359801f003a0024001844b004b00043b6827b00be1eb465185950a36161c7e18562803f0074004844b00020bec1b6876d04f6017c597896d221e082a00ec7430012000c35980370036009c5948f8c803700dc2c785710a9e005488d8189077207842fc903d1fc2124c08085208013))) (q (ReplayFast.packedGroup 4 0x15b429785370216003c05d808a801f2374429850b0032295c271400b800600244768007000200144c28ee88013001c5af8004800f00040028003124624440038aab00e23cdc0008f2702de28c4557891f0af22af48968223044a1d6c09940078006248c450800710de002c00489191e562644056891e8013002c001800911da2444450800710de0b6c49180050002003c0088853002a247c5578a6721fe06c4488817311da1f5c47d871b2296046200ac00300020014007801110a6002c00488ed12222284003886f05b6248c3eb804311f62a3404e897b1766452c26d8cc90d5e05f492b400f800600247dd400b8006002447689111142001c43782db124600143eb800112f2130c5d988dd0aa60044429914b00ea1c14557800b1232035c0de86f70c1e14dc40a400b923e22844298d2911f60aac00080291ea20dbc0dc852c8013148c00188a1000e21bc49180050002002448c8f2b123e0924155400980060004002800910a60c2400540098b2e000c450800504fe248c69488fb0d2e002427d834f16fa247a004c0031142001c69488fb09961c5a003c003000a001c29188ed0002005429284dd00e2132404780110631001e0028001060e000c00388ed098601c414982790555001e00188a1122200144918001001e214c00480d70c06) (q (ReplayFast.packedGroup 3 0x40018005001223b400389851555001e0018923001621bc00380051142003c00889191e56247c01b8b0b0a9e158c1ee92288023003c0018009000e0014008803b08960004184854f245206341e580e105310046003856f001e000c005886f11420b6c004892311da00143eb8853002623ec38d8a8d229614e400888dd0b8208342a74011894a0064602802b079626040e5400f8006002c43788a105b6002449188ed000e001400084c309820f2c007891903463cac48f8571180e16340b78563038e004405f8852801f0004476886f0986154c45082db0af61f5c1cb859700ca23ec25d869702b223742528f8f0732) (ReplayFast.packedGroup 1 0x10dc6000c00080050dba096a002c00300021b7401986b3001a175a001c0010dba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2158521 : (runProg 6 (evenMask 217) (s2158521,get4 s2158521 0) p2158521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h48 h52 h58 h59 h61 h81 h97 h110 h122 h126 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u118 := (R u128 (R u126 (R u110 Z3198 110) 126) 128)
  have u94 := (R u128 (R u126 (R u110 Z3200 110) 126) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2158521 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3983,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1032,Z1778,(R Z2752 u125 125)⟩,⟨⟨Z440,Z4057,Z440,Z440⟩,Z1286,(R u71 Z1988 71),(R u121 Z2942 121)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4135,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1409,Z2269,Z3372⟩,⟨Z863,Z1573,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨Z187,Z4002,Z187,Z187⟩,(R u70 Z1086 70),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2812⟩,⟨⟨Z487,Z4076,Z487,Z487⟩,Z1339,Z2023,(R u128 Z3083 128)⟩,⟨⟨(R u7 Z688 7),Z4162,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R Z2328 u125 125),Z3420⟩,⟨Z905,(R (R Z1609 u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4020,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1148 71),(R (R Z1874 u5 5) u33 33),Z2837⟩,⟨⟨Z530,Z4095,Z530,Z530⟩,Z1370,(R (R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58) u170 170),(R u61 Z3225 61)⟩,⟨(R u71 Z730 71),Z1486,(R u48 Z2392 48),Z3489⟩,⟨Z951,(R u97 (R u65 Z1681 65) 97),Z2676,Z3911⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4038,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1186,(R (R Z1926 u46 46) u166 166),Z2859⟩,⟨⟨Z569,Z4114,Z569,Z569⟩,Z1387,Z2214,(R u128 (R u126 Z3303 126) 128)⟩,⟨(R Z789 u112 112),Z1547,(R Z2433 u112 112),Z3599⟩,⟨Z992,(R u97 Z1727 97),Z2693,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3987,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1051 u69 69) u81 81),(R u97 Z1786 97),Z2759⟩,⟨⟨Z463,Z4062,Z463,Z463⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1997 71),(R u121 Z3026 121)⟩,⟨⟨(R u6 Z638 6),Z4147,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1413,(R Z2274 u112 112),Z3378⟩,⟨Z884,Z1579,Z2571,Z3690⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4006,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1110,Z1835,Z2817⟩,⟨⟨Z496,Z4080,Z496,Z496⟩,(R (R Z1347 u59 59) u155 155),Z2038,(R u128 Z3096 128)⟩,⟨(R u7 Z703 7),Z1465,(R u126 (R u110 Z2372 110) 126),Z3427⟩,⟨Z913,(R (R Z1613 u64 64) u160 160),Z2628,Z3854⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4025,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1155 71),Z1886,Z2843⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4099,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1374,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u48 Z743 48),(R Z1505 u62 62),Z2408,Z3498⟩,⟨(R (R Z976 u52 52) u148 148),(R u97 Z1687 97),Z2681,Z3919⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4043,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1196,(R u70 Z1944 70),Z2875⟩,⟨⟨Z577,Z4119,Z577,Z577⟩,Z1391,Z2220,Z3318⟩,⟨(R u1 Z798 1),Z1558,(R (R (R u48 (R Z2459 u46 46) 48) u64 64) u176 176),Z3610⟩,⟨Z997,Z1746,Z2697,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3992,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1060 6),Z1800,(R Z2777 u62 62)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4066,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R (R Z1317 u94 94) u122 122),(R u71 Z2003 71),(R u121 Z3036 121)⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z4152,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,Z1417,(R (R (R Z2298 u41 41) u46 46) u173 173),Z3385⟩,⟨(R (R Z894 u66 66) u81 81),Z1584,(R Z2591 u122 122),Z3753⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4010,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1122 7),Z1845,Z2824⟩,⟨⟨Z519,Z4085,Z519,Z519⟩,Z1354,(R Z2061 u112 112),(R u61 (R u57 Z3116 57) 61)⟩,⟨(R u71 Z714 71),(R (R Z1476 u94 94) u125 125),(R u48 Z2383 48),Z3445⟩,⟨Z929,(R u128 Z1631 128),Z2641,Z3868⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4029,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1168,(R u97 Z1895 97),Z2847⟩,⟨⟨Z555,Z4104,Z555,Z555⟩,Z1378,(R Z2167 u122 122),(R u128 Z3246 128)⟩,⟨Z751,Z1536,Z2422,Z3517⟩,⟨Z980,Z1707,Z2685,Z3929⟩⟩,⟨⟨⟨Z421,Z4048,Z421,Z421⟩,Z1212,(R u7 Z1965 7),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z581,Z4125,Z581,Z581⟩,Z1395,Z2252,Z3322⟩,⟨Z847,Z1563,(R u121 Z2519 121),Z3633⟩,⟨Z1001,Z1763,(R u61 Z2702 61),Z3967⟩⟩⟩,⟨⟨⟨⟨Z161,Z3996,Z161,Z161⟩,(R u6 Z1073 6),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2808⟩,⟨⟨Z480,Z4071,Z480,Z480⟩,(R (R Z1321 u94 94) u122 122),(R u48 Z2013 48),(R u121 Z3040 121)⟩,⟨⟨(R u70 Z670 70),Z4157,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1423,(R u110 Z2307 110),Z3412⟩,⟨Z899,Z1589,Z2613,Z3810⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4016,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),Z1849,Z2833⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4090,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1362,(R u121 Z2102 121),(R u61 (R u57 Z3123 57) 61)⟩,⟨(R u71 Z723 71),(R Z1480 u125 125),(R u48 Z2387 48),Z3470⟩,⟨(R (R Z945 u67 67) u81 81),(R u97 (R u65 Z1673 65) 97),Z2645,Z3903⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4034,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1176,(R u6 Z1912 6),Z2854⟩,⟨⟨Z562,Z4109,Z562,Z562⟩,Z1382,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u128 (R u126 Z3291 126) 128)⟩,⟨Z760,Z1540,(R Z2429 u112 112),Z3545⟩,⟨Z986,(R u97 Z1720 97),Z2689,Z3940⟩⟩,⟨⟨⟨Z431,Z4052,Z431,Z431⟩,(R u121 Z1249 121),(R u7 Z1973 7),(R Z2908 u118 118)⟩,⟨⟨(R Z604 u5 5),Z4129,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1405,Z2259,Z3351⟩,⟨Z854,Z1567,(R u121 (R u97 Z2531 97) 121),Z3644⟩,⟨Z1005,(R u97 Z1773 97),(R (R Z2747 u118 118) u125 125),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3984,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1034,Z1780,Z2754⟩,⟨⟨Z442,Z4058,Z442,Z442⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u71 Z1991 71),(R u121 Z2943 121)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4136,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1410,(R Z2270 u112 112),Z3373⟩,⟨Z866,Z1575,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4003,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u70 Z1089 70),Z1828,Z2813⟩,⟨⟨Z490,Z4077,Z490,Z490⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u48 Z2025 48),(R u128 Z3085 128)⟩,⟨⟨(R u7 Z691 7),Z4164,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u61 Z1432 61),(R u126 (R u110 Z2361 110) 126),Z3422⟩,⟨Z907,(R (R Z1610 u64 64) u160 160),Z2625,Z3823⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4021,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1150 71),(R (R Z1875 u5 5) u33 33),Z2838⟩,⟨⟨Z532,Z4096,Z532,Z532⟩,Z1371,(R (R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58) u170 170),(R u61 Z3226 61)⟩,⟨(R u71 Z732 71),Z1487,Z2393,Z3491⟩,⟨Z952,(R u97 (R u65 Z1682 65) 97),Z2677,Z3913⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4039,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1190,(R u70 Z1935 70),Z2862⟩,⟨⟨Z574,Z4116,Z574,Z574⟩,Z1388,Z2217,(R u128 (R u126 Z3305 126) 128)⟩,⟨(R Z790 u112 112),Z1552,(R u48 Z2444 48),Z3602⟩,⟨Z993,Z1731,Z2694,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3988,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1053 u69 69) u81 81),Z1789,Z2760⟩,⟨⟨Z466,Z4063,Z466,Z466⟩,Z1297,(R u71 Z1999 71),(R u121 Z3027 121)⟩,⟨⟨(R u6 Z644 6),Z4148,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1414,(R Z2275 u112 112),Z3380⟩,⟨Z886,Z1581,Z2583,Z3692⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4007,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),Z1837,Z2818⟩,⟨⟨Z506,Z4081,Z506,Z506⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),Z2043,(R u128 Z3097 128)⟩,⟨(R u7 Z704 7),Z1466,(R u126 (R u110 Z2374 110) 126),Z3430⟩,⟨Z916,(R u128 Z1620 128),Z2630,Z3865⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4026,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1156 71),(R u97 Z1889 97),Z2844⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4101,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1375,(R u110 Z2150 110),(R u128 Z3242 128)⟩,⟨Z745,(R Z1506 u62 62),Z2419,Z3500⟩,⟨(R (R Z977 u52 52) u148 148),Z1693,Z2682,Z3921⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4044,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1200,(R u110 (R u70 Z1946 70) 110),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z578,Z4120,Z578,Z578⟩,Z1392,Z2221,Z3319⟩,⟨(R u1 Z804 1),Z1560,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3611⟩,⟨Z998,Z1751,Z2698,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3993,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1063 6),Z1803,(R Z2778 u62 62)⟩,⟨⟨Z474,Z4067,Z474,Z474⟩,(R (R Z1318 u94 94) u122 122),(R u71 Z2004 71),(R u121 Z3037 121)⟩,⟨⟨(R u70 Z661 70),Z4153,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,(R u110 Z2303 110),Z3386⟩,⟨(R (R Z895 u66 66) u81 81),Z1585,(R (R Z2592 u118 118) u122 122),Z3754⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4013,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),Z1846,Z2829⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4086,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1355,(R Z2063 u112 112),(R u61 (R u57 Z3117 57) 61)⟩,⟨(R u71 Z717 71),(R (R Z1477 u94 94) u125 125),(R u48 Z2384 48),Z3446⟩,⟨Z931,(R u128 Z1633 128),Z2642,Z3870⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4031,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1170,(R Z1902 u69 69),Z2849⟩,⟨⟨Z557,Z4106,Z557,Z557⟩,Z1379,Z2170,(R u128 Z3247 128)⟩,⟨(R u48 Z752 48),Z1537,Z2424,Z3519⟩,⟨Z981,Z1710,Z2686,Z3931⟩⟩,⟨⟨⟨Z424,Z4049,Z424,Z424⟩,Z1213,(R u7 Z1967 7),(R u128 Z2890 128)⟩,⟨⟨Z586,Z4126,Z586,Z586⟩,Z1402,Z2253,Z3323⟩,⟨Z849,Z1564,(R u121 (R u97 Z2522 97) 121),Z3635⟩,⟨Z1002,(R Z1768 u33 33),(R u61 Z2715 61),Z3969⟩⟩⟩,⟨⟨⟨⟨Z162,Z3997,Z162,Z162⟩,(R u6 Z1074 6),(R (R Z1821 u44 44) u164 164),Z2809⟩,⟨⟨Z481,Z4072,Z481,Z481⟩,Z1322,(R u48 Z2016 48),(R u121 Z3041 121)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4158,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1425,(R u110 Z2309 110),Z3413⟩,⟨Z900,Z1590,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3811⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4017,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1142 71),Z1850,Z2834⟩,⟨⟨Z527,Z4091,Z527,Z527⟩,Z1365,(R u121 (R u97 Z2104 97) 121),(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u71 Z726 71),Z1482,(R u48 Z2388 48),Z3471⟩,⟨(R (R Z947 u67 67) u81 81),(R u97 (R u65 Z1675 65) 97),Z2646,Z3905⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4035,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1178,(R u6 Z1918 6),Z2855⟩,⟨⟨Z563,Z4110,Z563,Z563⟩,Z1384,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u128 (R u126 Z3292 126) 128)⟩,⟨Z771,Z1541,(R Z2430 u112 112),Z3546⟩,⟨Z987,(R u97 Z1721 97),Z2690,Z3943⟩⟩,⟨⟨⟨Z433,Z4053,Z433,Z433⟩,(R u121 Z1255 121),(R u7 Z1976 7),(R u121 Z2936 121)⟩,⟨⟨Z609,Z4131,Z609,Z609⟩,Z1406,Z2263,Z3352⟩,⟨Z856,Z1569,Z2541,Z3645⟩,⟨(R Z1025 u5 5),(R u97 Z1774 97),(R (R Z2748 u118 118) u125 125),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3985,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1039,(R u97 Z1783 97),Z2756⟩,⟨⟨Z443,Z4059,Z443,Z443⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u71 Z1993 71),(R u121 Z2944 121)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z4137,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1411,(R Z2271 u112 112),Z3375⟩,⟨Z868,Z1576,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4004,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u70 Z1095 70),Z1833,Z2814⟩,⟨⟨Z493,Z4078,Z493,Z493⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u48 Z2028 48),Z3087⟩,⟨⟨(R u7 Z694 7),Z4166,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u61 Z1437 61),(R u126 (R u110 Z2363 110) 126),Z3424⟩,⟨Z909,(R (R Z1611 u64 64) u160 160),Z2626,Z3824⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4022,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1152 71),(R u97 Z1879 97),Z2839⟩,⟨⟨Z538,Z4097,Z538,Z538⟩,Z1372,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u61 Z3227 61)⟩,⟨Z735,Z1492,Z2395,Z3495⟩,⟨(R (R Z973 u52 52) u148 148),(R u97 (R u65 Z1684 65) 97),Z2679,Z3915⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4041,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1191,(R u70 Z1938 70),Z2863⟩,⟨⟨Z575,Z4117,Z575,Z575⟩,Z1389,Z2218,(R u128 (R Z3315 u112 112) 128)⟩,⟨(R Z791 u112 112),Z1553,(R (R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64) u176 176),Z3603⟩,⟨Z995,Z1733,Z2695,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3989,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1056 u69 69) u81 81),(R Z1797 u67 67),Z2765⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4064,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1298,(R u71 Z2000 71),(R u121 Z3028 121)⟩,⟨⟨(R u6 Z647 6),Z4149,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,Z2276,Z3382⟩,⟨Z889,Z1582,(R (R Z2588 u118 118) u122 122),Z3696⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4008,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),Z1839,Z2819⟩,⟨⟨Z507,Z4083,Z507,Z507⟩,Z1350,Z2049,Z3098⟩,⟨(R u7 Z706 7),Z1468,(R (R u110 Z2377 110) u112 112),Z3441⟩,⟨Z919,(R u128 Z1622 128),Z2638,Z3866⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4027,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1158,(R u97 Z1890 97),Z2845⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4102,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1376,(R u110 Z2156 110),(R u128 Z3243 128)⟩,⟨(R u48 Z746 48),Z1534,Z2420,Z3501⟩,⟨Z978,Z1704,Z2683,Z3925⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4045,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1202,(R u110 (R u70 Z1949 70) 110),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z579,Z4122,Z579,Z579⟩,Z1393,Z2222,Z3320⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1561,(R (R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64) u176 176),Z3613⟩,⟨Z999,Z1752,Z2699,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3994,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1069 6),Z1806,Z2806⟩,⟨⟨Z477,Z4068,Z477,Z477⟩,(R Z1319 u122 122),Z2005,(R u121 Z3038 121)⟩,⟨⟨(R u70 Z664 70),Z4154,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,(R u110 Z2304 110),Z3388⟩,⟨(R (R Z896 u66 66) u81 81),Z1586,(R (R Z2593 u118 118) u122 122),Z3756⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4014,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),Z1847,Z2830⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4087,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1359,(R u121 Z2093 121),(R u61 (R u57 Z3118 57) 61)⟩,⟨(R u71 Z720 71),(R (R Z1478 u94 94) u125 125),(R u48 Z2385 48),Z3449⟩,⟨Z933,(R Z1634 u94 94),Z2643,Z3871⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4032,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1172,Z1905,Z2850⟩,⟨⟨Z560,Z4107,Z560,Z560⟩,Z1380,Z2188,Z3257⟩,⟨(R u48 Z755 48),Z1538,Z2425,Z3521⟩,⟨Z984,(R Z1715 u33 33),Z2687,Z3933⟩⟩,⟨⟨⟨Z425,Z4050,Z425,Z425⟩,Z1214,(R u7 Z1968 7),(R u128 Z2902 128)⟩,⟨⟨(R Z601 u5 5),Z4127,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1403,Z2257,Z3327⟩,⟨Z850,Z1565,(R u121 Z2525 121),Z3641⟩,⟨Z1003,(R Z1769 u33 33),(R (R Z2723 u49 49) u181 181),Z3971⟩⟩⟩,⟨⟨⟨⟨Z163,Z3998,Z163,Z163⟩,(R u6 Z1076 6),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2810⟩,⟨⟨Z484,Z4073,Z484,Z484⟩,Z1327,(R u48 Z2019 48),Z3050⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4159,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1426,(R u110 Z2311 110),Z3415⟩,⟨Z902,Z1595,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4018,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),Z1851,Z2835⟩,⟨⟨Z528,Z4092,Z528,Z528⟩,Z1368,(R u121 (R u97 Z2107 97) 121),(R (R u61 Z3129 61) u62 62)⟩,⟨(R u71 Z727 71),Z1483,(R u48 Z2389 48),Z3472⟩,⟨(R (R Z948 u67 67) u81 81),(R u97 (R u65 Z1676 65) 97),Z2674,Z3907⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4036,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1181,(R u6 Z1921 6),Z2856⟩,⟨⟨Z564,Z4112,Z564,Z564⟩,Z1385,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 (R u126 Z3294 126) 128)⟩,⟨Z777,Z1543,(R Z2431 u112 112),Z3547⟩,⟨Z990,(R u97 Z1722 97),Z2691,Z3945⟩⟩,⟨⟨⟨Z434,Z4054,Z434,Z434⟩,(R (R Z1263 u73 73) u81 81),(R u7 Z1977 7),(R u121 Z2937 121)⟩,⟨⟨Z616,Z4133,Z616,Z616⟩,Z1407,Z2264,Z3353⟩,⟨Z858,Z1571,Z2560,Z3649⟩,⟨(R Z1027 u5 5),(R u97 Z1775 97),(R (R Z2750 u118 118) u125 125),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3986,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1045,(R u97 Z1784 97),Z2757⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u71 Z1994 71),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z633,Z4139,Z633,Z633⟩,Z1412,(R Z2272 u112 112),Z3376⟩,⟨Z882,Z1578,Z2570,Z3689⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4005,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z1105 u94 94) u118 118),Z1834,Z2815⟩,⟨⟨Z495,Z4079,Z495,Z495⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2034,(R u128 Z3095 128)⟩,⟨(R u7 Z695 7),(R (R Z1449 u25 25) u157 157),(R u126 (R u110 Z2365 110) 126),Z3425⟩,⟨Z911,(R (R Z1612 u64 64) u160 160),Z2627,Z3825⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4023,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),(R u97 Z1884 97),Z2840⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4098,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1373,(R (R (R (R Z2142 u41 41) u46 46) u58 58) u170 170),Z3231⟩,⟨Z739,Z1493,Z2401,Z3496⟩,⟨(R (R Z975 u52 52) u148 148),(R u97 (R u65 Z1685 65) 97),Z2680,Z3917⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4042,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1194,(R u110 (R u70 Z1940 70) 110),Z2869⟩,⟨⟨Z576,Z4118,Z576,Z576⟩,Z1390,Z2219,Z3317⟩,⟨(R u1 Z795 1),Z1555,(R (R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64) u176 176),Z3608⟩,⟨Z996,(R Z1745 u66 66),Z2696,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3990,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1057,Z1799,Z2766⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z4065,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1303,(R u71 Z2002 71),(R u121 Z3029 121)⟩,⟨⟨(R u6 Z650 6),Z4150,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,(R u61 Z2292 61),Z3384⟩,⟨(R (R Z892 u66 66) u81 81),Z1583,(R (R Z2589 u118 118) u122 122),Z3752⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4009,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),Z1841,Z2823⟩,⟨⟨Z510,Z4084,Z510,Z510⟩,Z1353,(R Z2059 u112 112),(R Z3102 u122 122)⟩,⟨(R Z709 u143 143),Z1471,Z2382,Z3443⟩,⟨Z921,(R u128 Z1623 128),Z2639,Z3867⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4028,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1163,Z1892,Z2846⟩,⟨⟨Z554,Z4103,Z554,Z554⟩,Z1377,(R u110 Z2161 110),(R u128 Z3245 128)⟩,⟨(R u48 Z749 48),Z1535,Z2421,Z3505⟩,⟨Z979,Z1705,Z2684,Z3927⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z4047,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1207,Z1958,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z580,Z4123,Z580,Z580⟩,Z1394,Z2251,Z3321⟩,⟨Z845,Z1562,(R u121 Z2516 121),Z3632⟩,⟨Z1000,Z1754,Z2700,Z3965⟩⟩⟩,⟨⟨⟨⟨Z141,Z3995,Z141,Z141⟩,(R u6 Z1071 6),Z1812,Z2807⟩,⟨⟨Z478,Z4070,Z478,Z478⟩,(R (R Z1320 u94 94) u122 122),Z2011,(R u121 Z3039 121)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4155,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1421,(R u110 Z2306 110),Z3390⟩,⟨Z898,Z1587,Z2594,Z3757⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4015,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),Z1848,Z2832⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z4089,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1360,(R u121 (R u97 Z2098 97) 121),(R u61 (R u57 Z3122 57) 61)⟩,⟨(R u71 Z721 71),(R (R Z1479 u94 94) u125 125),(R u48 Z2386 48),Z3469⟩,⟨Z942,(R u97 (R u65 Z1670 65) 97),Z2644,Z3900⟩⟩,⟨⟨⟨Z315,Z4033,Z315,Z315⟩,Z1174,(R u6 Z1909 6),Z2853⟩,⟨⟨Z561,Z4108,Z561,Z561⟩,Z1381,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R Z3263 u125 125)⟩,⟨(R u48 Z758 48),Z1539,Z2427,Z3524⟩,⟨Z985,(R Z1716 u33 33),Z2688,Z3937⟩⟩,⟨⟨⟨Z428,Z4051,Z428,Z428⟩,(R u121 Z1246 121),(R u7 Z1971 7),(R u128 Z2903 128)⟩,⟨⟨(R Z602 u5 5),Z4128,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1404,Z2258,Z3328⟩,⟨Z852,Z1566,(R u121 (R u97 Z2528 97) 121),Z3642⟩,⟨Z1004,(R Z1772 u33 33),Z2742,Z3973⟩⟩⟩,⟨⟨⟨⟨Z164,Z4001,Z164,Z164⟩,(R u6 Z1077 6),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2811⟩,⟨⟨Z486,Z4074,Z486,Z486⟩,Z1328,(R u48 Z2022 48),Z3052⟩,⟨⟨Z686,Z4161,Z686,Z686⟩,Z1427,Z2317,Z3417⟩,⟨Z903,Z1601,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4019,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u71 Z1146 71),Z1852,Z2836⟩,⟨⟨Z529,Z4093,Z529,Z529⟩,Z1369,Z2117,Z3211⟩,⟨(R u71 Z729 71),Z1484,(R u48 Z2390 48),Z3488⟩,⟨(R (R Z950 u67 67) u81 81),(R u97 (R u65 Z1679 65) 97),Z2675,Z3909⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4037,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1184,(R u6 Z1924 6),Z2857⟩,⟨⟨Z566,Z4113,Z566,Z566⟩,Z1386,Z2206,(R u128 (R u126 Z3301 126) 128)⟩,⟨(R Z787 u112 112),Z1544,(R Z2432 u112 112),Z3550⟩,⟨Z991,(R u97 Z1725 97),Z2692,Z3947⟩⟩,⟨⟨⟨Z437,Z4056,Z437,Z437⟩,Z1269,(R u7 Z1978 7),(R u121 Z2938 121)⟩,⟨⟨Z622,Z4134,Z622,Z622⟩,Z1408,Z2265,Z3359⟩,⟨Z860,Z1572,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3651⟩,⟨(R Z1028 u5 5),Z1777,(R (R Z2751 u118 118) u125 125),Z3982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2158521 ok2158521)
