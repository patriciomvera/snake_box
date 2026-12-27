import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s406823 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 9445602264933327044768) (lf 17248821441) (lf 141841429446674)) (node (lf 837756402579759250) (lf 14027448519) (lf 3359067) (lf 837756402579759250)) (node (lf 127005875298467) (lf 6510338135) (lf 127005875298467) (lf 127005875298467)) (node (lf 3691405347) (lf 1941613) (lf 3691405347) (lf 3691405347))) (node (node (lf 1433759) (lf 12027736550504854511682) (lf 3326221) (lf 1433759)) (node (lf 4228128799) (lf 132506252353741) (lf 3359083) (lf 4228128799)) (node (lf 129205167038635) (lf 1004422578034032798) (lf 129205167038635) (lf 129205167038635)) (node (lf 31339772715033) (lf 7584211023) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 10470203538) (lf 1477224663142137864) (lf 3195179) (lf 10470203538)) (node (lf 53328528777241) (lf 1540278906820018198) (lf 3449251) (lf 53328528777241)) (node (lf 15906250925) (lf 811043) (lf 15906250925) (lf 15906250925)) (node (lf 11584834534455804051482) (lf 1080995317913600174) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 10330320810210796666888) (lf 5436448837) (lf 3408201) (lf 10330320810210796666888)) (node (lf 2751766563) (lf 122060489179290) (lf 1638472) (lf 2751766563)) (node (lf 16040452267) (lf 132506789404873) (lf 16040452267) (lf 16040452267)) (node (lf 35738356244535) (lf 2105577) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 40134926082057) (lf 13624729795) (lf 3195139) (lf 40134926082057)) (node (lf 6241394717) (lf 16040714443) (lf 3408225) (lf 6241394717)) (node (lf 31338833174565) (lf 6376087639) (lf 31338833174565) (lf 31338833174565)) (node (lf 11289668611578869858322) (lf 925805) (lf 11289668611578869858322) (lf 11289668611578869858322))) (node (node (lf 1543675923) (lf 127007486189767) (lf 3260687) (lf 1543675923)) (node (lf 6375858207) (lf 712787) (lf 3285391) (lf 6375858207)) (node (lf 129205167022243) (lf 1585320401457348640) (lf 129205167022243) (lf 129205167022243)) (node (lf 12953526455) (lf 7449960495) (lf 12953526455) (lf 12953526455))) (node (node (lf 10256777044239291965458) (lf 8560262142083443753096) (lf 3408183) (lf 10256777044239291965458)) (node (lf 123705863954589) (lf 122060287959190) (lf 3391869) (lf 123705863954589)) (node (lf 1433647) (lf 195720318304292) (lf 1433647) (lf 1433647)) (node (lf 103366643761306) (lf 13577312605488510795824) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 7969822190145161576584) (lf 14832738507) (lf 3195211) (lf 7969822190145161576584)) (node (lf 1368103) (lf 6510321741) (lf 1884262) (lf 1368103)) (node (lf 8781505959783715651750) (lf 16175145129) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 4228341807) (lf 1908921) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 630813) (lf 565315) (lf 3416479) (lf 630813)) (node (lf 10537361557) (lf 1712209) (lf 3391845) (lf 10537361557)) (node (lf 10920724719606218145828) (lf 123710025195727) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11437260579666835947542) (lf 892973) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 3422740499) (lf 963883583378350274) (lf 3227927) (lf 3422740499)) (node (lf 10671579287) (lf 5839151123) (lf 3441009) (lf 10671579287)) (node (lf 4094042157) (lf 8302034753247350751392) (lf 4094042157) (lf 4094042157)) (node (lf 12953526425) (lf 132507192090855) (lf 12953526425) (lf 12953526425))) (node (node (lf 118209782161559) (lf 120410416455883) (lf 3350935) (lf 118209782161559)) (node (lf 1335331) (lf 14564384921) (lf 3506557) (lf 1335331)) (node (lf 7449468967) (lf 1612349146651181126) (lf 7449468967) (lf 7449468967)) (node (lf 4094124077) (lf 9445818464107210014896) (lf 4094124077) (lf 4094124077))) (node (node (lf 10404224882845128286226) (lf 15906611405) (lf 3375445) (lf 10404224882845128286226)) (node (lf 56628540203047) (lf 6510321693) (lf 105565330604086) (lf 56628540203047)) (node (lf 11216124826914795126824) (lf 13355938164705535475754) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 106115691372719) (lf 25502253116) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 1679517) (lf 13691822274) (lf 3547567) (lf 1679517)) (node (lf 14832378013) (lf 12396644407632502292552) (lf 3359079) (lf 14832378013)) (node (lf 32438613270563) (lf 122610245099727) (lf 32438613270563) (lf 32438613270563)) (node (lf 104465886920854) (lf 131957301805228) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 1220629) (lf 44535120453701) (lf 3178785) (lf 1220629)) (node (lf 14966579351) (lf 186923151294484) (lf 3391859) (lf 14966579351)) (node (lf 11879686315) (lf 9445746396616225063072) (lf 11879686315) (lf 11879686315)) (node (lf 34638710399003) (lf 132507192058031) (lf 34638710399003) (lf 34638710399003))) (node (node (lf 118209782210711) (lf 129207314768067) (lf 3359043) (lf 118209782210711)) (node (lf 11208532131) (lf 12765570287955625001034) (lf 1376296) (lf 11208532131)) (node (lf 12819243183) (lf 130857454854342) (lf 12819243183) (lf 12819243183)) (node (lf 106115557187741) (lf 811091) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 120409073885339) (lf 6375989319) (lf 3359063) (lf 120409073885339)) (node (lf 127005338443943) (lf 123709890977949) (lf 127005338443943) (lf 127005338443943)) (node (lf 132504104607917) (lf 130857723322570) (lf 132504104607917) (lf 132504104607917)) (node (lf 11806208975238779502624) (lf 901182) (lf 11806208975238779502624) (lf 11806208975238779502624))))) (node (node (node (node (lf 1335443) (lf 4765294659) (lf 141303352131776) (lf 1335443)) (node (lf 1286173) (lf 16040730831) (lf 3391835) (lf 1286173)) (node (lf 127005875364007) (lf 53332690001951) (lf 127005875364007) (lf 127005875364007)) (node (lf 3691405331) (lf 7584194667) (lf 3691405331) (lf 3691405331))) (node (node (lf 1695919) (lf 118210990497987) (lf 3162383) (lf 1695919)) (node (lf 6375612447) (lf 132506252353737) (lf 3391851) (lf 6375612447)) (node (lf 102816082649251) (lf 1843297) (lf 102816082649251) (lf 102816082649251)) (node (lf 35737953443865) (lf 7584210991) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 1237015) (lf 114912455614601) (lf 3457325) (lf 1237015)) (node (lf 53330676293657) (lf 12617996332616565440534) (lf 3187075) (lf 53330676293657)) (node (lf 12684992677) (lf 7181492323) (lf 12684992677) (lf 12684992677)) (node (lf 11584834534455803985946) (lf 1974385) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 10330428900450345598996) (lf 6241787981) (lf 3424585) (lf 10330428900450345598996)) (node (lf 3020234789) (lf 1810525) (lf 1753174) (lf 3020234789)) (node (lf 12819226791) (lf 132506789404841) (lf 12819226791) (lf 12819226791)) (node (lf 4362592315) (lf 2105561) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 110512261243017) (lf 1613893) (lf 3219847) (lf 110512261243017)) (node (lf 6241624093) (lf 14966972615) (lf 3490145) (lf 6241624093)) (node (lf 31339370061863) (lf 6376054863) (lf 31339370061863) (lf 31339370061863)) (node (lf 1499191) (lf 7584194637) (lf 1499191) (lf 1499191))) (node (node (lf 1812111379) (lf 127008023060679) (lf 3293455) (lf 1812111379)) (node (lf 10805829787) (lf 745555) (lf 3309935) (lf 10805829787)) (node (lf 837765199746654370) (lf 1585320401457250336) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12416639145) (lf 7449927759) (lf 12416639145) (lf 12416639145))) (node (node (lf 118207768879251) (lf 1663051) (lf 3424567) (lf 118207768879251)) (node (lf 123705863954585) (lf 122060220711062) (lf 3416479) (lf 123705863954585)) (node (lf 4228259887) (lf 195719646969892) (lf 4228259887) (lf 4228259887)) (node (lf 104466155389082) (lf 1657386792527724592) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 7969822190145161560200) (lf 15906480331) (lf 3342667) (lf 7969822190145161560200)) (node (lf 30239321546787) (lf 794717) (lf 1917034) (lf 30239321546787)) (node (lf 1450033) (lf 1925227) (lf 1450033) (lf 1450033)) (node (lf 4228341791) (lf 1777849) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 630829) (lf 5167980613) (lf 3449251) (lf 630829)) (node (lf 12684861595) (lf 53331750395977) (lf 3424613) (lf 12684861595)) (node (lf 101716705222793) (lf 123710025195679) (lf 101716705222793) (lf 101716705222793)) (node (lf 11437260579116744491030) (lf 132507057873101) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 10403094675) (lf 1035941177416278210) (lf 3424537) (lf 10403094675)) (node (lf 12819095707) (lf 186923151409220) (lf 3457393) (lf 12819095707)) (node (lf 4094009381) (lf 9445746397716005191840) (lf 4094009381) (lf 4094009381)) (node (lf 12416524441) (lf 132507192090831) (lf 12416524441) (lf 12416524441))) (node (node (lf 100615985488019) (lf 129207314784459) (lf 3408193) (lf 100615985488019)) (node (lf 3422855203) (lf 15101272265) (lf 3539325) (lf 3422855203)) (node (lf 7449600047) (lf 1612349146651181094) (lf 7449600047) (lf 7449600047)) (node (lf 4094124061) (lf 9445818464107209818288) (lf 4094124061) (lf 4094124061))) (node (node (lf 102815008792731) (lf 6376005711) (lf 3391829) (lf 102815008792731)) (node (lf 10847144912193109418018) (lf 761933) (lf 105565599039546) (lf 10847144912193109418018)) (node (lf 132503030849709) (lf 131407546245323) (lf 132503030849709) (lf 132503030849709)) (node (lf 106115691372703) (lf 25502122044) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 1679533) (lf 1630279) (lf 3383707) (lf 1679533)) (node (lf 14832345237) (lf 12396716465226540220488) (lf 3408231) (lf 14832345237)) (node (lf 10994520702001000833058) (lf 122610245099679) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1515577) (lf 1957999) (lf 1515577) (lf 1515577))) (node (node (lf 1677893651) (lf 1477224663142154308) (lf 3424547) (lf 1677893651)) (node (lf 14966841503) (lf 1761367) (lf 3424627) (lf 14966841503)) (node (lf 11611234469) (lf 843875) (lf 11611234469) (lf 11611234469)) (node (lf 34638576115755) (lf 131407411994799) (lf 34638576115755) (lf 34638576115755))) (node (node (lf 819742003801809042) (lf 981897982156300482) (lf 3490115) (lf 819742003801809042)) (node (lf 11476967587) (lf 12765570287955625000986) (lf 1490998) (lf 11476967587)) (node (lf 16040468655) (lf 130857454854310) (lf 16040468655) (lf 16040468655)) (node (lf 103916332482716) (lf 811059) (lf 103916332482716) (lf 103916332482716))) (node (node (lf 120407194820755) (lf 7449731143) (lf 3408215) (lf 120407194820755)) (node (lf 127005875314855) (lf 123160135041180) (lf 127005875314855) (lf 127005875314855)) (node (lf 132504104607913) (lf 130857723322538) (lf 132504104607913) (lf 132504104607913)) (node (lf 106115691389089) (lf 770110) (lf 106115691389089) (lf 106115691389089))))) (node (node (node (node (lf 1597587) (lf 97322144410151951708749891) (lf 3162371) (lf 1597587)) (node (lf 1946378261) (lf 13893198023) (lf 3318163) (lf 1946378261)) (node (lf 819750800968704162) (lf 6510338127) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 3959840803) (lf 7584194667) (lf 3959840803) (lf 3959840803))) (node (node (lf 13825851550) (lf 127007083520195) (lf 3211535) (lf 13825851550)) (node (lf 4228112411) (lf 1008921229322191048) (lf 3441003) (lf 4228112411)) (node (lf 129204361715875) (lf 53332690051153) (lf 129204361715875) (lf 129204361715875)) (node (lf 106115288719529) (lf 7449960551) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 30238247673875) (lf 8560262142083443769540) (lf 3309873) (lf 30238247673875)) (node (lf 10625612834976808796184) (lf 119311441649815) (lf 3219847) (lf 10625612834976808796184)) (node (lf 15906218149) (lf 7315677253) (lf 15906218149) (lf 15906218149)) (node (lf 104466222637226) (lf 1657386792662171728) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 7969714099905612644488) (lf 6241755205) (lf 3457353) (lf 7969714099905612644488)) (node (lf 11544076450) (lf 6510321755) (lf 1785946) (lf 11544076450)) (node (lf 16040452263) (lf 15638257865) (lf 16040452263) (lf 16040452263)) (node (lf 4362592311) (lf 2105529) (lf 4362592311) (lf 4362592311)))) (node (node (node (lf 11275534473) (lf 4899512387) (lf 3227907) (lf 11275534473)) (node (lf 85837127663781805736280084) (lf 16040714439) (lf 3514795) (lf 85837127663781805736280084)) (node (lf 31338833174537) (lf 6376054815) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638307680279) (lf 7584194605) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 3422724115) (lf 127008023044291) (lf 3326223) (lf 3422724115)) (node (lf 10805829783) (lf 680003) (lf 3375473) (lf 10805829783)) (node (lf 1417261) (lf 1585320401323032608) (lf 1417261) (lf 1417261)) (node (lf 12416639129) (lf 7449927727) (lf 12416639129) (lf 12416639129))) (node (node (lf 100615985504407) (lf 12175328513094859710530) (lf 3506487) (lf 100615985504407)) (node (lf 123708011454623) (lf 15101272279) (lf 3441021) (lf 123708011454623)) (node (lf 4228243499) (lf 1603340847549022244) (lf 4228243499) (lf 4228243499)) (node (lf 1548349) (lf 132507191877809) (lf 1548349) (lf 1548349))) (node (node (lf 1269787) (lf 15906513101) (lf 3178833) (lf 1269787)) (node (lf 56628540153895) (lf 6510321693) (lf 1966192) (lf 56628540153895)) (node (lf 62125695672361) (lf 61030076801099) (lf 62125695672361) (lf 62125695672361)) (node (lf 4228309023) (lf 140753059381432) (lf 4228309023) (lf 4228309023)))) (node (node (node (lf 147339658756124) (lf 598085) (lf 3482023) (lf 147339658756124)) (node (lf 14832345243) (lf 62127843418185) (lf 3457381) (lf 14832345243)) (node (lf 8560118009301034123428) (lf 123710025162959) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 104465954168998) (lf 132507057873069) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 10403111059) (lf 1035945575865442498) (lf 3277083) (lf 10403111059)) (node (lf 14966579355) (lf 186923151409172) (lf 3482023) (lf 14966579355)) (node (lf 7315365933) (lf 9445746397716005126304) (lf 7315365933) (lf 7315365933)) (node (lf 1531963) (lf 132507192090799) (lf 1531963) (lf 1531963))) (node (node (lf 118208171532435) (lf 120410416439491) (lf 3522881) (lf 118208171532435)) (node (lf 3422904355) (lf 15101272217) (lf 3383707) (lf 3422904355)) (node (lf 11879702699) (lf 1612345298024710182) (lf 11879702699) (lf 11879702699)) (node (lf 4362575917) (lf 9445818464106941382832) (lf 4362575917) (lf 4362575917))) (node (node (lf 120407194837147) (lf 7449747535) (lf 3424597) (lf 120407194837147)) (node (lf 127004935774371) (lf 761885) (lf 127004935774371) (lf 127004935774371)) (node (lf 106114751783081) (lf 130307900137643) (lf 106114751783081) (lf 106114751783081)) (node (lf 35738356260913) (lf 208914457788476) (lf 35738356260913) (lf 35738356260913)))) (node (node (node (lf 13691617436) (lf 56630687899719) (lf 3178765) (lf 13691617436)) (node (lf 14832607389) (lf 12396716473473078771788) (lf 3424615) (lf 14832607389)) (node (lf 129204361732267) (lf 1008928926708908190) (lf 129204361732267) (lf 129204361732267)) (node (lf 35737953558569) (lf 7584211051) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 1946361877) (lf 1477220814650114056) (lf 3227943) (lf 1946361877)) (node (lf 8191210140627843104918) (lf 1540282755446358086) (lf 3473779) (lf 8191210140627843104918)) (node (lf 15906218155) (lf 876643) (lf 15906218155) (lf 15906218155)) (node (lf 34638576115739) (lf 1080995317913796814) (lf 34638576115739) (lf 34638576115739))) (node (node (lf 18143619768341) (lf 1053955576194228418) (lf 3342663) (lf 18143619768341)) (node (lf 11476983971) (lf 122060556427466) (lf 1523770) (lf 11476983971)) (node (lf 11745452199) (lf 127558852591782) (lf 11745452199) (lf 11745452199)) (node (lf 105565801250972) (lf 679987) (lf 105565801250972) (lf 105565801250972))) (node (node (lf 120409073901723) (lf 7449862223) (lf 3424599) (lf 120409073901723)) (node (lf 100617059360931) (lf 1826911) (lf 100617059360931) (lf 100617059360931)) (node (lf 864788446912544936) (lf 129758144315562) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9445602264933595545776) (lf 17248952545) (lf 9445602264933595545776) (lf 9445602264933595545776))))) (node (node (node (node (lf 13020446866) (lf 13356277955) (lf 3187075) (lf 13020446866)) (node (lf 2214830101) (lf 14966972619) (lf 3375457) (lf 2214830101)) (node (lf 1384489) (lf 6510338079) (lf 1384489) (lf 1384489)) (node (lf 3959840787) (lf 893035) (lf 3959840787) (lf 3959840787))) (node (node (lf 1204243) (lf 118211393167559) (lf 3244303) (lf 1204243)) (node (lf 4228112407) (lf 1080978823360118984) (lf 3457387) (lf 4228112407)) (node (lf 129205167055019) (lf 1585320401457348688) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115288719513) (lf 7449960527) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 47832447000599) (lf 8560262142083443769480) (lf 3195187) (lf 47832447000599)) (node (lf 106113677910173) (lf 122060287959238) (lf 3375485) (lf 106113677910173)) (node (lf 15906349229) (lf 195720318304324) (lf 15906349229) (lf 15906349229)) (node (lf 104466222637210) (lf 1657386792662171696) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 7969822190145161576596) (lf 14027432139) (lf 3490121) (lf 7969822190145161576596)) (node (lf 11544101029) (lf 761947) (lf 1835104) (lf 11544101029)) (node (lf 16040583343) (lf 16175145161) (lf 16040583343) (lf 16040583343)) (node (lf 4228341815) (lf 1908953) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 13423018121) (lf 5167947843) (lf 3350935) (lf 13423018121)) (node (lf 10805813403) (lf 16040845519) (lf 3375461) (lf 10805813403)) (node (lf 31338833158153) (lf 123710025195735) (lf 31338833158153) (lf 31338833158153)) (node (lf 11437260579666835947558) (lf 893005) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 1812127763) (lf 127008023109831) (lf 3195157) (lf 1812127763)) (node (lf 14966595743) (lf 679955) (lf 3408241) (lf 14966595743)) (node (lf 3288703019) (lf 9445746397716005191888) (lf 3288703019) (lf 3288703019)) (node (lf 12953526441) (lf 110620845065368920025317422) (lf 12953526441) (lf 12953526441))) (node (node (lf 118208171548823) (lf 12175328519692063703115) (lf 3359035) (lf 118208171548823)) (node (lf 864779649745649816) (lf 14564384969) (lf 3473789) (lf 864779649745649816)) (node (lf 4228243495) (lf 1892455) (lf 4228243495) (lf 4228243495)) (node (lf 4362575931) (lf 9445818464107210014928) (lf 4362575931) (lf 4362575931))) (node (node (lf 50031738707987) (lf 14832738501) (lf 3342673) (lf 50031738707987)) (node (lf 56628540137507) (lf 6510321741) (lf 102266795671606) (lf 56628540137507)) (node (lf 62126769446953) (lf 13355938164705535475786) (lf 62126769446953) (lf 62126769446953)) (node (lf 106115691405471) (lf 25502253148) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 1417373) (lf 630853) (lf 3514795) (lf 1417373)) (node (lf 12684894365) (lf 62128917192777) (lf 3506533) (lf 12684894365)) (node (lf 8560118005452542083208) (lf 123710025162911) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 104465954168982) (lf 130307833036972) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 84672462880915) (lf 1646665) (lf 3522845) (lf 84672462880915)) (node (lf 12819095703) (lf 1531274456344330260) (lf 3359091) (lf 12819095703)) (node (lf 90673421238059478307651620) (lf 9445746397715736690848) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 34638710399027) (lf 132507192058063) (lf 34638710399027) (lf 34638710399027))) (node (node (lf 118209782145171) (lf 129207314800843) (lf 3547567) (lf 118209782145171)) (node (lf 87650737709102135901454371) (lf 14564270233) (lf 1245208) (lf 87650737709102135901454371)) (node (lf 11879702695) (lf 131407143297191) (lf 11879702695) (lf 11879702695)) (node (lf 4362575901) (lf 9445818463007429755056) (lf 4362575901) (lf 4362575901))) (node (node (lf 120407060603027) (lf 7449731147) (lf 3473749) (lf 120407060603027)) (node (lf 100617059377319) (lf 123709890977997) (lf 100617059377319) (lf 100617059377319)) (node (lf 132504104607919) (lf 131407411765419) (lf 132504104607919) (lf 132504104607919)) (node (lf 11806208975238779568160) (lf 901214) (lf 11806208975238779568160) (lf 11806208975238779568160)))) (node (node (node (lf 148439304618014) (lf 12027664488512367419458) (lf 3195149) (lf 148439304618014)) (node (lf 1302559) (lf 132505178579145) (lf 3506535) (lf 1302559)) (node (lf 102815948431523) (lf 1008928926440472734) (lf 102815948431523) (lf 102815948431523)) (node (lf 35737953558553) (lf 7584211047) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 1243008891927830546) (lf 1477224663142154248) (lf 3424553) (lf 1243008891927830546)) (node (lf 1318945) (lf 1540282755446358038) (lf 3252619) (lf 1318945)) (node (lf 12685025453) (lf 811075) (lf 12685025453) (lf 12685025453)) (node (lf 34638576050203) (lf 1080995317913796782) (lf 34638576050203) (lf 34638576050203))) (node (node (lf 31338296188949) (lf 1679437) (lf 3375433) (lf 31338296188949)) (node (lf 93469629776035) (lf 122060556427418) (lf 1572928) (lf 93469629776035)) (node (lf 12819226795) (lf 16175145191) (lf 12819226795) (lf 12819226795)) (node (lf 1564735) (lf 203416228479026) (lf 1564735) (lf 1564735))) (node (node (lf 120409073868947) (lf 14027448523) (lf 3490135) (lf 120409073868947)) (node (lf 127005338427555) (lf 6510338139) (lf 127005338427555) (lf 127005338427555)) (node (lf 3959873587) (lf 130857655943338) (lf 3959873587) (lf 3959873587)) (node (lf 9445602264933595545760) (lf 17248952513) (lf 9445602264933595545760) (lf 9445602264933595545760))))))
set_option maxRecDepth 524288 in
private def p406823 : Prog := (q (q (ReplayFast.packedGroup 6 0xe041f981d303a20e3c20f84f507f203ce1cd83ad07520e8c27484eb09da0d7c15f401385d613640da81df03d6079c0f481e309b6137c0d481f1099a133c26884d3092611d4219843f0916014424a8427084610f423683ab06520fdc19380bf03fe08040e6816b018a004c0718391096a04dc14d8119073e03ca062c2eb0652030424a80c509e90eae0f481eb084e10c40f382eb05fa0c04271834d041e018e0e9803d018202340178062869b0bac174c0e3072212d427082cf058e08ac28684e8841f13d417580c5883e0e3c01dc4f5083e108c17482170076083c19f80e10699014626f81a909ae01442718301018907c60f184df03ce136c0d481e903d6077c17581b507e60fbc0e681d103a60e040fe838f083e13d418283f707560e6c1d383a109d213ac276835f06f605e40bb81f0857f0de41e785350a4e1202149c2ef05250ac601482b1057d120612982a488730284194427b85a2120213ac36707d9076e185827a827f0c2c1d540c586520fdc19380bf04ea07fc1008423027e10e40ed80830189125618284a8891b0e74276436181da136a11ec21504790d061b08526841f00f401d841d041e024219fc341067e0242224c3010919012615682af012100be017804883e30d6c095c0dd025504462248495032101460d882d1009a01441648197063207c401240f381e6044225ac21505660f6428742e9884613d420e82e9042e0ae2107c2ad041e0aca254c273064d123615482be890b002412044838566085427042ed87620d62174c2ed05d2107a202c2ad055e1012110c2030441120602882c885270a4c193447f852208ea212c1eb03d21092217c33f085d11a60f183fa885f0d0427b403f89ea10bc01f418f82fe063a22dc1290add11660b0816501bd115e1b0835886870d0c2a3445188a20fec2af84f088a313cc29084ee85cb0fbc27382e509c904f61bc813d073106b60d684da827b0de409e837e888f038c286401588a2005200fc485003d069e25481a6800312fc0004431897e10c20c4c4c50311110e262846888831314220442f898a10ba1efc4c107bd035e26080d68877132c25c44378996120a214c4d50851103626a840c885b1354240408d88ae0232102c48d040910ae246847e826f12d409b43df89760f7a214c4b707bd108625e83de840b116c102440d88b208120c4c447031104de221813681af10ec06b408d886e023200fc42b003d069e214801e802b108400a4001881a000209dc33b085901a60d98068809b069c02640db8276036a253c25706f101ae25a84a68017002c03544a38996128a2b9c393072a0072211c423003d15c60a98151031d07b60f68409860e0fea136c3d9068d03961e8826d07a902462048000806700cc048804081b7036c07244ad85320e8c25642d784360d62034c00b05ae01a227ec3a507ed12b627e801e893312b424c456f8396071404985008adb0e041bd44f183c613c22a9c101033101360f9804d032d151613682a489570cec25544b989720f7a261c2ab0aa5104610e83df08220d42211c4c3084510b61a8842d068d11ce10d854486970acc239834a8ad70e1c1f7416f82de0f2a2b2c3890ac911d626084748ad30e242b3c2a90acb08542b1c4130565124e26084928ab711f415e4433898210ca296c3890a5a156c1f744638982118a264c4cb09920fba259c4b5096515860f183f8889b11340c84427884e007a2afc1e707f5122e246848a8abb0e141f7455b8a22131a256c4d50959156628884708aaf0a5c1934411882212e2225c4c108951276260849c889b11fc246844c8a070aa410e8215057a140c159455582de0f1a2a9c2150565154615482b28a9f0e741fb454d86020c9a22ac2a90569106620c84548a970e742a4c30107ed14161c383f088131314204440b881608442824425884a007a299c5330475151e1d2835287070e0c203454586020af220ec41d0029101e10a8346880b101c2024543843a0af2209c41308e9150610a853f868e104c24944ab842a0d1c23982b2875f007c1d7842b090a12aa29ec3b901fe0d6a0d2c1a5032914d6117853484df09c41cb421984de086229dc3b907a914e617e853787360fda232c4b508c914d61db83588a4307941fd447d898211f223cc4d508f110b6288848e84e709cc290440f803e103c21645338932135422f453187120fba24ac043092914be03f81ca87570eac1fb443f898210fa296c39f06760d42295c33b073e0d4a07dc0fb06b514a61d683f88a4f08ac1ac452582c60092291c1f3032d148613a83f68a3f0c3c16444918996124213ec3fb04fa0fe228ec30107f5146e0ef83fa8a33073c1f9451785fa0fda28ac4cb09911046208849a8a270a8c19b449585920bf41fd4473892a12d423b4467899611ca227c343074a0d4221ec4bf0879106e20d844e84f70af413d83f6882f105c233451189aa1262287c2150695143619d83488a170cf41c183708a130ec41bf436f867a0e1c1b744a1898e09ae26a84a081e309ac09e801c81df03bc07884f789ee0002283c211068d105620a84948a07140c23c450588120002281c41b08e114061bd837f028e09ac00e44ff82c6037a212c425083f0054205841e880b101400044fd8846130c23644fb83ce0fe227cc22b058d13de00f8409098a109227ac425003d104e1f784130999) (q (ReplayFast.packedGroup 6 0xa8c0fd41f787360aa410a81f709d60ec4274833b082107de19e8421085201ac238836f0566092c17381f6841f0e6c1db8283076613a4275838703f6138410a821d027507ee169810f03f60cda106c2a90955080e1b382d3048907de17084e483e3138c154842b08e5038607083ee83c30b8416e80950101067e26f84db09ae13740cf81e103ed07ae093856e83b714cc1a840898112150a0ebc3510ab215420e9c165004907461de8023077d06fe19e838281f30ee407c412b82ba04aa0c8c2850321016e01a805a8373105c11d416b867605aa0dac4670922068a0d3c21505d605d20d1c26d0565063e18082a905d6063c15e408b81ae022c12341a183aa107a0cec33b06a506461048232831f132423d418b88f2076a0bcc1cf07e105d61c4853e82db0e142b1416b85d615020b4c347092211ea0a2c2d7057902760bd83d0810b0dcc0a284ff0add01c6138809d003901460478080805710dc16c805107f609dc052802b010a054c0d3842709ea10d4000833f00e2061421d40f986c603e41ad40c787fe05a40ff80c7003905a61ff817903f9053e263842d099a0b6c16c81bd06da0f7a080c35b06b20894080800682970c241fb4009843a002209bc3a507f1028e14e823a8143028405183fa826b1454229413384220aca08cc2e707e5043e1ff8274821b05741ad410b860610e2084c07d05c20ddc0e540f383d61022076c26104c61542075c17502d1038e28a83ef08ce10ec1a282b281c310a426340198032005c1cb40d786ce0922045c2070469004e1f883ef03ae07541318012807700ec1a3405385be0b8404e8269003900561c4833b073e0fdc0298351027614b424d849d04ca124428a84b10a1a0fc41e2808b02660054139832508de085414c4053873e0fe406b83f706760e2407084b1095e124c28a850d068e0fbc1f88265011604cc02940e1873e0fdc13c80e107f2035c054833b07120f14211840f08da11740718347082a133c1f78263064a0a62071c2790406098410f8301053103861cf83f701c20e7c19d8389096212bc24985150a1a0d1c1f783f107f204cc109808b01ae014e20f805281c30e7c19d8389078a0f1c14a8239068e105426783f907de0fc406b8053011604c420f40d7873e0e240a7814b0a5612641e3405b8162016a029c279015213d2028c2ab05b50026004823c80771054210402f83d20382009c299002a11ba008c01109b2139c01783ff09be078c01d82fd0602138c175851909a6145420c801309ae09ec21e819d09b500ee1ff846909bd004e0d18012805f139c26c8011080613b402882fd060e0c1418084e30076138414b80d701c2108c207805308ba133426785150896118c25983f907360e741cf84eb09d200bc26b80eb087a0b4426d82c7059205fc116822f0086013c0258193004a001c08581250ada0f2a070c3a307f1035e14b830109c60c1418382fd03ce07a426d842304f6135c0048053099a118c11f821b07c60b1a029c0d700a61074177838b07dd014e17881d307e500ee16782c7059208ac113822309d20e7c1fc81df03ce136c0d4805900ae009401d800680a30fec1fb84d909ce004420184ed00a60e8414b80e1099e1344259848b00a20a4c212838d02da0f2a070c3a101ae14c417782f10849035e0e8838d07e1014e27083fb03be079c26d81a907ee0e6c1cf84e906ca0d6c1ac8101020608941148053000d031617f84e481830aac16c40bf857a0226044823a811b0aac159408988f2117a030c3650a4d014e0128053032d017e16784f880a30a5c2ab8089065500ee07e8194805f002411f82210481004e0f181f68023004427282ab09ce0bfc17583fb07ee07ac0f4801305ca0fcc09a838f03a606e420f82db09ea10b4243849480271334263842d05b60b6403781bd04ee10bc1ef401189b2004c02881a109b6068c26f84e705d603b426684cf09a2134c249847509161254017851d07f20fec27182fd060e0b1417484f5084600ec2368011007a030415a82b9065a0f64024821501c20a6c1c48348805f0bac24a84750926068c26f819b03be07ac0f484f5005e031419481d1017e017c071839104020ad40b58049023204da017c1eb03d2109c21884f5086611d424981a105d60bf418084e3069a083c0e9803d01820ad404683d907ba01240df802f00c2043c08680d681db139c0f882bf07f5014600984d909ce014426d81e702fe135c0cd82eb0a3a0fe41fd84e305fa0b4416483ed008603cc266849308ea112c0c9810901da13a41b284b509c103ce1f983ef03a2074c079405189ae0144075c51d07f6138c17e827a80a30bac0da81df03d607a40f181f109a2122c0284063879e0de4022c2670549004e27382eb09b2004c1d584cd09a6145424984750866112c20c851d07f20fec13e84e305fa0c1c21e84d703ee137c03184db02fe06440c781110ae2011407582cf09ea109c024800109c20834159406389ce138c18382fd05d613640c582c5084e10c417480630077139c18382eb09b203cc01d41f7839e030c0fb403b80760b160d4839b02920eb41d184e909da0d7c1f683590a6a0b142918024887b09ec16884db02fe04421d5c4e700260fec27382eb07e6074c0e883ef00260fe4079c4e70602138c1828307070203cc27a838f083d0afe273830109c60c1418382eb07de) (ReplayFast.packedGroup 6 0xdac00983c303a2017c1cd82d309f2138c072821b051a08941e0814902c2059c01682e305e60bd4042824b04ba0dbc133806b07f20fdc19784cf01520c2c200850509ea068426f402d8552017c009839b070e0cf42b580e1099a133c23e806b06de142c1fc83f7005a092c06a81bb06120c2c26e84e509ea07140e582dd0882024c17b8081023503961b580130786074402f82d309f2138c154836506ba05941e0828905060214122820b02d9017e00983c3067a0dac27381a709c207442a5805f09c5004e00980d9802a13a2009c013070e02fc1ac821b015e138403084e300e2063c27340af867a02ba05fc33d06ca1384057c215034e05d404ec4e705ce01c4272830f09c5022605d835b06b20a2c2924013873a004c1b7824b010a15ac26784d1096610540df84e106ca01841ac84e3011207c400284e681130f841ac839d070e0fe404481f109be100427340898aaa13640f280fb09b5021617182e705ba1392009c39d070e129403584a30926133c25781bf0aba141427082eb00c2139c271800507f2153c200830b09be004c0fa83c880ff13ac03f84e906b20d7c246407f874a13aa03cc123038a077403c80df01fe03a41a184e880f3036407580e6804701fc03c807d04ae094c12c8025003a001c092808506f6059c22c8143038900662498506800b0e1c19e8071055200142b580e1099e01ac01183f707f20dbc1b8830b06120c34125814d09ca13d416e844105f20bdc00c8081825a0072011c023000b0dac04082e300e20b9c27282dd04960b7c19e836b06460aa41fc836f03be129403583df099e14140e681b709ba01f403c807f038a0014012825504a2001c08f801c810301c427582bb073a0e9427684e906be0d6401182e305ce139416e828504120974118829f05a60cba011c3a509d20e74276835f06b2086c1d383a9055215ac266847d005a008c27a402d861a0fec05382c2804715ac2668475067a0e1c15480e1005a060c0c08022805b0cf41c382a901c215ac26684750102124c016818901a60d22016c02d08a902061548187030a008e099809080330dc41fc80d50376046a002c4eb070e139c044830b02920c34211846d09ea092c00284ed073a0dbc252806b0946124c26784af037e0fbc28282f305ea0a6420f8131079100162758387000a0d9c1af84e109d2085410e83a50275001612584eb070e0cf40a4807101120c2c18684f506121394154800506b613a41d2813706de1294035849307be133c1f7850505c60bcc17a81cd036e0b7c20f84dd088e07540e2807909b2137c078809c800b13ac1c3807101120c24272802302ba055c1ea80e507a20a8c1cb825d003213840a38005041207141ac808109d20b7c171820c8113008c03882a900de139404482e305ba029427583f70a9e0e9427684e906be0d641ad820902ae039412e40a587f6077c04b408584b2094c03c807f003a021400340898a360224275809783d613742af846909b6137c0d4819502ba055c0fe8201012e1402044c2a9067a0e1c2b580e1099a11f41fd83f70a9e0e9427684e906be0d6c1ac81030436136c0c682c280df0524173851b0112131c21683fb07ee0b6416d8277049601b405284f500de13ac1ce83a5029e13b427484dd06be04340e5406f85ce07ac1bc84dd070206f4037833f01c1022617383ef0ad604641c0838909d6073427681eb06f613740aa851907a2137c1f481fc80e314e417e80bf09d2005427683fd011204f40ac807107ce0d9c270850305c60b9c19c84e5015e0c44012407185fa14e405f84e9002a13b41fe8089027a05641e783810282009405d807082830bf400a84ed01120cec145831109ca0b9c28183ef09c21334101849304160d1a038c2fd0a7202fc274801509da0ff4044813d02820e0419d82a9015e0c4c05a84e505ce140c1f780e109c2131c169842d06720fec16d8071037a071c26e4159802a13b40bb815909be05a40f5846909b905a627e84ea827b0cec15483d507a60d9c1c084e1042a05a42a1408985520a4415184e1042a087404440bf8a720bf4154834f027a0ff41af835b06b2086c145817b062600940ab83d505220a8c2708215017d05ee17e82a90576139419082e7013e02ec05a817b09d615ac2ad84cc82f70b9c1e1836b02f6131c1f78119070207341e8837b038e04e4095417b885a0fec1fb82d902a609dc1d7413d8a720bf415484ed071205ec27581af09ca0b9c1f784cd098e11d421683fb07ee0b6416d81530742092c052813d09ea097c2218133049906be17e8311062600941fd81df03d61374234855f09be136c08181a9032903fe07f80de82f70bf42a7400981ae138410a839b03de07ec0048291079a05ec274833b043a076a0bdc0d709c208541d883b909d600941c380cd04020fac0d881af0666135c26c82e3090a06d4230400983de035c270821503e60b541f584d703ee033419a81ff04020b8c0e6817b0aa2136423b847508ca133400483f509d20e1c1d884ea83ef13840fd839b004a0ee41da81f683f70e6c1db83b303ef13a4275821d070e04ea0f9c215066e0cbc06682e30aa211c428881f7004a0edc1d981f283ef0ee41da81f389d213ac10e844e81af0d9c15182d3021e0cbc0d881af001a035c1238207043107be0b3820f004a02cc0f981ef09b613740bf81f709c2))) (q (ReplayFast.packedGroup 6 0x2400284eb05760aa400182e305d60b9c04284e709ca095c129825905be008c26e801509d2005c1b282d300520d6410d801909be100402683ed033606a426d82c103ce05fc22640198712000c00482e305ce139400284eb010a0b7c0118051061a0c2c26e806d02f2078c0e784cd098e106c01781c1084e0f6c0c2818700320002014c009010a0b9c272800509d60b8c16f802309ba095c1cd801300be009400d84fb09b5005e16f8231054e00b41ae803f03a602ac19a83e30661000e2b484e1055201441c483ef099a11d423e82b3056a00e418084e705a6005418484e909ca0d9400b821b04520b04021804106b6000c26d8101020601ac012400380a20e241f7830109ce0b4c266847505520ad400a84e906ca11f4159830b061a0c24272801704360b0402684df0452010c020835b0052084400284eb03ca011c1fc84d70746000c27a816303d6024419f84dd030a0382026c40107da06a40d884db008e135a020c009000a13ac1cd801306ae0fe401281df0212066426e81e709b5005e00a84e906ca082c1c483ef099e12cc1ac824507360a441e2400389ce0054274836506b208a401280cb044a0d6c11b83c30012001427580690006001c06e837f06f6094c1cc801700820194033824307ca0cda001c4d909ce032c1c483ef099e12cc26684750012000c03d8037020a02f401c804d03be0adc26f83f9042e12b40b74051871214dc06c805107de133423e807d09c60aa42b484e106ca051203ec53701b20144030807189c201be10a817507b21592028c537001203641e1800509d60b8c17582e7010a139c272825704a60b7c12c802309ba00fc169846909be100419980a5019a009201fc2df054e00b41ac8231059a147c19880b1006a0142016c3e707c20cba00dc009000a13ac17182e7010a139416f8259016201ec2a9800680270eec1da84e9002a13b2004c539000a13ac009838107120de41bd800909da0a1c00d8025017200b401f84db032e0fa40d481ab07a204e40be403f85fa00fc02ec55f09b900fe00284eb00260e041bc82870036009405a824b00120dec04082fd038e04840e683f3098e10b429084df03b2007412980c109c900b600284eb00260e041bc82870036009405c838909da002417e83e507fe065c26f852109b5006e00284eb00260e041bd80db071213b40ae8155024e137400d801106d20f441f281148037004c1c484ed0702002417e800509d60ff404b401385fa001427583fb03be004c273802d03d6025c26e840103c6137a009c2fd07f6077c00984e3000a13ac191801b0556139418c831b004a07ac26e81e30abe004426f84db01ee069200dc08107de134424584cd08ea004c27182fd07ee0fec0a98081064e125419482b304c2028410a842309c211b403080d90535004e04082fd055201c427383ef099a131c268847508fa062c24584550892152428e83290562029c02e8153010e00fa004c0bb000a13ac1bc837b050e057c0124005870e0dac00d84e3000a139c18083f7031e0e6c10d807e800b006c271801309da00241b3806f07fa0a8c16980d7000a0fb4197833709be0e6c04c814b09ca025405583f9019e07940d6401b8012006c037801309da0b3c16482c7044e0094056807d09ce02261fe851280fb01bc00482cf0592006c1638227004a02c427c84e9074a0fdc04a80c4801301bc1c3833d09c2085400484e9074a0d1c247841504d6133c1b7824b010a0fba004c4e10112139c00984ed07fa085400d806f011a138c002800903f60e6c26f80250296139404a807d0139025617082df04960b8c1b784a10ad5023600984ed07fa0d7c10a801b00de0dac29a82cd004a0b2416380b1015a08b419b833305420b8c12e856b05c213342728475011902262708215070e0cf4175853e80f30154035c07b006d006e1c3833d0112139c17583ef099a124c00d840709c1006e05483870112139c17583ef09a2004c276802109d20e9400d8549059e138a010c34103e2115a00dc0a9070e022427382eb07de133c03584cd093a008403783a5026e0dbc2a483f703be092c27182ff058e0b24272822305ba0b8404a803505f60784003801b00f102a61c3808909ce0bac1f784cd093a01bc00984ed07360ee42a484e909c605ac27082cf058e086c227408980de004c276838701120e6c0ad816102ce0ee427480a909c2024c10d821d09c60b3416340a9802613b41fe806f06d60d9c15182d301ae0cbc1eb84df04de051c0e2809d8ac21372044c01309da0ff4037838706d6001427182cd058e086c04484e9074a024c27082a3065e0d9c1ea83cf02e609ba049c2150275022610d801309da0e1c19e835f06820d6c2708157042a14ec1a382910372125a037c01309da0bf429c8517074a13a41af835b06b20224049802101f214f40ae809d00e20ff4271830f09ca0aac037409d85160c7c18e822d0022001c29784dc8127145c1d284e90a72004c276835f06b20a2c0408387005a009427383ef099a134423a81f106820c6c27084c309c900b6038802d09c60c54012408185d60272016c071062e138a009c36b0786004c016828f03a20f0405f802102ca02bc1ae84e10456138c038831e80bf059c17182e7010a139414482df01660092016c01307360cf401684e1042a06fc247817504d60214125836e805b) (q (ReplayFast.packedGroup 6 0x2400083b10016138c00982cd09ce0bac16884d707d600341a084e1042a0e041ca857307260fbc26684d108ea122c15983290556030c1fd84e509be077c03a8053018d004e006800b09c6000c276800509d600041d8835f05da08b400482c900b2015405b84db000e116c02e400d8002000c276835f0016138c29a800509d60ec41ad8525004a07ac08184dd0abe136a005c00509d6002400184ed057600041af82ed07620fec0ef800b05c60bac1738085001e139c272820907fa029416f8231004a008c06b801b08a1002e00284eb000613b4000835f05da086c15482bd07f6077c1fb847b0a2a119c1d8800d01c5000600184e90002138c00582eb0602140c28e8549027e0eb400984890a9a042c207846f05360e3c20980ec80270004271800509d6002c2748549073614740ef830105d60aa419d84670a2a10ec006c55108aa0fbc1f9821100560e040e681b709ca0de426e8023038d002e000800309da002400284eb09ce0ff400584e106ce0b4c15183ed065e0cdc04c8573079e0f5c00983b3004a032c04581130019002e273800109c6000c274833b042a087409f800b002a009404f8017012608341a383ad05e6125c207841708de028a00bc4e90002138c10e813f042a0e0400f824b0032005c17384e4803f000427184e9043a085400284eb00120cec1bc80850736075a00cc391071e13a400284eb00120004271813f0496005c17182f505be1074011842309ba07a4294401785520cec2a8834b08e2144423c8429081a0d541a882c101a6054401884f6802b000427184e9000a13ac00184ed0766003c281820d06120e0425384e4801f002400284eb05ce021412b84e4801713a400284eb0012000c276800109c604fc1fe8149076a0294184830d09ca103c27a842308d6003c1bf837b070215cc00582f9002e1372007c4e5000a13ac00184ed076a13a400084e3027e049c08e84dd00160e041c7839106f2107412980830039002e10e821505520cec106834700760bcc24b8185030e093c10280908003002400184ed09d20cec00782cf06ce0b241638043044e088c00a80190016009404f80590162015405b84db0396001c26e80d10001002e167800309da0d9c00482c7044e088c00a8019000a13ac1da837b06fe0e541c9825b0016137401180530391002e00284eb059e000c276836700120b1c1138223002a00641da837f06f60e4c12d857302920b2419d800b05be0b8c17c83ef09ce13342688475091603cc24a84f5003e03440c2800700ae136c0f38026803f012407082b3030e102a005c009000613b400284eb059e0ed41bd857306fe0b1c11382230726096c00584d7072a0524164836700da00d402d800701fa037c07381070356043c1f6819509be0ff40ef8179039e11a427384c709a60c1c18280c30836106400f81c303f211140978170801700a416f8033011e002c044801080530be404c809b0022002e0d9800a804f010c004833b004e00d416f82e305f20fbc07084e7099a0ab4225819304fa07b4077401980120b2400284eb000613b406d8019005a0094093812502ba055426e800700ae00d426d817f00520dd41e883e507fa00f2016c0090592010c00284eb0676027c02c80b100aa136c00380d102521374000c1e702fe000417182e705be1392000c3ef01c2133415782ad089600040c983f904fa0544213402980120cec04282e10052038200cc0090592001400c84ea802b002416782c70446089c164800509d60e0400a837906fa00661cd8013004a016402a84db000e04a401c40158702002416782c70446089c00184ed06ce0014275802d06f6005406d8019021e0fb41fe84e7005e0094093815d02aa137401ec115002100be17584df00120b2400284eb00b20154003812909ba067c09a8518805b002416782c7044e0b2400284eb0736004c01e401980120b3c1638223044e0b2400284eb009e012c0128125000d005600284eb07020dec1c8838f00120b3c1638223044e0b2400184ed06ce0cec0cd83e5079e0f4414f81550272096c00e8025010601d402c8055016e107402984db000e071c06884dd080a079c0bf843b0221003e274800309da00242708215002a0e041c783910032139c01683e707c60fac16884d7001e00bc0c882cb007e0f3c13f8044807f0014275800309da0e6c00983b3007b0ddc0128059016202dc26d81cb007313ec26e402f800a13ac004800309da0cec1bc837d0736004c1d980db004a00bc1a8819d043603a4165811700b20d8426c402f800a13ac009800309da0ecc012839b05d6002424d849f08ce122c15982b9092a0fe4155803d03be1094272810909b900b6270801909ce0bac2748215000a13ac004800309da0cec16482c7043606441bc839b00260ecc1a88025093602c423382e1056600a615584e4803313a42708215000a13ac004800309da0cec1fe82cd05920b1c10d819106f20e6c00983b306a2009424f80ad082e11fc19b401589d2138410a833b001205ac1a384e7082a0b3426782c707de0644042400381b2005400184e30012006427c802900e1006600184e3059a0b3c27384e105d601ba00ac0d90006138c1e18009000a13ac03084e100de0b8c1738085002a139400bc02305bd0056004800509d60b8c17582e7010a139c272825704a6096401f40038786) (ReplayFast.packedGroup 4 0x309da00041af800509d60ec41ad82ed0012002c00683e307fa139c18084e30a6a08b4164800f07020dec0ae80dd004a0154003400f800613b400284eb00020ec4005800d07fa139c18084e30682138410a82eb07de133424984750345003600184ed00020d7c00284eb07620d6c176800d079e0f541c081570022009429a8229001e138c2b384e08023000c276800509d600041d8835f001a0f3c2b9839500160d6c17680090026139403a82e105be014c104837505f2026c0e484e709ba0c042718079000e03d4008401386120bfc27184e7059a032419b400d8016000c276800106be001427583b106b60bb40048281001a0e041ca85730026021428483ef02ba04ac266802500e611d417084e506120aac27183410905004e00284eb000613b41c9857300020d7c17682810012082412d801305be01d403b80250a7a001a009c00309da00142758573070200041af82ed05020ec417182f907de139c2a2802109a1003600184ed00020d7c00284eb05da0a041d8835b00120de41bd83d10412099c0ae80dd027204ac12d8025000e007401182df00a6026c0e380b7006d002e00184ed00020d7c00284eb0762002c27185350682004c16683e300c6000c276800509d6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok406823 : (runProg 5 (evenMask 217) (s406823,get4 s406823 0) p406823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  intro h26 h42 h44 h50 h52 h58 h59 h61 h63 h64 h90 h122 h127 h188 h191
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u124 := (R (R (R Z4060 u26 26) u60 60) u90 90)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u62 := (R (R (R Z4061 u26 26) u90 90) u126 126)
  have good : Claims4 f s406823 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1638,(R u124 Z3309 124),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z627 u69 69),(R u71 Z1991 71),Z3733,(R Z627 u69 69)⟩,⟨Z939,(R u63 Z2388 63),Z939,Z939⟩,⟨(R u57 Z1231 57),Z2753,(R u57 Z1231 57),(R u57 Z1231 57)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1772 u3 3),Z3380,(R u71 Z311 71)⟩,⟨(R u7 Z694 7),Z2051,Z3801,(R u7 Z694 7)⟩,⟨Z1039,(R Z2434 u127 127),Z1039,Z1039⟩,⟨Z1383,(R u63 Z2814 63),Z1383,Z1383⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R (R Z1825 u44 44) u52 52),Z3519,(R (R (R Z472 u66 66) u90 90) u106 106)⟩,⟨Z752,(R (R Z2194 u44 44) u59 59),Z3861,Z752⟩,⟨(R u70 Z1099 70),(R u57 (R u50 Z2497 50) 57),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R Z1451 u61 61),(R Z2856 u127 127),(R Z1451 u61 61),(R Z1451 u61 61)⟩⟩,⟨⟨(R Z549 u44 44),(R u6 Z1918 6),Z3653,(R Z549 u44 44)⟩,⟨(R u50 Z849 50),(R (R Z2328 u105 105) u125 125),(R (R Z4051 u26 26) u90 90),(R u50 Z849 50)⟩,⟨(R u71 Z1152 71),Z2679,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨Z1535,(R u124 (R u122 Z3089 122) 124),Z1535,Z1535⟩⟩⟩,⟨⟨⟨Z161,(R u65 Z1679 65),Z3319,Z161⟩,⟨(R u6 Z648 6),(R u71 Z2000 71),Z3759,(R u6 Z648 6)⟩,⟨Z953,(R u63 Z2394 63),Z953,Z953⟩,⟨(R Z1237 u26 26),(R u62 (R u50 Z2764 50) 62),(R Z1237 u26 26),(R Z1237 u26 26)⟩⟩,⟨⟨(R u1 Z370 1),Z1778,Z3386,(R u1 Z370 1)⟩,⟨(R u7 Z706 7),(R u57 (R u42 Z2067 42) 57),Z3823,(R u7 Z706 7)⟩,⟨Z1048,(R (R Z2458 u44 44) u64 64),Z1048,Z1048⟩,⟨(R u124 Z1408 124),(R u63 Z2821 63),(R u124 Z1408 124),(R u124 Z1408 124)⟩⟩,⟨⟨(R Z500 u3 3),Z1851,Z3574,(R Z500 u3 3)⟩,⟨Z769,(R (R Z2219 u105 105) u123 123),Z3874,Z769⟩,⟨Z1110,(R (R (R u50 Z2563 50) u52 52) u58 58),Z1110,Z1110⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z2883 u64 64),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨Z578,(R u70 Z1940 70),Z3663,Z578⟩,⟨Z898,(R u42 Z2340 42),(R (R Z4057 u26 26) u90 90),Z898⟩,⟨Z1158,(R u124 Z2691 124),Z1158,Z1158⟩,⟨(R u63 Z1549 63),(R u124 (R u122 Z3093 122) 124),(R u63 Z1549 63),(R u63 Z1549 63)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u50 (R u42 Z1701 42) 50),Z3331,(R u6 Z262 6)⟩,⟨(R u70 Z664 70),Z2011,Z3776,(R u70 Z664 70)⟩,⟨(R Z973 u52 52),Z2410,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨(R Z1345 u59 59),(R u62 (R u50 Z2771 50) 62),(R Z1345 u59 59),(R Z1345 u59 59)⟩⟩,⟨⟨(R u1 Z382 1),(R Z1794 u67 67),Z3425,(R u1 Z382 1)⟩,⟨(R u71 Z723 71),(R u57 Z2080 57),Z3828,(R u71 Z723 71)⟩,⟨(R u6 Z1071 6),Z2483,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨(R u124 Z1420 124),Z2833,(R u124 Z1420 124),(R u124 Z1420 124)⟩⟩,⟨⟨Z510,Z1880,Z3613,Z510⟩,⟨Z792,(R u124 Z2259 124),Z3878,Z792⟩,⟨(R u7 Z1129 7),(R (R Z2615 u52 52) u59 59),(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨(R u62 Z1490 62),Z2907,(R u62 Z1490 62),(R u62 Z1490 62)⟩⟩,⟨⟨(R Z601 u5 5),(R u70 Z1951 70),Z3707,(R Z601 u5 5)⟩,⟨Z916,(R u62 Z2345 62),Z4064,Z916⟩,⟨(R Z1186 u8 8),(R Z2722 u61 61),(R Z1186 u8 8),(R Z1186 u8 8)⟩,⟨Z1565,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z1565,Z1565⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z1744 u66 66) u106 106) u114 114),Z3339,(R u70 Z278 70)⟩,⟨(R u70 Z674 70),(R Z2033 u8 8),Z3784,(R u70 Z674 70)⟩,⟨Z1009,Z2419,Z1009,Z1009⟩,⟨(R (R Z1374 u89 89) u123 123),(R (R Z2805 u114 114) u126 126),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z421,Z1800,Z3469,Z421⟩,⟨(R u71 Z730 71),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3835,(R u71 Z730 71)⟩,⟨(R u70 Z1086 70),Z2487,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1431,Z2839,Z1431,Z1431⟩⟩,⟨⟨Z519,Z1895,Z3621,Z519⟩,⟨(R u65 Z821 65),(R Z2297 u61 61),(R (R Z4032 u26 26) u90 90),(R u65 Z821 65)⟩,⟨(R u71 Z1144 71),(R (R Z2641 u113 113) u123 123),(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨Z1510,(R u57 Z2926 57),Z1510,Z1510⟩⟩,⟨⟨Z616,(R u7 Z1976 7),Z3716,Z616⟩,⟨Z931,Z2359,Z931,Z931⟩,⟨Z1204,(R (R Z2747 u113 113) u125 125),Z1204,Z1204⟩,⟨(R Z1611 u64 64),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z1611 u64 64),(R Z1611 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u1 Z1644 1),(R (R Z3314 u126 126) u127 127),(R u65 Z31 65)⟩,⟨Z633,(R u71 Z1994 71),Z3735,Z633⟩,⟨Z942,Z2389,Z942,Z942⟩,⟨(R u57 Z1232 57),(R u50 Z2754 50),(R u57 Z1232 57),(R u57 Z1232 57)⟩⟩,⟨⟨(R u71 Z313 71),Z1774,Z3382,(R u71 Z313 71)⟩,⟨(R u7 Z695 7),Z2054,Z3803,(R u7 Z695 7)⟩,⟨Z1041,Z2435,Z1041,Z1041⟩,⟨Z1392,(R u63 Z2815 63),Z1392,Z1392⟩⟩,⟨⟨Z474,Z1832,Z3531,Z474⟩,⟨Z758,(R Z2196 u59 59),Z3866,Z758⟩,⟨(R u70 Z1100 70),(R u57 Z2499 57),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R Z1452 u61 61),Z2859,(R Z1452 u61 61),(R Z1452 u61 61)⟩⟩,⟨⟨(R Z550 u44 44),(R u6 Z1920 6),Z3654,(R Z550 u44 44)⟩,⟨(R u50 Z858 50),Z2329,(R (R Z4053 u26 26) u90 90),(R u50 Z858 50)⟩,⟨(R u71 Z1153 71),Z2680,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R u63 Z1538 63),(R u124 (R u122 Z3090 122) 124),(R u63 Z1538 63),(R u63 Z1538 63)⟩⟩⟩,⟨⟨⟨Z187,Z1693,Z3320,Z187⟩,⟨(R u6 Z653 6),(R u71 Z2002 71),Z3762,(R u6 Z653 6)⟩,⟨Z956,(R u63 Z2399 63),Z956,Z956⟩,⟨Z1322,(R u62 Z2767 62),Z1322,Z1322⟩⟩,⟨⟨(R u1 Z373 1),Z1780,Z3388,(R u1 Z373 1)⟩,⟨(R u71 Z714 71),(R u57 (R u42 Z2070 42) 57),Z3824,(R u71 Z714 71)⟩,⟨(R Z1051 u69 69),(R (R Z2460 u44 44) u64 64),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u124 Z1410 124),(R u63 Z2823 63),(R u124 Z1410 124),(R u124 Z1410 124)⟩⟩,⟨⟨Z504,Z1852,Z3575,Z504⟩,⟨Z772,(R (R Z2222 u105 105) u123 123),Z3875,Z772⟩,⟨(R u7 Z1118 7),(R (R (R u50 Z2565 50) u52 52) u58 58),(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨(R (R Z1480 u89 89) u125 125),(R (R Z2885 u52 52) u64 64),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨Z579,(R u70 Z1941 70),Z3670,Z579⟩,⟨Z900,(R u62 (R u42 Z2341 42) 62),(R (R Z4058 u26 26) u90 90),Z900⟩,⟨Z1163,Z2700,Z1163,Z1163⟩,⟨(R u63 Z1550 63),(R u124 (R u122 Z3094 122) 124),(R u63 Z1550 63),(R u63 Z1550 63)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u50 Z1705 50),Z3333,(R u6 Z263 6)⟩,⟨(R u70 Z667 70),Z2022,Z3778,(R u70 Z667 70)⟩,⟨Z994,Z2412,Z994,Z994⟩,⟨(R Z1348 u59 59),Z2782,(R Z1348 u59 59),(R Z1348 u59 59)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1795 u67 67),Z3434,(R u65 Z399 65)⟩,⟨(R u71 Z726 71),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3829,(R u71 Z726 71)⟩,⟨(R u6 Z1074 6),Z2484,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R u124 Z1421 124),Z2835,(R u124 Z1421 124),(R u124 Z1421 124)⟩⟩,⟨⟨Z512,Z1886,Z3615,Z512⟩,⟨(R u1 Z800 1),(R u124 Z2266 124),Z3879,(R u1 Z800 1)⟩,⟨(R u7 Z1130 7),(R (R Z2616 u52 52) u59 59),(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨(R u62 Z1491 62),Z2909,(R u62 Z1491 62),(R u62 Z1491 62)⟩⟩,⟨⟨Z609,(R u7 Z1967 7),Z3708,Z609⟩,⟨(R Z924 u3 3),(R u62 (R u42 Z2346 42) 62),Z4077,(R Z924 u3 3)⟩,⟨Z1193,Z2729,Z1193,Z1193⟩,⟨Z1566,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1746,Z3341,(R u70 Z279 70)⟩,⟨(R u70 Z677 70),(R Z2034 u8 8),Z3786,(R u70 Z677 70)⟩,⟨(R Z1025 u5 5),Z2421,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1375,Z2806,Z1375,Z1375⟩⟩,⟨⟨(R u42 Z425 42),(R (R Z1820 u44 44) u52 52),Z3481,(R u42 Z425 42)⟩,⟨(R u71 Z732 71),Z2170,Z3837,(R u71 Z732 71)⟩,⟨(R u70 Z1089 70),(R u57 (R u50 Z2490 50) 57),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1439,Z2845,Z1439,Z1439⟩⟩,⟨⟨(R Z521 u67 67),(R Z1900 u69 69),Z3629,(R Z521 u67 67)⟩,⟨(R u65 Z824 65),(R Z2299 u61 61),(R (R Z4048 u26 26) u90 90),(R u65 Z824 65)⟩,⟨(R u71 Z1146 71),(R (R Z2642 u113 113) u123 123),(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨(R (R Z1532 u90 90) u126 126),(R u57 Z2927 57),(R (R Z1532 u90 90) u126 126),(R (R Z1532 u90 90) u126 126)⟩⟩,⟨⟨Z619,(R u7 Z1977 7),Z3718,Z619⟩,⟨Z933,(R (R Z2381 u106 106) u126 126),Z933,Z933⟩,⟨Z1207,(R (R Z2748 u113 113) u125 125),Z1207,Z1207⟩,⟨Z1619,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z1619,Z1619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1661,Z3317,(R u65 Z32 65)⟩,⟨(R u6 Z638 6),(R u71 Z1997 71),Z3756,(R u6 Z638 6)⟩,⟨(R Z945 u67 67),(R u63 Z2390 63),(R Z945 u67 67),(R Z945 u67 67)⟩,⟨(R u57 Z1234 57),(R u62 Z2755 62),(R u57 Z1234 57),(R u57 Z1234 57)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1775,Z3384,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z700 7),(R Z2059 u72 72),Z3805,(R u7 Z700 7)⟩,⟨Z1043,Z2437,Z1043,Z1043⟩,⟨Z1406,(R u63 Z2817 63),Z1406,Z1406⟩⟩,⟨⟨Z477,Z1846,Z3550,Z477⟩,⟨(R Z760 u8 8),Z2205,Z3868,(R Z760 u8 8)⟩,⟨(R u70 Z1102 70),(R u50 Z2547 50),(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R Z2880 u52 52) u64 64),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨Z575,(R u6 Z1923 6),Z3656,Z575⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u62 Z2332 62),(R (R Z4054 u26 26) u90 90),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1155 71),(R u124 Z2681 124),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u63 Z1541 63),(R u124 (R u122 Z3091 122) 124),(R u63 Z1541 63),(R u63 Z1541 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u42 Z1695 42),Z3321,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z656,(R u71 Z2003 71),Z3763,Z656⟩,⟨Z959,(R u63 Z2401 63),Z959,Z959⟩,⟨Z1334,(R u62 Z2768 62),Z1334,Z1334⟩⟩,⟨⟨(R u1 Z376 1),Z1786,Z3390,(R u1 Z376 1)⟩,⟨(R u71 Z717 71),(R u57 (R u42 Z2072 42) 57),Z3826,(R u71 Z717 71)⟩,⟨Z1057,(R (R Z2461 u44 44) u64 64),Z1057,Z1057⟩,⟨(R u124 Z1411 124),(R u63 Z2824 63),(R u124 Z1411 124),(R u124 Z1411 124)⟩⟩,⟨⟨Z506,(R Z1875 u5 5),Z3578,Z506⟩,⟨Z775,(R u124 Z2255 124),Z3876,Z775⟩,⟨(R u7 Z1124 7),(R (R u50 Z2566 50) u58 58),(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨Z1481,Z2895,Z1481,Z1481⟩⟩,⟨⟨Z580,(R u70 Z1947 70),Z3689,Z580⟩,⟨Z907,(R u42 Z2342 42),(R (R Z4059 u26 26) u90 90),Z907⟩,⟨Z1176,Z2712,Z1176,Z1176⟩,⟨(R u63 Z1553 63),(R u124 (R Z3103 u123 123) 124),(R u63 Z1553 63),(R u63 Z1553 63)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u50 (R u42 Z1707 42) 50),Z3335,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z668 70),Z2023,Z3780,(R u70 Z668 70)⟩,⟨Z999,Z2413,Z999,Z999⟩,⟨(R (R Z1370 u89 89) u123 123),Z2783,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z405 65),(R Z1798 u67 67),Z3446,(R u65 Z405 65)⟩,⟨(R u71 Z727 71),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3830,(R u71 Z727 71)⟩,⟨(R u6 Z1077 6),Z2485,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1428,Z2836,Z1428,Z1428⟩⟩,⟨⟨Z513,Z1889,Z3619,Z513⟩,⟨(R u1 Z809 1),(R u124 Z2268 124),Z3881,(R u1 Z809 1)⟩,⟨(R u71 Z1139 71),(R (R Z2618 u52 52) u59 59),(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R u62 Z1496 62),Z2910,(R u62 Z1496 62),(R u62 Z1496 62)⟩⟩,⟨⟨Z610,(R u7 Z1968 7),Z3710,Z610⟩,⟨Z928,(R u62 (R u42 Z2348 42) 62),Z928,Z928⟩,⟨Z1194,Z2736,Z1194,Z1194⟩,⟨Z1589,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z1589,Z1589⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1754,Z3372,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z679 70),(R Z2035 u8 8),Z3787,(R u70 Z679 70)⟩,⟨Z1034,(R Z2432 u127 127),Z1034,Z1034⟩,⟨Z1380,(R u63 Z2808 63),Z1380,Z1380⟩⟩,⟨⟨(R u42 Z434 42),(R (R Z1823 u44 44) u52 52),Z3501,(R u42 Z434 42)⟩,⟨Z735,(R (R Z2191 u44 44) u59 59),Z3839,Z735⟩,⟨(R u70 Z1093 70),(R u57 (R u50 Z2493 50) 57),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1440,(R Z2853 u127 127),Z1440,Z1440⟩⟩,⟨⟨Z528,(R Z1901 u69 69),Z3651,Z528⟩,⟨(R u65 Z830 65),(R (R Z2323 u105 105) u125 125),(R (R Z4049 u26 26) u90 90),(R u65 Z830 65)⟩,⟨(R u71 Z1148 71),(R (R Z2644 u113 113) u123 123),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R (R Z1533 u90 90) u126 126),(R u57 Z2928 57),(R (R Z1533 u90 90) u126 126),(R (R Z1533 u90 90) u126 126)⟩⟩,⟨⟨Z622,(R u7 Z1978 7),Z3719,Z622⟩,⟨Z935,Z2382,Z935,Z935⟩,⟨(R Z1210 u72 72),(R (R Z2751 u113 113) u125 125),(R Z1210 u72 72),(R Z1210 u72 72)⟩,⟨Z1635,(R u124 Z3307 124),Z1635,Z1635⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u65 Z1670 65),Z3318,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z644 6),(R u71 Z1999 71),Z3758,(R u6 Z644 6)⟩,⟨Z951,(R u63 Z2392 63),Z951,Z951⟩,⟨(R u57 Z1235 57),(R u62 (R u50 Z2758 50) 62),(R u57 Z1235 57),(R u57 Z1235 57)⟩⟩,⟨⟨Z368,Z1777,Z3385,Z368⟩,⟨(R u7 Z703 7),(R Z2060 u72 72),Z3806,(R u7 Z703 7)⟩,⟨Z1045,(R (R Z2456 u44 44) u64 64),Z1045,Z1045⟩,⟨Z1407,(R u63 Z2820 63),Z1407,Z1407⟩⟩,⟨⟨Z484,Z1850,Z3555,Z484⟩,⟨Z768,(R (R Z2217 u105 105) u123 123),Z3873,Z768⟩,⟨(R u70 Z1103 70),(R (R (R u50 Z2562 50) u52 52) u58 58),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R Z2881 u52 52) u64 64),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨Z576,(R u70 Z1935 70),Z3658,Z576⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u62 (R u42 Z2335 42) 62),(R (R Z4055 u26 26) u90 90),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1156 71),(R u124 Z2690 124),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R u63 Z1547 63),(R u124 (R u122 Z3092 122) 124),(R u63 Z1547 63),(R u63 Z1547 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u42 Z1698 42),Z3328,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z661 70),(R u71 Z2004 71),Z3775,(R u70 Z661 70)⟩,⟨Z965,Z2409,Z965,Z965⟩,⟨(R Z1344 u59 59),(R u62 (R u50 Z2770 50) 62),(R Z1344 u59 59),(R Z1344 u59 59)⟩⟩,⟨⟨(R u1 Z379 1),Z1789,Z3413,(R u1 Z379 1)⟩,⟨(R u71 Z721 71),(R u57 (R u42 Z2074 42) 57),Z3827,(R u71 Z721 71)⟩,⟨(R u6 Z1060 6),Z2482,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨(R u124 Z1419 124),Z2829,(R u124 Z1419 124),(R u124 Z1419 124)⟩⟩,⟨⟨Z507,(R Z1876 u5 5),Z3589,Z507⟩,⟨(R Z786 u72 72),(R u124 Z2257 124),Z3877,(R Z786 u72 72)⟩,⟨(R u7 Z1127 7),Z2594,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨(R u62 Z1485 62),Z2906,(R u62 Z1485 62),(R u62 Z1485 62)⟩⟩,⟨⟨Z599,(R u70 Z1949 70),Z3696,Z599⟩,⟨Z913,(R u62 Z2343 62),Z4063,Z913⟩,⟨Z1181,(R Z2721 u61 61),Z1181,Z1181⟩,⟨Z1563,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z1563,Z1563⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u50 (R u42 Z1710 42) 50),Z3337,(R u70 Z277 70)⟩,⟨(R u70 Z673 70),Z2028,Z3782,(R u70 Z673 70)⟩,⟨Z1001,Z2415,Z1001,Z1001⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z2804 u114 114) u126 126),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1799,Z3458,(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z729 71),(R (R u42 Z2142 42) u58 58),Z3833,(R u71 Z729 71)⟩,⟨Z1079,Z2486,Z1079,Z1079⟩,⟨Z1429,Z2838,Z1429,Z1429⟩⟩,⟨⟨Z516,Z1892,Z3620,Z516⟩,⟨Z814,(R u124 Z2269 124),(R (R Z4016 u26 26) u90 90),Z814⟩,⟨(R u71 Z1142 71),Z2639,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R u62 Z1497 62),Z2911,(R u62 Z1497 62),(R u62 Z1497 62)⟩⟩,⟨⟨Z613,(R u7 Z1974 7),Z3712,Z613⟩,⟨Z929,Z2357,Z929,Z929⟩,⟨Z1198,Z2742,Z1198,Z1198⟩,⟨(R Z1610 u64 64),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z1610 u64 64),(R Z1610 u64 64)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1768 u3 3),Z3373,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z686,Z2049,Z3791,Z686⟩,⟨Z1035,(R Z2433 u127 127),Z1035,Z1035⟩,⟨Z1381,(R u63 Z2811 63),Z1381,Z1381⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R (R Z1824 u44 44) u52 52),Z3510,(R (R Z442 u2 2) u26 26)⟩,⟨Z739,(R (R Z2193 u44 44) u59 59),Z3854,Z739⟩,⟨(R u70 Z1097 70),(R u57 (R u50 Z2496 50) 57),(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1442,(R Z2854 u127 127),Z1442,Z1442⟩⟩,⟨⟨Z539,Z1905,Z3652,Z539⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z2325 u105 105) u125 125),(R (R Z4050 u26 26) u90 90),(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1150 71),(R u124 Z2678 124),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1534,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z1534,Z1534⟩⟩,⟨⟨Z625,(R u71 Z1988 71),Z3722,Z625⟩,⟨Z937,(R u63 Z2385 63),Z937,Z937⟩,⟨(R u57 Z1229 57),(R (R Z2752 u113 113) u125 125),(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨Z1636,(R u124 Z3308 124),Z1636,Z1636⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p406823 ok406823)
