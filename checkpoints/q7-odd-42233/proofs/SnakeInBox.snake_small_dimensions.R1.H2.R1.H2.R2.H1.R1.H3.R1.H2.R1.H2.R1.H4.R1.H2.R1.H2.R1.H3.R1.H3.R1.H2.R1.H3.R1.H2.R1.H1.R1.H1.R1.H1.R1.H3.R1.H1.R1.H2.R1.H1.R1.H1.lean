import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473779) (lf 548869) (lf 548869)) (lf 11745435815) (lf 129207314800843) (lf 132507192090799)) (node (node (lf 1695889) (lf 10200743943) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 12544200348022960848916) (lf 8255266907)) (node (node (lf 10671546515) (lf 98967321215016) (lf 10671546515) (lf 10671546515)) (lf 11437512780695877238806) (lf 1826911) (lf 3514795)) (node (node (lf 10805829783) (lf 139654620758136) (lf 10805829783) (lf 10805829783)) (lf 855787295642878112) (lf 132506789388457) (lf 3424567))) (node (node (node (lf 873787397950718084) (lf 3441021) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289445) (lf 13758980293) (lf 141303419363561)) (node (node (lf 1712273) (lf 15704342535) (lf 1712273) (lf 1712273)) (lf 16040583343) (lf 16711885013) (lf 141304224768237)) (node (node (lf 7969822190145161576596) (lf 128654940913716) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4228210715) (lf 6376103969) (lf 3178773)) (node (lf 10805813401) (lf 13624729795) (lf 109412288176132714901618730) (lf 3457353))) (node (node (node (lf 1368199) (lf 1187845) (lf 1368199) (lf 1368199)) (lf 129204361715875) (lf 7449862223) (lf 1007667)) (node (node (lf 1220629) (lf 442385) (lf 1220629) (lf 1220629)) (lf 434227) (lf 138003542139035) (lf 141304358985967)) (node (node (lf 1286173) (lf 15301640264) (lf 1286173) (lf 1286173)) (lf 16980091061) (lf 59930162520101) (lf 3178785)) (node (lf 1351717) (lf 125908377182403) (lf 68726792429613) (lf 3473749))) (node (node (node (lf 1679493) (lf 14630821978) (lf 1679493) (lf 1679493)) (lf 7315365933) (lf 12396576851988690042896) (lf 141303956185305)) (node (node (lf 99516339658901) (lf 16912449553) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136125460) (lf 8389369941) (lf 17249050873)) (node (node (lf 12684861589) (lf 136354072559706) (lf 12684861589) (lf 12684861589)) (lf 139650795946142) (lf 16040927431) (lf 3162411)) (node (lf 125905692598437) (lf 1477220814650114056) (lf 139104127590605) (lf 3424613)))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (lf 22542605918217) (lf 1053962173398221003) (lf 140203907735759)) (node (node (lf 1433759) (lf 12080021511) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 119311307415701) (lf 16980599019)) (node (node (lf 13745439023113) (lf 119858042454056) (lf 13745439023113) (lf 13745439023113)) (lf 16711622837) (lf 8523604047) (lf 3178765)) (node (lf 12819095707) (lf 1153025970560958624) (lf 1925227) (lf 3391803))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (lf 8560118009301034123428) (lf 14832771277) (lf 9445818464107210014928)) (node (node (lf 3422724115) (lf 16643981319) (lf 3422724115) (lf 3422724115)) (lf 1369121227842879504) (lf 136354006204568) (lf 139104127525053)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (lf 11585104750432842235930) (lf 193520355475488) (lf 3211543)) (node (lf 2885984291) (lf 46734143692867) (lf 1126030764565946570) (lf 3260747))) (node (node (node (lf 684626317392527492) (lf 10201636888) (lf 684626317392527492) (lf 684626317392527492)) (lf 128654404575394) (lf 16040730831) (lf 13651140118577370775602)) (node (node (lf 29139004497941) (lf 14227767313) (lf 29139004497941) (lf 29139004497941)) (lf 3691405347) (lf 1126020867820175514) (lf 1153061709118554334)) (node (node (lf 2214830101) (lf 16912449608) (lf 2214830101) (lf 2214830101)) (lf 139100905971869) (lf 1603336999258325028) (lf 3457315)) (node (lf 29140078370853) (lf 1026937276495052932) (lf 132507057873101) (lf 3391835))) (node (node (node (lf 918828892453732484) (lf 15704563818) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992683) (lf 5704933443) (lf 140754200363192)) (node (node (lf 6641530511650192507012) (lf 92369177608216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996995749) (lf 68725718556749) (lf 3162371)) (node (node (lf 1302559) (lf 16107995236) (lf 1302559) (lf 1302559)) (lf 12819308721) (lf 15973810374) (lf 3522861)) (node (lf 8412490009117514285188) (lf 58829040083011) (lf 8855504637150434525356) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (lf 1333088032240467976) (lf 5167996997) (lf 16040943791)) (node (node (lf 1187857) (lf 589831) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 118761551593620) (lf 16846250203)) (node (node (lf 1261021641035644936) (lf 136350717116456) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12416524441) (lf 17114587355) (lf 3293453)) (node (lf 14966841503) (lf 5570601027) (lf 59930565173291) (lf 3350935))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (lf 8560118009301034107016) (lf 15906611405) (lf 9445818464106941382832)) (node (node (lf 5570256915) (lf 17046683655) (lf 5570256915) (lf 5570256915)) (lf 16174686383) (lf 104576584825608357357961290) (lf 1139548160517701820)) (node (node (lf 10404368998033204142098) (lf 15301640246) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094074909) (lf 7181475939) (lf 3408153)) (node (lf 87650737709102135901454371) (lf 46734412161093) (lf 1126030764498567338) (lf 3211601))) (node (node (node (lf 630801) (lf 12080685108) (lf 630801) (lf 630801)) (lf 3020251173) (lf 14966972615) (lf 8121147447)) (node (node (lf 83417800140907063963435012) (lf 15301640209) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12148170915) (lf 6241869901) (lf 1148555359906676926)) (node (node (lf 6241624093) (lf 128657088397396) (lf 6241624093) (lf 6241624093)) (lf 4228309023) (lf 130307766132901) (lf 3211559)) (node (lf 88253503491431971867082756) (lf 43435608825923) (lf 130307900350637) (lf 3408225))) (node (node (node (lf 253959) (lf 16644087928) (lf 253959) (lf 253959)) (lf 15906250925) (lf 12470404363979179180050) (lf 2056315)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 121510733455517) (lf 3227907)) (node (node (lf 6375612447) (lf 16108044394) (lf 6375612447) (lf 6375612447)) (lf 17248542881) (lf 15973531814) (lf 3375413)) (node (lf 1368103) (lf 12175256455500821782594) (lf 1957999) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 101716168335525) (lf 6241755205) (lf 17114718383)) (node (node (lf 663569) (lf 14630469639) (lf 663569) (lf 663569)) (lf 12819226795) (lf 14899937478) (lf 1711436586065690716)) (node (node (lf 101715094462613) (lf 12080185396) (lf 101715094462613) (lf 101715094462613)) (lf 4228358171) (lf 17114587343) (lf 3244303)) (node (lf 2214830105) (lf 5570650179) (lf 61030076604459) (lf 3342661))) (node (node (node (lf 319495) (lf 1105925) (lf 319495) (lf 319495)) (lf 7181000739) (lf 6376005711) (lf 974931)) (node (node (lf 10403111059) (lf 11274616849) (lf 10403111059) (lf 10403111059)) (lf 16174686377) (lf 104576584825607806998102042) (lf 14093884496544902529118)) (node (node (lf 120407194820755) (lf 16912449590) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810925) (lf 7181459491) (lf 3162395)) (node (lf 11476983971) (lf 97926090784102505085681668) (lf 59930565189677) (lf 3342675))) (node (node (node (lf 1417361) (lf 1089608) (lf 1417361) (lf 1417361)) (lf 4094042157) (lf 1712209) (lf 25233924214)) (node (node (lf 117108257235091) (lf 1966097) (lf 117108257235091) (lf 117108257235091)) (lf 33538661834773) (lf 68725718605909) (lf 141304358969585)) (node (node (lf 14832345243) (lf 139652204838996) (lf 14832345243) (lf 14832345243)) (lf 69823216672815) (lf 129757943210148) (lf 3408169)) (node (lf 125905424130211) (lf 1695943) (lf 132507057823949) (lf 3195235))) (node (node (node (lf 647199) (lf 17046741118) (lf 647199) (lf 647199)) (lf 8707709976289488486564) (lf 46734814781461) (lf 1024123)) (node (node (lf 10256524826167014998022) (lf 16107372568) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 846776247694688404) (lf 139103053717661) (lf 3350935)) (node (node (lf 4228112407) (lf 16644964472) (lf 4228112407) (lf 4228112407)) (lf 17248526513) (lf 16712081641) (lf 3506485)) (node (lf 30239724199971) (lf 120410282221763) (lf 1648386740299874350) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3506547) (lf 155655) (lf 155655)) (lf 11745419427) (lf 129207314768067) (lf 17114734831)) (node (node (lf 1302663) (lf 10201653272) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 1531274456545656852) (lf 1007723)) (node (node (lf 711652314142883974) (lf 11274731560) (lf 711652314142883974) (lf 711652314142883974)) (lf 93696104730988573316399126) (lf 6376087631) (lf 3547567)) (node (node (lf 12819112095) (lf 139654889193596) (lf 12819112095) (lf 12819112095)) (lf 1153025970829459632) (lf 136904835899561) (lf 3473719))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (lf 128105521160357) (lf 14832738507) (lf 141303419347177)) (node (node (lf 1204243) (lf 15704580202) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 14564368537) (lf 139105067180253)) (node (node (lf 7969822186296669536392) (lf 16107601972) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11585104751533025017898) (lf 6376005665) (lf 3195157)) (node (lf 725166411895472272) (lf 111063963566275) (lf 138004750246123) (lf 3490121))) (node (node (node (lf 1630343) (lf 1089553) (lf 1630343) (lf 1630343)) (lf 95669055742114) (lf 100949364644900102929465414) (lf 811091)) (node (node (lf 29138736029715) (lf 1187894) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 1126021967399051466) (lf 140204578824415)) (node (node (lf 2214830107) (lf 15704342600) (lf 2214830107) (lf 2214830107)) (lf 16980091053) (lf 55531981545509) (lf 3211553)) (node (lf 29139809902627) (lf 125908377247941) (lf 13429720636300764741676) (lf 3490133))) (node (node (node (lf 1417373) (lf 15301640197) (lf 1417373) (lf 1417373)) (lf 90673421238059478307651620) (lf 132505178595533) (lf 141303956054201)) (node (node (lf 117108525703317) (lf 16912621692) (lf 117108525703317) (lf 117108525703317)) (lf 1387137825643986964) (lf 6241820701) (lf 17249050865)) (node (node (lf 14832345237) (lf 138553095848026) (lf 14832345237) (lf 14832345237)) (lf 12819341497) (lf 16040927399) (lf 3195179)) (node (lf 125906229469349) (lf 1477224663142154248) (lf 139104127590573) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (lf 10920688686960707141640) (lf 1053962173263995074) (lf 140203907735727)) (node (node (lf 1695903) (lf 12080701492) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 121510330671253) (lf 16980599003)) (node (node (lf 18143619768329) (lf 125355600674856) (lf 18143619768329) (lf 18143619768329)) (lf 101716973658265) (lf 8523603999) (lf 3195149)) (node (lf 14966579355) (lf 1153024871049330848) (lf 61030211084363) (lf 3440955))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (lf 8560081976655523119240) (lf 15906513101) (lf 9445818464107210014896)) (node (node (lf 5570207763) (lf 16644104312) (lf 5570207763) (lf 5570207763)) (lf 11879702701) (lf 1794139) (lf 1153060609606910172)) (node (node (lf 6107144219) (lf 589878) (lf 6107144219) (lf 6107144219)) (lf 11585104751532353863706) (lf 1585318752055590944) (lf 3227927)) (node (lf 6644080675) (lf 55530236715075) (lf 1126030764565946538) (lf 3342667))) (node (node (node (lf 756683911430455428) (lf 11274616837) (lf 756683911430455428) (lf 756683911430455428)) (lf 128654538793122) (lf 13893198023) (lf 2056371)) (node (node (lf 46731190542357) (lf 14228267092) (lf 46731190542357) (lf 46731190542357)) (lf 3691405331) (lf 1126021967331803290) (lf 1153061709118554302)) (node (node (lf 4093911069) (lf 17046683720) (lf 4093911069) (lf 4093911069)) (lf 1135011022027194524) (lf 13134568224772871192612) (lf 3178789)) (node (lf 55528357437477) (lf 8412670172895966150788) (lf 132507057873069) (lf 3440987))) (node (node (node (lf 253969) (lf 1966085) (lf 253969) (lf 253969)) (lf 15906218155) (lf 5704933395) (lf 140754200232120)) (node (node (lf 7822122132367603810436) (lf 98966247473176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 99517816152213) (lf 68725718556701) (lf 3187075)) (node (node (lf 2214846491) (lf 136354743648356) (lf 2214846491) (lf 2214846491)) (lf 12819308705) (lf 15973810342) (lf 3178801)) (node (lf 8412526037914533249156) (lf 58829979623499) (lf 9298240007368015970476) (lf 3441003)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (lf 1333091880732508168) (lf 7315497035) (lf 140203773485263)) (node (node (lf 139273) (lf 1105992) (lf 139273) (lf 139273)) (lf 12819243183) (lf 120960574849172) (lf 1144052860663447770)) (node (node (lf 1261025489527685128) (lf 138549740404776) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711622825) (lf 14967070879) (lf 3326221)) (node (lf 8191210140627843104918) (lf 6644342851) (lf 59930564976683) (lf 3547567))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (lf 1400875) (lf 1695823) (lf 9445818463007429755056)) (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (lf 11879686313) (lf 104576584825608357357961242) (lf 1153060608667254972)) (node (node (lf 87421711769747) (lf 15704342582) (lf 87421711769747) (lf 87421711769747)) (lf 8389107765) (lf 6778806339) (lf 3424537)) (node (lf 11208532131) (lf 55530505183301) (lf 1941613) (lf 3162451))) (node (node (node (lf 368669) (lf 442373) (lf 368669) (lf 368669)) (lf 4094009387) (lf 16040714439) (lf 8523800631)) (node (node (lf 83418980732527781374738436) (lf 15302008932) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12148170899) (lf 8389369947) (lf 141304359002361)) (node (node (lf 10805813403) (lf 16107864148) (lf 10805813403) (lf 10805813403)) (lf 8523341879) (lf 128108474179749) (lf 3227943)) (node (lf 88255274378863047984037892) (lf 1468216364241534982) (lf 139104127639757) (lf 3440993))) (node (node (node (lf 385031) (lf 16912449541) (lf 385031) (lf 385031)) (lf 12684992677) (lf 1744981) (lf 8523849851)) (node (node (lf 30238247673875) (lf 119856968712216) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163571364) (lf 139103053766861) (lf 3252619)) (node (node (lf 2080595991) (lf 136355146301546) (lf 2080595991) (lf 2080595991)) (lf 12685090993) (lf 16175145189) (lf 3391797)) (node (lf 25841275035683) (lf 12175328513094859710530) (lf 69826438324303) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 7315497029) (lf 9372026984762365821102)) (node (node (lf 1187977) (lf 14630838362) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 14899937430) (lf 1711436586065690684)) (node (node (lf 88520954912905) (lf 116560312827956) (lf 88520954912905) (lf 88520954912905)) (lf 4094058523) (lf 17114587295) (lf 3260687)) (node (lf 10625473221738958618640) (lf 6644392003) (lf 109412288176133265261609034) (lf 3227975))) (node (node (node (lf 581639) (lf 1089543) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 7449747535) (lf 974899)) (node (node (lf 12013723795) (lf 11275477032) (lf 12013723795) (lf 12013723795)) (lf 8855234388183685070992) (lf 122610379350219) (lf 14093884496544902529086)) (node (node (lf 86871888846994) (lf 17046683702) (lf 86871888846994) (lf 86871888846994)) (lf 68723570810909) (lf 13060772240729089523746) (lf 3195163)) (node (lf 12013854883) (lf 97926681079912863791333380) (lf 68726792478797) (lf 3375445))) (node (node (node (lf 1679505) (lf 14227767301) (lf 1679505) (lf 1679505)) (lf 7315267629) (lf 5436465229) (lf 25233924214)) (node (node (lf 99516339626131) (lf 1966225) (lf 99516339626131) (lf 99516339626131)) (lf 29140480991253) (lf 51133398294557) (lf 17249067257)) (node (node (lf 10805813397) (lf 125358956118106) (lf 10805813397) (lf 10805813397)) (lf 69823216672799) (lf 127558718357668) (lf 3424553)) (node (lf 99517413499043) (lf 40136939708425) (lf 132507057823917) (lf 3309923))) (node (node (node (lf 9961593105864873607174) (lf 139271) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 1531274456545771588) (lf 8523833451)) (node (node (lf 10256632915856606773254) (lf 136349643374616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 846777897163456660) (lf 995415378645057692) (lf 3416479)) (node (node (lf 6375596055) (lf 16913399932) (lf 6375596055) (lf 6375596055)) (lf 17248526497) (lf 16175145129) (lf 3522869)) (node (lf 10846892702916925472774) (lf 129207314784459) (lf 16175194347) (lf 3359091))))) (node (node (node (node (node (lf 286727) (lf 3539315) (lf 286727) (lf 286727)) (lf 783718705347707014) (lf 981897982156300482) (lf 16175194319)) (node (node (lf 1433735) (lf 11274616839) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 121510599237829) (lf 1007707)) (node (node (lf 1253401) (lf 11274879016) (lf 1253401) (lf 1253401)) (lf 12416622761) (lf 8523604059) (lf 3383707)) (node (lf 14966595743) (lf 1153025970829459616) (lf 136905372803241) (lf 3522871))) (node (node (node (lf 73733) (lf 3506557) (lf 73733) (lf 73733)) (lf 128105521225897) (lf 15906480331) (lf 132507057660081)) (node (node (lf 1543675923) (lf 1966087) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 16711884953) (lf 139105067049149)) (node (node (lf 7969822190145161576584) (lf 136351522422836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11585104751533025017882) (lf 6241787937) (lf 3227925)) (node (lf 1335331) (lf 1613893) (lf 131407546245323) (lf 3162443))) (node (node (node (lf 40134926082057) (lf 1187973) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 14027448523) (lf 811059)) (node (node (lf 46730922074131) (lf 589841) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 999920078253801626) (lf 140204578693311)) (node (node (lf 1946378261) (lf 1966152) (lf 1946378261) (lf 1946378261)) (lf 16980091037) (lf 1603340847750594628) (lf 3277089)) (node (lf 55528088969251) (lf 954875284410613892) (lf 132507057873125) (lf 3539285))) (node (node (node (lf 1679517) (lf 15301910628) (lf 1679517) (lf 1679517)) (lf 11879686315) (lf 114912791199888) (lf 136904835801273)) (node (node (lf 117110136316053) (lf 17046683665) (lf 117110136316053) (lf 117110136316053)) (lf 11363464594523139899412) (lf 8389369933) (lf 17249018097)) (node (node (lf 14832607389) (lf 139652607492186) (lf 14832607389) (lf 14832607389)) (lf 12819341473) (lf 15637995687) (lf 3260715)) (node (lf 125906229502117) (lf 1477224663142137864) (lf 9298240007368016167116) (lf 3539301)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732508196) (lf 1679437) (lf 17114718443)) (node (node (lf 1695919) (lf 442375) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 120960776315076) (lf 17114816747)) (node (node (lf 18143619751945) (lf 128654135607336) (lf 18143619751945) (lf 18143619751945)) (lf 136901614280873) (lf 69825364451407) (lf 3244301)) (node (lf 12819095703) (lf 1597507) (lf 61030211084331) (lf 3506491))) (node (node (node (lf 1122437) (lf 3408255) (lf 1122437) (lf 1122437)) (lf 8560118005452542083208) (lf 14832738501) (lf 8892402629997261095088)) (node (node (lf 1812127763) (lf 16912449543) (lf 1812127763) (lf 1812127763)) (lf 11879702697) (lf 51133398278171) (lf 1153060609606910140)) (node (node (lf 6107160603) (lf 14227767350) (lf 6107160603) (lf 6107160603)) (lf 1548349) (lf 193520355377184) (lf 3277079)) (node (lf 2886000675) (lf 46734412128323) (lf 1071986469458493610) (lf 3457359))) (node (node (node (lf 237585) (lf 11275378728) (lf 237585) (lf 237585)) (lf 1417261) (lf 14966972619) (lf 2048178)) (node (node (lf 46732801155093) (lf 14630469649) (lf 46732801155093) (lf 46732801155093)) (lf 417827) (lf 1810525) (lf 1153061709118423230)) (node (node (lf 4093878293) (lf 119860995244116) (lf 4093878293) (lf 4093878293)) (lf 1564735) (lf 1603340847750348836) (lf 3195173)) (node (lf 55528894308389) (lf 1026937276964839556) (lf 139104127639781) (lf 3490139))) (node (node (node (lf 385041) (lf 1966213) (lf 385041) (lf 385041)) (lf 11879686309) (lf 6107586627) (lf 136904768684216)) (node (node (lf 7822230220957683957892) (lf 10200989720) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447573) (lf 121510733455565) (lf 3195139)) (node (node (lf 2214846487) (lf 138553766936676) (lf 2214846487) (lf 2214846487)) (lf 17248542905) (lf 15570878630) (lf 3211569)) (node (lf 8412526040113556504708) (lf 58829979639883) (lf 9298226494919463764140) (lf 3457387)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (lf 1333091880732491784) (lf 5436448837) (lf 140203773485231)) (node (node (lf 270353) (lf 14227767303) (lf 270353) (lf 270353)) (lf 16040468655) (lf 14967054535) (lf 2072701)) (node (node (lf 1261025489527668744) (lf 139649252048936) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711622809) (lf 140202699612367) (lf 3162383)) (node (lf 1318945) (lf 5570617411) (lf 61030076801099) (lf 3195205))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (lf 7181017131) (lf 5436465227) (lf 1007735)) (node (node (lf 10403094675) (lf 10200743953) (lf 10403094675) (lf 10403094675)) (lf 132503030833321) (lf 104576584825608357357895706) (lf 2089087)) (node (node (lf 120407194837147) (lf 1966134) (lf 120407194837147) (lf 120407194837147)) (lf 8389107757) (lf 6778806307) (lf 3490073)) (node (lf 11476967587) (lf 55531042054213) (lf 68726792478821) (lf 3227987))) (node (node (node (lf 9887797121271134814212) (lf 1089590) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315234859) (lf 16040845519) (lf 2039929)) (node (node (lf 83418980840616371454885892) (lf 15704342545) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 98968060313746) (lf 6241869853) (lf 141304359002353)) (node (node (lf 10537361557) (lf 136353669906516) (lf 10537361557) (lf 10537361557)) (lf 8523341871) (lf 130307497435301) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 13893165251) (lf 139104127639725) (lf 3490145))) (node (node (node (lf 647175) (lf 16912523388) (lf 647175) (lf 647175)) (lf 15906218149) (lf 51132995625029) (lf 8389615723)) (node (node (lf 30238650343447) (lf 125354526933016) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571348) (lf 139103053766813) (lf 3260675)) (node (node (lf 4228112411) (lf 138554169589866) (lf 4228112411) (lf 4228112411)) (lf 17248526521) (lf 16712016101) (lf 3424565)) (node (lf 30239321546787) (lf 120410416455883) (lf 69826438324271) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 101716705222821) (lf 7315628109) (lf 141303419363565)) (node (node (lf 1319057) (lf 15301640199) (lf 1319057) (lf 1319057)) (lf 12819226791) (lf 14497136790) (lf 1711436586065559612)) (node (node (lf 119307817394325) (lf 119858847760436) (lf 119307817394325) (lf 119307817394325)) (lf 4093992987) (lf 1144036915530023070) (lf 3293455)) (node (lf 10805829789) (lf 13356277955) (lf 109412288176133265261609002) (lf 3408201))) (node (node (node (lf 1122439) (lf 1106053) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 7449731147) (lf 1007715)) (node (node (lf 12013756563) (lf 12080021521) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 138003676373211) (lf 14093884496544902398014)) (node (node (lf 119857371906203) (lf 14227767368) (lf 119857371906203) (lf 119857371906203)) (lf 12685058221) (lf 1876069) (lf 3244315)) (node (lf 12013887651) (lf 117111747289283) (lf 68726792478765) (lf 3391829))) (node (node (node (lf 1286277) (lf 14228168788) (lf 1286277) (lf 1286277)) (lf 4094009381) (lf 5436465225) (lf 25233924214)) (node (node (lf 117108525670547) (lf 16643981329) (lf 117108525670547) (lf 117108525670547)) (lf 33538661720085) (lf 68725718605853) (lf 17249067249)) (node (node (lf 12684894365) (lf 128657491050586) (lf 12684894365) (lf 12684894365)) (lf 17114325167) (lf 129757741613220) (lf 3457321)) (node (lf 125906229436579) (lf 1477224663142154308) (lf 139104396091597) (lf 3375461))) (node (node (node (lf 1302673) (lf 1187847) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 1531274456545771540) (lf 8523833435)) (node (node (lf 10268893331) (lf 138548666662936) (lf 10268893331) (lf 10268893331)) (lf 11437512784544503578662) (lf 1135028616763637916) (lf 3449251)) (node (node (lf 6375858207) (lf 17047617662) (lf 6375858207) (lf 6375858207)) (lf 12416589985) (lf 16712016041) (lf 3359031)) (node (lf 10846928735012479320070) (lf 120410416439491) (lf 140203907735787) (lf 3391859))))) (node (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (lf 1384489) (lf 1053955576194228418) (lf 16175194287)) (node (node (lf 1695879) (lf 11275395112) (lf 1695879) (lf 1695879)) (lf 4228243499) (lf 121510599237781) (lf 17114833147)) (node (node (lf 18143619768341) (lf 116559507521576) (lf 18143619768341) (lf 18143619768341)) (lf 12416622745) (lf 6376087583) (lf 3178761)) (node (lf 10671579287) (lf 1153025970829394080) (lf 1117024664621449384) (lf 3359035))) (node (node (node (lf 172037) (lf 3539325) (lf 172037) (lf 172037)) (lf 6789194545579406164104) (lf 14027432133) (lf 141303419314353)) (node (node (lf 1812111379) (lf 1966215) (lf 1812111379) (lf 1812111379)) (lf 26941189365801) (lf 136903762026649) (lf 141304224653533)) (node (node (lf 7969822190145161560200) (lf 138550545711156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11585104751533024952346) (lf 193520355475536) (lf 3277077)) (node (lf 2617548835) (lf 42336097181763) (lf 138004616011947) (lf 3244363))) (node (node (node (lf 79791760533807327459983364) (lf 10200743941) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128654538801323) (lf 14027448519) (lf 679987)) (node (node (lf 46732801122323) (lf 1187912) (lf 46732801122323) (lf 46732801122323)) (lf 450611) (lf 1126021967399051418) (lf 140203773386943)) (node (node (lf 4093878299) (lf 16643981384) (lf 4093878299) (lf 4093878299)) (lf 139100905971885) (lf 1603340847750594596) (lf 3391779)) (node (lf 55528894275619) (lf 1026932878448541828) (lf 139104396091627) (lf 3359067))) (node (node (node (lf 1679533) (lf 15704342533) (lf 1679533) (lf 1679533)) (lf 11611234469) (lf 6107603027) (lf 140754200363224)) (node (node (lf 117110136348821) (lf 17046839422) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136010772) (lf 8389369885) (lf 1157564759124410608)) (node (node (lf 8117414157133615939732) (lf 128658162139236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 17248542909) (lf 16040648871) (lf 3309867)) (node (lf 6641602578041397330052) (lf 1663051) (lf 9298240007368016167084) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 5436448843) (lf 16040943823)) (node (node (lf 927837191354318982) (lf 1105974) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 120960776315028) (lf 17114816731)) (node (node (lf 1261025489527685140) (lf 16107503656) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614280857) (lf 14967070927) (lf 3260685)) (node (lf 14966579351) (lf 4765294659) (lf 59930565173323) (lf 3522875))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (lf 8560118009301034123400) (lf 15906480325) (lf 9445818464107209818288)) (node (node (lf 5570224147) (lf 16912539772) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 50033349713947) (lf 1153060609606779068)) (node (node (lf 6107127827) (lf 14630469686) (lf 6107127827) (lf 6107127827)) (lf 4094074925) (lf 193520221159456) (lf 3375385)) (node (lf 6644129827) (lf 55531042021443) (lf 1126029664986939562) (lf 3178833))) (node (node (node (lf 368657) (lf 12080021509) (lf 368657) (lf 368657)) (lf 3288703019) (lf 16040714443) (lf 8523817079)) (node (node (lf 46732801187861) (lf 14630920282) (lf 46732801187861) (lf 46732801187861)) (lf 417811) (lf 6241869909) (lf 1153061708313116862)) (node (node (lf 6241361941) (lf 125358553464916) (lf 6241361941) (lf 6241361941)) (lf 4228309039) (lf 130307766132933) (lf 3227941)) (node (lf 55528894341157) (lf 1630279) (lf 130307900350669) (lf 3318163))) (node (node (node (lf 647185) (lf 16643981317) (lf 647185) (lf 647185)) (lf 12685025453) (lf 6107586579) (lf 1153058409375531192)) (node (node (lf 7822230220957885309060) (lf 10201137176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101716973625493) (lf 139103053766869) (lf 3219847)) (node (node (lf 4228128799) (lf 139653278580836) (lf 4228128799) (lf 4228128799)) (lf 17248542897) (lf 130857454583974) (lf 3309873)) (node (lf 8412526040113757855876) (lf 58829979607107) (lf 9298240007367613317292) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 7315529805) (lf 17114718415)) (node (node (lf 401425) (lf 14228185172) (lf 401425) (lf 401425)) (lf 11745452199) (lf 14564253847) (lf 68726792364093)) (node (node (lf 88520954929301) (lf 12080037940) (lf 88520954929301) (lf 88520954929301)) (lf 136901614182553) (lf 140202699612319) (lf 3211535)) (node (lf 2214846489) (lf 6644359235) (lf 61030076801067) (lf 3227973))) (node (node (node (lf 188423) (lf 57349) (lf 188423) (lf 188423)) (lf 7181033515) (lf 5436465223) (lf 974947)) (node (node (lf 12013707411) (lf 10201735192) (lf 12013707411) (lf 12013707411)) (lf 16174686381) (lf 104576584816600607743361050) (lf 69826438225983)) (node (node (lf 120407060603027) (lf 16643981366) (lf 120407060603027) (lf 120407060603027)) (lf 8389107741) (lf 7181459523) (lf 3522841)) (node (lf 12013838499) (lf 55531042086981) (lf 59930565189709) (lf 3277139))) (node (node (node (lf 1286289) (lf 589829) (lf 1286289) (lf 1286289)) (lf 3288703013) (lf 8781650092566125297862) (lf 25233924214)) (node (node (lf 99516071190675) (lf 15704662122) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 51133398294605) (lf 17249067261)) (node (node (lf 12684861595) (lf 138552693194836) (lf 12684861595) (lf 12684861595)) (lf 8523341855) (lf 129757943210180) (lf 3375401)) (node (lf 99517145063587) (lf 1630403) (lf 139104396091621) (lf 3514795))) (node (node (node (lf 385055) (lf 17046683653) (lf 385055) (lf 385055)) (lf 15906349229) (lf 51132995624981) (lf 8389615707)) (node (node (lf 30238650327059) (lf 128653061865496) (lf 30238650327059) (lf 30238650327059)) (lf 828761849185206420) (lf 139103053717709) (lf 3326211)) (node (node (lf 6375596059) (lf 139653681234026) (lf 6375596059) (lf 6375596059)) (lf 12685025441) (lf 15638241449) (lf 3473717)) (node (lf 30239724216359) (lf 129206509478091) (lf 1648378493627121710) (lf 3309935)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (lf 97318121808009) (lf 14027432139) (lf 132507192107185)) (node (node (lf 1450129) (lf 15301927012) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 14899789974) (lf 14020088513050138345532)) (node (node (lf 6789122479188201341064) (lf 125356405981236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228276251) (lf 6376104017) (lf 3326223)) (node (lf 10805829785) (lf 13624713411) (lf 109412288167125515646877738) (lf 3424585))) (node (node (node (lf 1237127) (lf 139269) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 7449731143) (lf 1007699)) (node (node (lf 801725406134829203) (lf 12080783412) (lf 801725406134829203) (lf 801725406134829203)) (lf 3691421747) (lf 121510733373595) (lf 115457101795695841518534718)) (node (node (lf 119857371898002) (lf 14630469704) (lf 119857371898002) (lf 119857371898002)) (lf 12685058205) (lf 59930162520133) (lf 3277083)) (node (lf 801734203301724323) (lf 125907840311491) (lf 68726792429645) (lf 3424597))) (node (node (node (lf 1417349) (lf 14630469637) (lf 1417349) (lf 1417349)) (lf 7315234853) (lf 5436448841) (lf 3080313)) (node (node (lf 117110136283283) (lf 16644186232) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674136125476) (lf 6241820749) (lf 141304224751857)) (node (node (lf 14832378013) (lf 16107913306) (lf 14832378013) (lf 14832378013)) (lf 17114325151) (lf 1062977070777794724) (lf 3522857)) (node (lf 99517413531813) (lf 12101424440460528091144) (lf 139104396091565) (lf 3391845))) (node (node (node (lf 1433745) (lf 1187975) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 1531270608053633044) (lf 1040507)) (node (node (lf 10671562903) (lf 139648178307096) (lf 10671562903) (lf 10671562903)) (lf 11437512784544503578646) (lf 1135028616360984732) (lf 3482023)) (node (node (lf 10805829787) (lf 138555109113976) (lf 10805829787) (lf 10805829787)) (lf 17248428193) (lf 136905372803301) (lf 3408183)) (node (lf 11342766243) (lf 129206509461699) (lf 132507192090831) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fda576c235047212cc258812b025e0fbc1f589a295d727fc2a347a5902e1e92574c39f08420f2a528c6e315ce28542ee8a5095cf1abc35684f9153d2b96339869d10361c14414899495c702ec0814a15868a2852570c42b084e155a56fc607040615aa55bc3d9156d2b7609a84c495b710b41e24ad9803e0f5c2b4856d0c0e081256bc42d07952b56303863095a32b342f085e315a12b4e56685df0bba2b464d58069159f0d143574acd8d561ab41a189aa9597011408a4ac989422562563c6870d1626042828960935713d44d54ac586ba182c3674ac386820bd2560c6030ad12afe3278656957b2abc23f4a7b82be10c453d4abb856608c255cc65114351e863fc87a0956f18142b44ab58b66155a559ca130d712ac60f88570955f197c556ca0510152a4e2808528950709cc0344a67894a291e18a866a94570c3c3354a21894a19aa3b9c6990dff27ec40d46f3894a19b221dc6f310dd000621d86350de621bc32d843b01e21bcc4378027004a204c3808735022a05b442986350cb619040828029004e0094405881110261bec37f87010ee61cd41718115109e19fc43b8a67000110ee379886f08761c7e01480270e3e18ec50ec2e30ee6215e37d88399016197a38fca1d148d10ee38f8852887310e421d471f81e21bcc437884f01ea2a4c0828027004a1c7c43b8a83022a194432d88110dfe00060ca88411072008c4358857000201244258305057215ec1c4822f06ba2882000c7a10ca210dc51581f700012a0e3288a8294470c145114a938e3e21dc533c6dd10d527be015802715591c7e01280270de621bc53688130e021cd408a88110dfe1e84404870510521944078871f13bb0d4c35e4837860a0ae41c0471f805600942808523093e0f3c54946f980f61be438f47e386660c923e1c2d10c991bce37988370942216c3e18841005600a401380230906133427084cf10e6217c34586af0d560cb41a08345068616cc427806905ce178423f877710c6190c37f87e30a951f0e3e187010ef2214c533866913de0c2415f884e906f1bcc07888368a4b14941f24837950a213c42982bf13ba1bfc3bb883693bb12741e7802b004a2772556c4e109052aae348864c955317640344aa786821aba3afc81504221c0e381875e954b1714316475b901e1d6a551ca9d0d39280e2be8a02954328344e74a9f8bba29ea54ec98d0ee92a6e4c687be953329f43ac4a978a322a5630b86c895270f7c42b4a918e6a1c04409865e951f00a40138025022a0b9c5408730951b0a740474a8b8dfa1f4a4d6c9ad10512a262bc86668a1b14342f986be950f1424296843b88761ae2542c3090cd52a0e39a87011026196a540c81f0ee527be014802713dd20de0148027106e19aa531ca630ee129fe3ce8a7d903e1f7a53dc5df00d129e632d8a77822a29d64098a738fae1cd2538c6fd10191ce640b873894df1bf4406865894db194432d4a6b8d7a110435d4a6980f604c438b873b90321cea533c57910d5299632d89fd0d79298e38288290d79298615c838894bf0f0c034475d8dfe1d7252ec50f0802132a52dc5e300d1296636d8a578afa2956189866894a7180c3654a5189ee1aaa527c69d149b202c525c81f103929262ba8568948f1dcc4f44a4593f61dc2521c4a10cd92906250866a947f1284189866c947b128451dc5750cd928a63be8705145128e61848668946f0bf451ac99d0ee128ce36d86689463141435e4a2f8a02126a516c2c705f928ae0148025042219744f8c9f10eb928a63ab8210944f144c24f4a258efa1c14404865e94470ae41c54a21908220e451085190a36023a510c8411072127c1ec8567011e0d7c3674a1f8be215aa50ec6fb1437202c32d477b8e061dea50cc313057208ba50bc5d70c6528561a18068942727f432d4a118e021f0a507c6e10cd5283623f8a0b8fc61fe43e04a0985c6281e3e187d70ef1281640f87bc94070c343364a0185c615244ffc9b10eed27f640489fb905620a24fcc549136a19724fbc511093d27d6269869c93e71e844f8c7f910211d4e403875293df20dc33449ed86461e1e382878693d71b5c35549e98582279e014802705c520de18482e3109d1e8e250879b8aea199a379c6e510d5000641f802b004a000441b807b0e321bcc3cd865f07a6204c1f087010f4527962e689e38d121ab24f0c3090dca19a24efc8070f3527763d083e110ad276e301863093b319744d9c9b30ee5275e03d87150dd61dac15444378056009421b49d586820e2a4e9c3410d5910de1f0843707c91d963fa876493a30b0419982de939f0ed42a449cd8786122417c833f13970cf403449c98d02119c32449b9884626e24e3c4a1093527162ad8559085e176c03449c38ab6156421783c49377114c4dd49c18c32114c04749bf8bf616c24dec64f0d751f9e41587e693770a8404749b9884a1aaa4dbc6090daa1b224dac7df1367207c4054993932600324d8c6ff0fc526be37d877305c126b638287ba935713cc03449a98e2e269e02a86ef8dde1c2a4d2c6e90019268e00680550dd2205c38449a1902e1ba24cfc809133b20ac3be499b8baa174c03449998802265e28a84c2932b194c1a986ba932701ec37688190e2d264638b807a931f1a644c6c6fd1041262e1cf85a89313075c17b498781ca12424c2c02f016a055409d807d00d1) (ReplayFast.packedGroup 6 0x2fa4d0c8d70bfa18ba310c00d13421d02243cb5b11862d1c3108b1311c6239c243850116ba2d3c46f4b5d89422a4c333411980fa21fc08c80b302052d6e5ad8b1711bd2d6e31088c3168e2c4c47188e70a022d3e32c8673169d2d661a6832d07012d5e37f869c96ab1bfc35c4b478c42239c243864f11be1284591c8db163b15e437286669627121c040807d09de147250bc7d30dfb1bf4406865e8c43188446d46fb81821bea3efc75b0fa51ef606f82f88c431ef446f86210ca2230a3dec05700b6144427e86d5090e1c262508a888df70e9424846218102016c288805709fa1b5459f840911ae1a1c050809f0c06285c31785b30bae234c29888290af6237c45d865d10161bec3ef85470a8a07341d288bf16461932243c05b00ae121c28884fa890f2d1c465850100b6015c27d84bb097a236c24385c70142027c31085fb0c5d1bae2528a2a8c431bac2e386210b511bae2fd8a16890f239c375848711ad1bae32988c2890f239c33d84cd10fa210404884870d721af42f8828f0be620a446f86571016203437d86fd0f7a1f7c3e9852902de01ec38a86eb0e12285c2b988d3118e14c459283b5139e2bfc241825f0292015250bc0a1013e18c4353862c9053028404f86df0e0b15e431844878142027c414882d0e0a1bec3ee88090cae237c36f848711a615fc50b44878af214c42c48b1d0cce121c589854a96a7195c5a7cb4f10112d465458656969f1c1441489dc969b03341714b4b901e1e024ffc1cd05be27fc4e74af995f219725a4c09f013a01fc03e8361070d2d1e02d805709fd2d1612185b09687016442281b703cd2d06354838695172a2c4064b3f8142027c2fe85c70c5d2cf61da847a967717c43164a35946a0bfa58ec5b5163a1b7c4714b39861a19a259bc4a111bd2cd655f88de966720a438287dd0a8d2cc632d880b0df61f7c2a34b2d8a62151a590c40709952c6634386d50d592c562a3885790ae1f7a374c6e911be2c5418983091176073445f4b158dd2237c58a8669162f1b9446d4b158dd2237c549c57911b5276e16382fe931b26343f046e990ae121a311c3b30a89121e4ed88bb039a22fc3118307162e276c45d81c50396073440e87fd0fbe070446b848711961ba447187018cea16d427086988dd307043ef87fd103a276c45d81cd0396071458b8623090e232c45b88df117e1ef446b808100b6015c422870101820bb4075801d014602d42038b2510fa2104048865f101a1bf43e98b15075e003437486eb0e120154271819908fa119c467868b1526132a58ac5310a8a2c842d984cd099e1ac434588ce8e03235c3ef8b1713b622ec0e087fd103a07340e581c5090e232c45b88bf0f7a14f438083a51642133458a47018fbe2c5c4ed88bb03821ff440e81cd0396071424388bf0a7a1c0458ac34100b6016417c864b0d5e1ac437185e88e03276c45d81cd117e0704040807d10fe016c02b84fb165a12ec20383a106820be4571849e890f22dc45d88df117e230c32888c7008a235c2988b31162a12242438b1911c61c042a288db0b661b8c359470187660eac3804b198a6219d42da86990a8a10641d58b18962b235c29882f9162a18fc59988e30b6a1a642a284cd074a124a599c64b11ae14c459983a5090a15142d986b09667020402d8493164613bc2044b31865a0d044718b2f8cea16d434d4b2d96462ca61a082f8964721fc42282d105a6008439ac3d707451c0643e88410122124c060865f10261c0439a8115164606644d14b239646044258cc87d1082024433a8b18964703cc461462393b622ec58b88df039a22fc0e281cb103a1f7c0e088d70a6221f442080910c46238c33a85b50a8a0e9459488b71646231c02283b307562c6658c865f0d32015440984cd0e121c0424986eb0e6a03043748111118603cc0064b239652232c591832d09c21a7a594c4a3118e2bfc465462393b622ec0e688bf038a072c3ef87bd0382235c43e88410122188c45b84a3118e232c1da8b2516520304241847f09c62cae234846b13452ca61a082fa8c47276c45d81cd117e070429e8b29068201fc43f805b00b20bcc17d864b05a2121c35782050d6217a430e86230ad52ca608281cd117e07041a08b22964f0b441698020964b14c42db83b70a892c8e02b884505e60bec16980ea964314c42a2848308f616dc5904b178fbe235c2988b130a8a16cc2da88e3162e236a590c46916351cbe3be882b0e5d2c7e25088ca963b028404f8afa963721f44208091018a032c4d14b1989ce1a6258bc0a1013e1b7c2bc8632962b0af4341864893b7070404f809b13b6237c2be831304612c4e25088c7076a232a588c2fd0f021bf441786ba93b7276c46d46ed90321bb2587c2c7060126a64d4807a93b715ec461865f10121c1441488d70a7a276c47380a1013e2c3c58885f10dc618c2588c67b13292c3e46b867b0a7a028404f805b00b217b431685f11329276e050809f00b6016430189db0bda18b2586c2bf05fd2c2e18682309613032417049db8142027c36a89da960f14042634b058e1201524c7c98f10192c0e199869c9603033423e4aff876a151257ec3330d35269637589a495f32be44094afb8b6618cc46d4af9942211f257bc57311a52bd606682e095e71514505847a94bb1a4452e4af18d761af4220850b15df01ec2fb871d0f9e)) (q (ReplayFast.packedGroup 6 0x1e4c3c747378f261cda3dbc7d70f99110e3fc844283631fe40d84649900a19223dac8030c911ece3ff86488f5b1fec32447699002192229dc7d90a751d263ed853a88e31edc23847478f6611c238ec7b908e11c6e3da847088871eb422142638ed2098a0d8c74903611c4e3a381b080f71c7403d470f8e3601ea02ac71300a91c3638680548def1c3c02a400d8dee003237ac6f500191bc6378800c95db1a0c57649c98a6227224e6c03313992b6600c8ad8950f193c5434a7b813a29ea5bfc64f16fd2e2600c8b8895a71b8c5694bdd8ca62f725a4c34116912fd62c18a54958b1a345a049c18dba2b124cac043138103e601b80f88553025c154419b812a066a069c02701a5035601380d487a719fc4ca41d5805207520e8c02903a1074e01481d281f700dc07d41fb807207ea0fec03903f900ee01d83d2877700ac1dd43b980560ee24dbc687136d26663488998808f0094023446181321182068c02701a12fce346864c976319cc4de49d58dc2275259fc0a117611efe2b987be8dab1b5459f4adb80662b6a56bc03315ad2b8e01f8ae2879300cc1e4404b807a012a232c0a108c903a601780e881d700bc07540ed805e03b215dc09f0575012601e8048834702740d149bb808626ea081c03f020508160208204878b00cc1e240ef805e03ba0f7c03103dd0f2e01983ca878f00cc1e343cd80660f320f6c03103d907a601881e883d700c40f541e78062079a5cfc421173d2ba60198ae897e3160c3364bef8802130a5f6c4010b5d2fae2e386ac97d310042d44be183420e2a224c62b089218ca40ec4010c1e16a23f6c7f90fd91fa640e865a8eeb203c3ba4717903e1fa2385c67317c617cc03d871710321c2c5f085bd0b76015240ec81d10152f9e061810e94f71ab453d86ae97cb17242e5806888af0f6422b47158e2a01ea5f1c4e706761a725f0c69b0d320cec19c84e500a92f7e147828d05f92f761ad8bdb8a161af25ecc0c906760b820a7c14f05c11c4602a87cf0e212f5e321854497ab134c4a6442b8c5610ac3184bd3972a0c023b6c6730d351bb6376800c8ddf0154377876c8f2f201c3cb4281850209fc17e4bd1865a2f3e06082e08f2b20643ca4bcd8cee134c34c481d903e207434d4b7f8a0a2dfa5e5c5110da12f26196869a978f0ffc1d14aa98b6616aa2f3c5db155117962f280670bcd2f1634885aa97870b1c1a983249783019403185e8977f13bc3578bbd898e130c13b8157137201a25ddc8210fa6139c34e814b0a5118d631a86411773196c4d982de976f13e427b8068976b0bdc179816101d5270e4e18bb38066156a5d8c42b08c92ebe2c28b3895e7119c57947fd8ffa19225c2c3b5127d29fe53f83e090532ebc41486870db2180c5c28a890af21b2c28d84950ade2a360208a8c975f1a1c28c89b6975b00bc01984909757119c59e4ba98942123a4e4c3b5139215144d88800974f10a431748298c0620a25d2c6cd1747063424f4ba182ae132238ac8170e292e7e1cf8406973b00bc0198492972f0b0416f4b2788f6282c2a446d38da62dca591c6750b6a1a62552c6730d311f86422887f164d1efe050809f0bf62a923c0c80f0f7d1df640787e0890f1e04243807d10fe1df446f8b9d0d162c8c2528b97093e2b8c3264b97972e2e72399c80f0e652e76591877d11be015c02d84a109fd2e6e36d866a97330d4c17f4b238efa2c8c46f4b938dca2a12578c2c105c11e7e407879e8efb2e643be480d8142027c2d9862f0c6617ec2b98b9b11ad1df646188e31726239c327865b0ce61334405880d1012207c407882b103a20bc3be86990b6619cc46d887d0142027c0488353058e265417e85f1051a18b45788573173716d44694b5b869a2d6a5cccb9311ce121c4618b97093e03c45c1864f0cb62024415877d13b51e163c98784972f236c3c0868b090e01fc02c808100b60f5c3268b8d0996101c2e385fb0b5606f41214b9581e2127a5c9c8db0c06121c3c088db0d1e2e4636e86c8971f19ec35d4b8d80fa015c5c5c0bd02752e2600e83d70206127a5c3c84510fe2c9c3264b7b86220e025a0c60d0d911e0602b805b09f6236c3c088df16f62d044674b858daa180c5b94b7f8cfa2aca5aec2d50c992cde5ad849a8f032dec5ae8b37090e2dfc3c088e716e6180c5b9866b0d0e1b34343805900b618342f483630d591e065bd8b7f090e1e025c1c35311852e062f888288f03233c282867d13aa22fc4618653057e0d4c35e882f101e1e0417f80f1138d2dfe3708b7a96fb028404f85b30b6a18b42fd88d696f7015c02d84fc96f307fc2b54b77949a197a5aec05700b62d7427e4b7596ca2c0a5b7c5750ad52d765af8b6f11b6028404f8b5c96e71a1c3644b6f96de236a556c657155a11ea5b7c5fb16dd2dc62bf863296df175c2f888cf0142027c46b86810ae6180c31988e70dbe237c327850515652db60f18b6b8aee156a557caaf08f92da62b9863296cf180c46d49d5813e027418489d48e331c6403d4b65949a195a5b1c5730aad2cde467805700b613ec27e8b3711b62d065a088e70d0e121c36a8b618c061b225a0c64f0a0a19f4537864f0142027c04e882f0d721af446d85f1069a1b8c5a04b5f8dc6236a5a0cb410c5d2d762eb862e8fab1f5c3ea4b5b81e20bfa5a7c6790d392d1e196869c960719e45814b1381e2) (ReplayFast.packedGroup 6 0x199a3a3c4710e8e20b461a889f126e12845448bb2990b0aa410a4747986a11c43a381cd0a620b0453e8a810f8e15241c882e3015607342988a7d0a9200ac2a385b90b6e2a0416086fb172e128419888a911ba1c3437882390e2607d449b4c7383460e1a3a3c96b09422a244b44471858211cc61a84710a0a256c42f88cd0a62073432c880b14fa2a043e385470a920b7c17180ab0b6e16e41c883310e8e2c12238cc35058211cc32c880b101229f454089fb0d7a227c35c835706aa17cc639895b1132233449f8531039a1c3c3d6854905c602ac1d5847098e719644058a810f7229f449882c10a6207342a382df0b66162c19683190d66133425a41f3914630d44c18965125207cc2818507188231cc4b78531058224540e688e5116221dc32c880b102229f454086fb0eba151c16f84a30b6e16e419888ff12962c140228c0f0e2a09fc10841f39252260c0f98c7393021284333857912f91bee53e8a810a921bec17141f3858225bc48a81cd11ca22c443b84730cb2202c408881314fa2a043ea82e305be31041968331065e14c464485470f8e15242d985b708de1acc3868b050de2133439287970472149c29480d3077206c422e819703e61c52451cc73190a14144b188cf12be15cc4514c898a6e11b43e34c87833614ba639cc73190b260c642897d11ce228a642c57312f931ce3d18c7312fe30d4641ca1318d532064928a1318cd31fe2688c7d88be149a63ccb9703821562639cc7318f220bc538865711be25e4451c8a30bae2adc2ab8c75078618cc50a82b7176e1aca63ccc73186a1ae42f8856907b231d463b8c7898f7156c2ab827503cd31e661a8bb298ef175c3144c7595c21192639cc350ae62ecc638c82f14e2195c4bc4c6f865e31b60e482de988713544d381c9188531ae44f893898d3204c3ea852698c71a242e685a90d561ab44dc8c6298cf227c48b4c658d12173435586ad0aae10b4631c16509f5318606684cf08f9317607a81f103ea317262fc35305fe0bf407a80f303e231760fb86f10ad615b438c85f1079e0fb422e844290b3250c42c88c71875316e3b089a50a6e08ea62cc3c10745315e223846498ab1af435c85f30b6e16e41988c5386ae0d544d44c5190e2237c61d89728ddf08443778214989f1bd439346ef84fe1bbc1544c4d913e24ba625c5790cd131262bc8922988f04bc4d14a47894e291a622c8f7116e212461d4c4389aa1344582832f172d310643c88e7187625da61fc353126621544618c3a987b026404a852c98771a2461984f909ee266c50a86ac9873233c00c8015002e1f2261bc85f113223344848961039a196c615880a986b19fc342896498671a2435586af068a266a618c72b0e3130be44f87c7105930b60cd86f70e891ea60cd83f30f521d12615c2c1140a2a043e382e3172e14cc29a80cf018e0cbc4d28b051853137c613c3b708f51e9e1f986f10f4d309644088b5028623ca611c7410335050e23384cf0a4e14a421c870f0e8a066c0a18149096611f43c087ca9843221442588b90c9e1af41ab83550cae307e267880b102628143dc87c70faa11f425984b10a6614d429380a7086a264a60ec529150e137c4d44c1b89220e7424e4c1989a6258260bc5190a36006260ac0e7067e0bd25fdcbfb11fd304e49985b51261304632b864f0ca224ea607c045042930362698964981706140d14c09840615c2603c937113e2602602c08d089a300e2d8880704853006228844d07452ffe030805d09fa2e725fec043007e12725fdc89f11d92fe633b867512b927764ee8bf792ee16d44b74bb3913e24d2569c18b027527764bb88ab12dd22ce2da8544915f1fd43e788ab8a621512453c9710b6a25a2451c0311765227e32989dc9137115428e818f0ac2127244bc2f505f60b440f4404b8136012a449c1b10f05223e007801105a9222e269895a910719e44418698910f0b4c32648838d360ccc269891c90ff134c3e4482b873e0ef4415481780360b4c40b487580ca04ea422c031005e0bea41ec043008215c2415c5a9100e17ba402c1b51009207e2d58559037a201240cc1cd13a1205e06f827385ee0bd413981e8901f0f1c24648078b5209ac2d8480584ce079a401c68b15a5008643680209003217440047ff90aa1ffa3fec8750ff91fee43887fa8ff321e43fc47f590d21fd23edc8590fb51f6642887d88faf21243eb47cf90ca1f3a3e6c84d0f991f2643087c8811f21140474791908a1e4201ec02d0079012e016804a809300b40244047812600d4023408f907a023a00cc019011d005e00b808e802b00540474021914e0082400c89700411ffe44780208ffb22bc01047fb915600823fcc8b300411fd645180208fb7224c01047d9911600823ebc88300411f3e44f80208f9b221c01047c9913600823c8c87f0041021604280208107020c010404380860082020c041004100f601e8020810f021c010403f807e008202ac79100a900363c8800c80f71f3c03d470f8fea1c3a37bc7f50ded1bd63fa86f48f531fd43d4471b900e1c6a378c8070de11d3e403874e8e57201c3954725900e1c9229dc8190a751d8e40c87628e9b20643a6472390321c8a3a3c8170e8d1d8640b87608f67203c3d947c7903e1ff2389c81f0e251ee640f87c88f13207c3c447ad90561eb23c9c82b0f8d098e3c982628f1f))) (q (q (ReplayFast.packedGroup 6 0x133c43081430f8e12c423d847d0a52001c03a85950822033c3d442a78cb220244fd82a684c730d4131895712c625fc2828c6b0a0a133c2338873115a0b04417882d10661e043d987b90faa2c0425884b311fa04ac097812d094a14ac6104263858230d413186ef0a0a142c284894d10be2264466896113c6256c61989910e321c543ca872b184a23cc0668b8505ce188458081c90f821f143d0877b05c20cc4582893f008a0ec4621c45f07c90b9e06682c10a42138c26f8b05065e072417387710ef21eb45088a7308fe2b2c1c983ba970b142c28282c108d211ac5c2889910be1bb40e1873b119a0b0406682e30ee21de43c38a1114e624fc2418acb008a0ec40cc8111134e04c407d832f178530ce1aa86bb0be217d4631895c970b233444c885f0a4211dc27184df14022e144798c25894a1e6a5c2c2e30ef224fc5398aca9403070c0e48b2a93c7141416081cd14022e1431089e2970b2804282852113c60734466889910be03346158731159624fa500c505058228044f181cd019a0b8c3bc8a11170a120a500c643039a11dc23a8a008ddf30d43778c4c97f7281c24146ef986a1ae42f886bd06aa0d5c16086ef12aa22a446e8467099e21840a189470fa61f443c087b30f7211ec25883b50b2a25ac63189728ddf30d435c85f10d7a0d541ab82c1054e119c26786ef10c2308425288f5184a318c3e987d111ee1ecc3dc8a098b2a12c2430c4cf08ce0b040668b010f761f143c9877b09660c6417046ef839a1bbc2528621184a23bc3e983b50f0211ea377c66b0c420c545fd4621819a282458042a7913e24b2131c8330faa20b43dc882f0f020b04310895510de22a446e896108ce133c28287b3160212cc258812b025e04b41f3852b12d6098c4b9868918c6173435686ab0b5e0594134829b09f6090c21681b50ab9098e1cd882d0f7220d4576853907d60fb42c786ed134a2c144c8832f03920a9c131452b873614c429a86ed001a1d0c3d5819b0a56103c21a83f28c4320bc3108505129a1bbc4ad8575119a226442f87750e661e041608667094a23cc49f80cd05c60b8456581c303920cc42908b010906233c1d88b048c4318844a686ef12b6233444c885f10661f5441787750f020b043cd84a511e624fc06682e305c207040e181c90662218458288cf08fe0e942ba855a919f11a423589a490c3137c63e46ef919e2184417878105821bbc321853112ba30cc2668b0113c7299c47946ef839a20bc41687c70eea1df42a4847905c5188641787810dde18844f18467099e2c0461084a511ee23d4632857f11f130863338c210cd5278e4a7895113c63192310c82f0f02310c252882f0f0220b41608c8910661f543dc877513ce311423384cf0f6612cc58085290a7204ac097812d110218840cd4c45905e1dd416089e710661f5461e882d19122d2c418894f112a23c449e8c450f6614e42ba8c5f1259311644a88330faa30f44178b4b10620b042378575125a0d4c17f8c5d1459310e333866b13c6119c2678b0118430c542ba88f493c715d44a746ef8dde0734417877505822e5c19689e3105e1dd45cb832f06620b0417189e710661f5441686430a6a14cc61084a5187a31140668c42988b30f4465885d112a2544478893d1866030c26686f10a4e117c3864c218c8620bc3ba82c105c6279c416866b1842033418a88b51887220461549e3905e1df441687c70a8e119c2d989e312a11bbe0e6882f0efa20b416085310f8e119c42d88c918421294478893d008a151c2db87750eb62e5c198832f0ddd3086333857912a511c61608913120e242428284711222284c35c85f11842242c4878c3f8ae62adc63a8c76984314142338c2088e324242828907099e119c442884b11720b04238890d187e1eec3c989fb0f5a12cc25886bd0d7204bc096839b06aa17c421e8c630e32242c29a86f0987f310c3358315187d310e2528c3f88fa03344744471910a212c45c82c108e220bc41687b30f121ee4644853915da12cc258812b025e04b41f583ed0de21c3438c832f06aa0c8a238c89f120507ce61a81f308e22474282889b1901228e23786f09137312464548598b3e0c7425a447183e6228c61a8471191a226c6288c3f039a0b0432c880b15020b7c40987d514e620244fd88110eba1af444f834d06ae0d5418c885912c6311447088ad05820b7c19689e9094623f44a48c0f054a0e1c0ca8a870a5a14a44c8871508be310a622ca8105c603043dc848f0df6133432184b290b3073454082df065a0b8c64784a3187a21646228045181e030c10882a500720e1c0ca8a8702261c6439580fa991f2a0417180c10f7229f4248848f0df60e9426686430a9a12cc2d989e312b9226e44d8c5192da234c4328c3b12cd226e44d8c3f8a0a218446789631876257244dc89b12fe306e2508a8912f5226e6288c35039a0b04645889b105a30fc35e438f871e00ea44dc4a115020b8c0608ba9092213dc1e3801f073a306c24c818f113614742b8808d0409323623889131176213461d890c98ab1964488447183e630d4238890918aa24442508a89121d31562828b5312051d1e4fe889e88e307cc4518c3508e2258c4b6850510e62384456897b0e8e1c244bf4747839a14c432c880b101229f454089fb0a8e31545cb447188e21d1c282896109422a244af4c8b8942) (ReplayFast.packedGroup 6 0x29cc42a8c650dde133435489ab04e20e0c1c38c6f032a223446080cd0c42043c387846b0e5a03ea631c68b05822e5c171832d019a1abc637838304e2318a637c31511d9317e1da8482989b1a2c4178775172e0cb435786ad090e13d4626868b105e1dd45cb832d0d5a16cc35784870efa13d416089e7105a151c2988c6f1076210c62f4c6f9006266c4b84c49854e073462486bb07a62e0c6374c49854e073461085010d160b04417882d0eea1e24640886d1906312424386af065a131c0948b830649320e34584f5159d320634586ad0d560cb41a1848705c226ac62dc0cd18a3299c4244c21854e1a2c16086b9105e20b43be877513ce1cac628806b00e2316c5cb82e3065a033435786ad090e16cc62f8c7715a221242528c2098ef299c47a4c5f8a8e190c6154c5b86ae1ae403b807100d620bc3ba872b08220b044f388330faa20b43c4868b0386317c63b86af065a0b841928323018e05ac29484df08ee2c1462d87b298ef0734243868b18ed317e1ab882d0f1220bc5a5868b05821ab4355832d090e0c946328c5d82e60bfa628c2a70d7220bc3ba84110582279c3458c5d06a62e0c6288b9705c60cb435786ad099a13d462f4c518d1607346284c7798ee1abc1a28c4c98ef13d46264c6f8d163142632c68b0d5a1aac1a18c6390aa26aa62ec4ab054e1ae4417882d0f121dd420882c113ce1a2c631832d172e0b8419281cd0386031c098873d06860d1462e887d090e234c37886ab0f4e173446b4c5d839a31940e681c10066219462e855c98cb1a2c62489ab0d55318e15386b9105e1dd420882c113ce1a2c35786ad099a121c27a8c5d05c6317e06685b310661f54417877d189a15341db8c3d185a14a262ec1cd18993146498885515a13136624886d90ca175c4364c498d162a7c56889688f4f11a429b87b28e471a2c252849b093203fc07e813b0996112c1d0840717fa266c11f8bc488230b0419880cf05c10a9e42687a683e7050c0f9867f11ce0a9c4c141f3828607cc2088723130530de0c28386977b006400a80408e472ef4084c91312fe1424285865910162a043958809133a20443d08789058230dc35b8109066208261708145064904262f88a8110e62384456820905c624e417f82fd17be02940f889910e46269c2b880d312920f3c0848c48841317c4489887311c222b449c82fd17be07c41048991134e15c44a483cf1893117c1f14c45808a084a61bc97f186e196261fc3d718b130de40489fb07a624e23b1c73b0ec608ec19480a7026130d62e28bbe986717442ae4c1f88be306e02283e4977f15cc2ac4bbd990625fa534c3d70ae11ea6568896e882310443d4868b09de1abc19686ab173a29a45c28bbd15a2175c46d4bbd89de2e744698ba1900625a25c2c1cd13b22e5a534c4ef173a237c531c80312f1278e0e6854c8f5313bc5ce87a79176200c48741f3828607cc60d895683e707cc47382a7854e25620f9c1f308211e961448a688ddf1a2c3578bbd0d55104642e88cb1006254a0f9c68b058213bc35786ab04ee0a9c02d8ba903e6261458342a78d1613bc35786ab04ee2e745df82a70b9a1784034815702c21324249844d173d0a9e34584ef0d5e1aac13b8b9d177e0a9c0b080691372132405a8ad2854f09dc2778b9d0d16124c21783c700d20e7c5d041f384ee0cb45ce84a1175212340608161085e01a41708b8314c5050e61a81f3028624a448d884f111222f4493891d054e2494208891f0cae246c48e84cf08ce141440588090f7227ec25984b10d7a1ae418f85f10f8e318c2ca89208823133c23385050cae202c40487b913f612cc35e812d06aa0c7c60f42a7923624742678467054e247c2088471923a14146334411905e1e0423d83a50822155c2eb8922882315fc49142a7899e119c2828889109e0a9c20886bd063e12cc3e5878108f60ed448c4411859e0b342678467105e20b441987810f721f5423d84b10a4e0ebc1db83b5086a26943d78460854f1414444884f18ce133c233882f105a20cc3c087b30f721f5423d85330a6a14c425984b10a4e0edc09784350f4d098e2fd856882870b040f98c35028621dc45888e5122a260c4ac896508ce133c13189810cb6202c4098a0515021ee43e387d5160211f423d872b019e031c1c982a70a0e10444b78471172e0cb44f289770a721bd44d287450f522c12238c3a5038215742eb897c8823073461542a7872612c42938411086a2c143d289a50a720fca131c959099e119c48a88e5116221dc160826312de309447f80cd0c422c0415381c10f8a140439b894b008a044407885750ab6270c1ce849e854f133c23382c10c422c040e181c90f7628143c987ad0fa212cc2588527025604bc1cd840f1345098e16081cd0c42299c47f414383e630d42388263028614142858509129a217c44c88cd12c61bbc4ad865b101620244098a05150227ec3ea8c3313221c6438a8741054e1cac3ca8b0108f611f406789a70f531054643479589c6137c4d3472b858231ba153c94d119a226442f82c108d211ac37881c305c62e5c06780cd08ee0cbc0cd89a70a5e117c49f414388e20a9c32d880b1012204c4fd87d50d72050c377895b12c617c461f895e8ddf196c4058a8114fa195416081cd186e14ae17182e78c8611e42a441438d7a0d541ab8c3d0d721ee450282c108ce)) (q (ReplayFast.packedGroup 6 0xc8c1448325104a1f5441087750f02292c25589ef192a321c45c88850e1e264439f8131019e0b9423e81a91899323606782e4990f1e0464a86bd0a161aec144877509560b045cb84110e560b8464b81c3019a1cf439f8c870eca129411d8a2f0f4e22343784c558a161384581882114e2323462a4c978582104417080c70261325623580c708f932362708b0310421e044f788250faa206c4fd8a710eea0b041998657172e104439582e1115223740e180c70759320e023867919060ccc2708b0310421dd464682c105c2033453388e8991b138458188250faa206c4fd88210eea1e041aa835705820ccc4f38b9708221cac17081c3018e03346464c9394ce23b2646ca67190f22d444083ac990b12943374c83959a2444635c4e116e92b362708b03104a1f5440d89fb104229c43ba878106aa0d5c1608333172e104439589e705c2070c0638657115223741d6c143065f142456641438e2a0eb44c840478286011c1974c318a622482575c44908c90a36141828d0426011448c432f865e249a3a4c71513221e543a48c4d15f11d2606580c5075b2c141d686ec865f22fc4288803124507ce29a85330dd9011e0a181f3008e244c4c1874911fa2bac4bf80cd0cfe21cc47088ad058212ac19782e10ee21de43c389fb142230c40e181c918d6142c2848c8313220d5419182890d75320e3ca8b01189b11a423586ec9863033416084ab15d625fc19782e10ef229cc3b889fb0f0e19fc47088ad0e0e0c9419186bd0d7605dc144850913221cec6188acb129130c60bb81990a4204c4235862081f702b407d46f58ef229cc50887770f4226c40668045076a323c292c52515950cbe0668331065e1c1c49c81cd12da15d40e0867f10e62384456847312921bd461886bb105e1e0423f83a50ab530c62f88c2b949230761eb89c28deb0b04234846b14021bd426f83b10f76120a197c0cd05820b8c3bc8a110ee227ec4ce832f066219fc43988e1115a1c1c35e86bb0a16142449c82ff05fa2f7c07981f50e2a264438c86f1160a1e541d64aeb819a19fc43988e1115a0b04255865d101620244098a81185627ec3ea84110e560b84171896d065a070c6328c4d069a0d5c1aa85f10d6e30c460e85f3032a25d44bd83870d220adc15885c50ae616ac2b58a638372090a3a4c4ab12261d24533897e945f1dfc41682ff0d7a1ea60788a2e8deb19fc4ce878713f60bf435e86bb17ba07d428486f48e9321cc470867f115a0414153820d0e0f0d4c49c42a78cb6202c540872b0822204c3ea880913f619fc0e18c65189a0d5c1aa86b71701011e0f98143008e19fc341897710f2239c087cc8313361c8a023c047122a043c4c082c111ce21e43458ad11906299c391896f11fe16cc4cd81cd019a25dc171853115d5043e47388e5116221dc43c868b0cb6202c61587a8808f043c16084ab054e1d24531865b10162044404881315021d744fd87d513ce104439582e3019a324c6438c8d041a0d5c1aa8b810a121c544c887070e821dac5828795033614bc22f804719092e065c0819b18390836160865b10162a0417180cd018e1cac20889e710261f5440489fb10221d743c489bd0d7a142c284820d18621c544c887070e821dac582873b0f2a066c098852f0656117c0d680470552082a649c2c11502279c6488c2b006a00e41084c918126025c10a4a6391be21c45314c8f876a11ec32189ce841b0a0c146820c99030a244d44749858212ac01481cd03860724640865b101620244098a05150227ec3ea8411190e32346268c650d6e0d5c1aa8c1d1702066c0668c31087217cc29384df14021c441c9c7c708fe0e4c3a44c318cb6202c5028c30991b1a2c41d887d15a22272632c65b101227ec35e85090a161aec4058a8108221e2450281c300520b046328789140a07240e181cd00520b0426f879514021c444c887c70bea0a243a4839306460b7423f4c878d16210c0488ad111a131965d086f508d211ec1c987c68deb1bd4378873f0e3204c46324c818d1621c446f8ad112d53196144832a98c7196c4058a0515f2120c46783b71609313632d880b1502104440489fb140a1ae435d850b0a120d54618c7150e3226445828795075a2e843784c2b950229f416081cd0a5630aa5d0c46b018e2be21d6c469075a11ea5c1c2ff17be30c407c4b818e821d0c38a8795159b10e429347238d162b32377ca6711ed043e153810f17422e0c280850b0a121adc6318b810d160b0437786af065a2e5c3b8878718991bbe37785b3099a1c8c5338c6510911c8e26686ef0b66320c401872318cb033431082e30c862baa391c9ab09e617c43914c638d160b0435686ab19020cb41a184cd090e1dc44d5899d0f0e008c41d8843064a0c8c144870f0e321cb442a82ff05fa02b407c81f50de211a43104b838d16318c3778c65090e2e0c35786bd065a20bc3ba8b9698cb318c632889f176621544014c658b66320c160882f105a20cc3be87750faa279c2a386430a6230f4615883b13362282631c68b0d5a1aac1968487172e1dc44fd889f18c931361928c498252131a610c3b50a992e8634581c1039a1bbc35686ab0686121c4d5803310ca15d42af472380be1c8c47c46ef90da1bbc5c0cb8111b51bbe3458ad11741043e61085010a1614246248c4d0d760f4c1a6835517060b046328c630ef2) (ReplayFast.packedGroup 6 0xc9419186bb0d7a070c05382890a1604c439e873f0e4a1d94069823b0b2e1ecc38d800717ce1e8c46847b184120b041998b030d36139441a89af0d7a20bc41688330e661dd43c487d513ce0b8419280a7187a269c3d8870c935f2c0c266865505820ccc51a8cab118212845d48a2f018226ba51ac43b13ce28d44294cab8a160ccc34d88351606139410482c10fde1bdc0018037111a1cfc17f81310efe1e24192420985820ccc1044ca989560b041998ca91042206c3ba8a710f0e27ec4f38b970e560b8419283230d761af40e180a70512142c098873d0e7e1c943b280d30476165c3d9871b000e2f9c32e88dc995312ac160833316061a6c26684e5106a32a46558cae8f63327c3d88725195932ae655871f10dd32be35e882f105a20cc39987750f121f544f382e1064a269c37b80a7193e1ec43938cad80f205cc0b580d30a5a044c022846099571d8c3f7865b1151324e649881484132f8c410881b0eea1e1c1044ca59192216c25582c10666329435e882f105a1dd45a58a4b0f120bfc581832502e6139464f4ca5912a232442d84ab05821fbc5f38a4b11e2326e2528a2e99272254464885b09560b041998cab18fa2f9c35e882f105a1ccc3ba8a4b0f122c0c19284e5193e05cc0b58113008a24f263ecbe3153a2f625f3c5090a160b0419987ef1042206c3ba878713f60b8419283230d76030c3d247ef8a12142c160833316061a6c2728835134e1c444c887ef17ce1aec417882d0eea1e2464f832497cf0b0419985f505120c8c2e1878b0eea206241ac2c119352056464885b0956255455f876385820ccc405880914962a043c489fb16062f8c19286bd09ca142c64f410d86a604344814761904a1f5429446ef89ca31f207dc885109622e41aa835705820ccc377865b101620244098a4b15021e244fd8a7316062f8c34d8b9705c2139412f80c301f61bdc58287110d721cfc3b087ef0e1604c42e18329038e08ea377c885109622e4199865b101620244098a4b150227ec3ea8b0317c61a6c5cb84e504be110a086c1af008e19e40864443934e2f9c4c843df833e047a086c3d106a623041a984ab0dde324c446833305821dd417080c317b22e5c0e1872b13ce1d6c1aa83570886208c40d88250fda1e1c4fd87d507d21ae40868c9f160a0ca43b088150e2904361aa835306ae1394197852900f604343aa876f07bd0fa61aa835705820ccc28486b70e32264437889a70ec60fa42dd85370b35110e19982c10eea0b840618bd9018220643958b9713ce0d541ab8b030d36139464f8b050e22328c38a87ef0a12110c194878f106a1ae438585c288871dd44f38bd909ca2c1438a85090ec213340e1859104761ecc3858593072a1ae4418844308ba2ea449e4c9386a6324a5f3c509065e10e42728c2d0a5916462c8823a8ddf12ac3c58821105e2c0c2668ca50ee21de453986ef17ce00dc01a88950222320e0608ba897cf000458184e506661a6c5f184ab01f62f9a000c027004a00040884be78d7217c4199869b0b660d541a9835709561c2c29d8433126624d434885790b5218a4547c3fb08c914ee1aa83570e1e264439f853a8e5b107c23240fb86aa0d4c1ab82c10a1214843878991151e1cfc39689a704aa0ca409880fb17cd1bbe3778741912a291c44046ef895632943b888211606139426683330d362f8c417878b06aa0d5c3a086ef19061ae4655853b148e211a29dcb0309ca0ccc34d8be306aa0d5c16089a70e1609542e08329026202c4004800b0a761eb2655ca6711e11bbe1aa835705820ccc2808509132232ac4d382550b7a0ca409484c70d221bba655ca67108d32964108b03099a0ccc16089e705c232840608ba911290f461e8882114e2329240ac5f304750f7e15481fd04250f465818be3099a139465488150eea1e7c5388ca90582279c395833305c203044d3835506ae196c4aa88a91322123c24983a5128e117465580c3008a328c1e883de9957255425188fa99530b0419988dd1192024c04c865b1016204454087a105c2030424983a5193b0f9446248158582327440a8027004a00044f38ca78ef229cc0884815993a20bc3c58b0309ca0ccc34d8be306aa0d5c25582c1102a00dc00280351152196c4058813150229cc3958c9f02261c4419485210ece1ae42c6823a902b12ac650877b102a32961a9865b126d3286417878b160613945f1835506ae0b041998b970e56327c0e189a70e220ca44c887670a1208ec38586b8993b2c0c2728be3193a23ec440884706aa0d5c6504ca3972e1cac0e189a29943196c4058a810e56269c4c885091905327e160872b05c21bdc053873f0261327658184cd06a60b041998937125a196c251880b15022f3c2474c83905e1f4c3a18c831321321e4ec872a8e8320bc3e9873f0e721c3c3a08509190710e40cd852c835f011c0d7891503931384581882114e21dd416083330cae0b8440c8981019a25bc61288fe835f011c33c8c83190d014e160882110361dd43d98787064a0c8c0d785970476014c0e48131018e0b9264bc2c106661c3c38a873f192e2c0c34d84e909d62c1464dc72b04aa27b64f68770992f0b04410881b0eea1e1c64b8324990f0b0419984e11606206c3c389fb06461aec35e8289190e315264cc5970475321e2708b03103627ec35e85090a161aec19982c10f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x11e32d89b30821001e0238679000e24a4083891b0392226c49283f3021b043441743f3924a2d9448e8505124a134c45e8889109e1a7419b8abf15160b3a0e4c007008e19e449481071236226c0e44255866a1a6c12a8322875b0d5c1aa8990873710e421f83e286370b1c5cc41c9800e24a40e4828d905e29c455f89248393001c49280470cf224a40e4828d18cd0b3e35e835506ae1a7434c8527065e0cd420b89a8851b240432d88110eba202c3c48a4b095622f4444884f0a16142418d84e509ce0e6c35d828d13221cec4d383350d3609541918327059e04c21cdc8bd1112213c1aa8991134e0cd434d825b04be303c48c431b8a12142c480865b10221e843ae880b149622f4444884f0d3a1a6419a83370b221aec1468991134e105c20d8c1b123107264758925020e246c63385010946245c16383530cb620244ce8b36828703c424d4107917a213c2708107123a14142338471105e20b44198a4b0f721f54441869d096612c41308413066e0c6c02a87b30f560e6c2c783f3086a149a083c4e1117a22244278901039224942c881071042206c5258781169627ec35d86bd14d6142c0a188eb122e0b1c17f8a2d17be03cc0fa89910e3231343788919075211ea0a1c4a5122e0b1c517410792020724492859109c222f4444884f0d3a1a6419a8337075a050c35e882f10661e045a587d50a52149c20b8b05122e0b1c17f8a2d020e07d4467847c8fdf22fc00a8019002e1f620a1c901039224941d684e10d3a0cdc19a86990b2222f4444884f0a16142448b82c70fde1aec417878116960bfc51680f303ea07dc0a147ef8a12142c2d988bd1112213c2f887ef1322269c2df85bb123e248c490857f0d22207c32647ef8be217d449089230d221ec62bc87b08b230d4c48b43ad94ce23aa0e4c4e1117a22244278657101620244098a7d140a292c4fd87d50d3a1a64197832d066a0cdc2d981c90d761af42f8850b075a16442fa8921124615cc34887b18b5218a455b8a8e8b23264403d89a70fee16ec2fb43ad917a2224427891f1232323c1da85bf038a2cac23d41c98b66138445e8889109e0d341ab83551322269c2dd84170836248c490852f08f606546268387034a0adc15882430bf62f12003c047000e0eb448a8c0d160607244ac882114e21dd440c896f0cb216444c0474189c22f521d6c007008e19e41d689090e42103e1a98902875b001c0238679081e0824390885f113223343b18abf12c20eb43b8877b13f6209c3f786bc875b1c84466889910be08241d684731032256c61288f317ce1af44168a4b0f61103e1a9840f0ef6209c58184d3125d103e1d68c8306aa0d4c1ab82c10666279c5cb872b05c2070c64984d30a0a2c0c40d88250f2627ec3ea874118fa030c2828c3d111a103a3a0cb03104a1f5440d89fb08e61d040a4cc3d065e14a438a81491845324e1a9892e99070d4c4ec84d3160620845388abf126d320663e80c3081f141419785271322269c376840f08da12c24ecc9610eca233444c885f13b2043465043ad85820ccc1d6872110be2264466894d09c22c0c40d878713f60c8c35d86bd14d60a242858c968e43134c2828b030dfe1af21d6c353125a0b0419984e11606208440d88250eea1e4c4fd87d513ce2e5c208872b05c2070c06383ad0a0a119c35c84b10f6610f42ca839b0e4228d61f987ab00aa21ec0064721881e149a1d6c0c709c22c0c41287d5103627ec410878106aa0d5c44c88cd07591496566894d12aa0e5e2698765160506be21e839b1325001e0d78007122a239443b84ab0582011c1998679072e082429287710ef626743c38827064a0c8c581869b04aa139437b873f146a05ce0b980ad026114964ac816b130219e410488e510ee0b0419982e1135e208440d8b4b0f3e1e1c19287210a4a327c0b98a3585fe24ea390c0a701a61c8449d873905fe05cc09849af86660b0441ac2e101821de658184cd175105ae4ec8b7506660b04170872b0cf20824472887709ca29bc386878b0e4a0c9432d894b193e029c409817302d6034c539804502250e5e0d7800712b22454023839513020e5c4108775103225bc2c8cc8b0afe25f2292c0c112b22b2424883a5183e252a1cbc959122a0e544c0833316060e5c3bb87790f4229cc4ac8a6711fe2b24266848f091a03041d2894b008a14921cbc4cd0582320c170439596ca0ccc33c8b0317c61a6c26684e513b20ccc4ac82c114de1e2c47288b110ee19e45cb872b05c2070c386871101821c943b38493074a196c4a5880b10221e842c880d3194601141f08397072a1f1a2c8c0a701560ca43e382870b211d96410810d94e22afa003c1af0956011c33c810d000e1d9448347a5802e1f323b2c84b11720b0419982090eca1af4417882d0eea292c3c48b9705c22c0c192832304a206a405384e50e1a1c4437b874f0ece1cfc0e98131165e01dc11d47658412221445c82c10666142c28487651042206c3ba878713f60b8419283230d76029c3d247658a12142c2808209110a212c45c82c106662c0c34d84cd09ca147c39e865b122212845d4848d093203041d283cf05c224143bb87a107b91cf6160880b10122a043c489fb172e0c8c35d825f1901001e33c80068e37005c3fd4007992612ac1608333041232a43d8882110361dd43c389fb13ce2e5c39582e11032) (ReplayFast.packedGroup 6 0x1f5440d89fb1042229419982c10eea0b8433f835506ae10e40a444e386660b04238882109bf1dd417080cd12a511c6581843989c2254a1cbc03b0212001c1cb86e5075a1284282867f058221ac46c89351956292c5174435804e00a41724397800e00ec08483970dca19fc4af8721075b0d4c49a43a789a62c0a1cbc03b000e1b940848333072e0e9c417882d0eea292c58184cd058223e42538315091e030417281cd147625a21d3c6e5073719fc5d943978076042419982c1072e20bc4168775149620d21cbc03b000e1b94452803b0212001c37284ab0cfe1ae435e82c1066621ac46c8945008a10d43ba879f13a20b841cd81c301860eb43768397074e310a21ac67f0f16208465087770ee21e841cd853a882f31343e343f383820f462ba8c2a872f226439589a68213001c084803a821b112c20341098dca1b844bd40fb8212130a01dc03b01f604321c9c5c50aad043648883330cfe0b041c983d112aa1384581881b0f0e27ec19186bb021a1af21c9c8dd115221bc48883330cfe0b041cb8961183214143908b0306ae0d54410881b104a1dd43c989fb0faa2744170872b038632040a4410d8512315207dc10d00760e4c07d890909a62dd207dc885109622e433f84ab01f61af4535850b157e19fc10483331016292c581869b09ca1cf21c9c03b18d619fc1c983d10e4220544a643d18cfe149456683d0872700ec33f83930a0a0e5c4ec8abf10be23343b1439788e619fc1e8820908e619fc1e88ca8872711cc33f86bd07a20e5c4ec438f8aba20142d742dd8ae6175c2ac407389aa01ca153c9730a6225aa01dc03b105e29c4153865912fd0a9e003803b14260a9a106c99f0cb101ce09584b2807719fc01d889f00e624e20e4c04507c104260c584c881c7066c387874481b301141cd40738cfe00ec03986bc808f055405a80e88077001c1f9804708e619fc0848007041a00ec32d880b102629cc40887a10eba1414023867f000e321c03986bb081e2a0444c89e90f12140433f82c10d1613bc263812906560c9406c80950126045416e8c9081b30a241c981c9008a142428589910e32269c4ef845f07c60e3c1f2407380e6001a01dc5090a16011c33f82c1007622b4470865b1016202449c8789133a0d4c1e98bdf17060bfc03d80af015a1fdc3e3832b0b2e17da01dc4170a0a001c20784cd0a0219fc160868b098e130c09480d90cb600ec40588b515021e2425188c1091a123c5e184210182261419682e30d6207342f188d081b3140434584c70252130c5ce867f117623a432d84a31016240c246848f0f122f0c1cf842101c60364196813b0d62022c4cd840680770b0432d8809133a11c432d880b1502053c4f48809133a20443d08789190e1404266868b098e04a428f85090a1619fc16080730d760cac14489910e32269c4ef84190dc624d44a28b8307ba002c01d414f8582053a20bc505000e10d428082c1082e23f432d84a3101224e44ce8353166d105e20b850109de1a2c26384c3025210e220bc099012a105a21ccb9d0cfe10e445d88e90cb6128c4058903091e12343c48bc301c6108419680690d62177c48744398582196c404899d087211c601b80390602223221cc65b10162a044f488130faa1e2464385090a1619fc16080730d760c9419583310512264438789a70e8a066c297845f07271b8c4a2407386a62a2a023c00700e61d242388047087219fc35e88611136258427184df0725011e21c83f30cb6011c40987d518791d26282843592c6103e371895e80e7001c21a807308e2103c3a484388f2b1734358474989c6137c1f98393819a19fc35e835506ae1ae4160865d190e202c4098a0515021f544f482e3187a07340e187490e2201d42f98a010725103e33f889f081e24b20a7c331029d103e33f889f09c624dc33f86bd06aa0d5c44f8c870cb6202c4098a810faa27a461e888d170101ce26682c10a0201cc4898911120e1a2c2638129110a212c45c85090a1619fc20786bb020e29bc3c5410786560c9412982890f2a2642039c107087214840668073012629e446e4073895601ca083c4390a3e140425582c1020e024c46e88c10cb60d4c40888090f42267417f80f113652a3e1e783e2820f0fcc28482c1190e196c4058809150226744f48795020e0d4c44683ac9367127c419c3cf07c6231221ac67f000e10d444f8c07120624b446089b3008d10d6160850b0a1210d445c884b110a244448389030cb60d4c1e98ba1101620245028a81133a2e0c5168bdf019a2c044c882e3034e313221ac833087210d425583f30582196c404899d151e041e0838b09806e00e4181888c820f196c4058a8113d2041a547c35312722a2e3718934936710e444dc67f0d7a0d541ab83f3019a220c33f865d0e92204c3ea832e906720cc21c489985820cc4584483389560334441807390660fcc06685090a1619fc160865d0e92202c0398a8118ca0b8a441c099012a024c29781150e661f4a419c3550a12142c3a483f2903f12a424d4749819a0b0432e8c871016204c5028a8114e627a417181c30e9200dc01a811088e3244c106c6e3121d011e33f86bd06aa0d5c64380470cb6202c4098a810faa27a41068b808873255c3718952886b026404a88dd082f2d4429743f392fe0a9e3718978841b22b40e4c6e31149041e33f82a70419)) (q (ReplayFast.packedGroup 6 0xb8c3f981c709d2318a23cc865002600440078b510ff6193c32d8809133a27ec4058a81140a0af4434858908f21eb4447853f0bee1fa229fc4eb09d214d429982bd108620ec01186970b82150429f8b0505be11fc4d28851018a0c1c424488f94962f5434c4479802600440078b510ff6193c32d8809133a202c5258a0514fa210c41d8023115e1a6434e85c10b7e223c23c8855066e0d4c63181f51459223e32188431076008c2418549029a223a457c643108620ec01184e909d611d42a285490b82223e0e28b2a90d321945258a7d0026004400788690b6a14c434c88af08ea1f1a030c0330062018443285ed8ae6156a030c0130022003c5a887fb0ffa193c2d987e90cb6202c5258699101226744fd805f00c214f42f685890bed1fce421883b00260044011800f060a0c443ec87d7133e033458282e3038e233c3d6854308fd17de0a884e9002600440078b510ff6193c15e88430046215419a889f07a6269c2208bdf0fe617da3e6c6a90c962a2c35746a98cfe017403087cd10121aa444784fe97ab28143e3853f08f5223e3e688090d5221743258c0d099a16cc2e387cd1016292c436886510d214c453e8aff0026003c00887da90db00cc0098011001e00c42ae85b30bae1a643fe47cd802600440078b510cbe1fea354c4cd002600440078b510ff6193c15e88431076008c4fd888f17d21ff42778bd50f921af435c828f183616cc354886d0b8e21a432d85310be6202c40987ad14fa32243ea846f0a5206540b7838713220ae437687cd038a151a60dc64b181b2a2c3564be9899a004c008800f16a21fec327803300621a5432d880b14961a642d9855d10ca16d43fa85fb17d1301e0b789a897d3192c2d585a90022017c0308bff0802119431782b10485223e26680130022003c5a887fb0c9e2114325803300c200c41a683690d7a26f45ea85f10ffa196c4058a4b0d3216cc2ae862f10ca16d45ff846517d21fd2304c6090a321b22422c845111d300e0e68b3097cf063408f4bd5806600bc0098011001e2ece24984ef0a0a1f22422cb6110f22ecc0098011001e2d443fd8855108a0cb41a087fd17aa202c6084bd580260044007867f0c96292c3c4869d178613340948b9d098e217426c87c8976719fc0098011001e2154422832d0a020d043fe889f105a292c34e8bad899a2e74270885c97431bf44174b618c962d8428c851b011e2e663058b8186ba1b2a5b0c64b16c12d465c086e517022d446254b8180260044007802096a32d44184885096eb15a42b6860704092d96299853513491bd60e686f505c52d46007801105ae0b52395c1cd076a273c17186430e5519ae18b866a966f1b2c596c51b0a320d740474b09876a073459343af876e0ebc4d14af98f5a206a566c60f10952a7622684c895170044007834105a92a0e2508bac94f3073c5964a5f8ba2173c0344a5b81ca0bd2508c06500c617b2503c347069201a2500c6ad0d5615640b28a8293d31e1432449e783c615624efc77d0eea151c32282de93b30ed423385e18bc215124e5c1e30ba2173c17982f702c201a24d9c2c30f65267e19c85c10d35261629a82c30f8d240619984d905c2281c23e48ad8db6299a44dc18702050a2e17f828b0601220e06182c505c12186247849102ca297a42dcc151395212e3258c02906b005c00c803e8ee31dc44e848158bf615aa3cfc3a509191e561e18b628f1f02640498c9c8eef0e94084477183822efa3b5c46709651d8e0e682e30182123a128c1a904a208ea3b0c1ab03a510ee33f878b105e1d82012c027004a10ec4f38ca7108d1d86191858d0d751d3640d879309611d263c788268e8b28443da473d873a0f1a395ca0708fd17864d887688b2300d401c889d039a084229dc0cd15950aa62f08a5a84ff0854108827f0551137e1608331191905ae1528380800f001c0b586e50292248a146c4e7066e1a7212dc7d317761bbc582416b82d60524494867f117a22244278901124a164414685010a16142448c8657101620444048a4b0f121d743d0899d13f626f448b82c705fe28b45ef825501e207d44c887150ed6096c24d849f079e137c47581070946246a26fc74d008a303c07983e103aa0eac376428d8b2219fc14686bc84b70aa412d83350d3505ae0a4816b124d041e16382ff170611ac05280ad020e2be2238c48d086b0e7c1f4c421078d0e5e023849282d7001c37189228293001c01d8149122a05ac4c086e512f90e563b08b0282d72dd463584d3072a05aa104c5750ab1070e233847a829300ec4c180070dc600ec4be41098182124a029c6890f2900ee01d8053000e1b944874053821200ec003839702921b9433f872106660b041f484710a16142410484e11606208440d8a4b169627ec35d8b0900a622d464d88c080a70b0440d878706460a2419288210eea10d403d870f13221d9c39f805308d6313409881c31919082633f8721129a24b41048ca488e319fc35e882d149611c21f4c67f06660b041f486bd0a76137a271ca9d1605137e271867f058231f4390885b112a2f9a1f4c2c10666137c417414986a61b940a485e3125a23044468b0310421dd440d878710461fb41608333086a141433f89d105c21cac20881c3018e0fa22f1c4e1125914ee27080cd1606149654e82e089c7232427080cd110505262718471104a) (ReplayFast.packedGroup 6 0xc7c3718341010602143c886a30d661abc54f85d70c961a1c0f4836105f21f260ad83868d47003c28e87ff06121fec3288307060a1e4440187c9063e1b8c1a08083010a2edc400846706fa0e1c43c885d153e175c3fa81630f9e07a4340853105f2197415e8b2a86fb057c0d1431f801e14743ff83090ff61e4440186e306820da41be800f0ca21f240418791027e0b1c43f85b310ba2a7c2eb861f0fea1f3c18f816701ce20044e487da863f1a8c18f86cb0ff121fe342865116321fe42828b528a3b003c3c888030dc60d04041803f00860214043887f05720adc4578b190a3922be0078a9f0bae07a444b82f302c6192c357487f801e1b8c1a08383071621e453d8a9f0c96056c17a487996320d823b5c651057e2ee218fc00f0f220c7c54f8020863f133442e87f50cf6193c27c84f510021f2423385050cb6202c40487b913f61dac25886bd0d72165418f87ac90bb003c3c8899b10ba003c020804310db18342b84845908a1962432c2f505f20c340f4451d8a3a127a42ec00f06921a243fc8083010a21743fd83090dc21abc0af83610709217655f87ff001e0104021880913f60f4c2f8857090ab0cac428c1ad03f521260e581c51345210e06684169077161433744e389c6274240cc60d0d9518d64cf83390c691f6637186ac8e572a0440c4417876a283420b46f58a26126a360c2910711189e1c283810c4e1b9a20bc1cd0e5619144e743958d1219321bac6e10cd10d6e26184550b5105c60b781710d790a2633c869a841b0b2c23587c6835f0ea44d141ab89b219dc34e41458d0e1932083c46709b211f2047c4e1160501862bd856a80bb1d4c0fd4033819a1bd2018c1110e5e0c02017c5250d3500b61028570804717cc38a40138ca60d6c17f817b0d790046329835b01ea0bfa007c85500ba023c0308031109221e40098011001e1fec3fe802d0cfe0d4c32988431076008c32d880b10121e244fd899d109a1aec5358106805b00440078013115e1f6443c8353058e194c017802d100200ec188803305fe03c42518122806721e4329820c8063004c008800f0ff61ff40188145100100c6007801100261ff445780130022003c3fd87d910f2194c01980310356001c5b588648357033433f8353058e194c421883b004619744058809150227ec4ce82e3113e1aec53582ff05fa069c0bd8bdf01e626440f98416828b21e433f8653006600bc0098011001e197440489fb1766227a030c00f0022004c04787fd00ba21e442a88af0fb201840a281ab150620020d5c5050cfe0d4c1638653108620ec01184cf08ce2c0431087bb13f626743c987ad0d7e0bfc25881ab17be03d407981ae828b003c0088013011e1ff43708c5080c3003c0088013011e1ff4008800f00261f2434580610c99023e02e88790cfe21541a982c70ca6210c41d80130022003c04787d90e420ccc5d68b0315ca208440d8775169627ec3c38bdd14d60c94191828913221cec0a241958afa19b20a2c2e105fe05140b9408f80ba21e442a867f06a60b1c3298061108620ec01780130022008c007803110da0be43fd832d0cb6202c4048a4b0f1227ec4ce869d051a09541918bdd14d60bf42728b05050a1c5202ec6c1165a017202fc2f706c60be202ec00f0022004c48087fd0d82023c42a805d0ff6194402f837515161f6202fc08f0d9621540098011001e023c360890100ba1fec338868f001e004400987fd17fe21fc428885c80bb003c00880130a02017c02e86db10da1b2c3ec834b0d1e0afc007801300221f2443687d90ffa2ffc43f885d10e2212418a8385032a0e52480c08f0d821b5c3438b368d83023c42a80130022003c5ce86c116e61ff2438c467168d1b0634a8b9d0022003c00986c10fb20afc5b088710d921a3c3e48bff10ba119c62d8900973b004400780130d821f6436b86db0ffa1fec5b0c651151719644058a4b002600440078c6b160620042668b9c8d830184017803105ee0be41ba83630d9d0dd6030802f00620bdc1ba82f8811f004c008800f011e1b041af851b16c11b0654588550026004400786710d0e1b0434787fd0f920b1c5ff887f10ba21444388c5110da1f645a3c0cd120121b6030802f006221b2428c061005e00c4328865718d6202c4288a4b168e0be2545c0130022003c5ea86870d1e1f242338a8a97ab023c28d835f002600440078b618d9a1b74010408f8c32023a5a8c65916571eb44044a8b97fe2002047c617011d22be030802f00622ca2436c30905ed21a614a82ba909b19fc1ab8bda908b20244fd83d28fe71b5c36647cd8cfe1af2354c2ad054517de5bb86988a7f0ccc3f444798cf21a62030c0130022003c01080130022003c03084790dc61ff223cc479002600440078b510ff6195c5d6853f10f219cc23c80130022003c5a887fb057a210c41d8023101620244098a71149627ec4ce87d50d3a1a64436826110ca16fc19785f70a160a344d38c53132226f45ef885486b30d645ef89bc8bef19cc19786b90d7a19cc421883b00461adc1478bbb180e14a229fc6dd00c111e603080130022003c5a887fb0c9e1b7443c406180c22d8443c4061908a004c008800f16a21fec15e8843107600cc01180310c9e19fc3548b9d10ba1f343fe865b101620245028a4b150201842ae886508f2213418283110fb21f5c4cf80cd17b2))) (q (q (ReplayFast.packedGroup 6 0x2c6a1b1c3631185093e243814911ce093c2464363879e01140cb84870292239c328865d10221d743d0821107c207341d283b5117e232c1eb848d0fc2093e5f986e883371b6438241978292239c46188c703e2028404f819b0ae215ac1e788db0af615e445d88df03ea07dc02286510cba204440987a114e60f8c1f0845d08be0eac1278113032e16cc36e862e849f21f4048884101ea03cc4c941978ca219744098a7310221d74405878914fa011443e80911082065c0cc8991134e1bb40e580f30596303c2a3811104b2093c31e80a706510b9e29a81a70a8d07ce0a488e70d1a121c03f807d01021b5c40c8aa70d5e0d8c3f7419b82922d9c4734149901e237c040807f00fa196c3f7864f0d6a052440788df0c9e28a440489fb03e6066c45b880b1502020403f807d0cb61fbc44c884d058219fc103899d0f1221f404888c306a6227c1e982ff145a14145ef89910e321cec3a9817310a907ce33f8509113e230a0cdc67f010201fc03e865b0fde1d8c16088cb020a28a440987d5101226744fd880b150229f440788df0c9e21f4048884111862f743b583111176073417180cf018e0b9c3e381f30e521d0c07c819b05162a1c4c8476b901e237c040807f00fa196c3f782c1145220244ce880b1502193c04f809d01361dac0e081cd1176089c0f882fd06020d34078838117a2047a3b1c4a30ec51dae15f809f013a026c3b582e3065a03041c08b5b023d1d8e5148809133a202c540808100fe01f432d87ef101e237c327848711860afc3cf83110ec622ea3cfc09f013a026c092812701e2321c5ac82fe8cb7203c46f864f1436230c03e807f010227544718a1309a630e43cf86910cb51e7e58f865b93aa238c46b85b50a62196c4658a13099a29f440788df0c9e2cc42a286e90f3d2c7e40788df0c9e195c40489fb163e2cd62f883d2963f01f403f808113aa238c50984d31872133458f85b11906132258fc9d511c601f403f80811426134c5c38c389427292c40788df13aa238c339864f154a16fc2e08a291012204c4fd899d0faa0cbc461867317ba21f40488841051a0f4c1638b0517be1c5232dc80f11be193c50989d511c6196c4614a29901e2cd232dc80f11be193c426867307a6227c2848353058e138440788df0ce6193c43e80911082196c405880914961e244ce8aa5051a09545ef85bf1351275604f809d068227545af838693ab1ad403f807d06c1203e4ea88cb090e14f402b805b1452203c2478b1701d128a64ea8b1e93ff28a418040e9948e2a14074480f803a203a4eac9d511c62df42708aa510421df43c088c7076a2f5c23d49d58dc2295c45d808100fe01f44ea87ef0d6a027c04e8ca107160b0419688c7000e18dc4ff4ca1862a230c45b82bf0066231a64fcb570d7532762708aa496fb236c2bc8b7c993716d42988b2f0a8e0cb40e082f2992f134c5914c93836607a2641c07d00ae320c03f80590485323645b8317094a280c63e4c8781820b8407288be95ef028404f85b30b6a2bdc316482b878220aa641c01b02753206275869c876313a41d8847a98fb027404d8057024e049405980ec8e0b028404f86030e0931ce2ba866898cf077417c4ab5905e20b43c08a4b08f61a641d28ab495372a6c0834c6583520ca258dc6430a6614d458d847e970f100c5c34c6396ee1a6a62dc4030985315632787cc98a30ed44fc4a5185ee02cc5284c43832e14a261dc5b50a8d30ae33a85b50bed2686050809f0b6616d44d04c258b6618b2611c0e5091d306e2a4864505c5303615c862a963315dc58c498b868a22ba40cc68d10310fa64c583e8980f058c56d8bff803a03aa5f4c2f705e605845f44bfd85a20bdc17985590ab605842178be984ee01a25f2c2a106c2022c30d4bdb8a2604e42634bd5894212325dec43102ca01a2451c46d11452ee6262817f02a604ea5dbc46716a12ed634488af06921aba5d9c6af0d66192c249855505f12eb62bd8b9d840215aa311c5bf0c452e5e37785270a5211740a589a897031a1c36b8a9716a62cdc5b5c51b16c30d7c3664b538dae1a1c5a3c61917012cde4618017002a00643ff4b2d8dc60ae43194b2b85a60b4441e884b084a0e7c1d085690ae208145b68b198af617ba573c02b00521532572c0550fe2170a54ec35307a60bf42f88ab090b72a7426347d7916e005c00c80150fad0d8e196834d013e026c1b188c305822e5c32882fd038207340f88227117518d60e7863487b70e9424980c1022a0f6c463400f801e216a503c00f140d20d600788348553003c1544a5f801e297a568c00f1875272e00789ca9403003c5004861801e2182087c00f021d1c8e0078722953f003c5de4085801e0212041c00f010500fe007803e810f003c0434041801e0102545c00f17f9010e00780429507003c5db45e7801e179a53dc00f17c929460078bb4942b003c5734a0d801e2a7a4e2c00f14a126ae0078ad09347003c50a4803801e200a4cdc00f1355240600789c480d3003c03448af801e266a43fc42f078d1e46010800f0c961e44528487982ae04ea41ec00f107921162f888448feb099c1214747801e01040218085010e186c2b8431f863e00821b5c34106d6057c0ad86af0d47192c17a451d8cbe14143a3431f801e0d0404180850dc6147418f83070d46018c2ef887918e51a8e007851d060a) (ReplayFast.packedGroup 6 0x2e409d483580ae005441a485595d2132c2618159085a13fa424c5190c261b22420c6150d95207602b8017003200543fe480f853e024602b80908feb0b1c3fa47e1840e1f8201dc2d7007520362dc8a78888719cc22147f58ca62a723f0c6b5000d1efe01488488a7f19e429f479f85ae001a12ac67904a91c8633c872080771ad401d4795858221c2071c09501c51dae3288c6a851b19e414647658bb21e52039c68500e51d0e3408c888ccb1154602451f8cf22bf2243c60717590f6e33f889e86c719fc5e1424f8d2220720a4c29714c504660da87f481d302e444d40a180ae005400c80171079027e02b8a8c8123005c54f407f86a628b202dc68b0c990166060848280af1dac0a488d300b2016c0488057078a01fc3a1824f0a9e17ac040c6e1191501fe048814911a6028404f88db0afe1b94319407d8dc21aaa02bc0e90ed60e7402b80910292234c03f80810e86093c03e40e981222c5c00f814911a6024402c85750cd215641848a5703cd01f630d8a4880af052446980910142027c36d8057003a007c08c864d0d0e238c03e85b301d10466243805900b604643a1824f0bd6066c16a41198db6052446980a1013e03a65b888da80af02440a488d30db6121c3b5805700b60f141ed851f0eca153c08c83630cca123c05b80e88ecb1dac02d8c8b0789147e04886db0142027c28f864d0d0e238c57d807c87b71b6c0a488d306122a143f086690912154c17b409187b6238c03e879f01210f6e406809187b622fc46d80910dc62d22048c8e711b6237c327887d01222104471807d0ce6195c4058809149627ec3b288d70b7616f43df8bb10d7214241468c528f7f01f42f88af68ecb236c0a487bf11a50f6e1ed876511b6238c0a488d30142027c3718b68901b121c3b2811887b701f41ed879f91b61b7440643db91b6237c473864f05ae00ec473864f0cae20244fd807d0b66052446980a1013e160431685f107b51dae28f814911a6155c3b2c74311b5093e0a488d30b661734127451f8292147c46947438292234c2d985d7049f01f447141198d0e27aa04ec4e10eca2a9203ec07d0292234c3a188df11b6026e2bf89e080fb1dac46f808100fe01f43f7824f0232232c270809d013619e419982c10d3e20843c0877505c2030406688b7101e1e7c2338c39094a1934093868f062e00ec473480f8c721e7e160833305c2031c4e881c1082213840a488d310fa0244420847b074a156c2c188c711760ec41d48ca28ed7020403f807d0ed5093e127874311bd1dae3f787638cf22ddc57e47438232232c27088c30cf2263c53646d58cf20ccc017424f8292234c2ba81191196138436a86790d32206c4fd88c3049e01fc1688205061219a436d88e7143e0f4a395c30f0de51b561278119119613840a488d300fe01f404087ef16861b5445b80cd1526156c1d28bfb0daa22dc08c88cb010201fc03e87ef057a0ccc57a46d582320c5436a424f8232232c270814911a6027c04d807f00fa02042c1824f0fde19e4189823103821a644108775191a0af4382c0cd06660b9236ac4a518f9093e0a488d30b06027c04d87048233093c08c814911a615dc36a8b670ad11b5612781190daa159c0a488d30aee236c050809f0dba18c236ac14911a615dc5b3856a8233239c127807f00fa020408c86d50fde192c5c688c30ca619cc03f807d01022bf41a9881b0e4227ec61c86bd090e2c1a36ac14911a61f841e08b6c8233239c339824f0292234c2bb809f01361b5446f88c30232227c4168a4b15fa22fc382c1e316151b563278673049e052446987e90a7e0cb445f81e3060a0bca08cc4870a022ea4250866d0232271a127c6d511be230c32886591016292c23c824f11ce2d9c03f824f11ce0524469807d0102134c61c868f0c9a09642b5851f8ae6236a12cc1bb0409093e36a88df1186194432c880b149619cc552869b11b60cb446f88bb1186194432c880913f619cc5ee880b1496052446985730f7e235c1ed824f116e096446343db87a6230a127c14911a621f4050809f012221042f885f50e1618b445f80e5049e0c1c2aa82fa84b3139c27286510cb220244fd867317ba204c53988110f421d7443e8091108201141ed85f50be626444d3825d04b2303a1edc4cd0ce61ae428f852107c60f6c1f246d589421b52374c1f1143d1b560a488d31476052446985750daa1b6c33346d58612230c47381f38ca6001a0cbc6db148d05260a488e703e61b6c0cb465d862e06520cbc1f3032e22dc18a81f3032e288445b465b836a07a222fc0c105f5093e26684e11196039424941f391b6052447386dd11be065c45b809f013a07cc471824f08be0c1c1c58679065a1a6c46188210ca229ba22fc08100fe01f43f788e3032e22dc1b183111176230c3958ab886c7027c04e805900ae0d2c1c540ed803603b20f9c14911ce1a1c29e848711be01641b1805b0d5617a432f880b10122a044ce81f286c7052447388c7013e0284301862f0b661b5446b8531090e197c4058a7d0a8a2bfc2a383a511961ba4246424f8292239c4d088da83371a1c36b8aa6832f231c46d814911ce1b740a488e70336237c30181970a7a028404f807f00b618c4317857b0b6622ec02283630ae2215c46182050ca2007c0dd865d078e202c4088a050eba1e8410881cb049e232c57f83b5183e)) (q (ReplayFast.packedGroup 6 0x14fc67589248a7f229c29f892299830c1417a82f7065a07044538ce910421df4538854d182225aa3a4c63b0c9e1d24492466190b602244cb848f0c960a4c150808d19e60e9467b862f198219841b382f50af622ce4598cdf000d33ce2888cf299ef109c2324cf38d1e335e21a84c2997b07ac13c48b392de25dc2988cbc8cb3336466b8ccb0d7a20bc53886591165216e42d818910e9216e42d8ae919e6131267ac50f003133ce0c8850f00320f22678c6e30c5d33be33f868312ed265e05a899699db19e4341897499d70b043a4485b853a0a8442d857099d3229c34d4cd58c9e195a665c9dd130521d61e483cd003a21d242dc39d079118f642d8cd519ba005c14c82a1013e18f42a98bc519a2332c5cf84c3092a302266ec1910312131c2628691173d18f631e8ccf8d22336a665c01b19a2332c650463d90b62e7c66e8089003e006c1a683a5078e0194667813b0382328426286710d16140431e857912fa3394673c8a712f533966708ce38a9a25a2670c7dd13f61af465fc653126918f6345867103820d3465f8cdf0d7a18f4417896b12e625fc3be8a8c99bf193c3298936997f25bc4bb8531197d33763478cdb10b61a3c5cf85110985336665b8cd899ab216c66a4cdb85420a642d54cd99986260a66bc7dd136227ec40886bd0cb2260266ac01f07920f142a980650842333e6678cd3832206242624ccf802e027c667829919a3192c0df4ccf803604ec2644ccb891e265e0aa813a90b7022c0468361132e022c00d868f0a2a130c42d844b027605546654ccd85821f8a665c48f0d1e27dc32684a315c5265e00f899707ea0f124cbc08d0116265c1b04cc98d16331e4d186b0932f1a3c4cb4cc589c2253a459c97312d622cc4bf4cc38ce619ec4ba4cc186da0da43174a5b860e296a31ec65f101227ec35e863d0ce627e44b64cbd997a24a265fc9810c9e26044fc896e997b260448a896f0c9e07344fc4cbb861a2c7a65cc30d05e532de339867512ed32d617982f9061603aa659c565037d32c621383c4995f10c454343038ca60c0a656c4f117512b062bc8ac099570194033834a98b71a4462d4ca9869e0d444c84ca783c60c1417d4bfb802e2fea652c2b90af608ba651c3470bbe1ab2650c85b173e13225a4c069067a2d22623c60d188d323632682d105a6010a644c1ff182d321e2b485710aee0812641c0cd122d07662bb81d9138531f60ef82fa8ca3128c611464f8ca2193c49a4c478d1a1b42615c5770ad52e060958c46958b039454f464f8ca2193c49d8b8112721b743018c2b17962704562835f166e24cc5da83d9156e15c424c857b0ae60814498801b0206128c49686fd10421c02615c6510c9e24ec36e851b0a32144459b892f06ba0ac440c8c2b0ae631d456a4c2b8ca224cc327893b170224e42698c2b1261312614e8204975b146c5d643e187c2011447e43b9808a0ee23a4c3330a3e1d2419240618c060182017c0cd005d30ee1eb8042983f29a401f4c178aee15b2602c2930c5d2ff654186b297f7005400c87f897d31d743d0821307c60a9422c863097af1d3c3864bd18c062e325e5c6030dba1b3a5e1c403131d2ef61eb83d9002a010a5dac49f07b202825d6c51901212e363478bca970f13346244a7582c603aa413c0450cbe29d408847378e6e209a3afc0450ebe197a5bec65f10162dc65258bcc96d309b415d4b6785a60b443fc4b5f85220aea011c5f500452d6e2bd8b2c96b30d7c3654b4981c20bd225bc4d9096d0cf619f833d00d12d0e4038148962f128424c4a15942a2c5c35686ab09ee281a598c269048d2c7e0eb82f296371abc3558b178bba281a585c1dd0ab909061208016960f18643654aef87d626a24fac64f137a29ac577498b8cf227d202bc05713152bf602b8bbc95f7015c5da4af980ae2ff2503c057140d0aa602b82a894bf015c52f4ad180ae2b424e5c0571395280602b8a0090c3015c430410f80ae043a391c0570e45005e02b8016802b015c00a401980ae0062541c0571505179e02b85e694f7015c53d4a1580ae2852506c0571419271602b89c49357015c4d549a380ae268a401c0571005266e02b899a939b015c4e6499580ae2652480c0571201012602b80489377015c4dd406980ae01a2457c057115d2bde02b8091002a006400b80430add2ae602b84f109da01a254fc4a309212a76072815f091d2a4e343868b12c92a362988c3a8e37015c00c871a950f1a442d44a7980ae29e428d8519002929e602b851b0a32005c60b87fa94df10bc218849294db015c0f189e70ab610bc5f4400f80ae003c52d4a6384ee09d417d4a3b81c20c1c44b47a580ae00643d24a29889e288626589f70986287e0ac80b8943702cc0814a13853e08124f5c4ed099127564ea89830cee25924eac6730cfa258a4d0c97b0ce625f24c7c5af0b520a6c12148e78532090a471c057176a1aaa41dc3130dca20ea202c44b0742101246fc57d0ad5236e30c86d08173061c05c48d78aee001a469c5730ad5232e26c8aa487bb0ed41ee472d8a622d42080c10101051116222872c86070d4c1638302918f19cc552865316a9230e0808139017d22fe1a988bb8f8e20b435f48b793f61e4c35e86b909620a3c21e8aee916714c4459489f858e245a44dc423080d21f657c869890e3132c26181590275215e03184fe8173) (q (ReplayFast.packedGroup 6 0x337c2bb824f10b60f0c19e800690b71a4468680fb10b50a1e0ba813084770ca4192828704751f2633c8d2284ab09540de8511188d09560de868f04a905860b087c8998f018c09b80850485216e686885b15d2005a604cbd703a120f6163893684470284604883c80b7088c5e8868b00b6022c07d8b9f07f6331a1e5c0b3007d016e1e5822317a21a2c3588ca102ae2e2c02d4cd18d222ba41fd8ccb178a08f46904ae98b520a6c2d74ad787a624c2111c3cb044527ae09c808287971a4412783cb086a0f1c68f8a8713d60194308818b0d8d0f2e127869115ae0f2c57480670b5e03ec120898e999f1514660c98d0a3d0956288825499571864100857084ab1b4469484c2844709540de8d2b199e088c66b8ca103160f1c0328b8b0c991aa60ef82f2844733cc1d28659078e01941d28cf3086a1b9c1e484c50172126c24480650172019c325849f0aca15841ec897b198232ac1118cd1003604e400a82490d51334609d8c3b0112091c66842238442088c1c14cc199da3302679ccf3085a346439e83e89a5709542c34d29889e2e7a693c64f156534961c38383060e0df2691c3330651332e1208bc484ab332c12a4d2180d2090c06e808499e3130c33284c8999710d42fd8a8697bf265c17c489f8582227a591c353125919960c5899684ab095434589c5079109563328255074a1966280865799be337432b893706a6196232bccdf0cae202c32c8a7d0e0e29fe1a98bde87c325bc4bb898319962634591425584aa10b468c8cf084ab19941e48435078e1314032840d017215ec21a84c50252337c1d2804b093612240038cdd07c2127c1e7825512d625cc4a3891112fe23ec2da804514fe22aa12accef1822202c4088809102629f452587890f4227ec4ce8a7304a90f8618388171772047a12ac78f093e128c1e7884704aa25241f0891284ab09545efcd2112610956163835306c60f4c18d801304aa29ac19b8bdf006e26a266ec98119ba332a690c933182622aa68fc435078e10b42614d1b839a249a5e8c4ef15ad20d6158862e8d8f005409d4665837a2f4231ecb17093a143c41a43e98a2212620dec3e90c7a06f43488cdb0cca15d436346658d22007c33086650322006268cc48515b51b1e36381bd0d2218f466d836117da235a4d5ccdf000d1b1e0de83e9135612ec3638a869a272c0c4924cc985e60bec16980ea97db19343e182d3010526ae0de869119b60fa4326866115b6121455c849b031a02ec5f6803e8cc31a4400e8403199112f637089aa837b12f41ce8661037912f631e85750c7a15cc68c83e9037a064425e850f013e344c1508571191a235a68cc511037914fe16882d3151506f61f481bd003a0e7c1ce8d190a7e132c3478d1a9a3b2c0c4914d1b893e06345f28cd3013e15c2687c4ff02c6059417c41bd8c7a0fa468781bd1a3215d468d4cd38116334a68dc48b0aa610b42bb8be519be001c3de805f05a220f20dec1bd1a1d2fbe19e8ca6837b1a3c1f48ab90c7a154c326835d17de2a541b7836704f206f41254d198ae618f2687cadb07d12fb6348823f17da005a67ac42d079a121424c463d99ea06441f4863d090a10b439e850f013e127441a82a11a1d345e19e82f49a1f1cf42b84c058542301267ac3e90c7a12142168cf18e7a1262669c08d06c1333e21683c697df2fbc5cf8015199314fc2654bef811606245cf84ca8ffb1b8453347f9856e33c2330c19119ea0a7415085708c7b0fa421683cc8a7f05640c4813a87d30fa466783c319920fa466783c10c7a198429f869119b62fbc3328015069a1ff433c8cd30aea005438d864f0ff1334e66786610a7e0fa431e83c10a222fbe3488cdb06c22fbc01f8cd2999f14fc3488cdb0c7a333c0c886650032216a667c53f0d2218f462d885a97df1a445f7801490b7343442d83c487d3333c29f86610d22335c687801508aa0fa2687c63d0a7e19843488435099204ec031898e99a7010c4fb43e987d216a2667cccf0a7d216e033898e8ff31fe42808a650ff514fe42d853e8f7b0cf416987bc8a7f14fc2ba8cd29a0f10e434e40e9893e126425280e89a07337c68348d799be235a669c63d0a7e340c669850119da0d342b98d0e9a2b27f41cd4d0f99be25f435e882f14e230444bc4cd399be334c1b0808d173e154c1a688b3098a192c4cb805f025215cc2bb8d0e99bf193c66f89809a27186c0504d0f99da343c688c9830076249a687c9790cae202c3c48ccd12453436210839f0789342e05c84c49a13260c4bf89130c9e1f82683c657130200ec4924d038c7a340a682c33d05f1340e34785111165340649282c1064933fe3278006908f00044234cd381162e7c6694cfb8c9e25e2459c64d098e130c05e8b9f073e021a29fc53f10b71a2c35883670d5514fe42d86610c7a33cc45983610a7e198467d834d074a12842808ce719da15f467c897d19c2001c67ec6370ca615144984cfb8a020e941a6897d19be196267ccc23091e286c06f8ceb9876127266ec9b5182122ce679885b0cc218f41b0808d05420a74149853f19ee18bc37288b3092a15c2459c66106c20a7415083a50af6123c2b8839d0086037c45947e98c9e16d43f447498daa248a330c08b19b914fe679885b069a02340448b9f098613143308b9f098a265c2618ba90252192c67683a50b0e25ec4538cc10e92) (ReplayFast.packedGroup 6 0x33ce0c1818d024933c618281d705f533961828d16995f0fec6574ce386ba0d7c40e4cdd85660e0266bccd719b11c6e33c871a932f131c2498189132d33662638997092506f653d81bc97731a0c5dc4b21802e00643e7407d80fa25d2363c6c700322c82668c3110711333e34785110d913326678849299830c141a084ef133613d40ef8cc89903298c55c4c3782b6057417a4bdf8156034a5e4c6e30d660e2c0d08a0c9787064461b4bb985821eb25b3c0b9093d14ae53e8a810a561f1a5afc30503be089a5a4c099012a14ba56ec2db08fd21d6543887495a720344c6899e956713942df8aa4950f170419a876c94ff021c203445f8382117a4d5c691003e2f0a13cc1df04f11e9600a87a490f3281c3584215838a085243ac28d18a5196e20e854486770cec640426784ce196a1dbc3b70b7e1512434c1cd1519215e06f849290630f4c49a47ed8fda20c23dec4cb02b2297a3b9c0e105f50e5e32c8ab9072d1c6e19982c10645196655c84c689771dcc35d43e1860e2d220f4c0150e3506f620085ff150d054e033885680b7054c21681e900b615d4155873d162d016e0de81e900b6311c34786d11a521584510405b82a612ec02d839d09ea1a2c0f4839f099602e400e83e0897707a40a984bb0c96016c1ce8cf50ae633ec2b983c10aee154c216897d1a1e1fea25dc1e902a610b432c873d00b600741cf84ba8cb319641e0805a8cb307a40a9842d1a1a0f1400e839d0977132c0ac80b907c3289c09d422583be0bda0f4c1e9044a054c21682ab8aea0f320f4c15309de2ae411285110cb212ec21684cd074a21a439e89ab03d215f415583e919b20f8443a833d121e25ec4b487bd124521d6673850104f207046728707154a263453f48698aea0892391c6e10e4519662bc822487d30a6c14b8570844b1404112851107d1195e4bc85f712f50fa667d8b6712f908960a9842d044a15cc1e6422582a613bc242805b078208941ce8501074a0fa432b422580b6054c25d81e913c5054e02d801d073e0e740a98659044a131443c857510d221d243cc39d162d099609d899710f2018c43242258a220894280805b073e09940a98ad30aea0e941e68065044615f4676897d12f6339c559830917920e6a569c9e30a02007c1d283c10afa12840448cf91567339c660897c93c7143c28980189357144c31ec4a10c79235e22a861a86b70d6c455892086b722ac4f1890c84cb1a441ad42258af2054a0f4c69115d1054e02d81bd02a607a41cf84c30d1e1a2c37384c5003a2ee41ce88d70b0e127c13288790449235e1cf84c30d1e192c262801d073a154c24f82651356235a0f4c05b02a60e7c261868b0d1e192c00f8c5b098a00741ce85730af621a41d2813b00c607a44d580070c6e193c4bf897312d624942da8cce935721e45ef486984ca289a0a9c05b073e00740a986598d16132407d88790d61054e02d81bd02a619c434786910cb221a41d28501073a161c66e850f0a26006410085710be233ec55948698d221a3c325855307820efc2bb8cfb12fa0e7428986e713562b74682806310d2058232cc1530ae60e94348868f0cb1054e288815295672acc4bc4153874a06f402d839f06b6196400e839f09922b4c07d8879073a15cc2bb84c902a6018c373838710d321a45af8570998f246c0e6890686b703ec1ad8ae9003120d630586dd106932ce22884550ae131c615f893497a3346c48943c984aa254a03ec4e112a1016e02d8cc707921a2c5e8807c8793331c638805b074a0f242bc857d086a0f1c032842d19c612842478cf10d22339c4be8cb30a023306668865319fa24e4660891699c710d41e38065085a15e41d284a10446123c67886710d22339c6598501061225f41cd897b179320bc416877d1496338c0e08bc905e5088e325822299a30e6c134882f0efa22ac01d891e87930f24663c57500b532866788ca1173e022c4cb4cb39a16126a638c05b0d1e15d421a83c700ca10b442dc2230c991ef60e684e284ab13844bd423d85f20bcc18780ea8447132407d8b8a80b7016c2b9897904aa016c1118adb091615dc68c842d0aa6193c11e800684ab088c68c81bd07d215845c6423d8a7e3412111c05b04aa088c34586b10aee0d044d5422380b615cc11e822304aa016c63888d70aa625f44bc83c30f7a1944081865f101227ec1cd850110b6273424d4c718aa615dc1e2806519be25f40038add95ba14045b3cc7107352b7668684c510b6265c05c849b05ee0c1c25448b385ee0dcc17c485b8c960b4445947fb8076248a134c03b124108f602d8573047909960c787fa847b088c0458b9f037a016c12a826501f6192c1e185530a26131456e8139030e01a4041849f0aca1b9c11e8269037d21160c3849e8ff7061c262426581162e7c2a983c50112019c12380fb0c96144c2628139030e020c659849e847b03ec32584c515ba04e40bf806901060e1c13281be84471a4412a805b0aa633cc127885b0786348c3268577049e1a441118d03101227ec4ce87fb178a332c0508297047a33442b884c7092a123a3fdc6110ac22cdc3fa8bfa8447337c3de87c316ce323411187fb108a1ffa11eccc700d208f43634d2380b609542bb8cdf0d222fb40034627829e2c0a112c627044a0e1a690c33307a6245a1adc69108020d6a11ec23d055609e2679c25500b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xed44b548458032005c01048178a221a3c46d41e192020784034434b8aea359213bc57d173905761c18389067a09dc0ae834a8fd319d43f446d1822622d2225c44b09951b1e045840110e1112e22583a1113519864bd83331245195e20c84150a4d18f64ba853112d912fe0f28c3287cb1b5c5684287850e0ca21eacc750c590ad615a81df04610d9e22c8b3a844b039417d40bd93e60f92016c02d0a2202f43638c470d1e26642638997031236444dd40bd805a144462386610d1e347c368402d8a22089401686030ae62e3455b8367137500b611285110d1e00b405e8ab909de0f541b68bf1143e121424d43d5844a00b430b868f0a2202f42778ced0c7a2ae42668d910ac2288425f8b5d03ca15742d98656817b193426184c71a52364c05e8cd918762112016c68f044a19342888b8d07aa13c4276802d11b615dc61581ff06be2ef42b443d5971a1a3c28884c3098e363c4cb8189014236446b14225844a180c36e8cce872f25b44938c031225089611284ef19da18f467384cd0cad089611285110d1e130c263843519b22f6c0c38a2709360f5c02184a319fa019c32682d1072d089640b85110d1e2e341b38af707aa347c4cb8cfb099a089455c4af78a220d9c34788db0141205e31e8817099a13bc6738ced0cad205e288868f0986131c21a88170ac2211466b48178a223632368cc470d1e265c363c68f0c1a311c55c8cf511b60d7c050436d9ac62e7c2ab8d451ab90d9e0458d86844b1a3c36886c90c7a179446d835f06ce0db41b78af7044a1b1c6b188708d8f006c40b8c80844b358c438822512f225ec5bb8d1c805b1a3c46d86d1005a09643638b8b1a9215c26c9c01f036e33f4212855c9b23153c02d4d8f898602340448b9f19b100b6347808b0312226c265801f074200b246dc35d11b5363634789970da12d1e36e8b4696f7067c5bd4d8b92e625ac2da897e9b1308046154d878d1e1b440c4889b099632f61d085689903092c65e4987894e308c072830f1902129c187898700b619b26bec4350b6118f636d863d0a2b1a3c28a8a948c7b1a3c36d8b470a2e005c00c8015008618f25b0c5791af9145e36d868f0a2e2d825cec611173936164e18c7b03ce019c1e24d839ac60e846b242ab8556016a6c0c5b30aae339a6bfc6110b6135f63018af687ab185c1ea85689af72b7c00b4b578ce62d5c35c445588a211542b442ab885e0aaa6bcc295052215aa14dc297053615aa6bbc3b5039a24126b6ca8d1ad926ee6b2809f137615aa6bac041008615b26b9c6e114ad35c62f18b869adf006400b803e9adb30844a14d6b92b2252c494891511fe210c4b74d698ada15a414f861a9acf15f4100856c9acb15b440785689ac7113c225856888a715ac229856c993f19cc64f4d6184ea07b26afc049046135765f88557084a01a266dc67309752bd615f8af497e3156c13a8556862f0c5c5f8447f8fb6336c3d287d70fde00cc23f4ba788622e9a6adc867114223544d44d5990c6227446889a8807f010c01f849e9aaf249c49c82bf124e2d3447e4d5586261b942c286689aa716143794d51857e00ca6a7c5b512411db634e876d00fa16d466242af855e08ba6a6c98d0a951bce18b86f29a97256449482c11a55226e265889b098d352622584ca9a8f10bc1e645258a4a1a723a2c7451601351603280630bd5350e03181e5120135062c1830d14d934fe2ae805b0ab134f60cc85289a7719e433f8982985f19fc1638c2e9a7318c459fcb3f0c5521061ae88408dff1bfc1ed460b86ba182a66dc0150032336a305c6d90c161b2a3edc0150032005c3ed4cdb802e2002385c5f50e15036632780d894770cfc51d4a318c9e28c225bc467096d28863478a2091c71a2447148198c1a333c3468819152e1b2428d809f0ae2028414c85b119b6109420242cf987a0b3a45bc67d116d2e5e61e8b96945f194c5174b518c9e2d425dbc64f176d275e04b89d69477018c51d49f98c9e27e23f0c2d70fc12ab63278aac95a719d45694ca1891632820ecc01f03b128c633e8a30896f19dc25b4a218a22288236ac2c10da931463278c50970b193c5c24c038c9e300a635c64f18d533d63488cf4961b193c5864b5f85662d7a3fcc5df0ff11f2616087c88cc3198462d4ccd8cf2333265dc2d1197531862338c6090931a34424431b8ca60c6a1b5c37106d512f634584bc980f122c6034afd84ee2bf269bc0a7047534d621285e89a6725a449188f9128a00cc4874d2b9a5625ba575caeb0c651ce639c81309a5b0de41184af983ba2be2574c1dd138516be57481190b5d2d7626384cb0846101c6968b5c816b02d40aa80ea9a630ed46914d2f886210a43194d2d803a33f42654d2b9252252c48a803311fd043e370810e9a471d1423d4b9b80b61232590c4310bdd089642b82d301be089455c4ad786122e6a1e5cad712dd09ce1e5827288ff0054590445f876a2a8415e87ad0fba1eec4e7845f08fd2a861da82f505e603040e08aa0993729f45258c9a9a371c044c688aa9a2f20843b64d0f803a040a50fc4c3143e132a685c35d06be07a2681c1e50ab933f6227840696bb007c5ae4cfb89de33625c3c92d122e2c04476465b8832196a3f1c2c114961e2468e8b870fc533e6229844f0746021a123c26b048d28a6347845314511ef62018c5b0f7a26aa67ac401100d) (ReplayFast.packedGroup 6 0x2d9c2634a6f8116334c0d1838087ff00b436b840918022dca0aec33d0afa15ec16982d1060a015c07380e5115e01a402482b316be08042b2804107460ffc00a815d0dce0d7c6238c0b070105761c5818302b90f9602b82eb05a2039c45780e501be0c146ba8abb07ca29ba586c5a50ad12aee2178a6f80d2203e0248aba87cb2e74033842516560e8c2b380490459015e1f28b9d00ae29bc08cc30514c62fbc67285ef0bf62caa02bc3e5060a298c34485cd115e015c5418ac305f633c416987910232124c1ce8d7d0ada183c10b880f033a2b560b3818907010f961828a6315aa2c3459083e5115e015c54182fb02ce08841c0818906c12b562bb857b060a298c308820115aa298c2e98a830ae21cf42494b0d8af615dc5868305002a183c5908057158633c4169879107fe212a590c5770af60c145318ad596422b542f74b0d860a298c0ce88af13ee2c8456ac42f09252a864c58964951715ec15c8a618b9217ec3168c570ad117262fd80670b9218b420f85ad0292205252ec3151909293e4ac84d912c928663038605002906f652e84010d22143c26181590c1e093c40381bd115e2c82226c6050dba1a345a0844d19662d0c4df4a13803e019c217898e941f2e841ed4a018be22e841e949c993f628c24d5c6b50d25207655b8499093603f407f8d7b187520063eb8b968f531ea418d47ff8366081226dc64b0ce2119c4e48aa1076a1da43d985b70b720cb469189b10f160c8c26d89cf03523022007c64b18462b14216800e8fdf05242d847db957233223ebc6b9051e1af23e7c31114c11e962e686890d56155c2168a00882f0c24507431f885e1232050c3b511dd00fe07388ae80431b6c420884900332dac01e4017868e1ab200ac01700320054010803f17f6180c05041e98b762a9201fc019002e005401f83530ffd00fe01e81e9063e207466a880913f619cc01f431f882e1e9401e81e90c9e006400b8015063e1f843f7438f8b9a0e3a20bc03d03d2105c5fd8cd5101227ec59b83d30be2028223fc8af0d61038e19780e30a51110e26784670c41105e00b8019002a008415c86dd0af6180c69c40438d0e271201ec017002a006401080910032005c00a803d0696010c4f087ee8697161450c4043802e006400a834b05ae1b942bc8669062a010a1a5c4a11515010e3d287ef0fae005c00c801510020334021834b0f9e1f6c20b864708fd096e3718bea807f193c00c8017002a1af4280803e81b31bbc3398bbb0c9e096c22180d90e29261e248842d17511fc64ac84e113051f6663e81c312c51e6656a8d790c0e2cfa2e1c653007514de1688ae318762fc227ec6e109f912de4f0895e883729241ddca130ad90b661a085d70fb106ae5278cd481a30f042498afd0ab902a666a89b51519029e3728a6680ab233401688e48017292c502867708ce06ac34c847b04c2053420d8b050dee015439387990fe2029c00580d105b2261c29b87c68017002c054888f0775029e502846708f6106c33b87b9076a0ea42e1898701a202a405387c70b1e12da4c3ca0508f6106c64a8b0d134913f625389ab130e2b14611842d09f90f464ef8d16843329241eb857507a206cc10c8d84996b1a342d44caf8bc624e2650c82f16960c6a5bac39d16e9304e609893897ef2fdc4c14c8192b6258c2da895c98fb25241da896c98cb0f5c5244ad59af22b521a5c7f30c0a0d2a619cb4b060527862bc89e0985335e41ea4c1f8a0a24ba5f8c18f09312e363708b8c89ef127424c818f09ed2ede2668bd4972319ec33e895c8d531aa40344b8d8afa322a27bca1b0206123c00e84f7078d2e2e26a8d3c96c3253c267895a8e831d044b184cf12ad2d7615f8bb68a6f2d9429b85c2961b261416185c30a7314e43e34a9d91461c6253fc3a11453358c2034a27886213ea08bc31101c2045c50f4a2183ae0b441a08cb4943f0cf466e806894170804156822e93ef0cf463e80689357039c18784a7153a049a4ccc44918ea18ca438c3410dc21ab2422c0fd183d205e28f8916837706ec32584530ad618442d280fb002d1f8e36a89248d931a2c65046c78d8e25e20b7c02d0a1e12546b4416d82de05b417f46c78a0233540168d1512f91a3e43889548bb707942ac4517826208ea28ac57713cd112e0cf8cd0805b00b428b844a8a2315f459c444b805a1b6c01688170a221a3c54a8b6110890ff60668524805b1444016868f13e625e21fac5db0c5900b6288844b14521454016868f07ea29744cc86c7026e287a1fac511135627dc078851519da0fd4347844b14521b2436e8b8d069a205c64387c31246197c40588090fc62674586893887eb1444347844b14521b2436e8515005a0fd4200899902a62c842d443f5889614443478a290d921b744d58a2107fa0fd424c89f7005a12a407e857114fe15a40ff858693570f6422547f38ae615a228ac44b0dae14523b5c153164226aa030c1ff00c1112e288881708962cec1af8c468897144401688171676289c28888171676112c3f9868f14162f2c1eb8c8d124625ec3b5893488971a3c0c68189089627da3f9c5110d1e1fca513ca27093203fc2544b3b802a35ba592c13118c92bde0dc8204943f32bc27f472d8c9e1cb2505c02d0d1e14444a989f38c062e424cbcc2914162c92422c0151089236e0ff845291370ed455e4871928e)) (q (ReplayFast.packedGroup 6 0x174e0958324896f1abc51386ac86930d2425b45a787ae32322d1c01f15d1158e168854d85a6020a29bc6e117e90e3e32582d3131e0e7c041415b82b60aee1c2838b05260aea089c42d071d02960898115014a035227dc5ff0c02005227bc2c713d228b226dc50512bd12ee4a28bab12d112de5e086ac88132a5c3668b0707ff146c00a43e18a0a231a1d8c0dd01050bae15f8b4c84432a6c465421f986e068a0d7c467020e11ec1d880cb018a06ba10dc4d30e9a2f320cecbc5080a16b20b3c0150406090430882a2827f15642ab81e5078601a208ec353097504662bb8a6c81f720c44be4087811a183c5a24041808215f408e8cbb01f6021c21284051619021e020811d197603ec2be8a390db602cc01f8119085e04fc1698086827f173c03389d50e8232ec2d98865018204fc4a6895712b224b434c85050dfd04fe4ea8741096e119c23e87bb0f0227ec410813f154a24e428283da8233010408e8cbb01f615f451c86db04ee02cc01f83050232059c17989cb04ea17ba0b3c0c113aa1d0413b85b305a6212c07585f100c617bc5b683a512a6120c3dd878113f62084418813f8d32260a07dc57d04ee02cc01f8691110e193404182eb080603ec2188a750231047602080b3007e16cc19f833d15fa297c212811d0d22216a08ec57d14720cb4182866d0db61d040248085038204740ae84b702c604fc2828ac882c714144a5415d92de14144ad413f896e0ed4233847b0f8226c4610411d92fa1d0408e897b051220843c083db125e24c4495813f08ce24b209fcb3d12a50476417882d0f02292c14487d912ad010602080db8afa1bca020c041016616cc06d411795ce218a06dc32d12f233544058a4b051225ea020c305022e035c020808305a22c7a020c3d7022e035c01f80b301b6297c6a3811d0c1e15c40ff8bc7008104760598305023a15a42b8857d0402086c0ae8015033e0d7c373838a823b00fc05980db14be351c2d185a50c2200541d18bec822f0c1405980db13ee109452f803f1a8e0c1408b82d305e9045e678808681b70194031833f01c2329c2f740b3860a0d04059811701b6174c45785d50d12068407083e105f633c41698083023a1b5c353816702c60e04473818906c204fc2018d7e82c70ab4110821f05d6061c08f411d87160e141568221043e2f9c175411786820c1415c86e3141a288c0af8bc881b70c141a0803f01b61b5c08b8a63194e0bd46788d351a8e0b4c1ff82b4823730ec2b48cf91ad1045e01f80b301c20aa46a380d71442020c06d86d7060a046c61d83a3084a287c08b811d09390576100821b16f6005208dc0d717ca334c61d857107ca027a06dc03f01b60d04016819b086213ec0b18ca71781036e0598341060a036c2bb8bc102ba192c553843113ee01a4159838b0706046c0cf8cd3013e2d7a0aec0db0aee0c14059834115860bcc06b827503ae020c2f48d35085e0ffa06dc0b301b60d0418282fb05e603843258aa7086201a4159823102360e2a06dc341060a036c0ae8383055a085c2b584530c3505760c18cd31375036e1c58385042e2f942b540b382ba00fc05980db0952102206dc19d068200fc18280db086229d417d8cf113ee30ec0af856d042e0e2a06dc341060a2bec553864b0d4629b40758bc1186e288a059c19d02ba0d0401f83050b660b4c56182f301b602cc13a88af141a01a4218819b154e136c27b808d01120ab44dd838289ef207c22a88d7002a15ac10b8bc289b71a2c0ae8cdf03c607041a08305040e08841c1834d09b633544058a7d12d22c542a6853112860ed44a844db85ae2374437896b126e25cc4b08955128e14c416384da833b057401f86a1033a12a4443840986820c1420484f705e6075c67544f785a233aa204c341060a040c0c681810702088429b82f2833b1a8437186d7033a1f0c20482d3056a30ec6b4808b08aa2e22204c6a10c990676350864d115e1a9c0ce80db0b9a174c01f82d110ba30ec2b485a5079a0e8a1f2c191174506765ce88af06820c1417d82f519e20b4c42e8c3b05d615b40ce821715a90bae00a8d8315990ad616882d30e8d05762be8228807f0c1401f8057085e1094218885702ba0d0417981d7010d08a63708a3882bb00fc02b842f0862215c5b6830502ba07fc0eb81bf044e17942d3864c844f15ec15c822882bb00fc02b842f084a021e1ff8082810b0c142be8d2d1471020e041808480af0c1460a833d0d5100fe18282d105a600fc6ba83e500ae021c1e0842f142227dc07282eb1575021e02b803f07ca0c145b685e50572021c218849301ca0bac6af408780ae00fc1f28b6d0bca284418289f700d2039402482b480af00fc1f282d305a235d43258305138a015c5b68bc102ba17a44fb827501ca021a0aec4250811021e40785e880af0c141e0842f178217a44fb827501ca2aea01fc64b060a15ec2bb8087085e1cf40ae803f178227dc072848909ed00fe01f805682bb15dc21783c70af6179458c882b00ae158c072804916bd021e16982d10c96057403384250862124c07282eb0092102411383a317da021604380850029089e2bb857b0bca0c142b28561044e0ab4595440985a60b443c883ff98760e8a0aec5770afa15ec16982d10c960c1419e815d0bca2f042f4879113ee0acc072804916be15942b183a307fe29bc20486c71982) (ReplayFast.packedGroup 6 0x23fc1758928856b1a644108b4b0f02059c17e42ad922e23b4382892c82cf18e43298d7080cb033436a401d84aa17144bc801d0d2217442ba806504ca26ec01e829b1af235fc0b384031b09099634884010c1e1fbc229401d84aa0072043c6910802021a00ec5c5003a25e212ac02d0b9a16cc12a8929124e027448d4255805a173432a82551a12260c3278d3b0e0e24e466a880913f6267435d8a2d0be207c461542558b661d8a127c137010508f6348840307821f6a117c6430c7e1a6423a854483db322464341df85262da20a9c03f0a2904ee02584fd0dd5049e21a81268273134c1f04127905621fc2d440fd92e200cc298862112bd036e45684a501b628ac501804b09fa1b8425280db1406012c4be8935024e0d4c07e4127894a280c395857514760c3c515849d024604941ec856507ae158406b853f027103f64a2895301b609542528a030e5615d451d8969076a26844bd804b14560c3c4be811d01fa03fc0ef84bb08f6120c4af86430182049c09d837b112e1a8c17d81530382131c4e7850119c1077e07f87bb0f0227ec41086bd0d762a9428084db0be216cc4538499049e332c2b28844837b2a8c16f40db92fa047406d87fa832b04743fd416f803e0f5c20d413986f60dc40cf837f047a005413382a2823b32fc4be411b832226ea077c4cf076a2bca075c0db0afa03aa00ec4a5062e019400e81bd04ee0052075c31305ae254c47c80cd06ea25ec4d083c90cc20b0429240e99ac207b40338aea803b0074045c57d147d0216253865c80cb129407f86f4803b036c6aa80850afa0c4c074808b1abe0c4c00e801b00ca15f401981ed00ce018c0a9840701de088c0248a0b11860052045c57d0a1e022a074c313055a295c1bf836f010a15f4016819502de022c6b48015092e04e40c9408b805a00cc4be89350ca625ec673821d07b2358c2b480e90be21314266811c810b00b4042801f0afa30ec3348d6708ae15b2042c083005a15f446d81ff0ad6186c14a8049062608ba032c57d13c2280c0b7808500ca00b44f0857d0116131453a8265003e132c3258ce5085a046a032c9e10afa00b422781df00ca03ac132408b810a27842be802d016a09940ef802d010a02d4132801f13c215f4019808b0982215408d426593c20ad43368082811702142be89e1005a007c261864b04ca022c61d8d6883bf00b41fc844e810b077c00d82d3010a219406089e10066339c10e897b05e2208418142f180660bc44bd430387921a62178c78112d2254c2708483076a2512042c033005a27842be8b3905a60214673830d043a0cb4178837912fa01244bd822f0d3607c4410881b16961e1c49a8363060604a458940859972012404241df861a019c0ef837d05a60cf465c437d80c6019c07589f682cb0b440b240338ffa1a84279899b004a187c01684bd0e461b844d1827114ae0df4184803312f90df61c5838303060df2350c0250d1612f439186e117821abc4d189b910b500ce00386390ca600cc498466d861a2622227c44f197a28a2334c3d70ad1113e227861b19fa02246c1461f89de187c3648ba88c3f13bc5ea421d843a00b467745ff97f217fc4ba4615972225dc34089648c270d4c390461192be23e43ca89228bff1a044b145ef8c26185400a444392be23e4221892288af115c30d808b1711115e5d688d682cb0b4c61d83ba82bb0fb457740258af20092050c2c10f69026e59189588067245c481892d11da210c49540258dbe199c25086df0cce12944f086df02ca19a4344868b0d0e19c404d8a550bfe0284323861f004a256c49f890911e600cc4a640258caa191c01286390c86119c4648895129e2544483893d11e2331c28280450bd22c8c0ae86bf105e1df43ad8775101a15241088899076607d4451870c82bb191c31c85f10ad615a40f883cf05fa2fa43c140a1913e17a42f7862501422c8c4a789510a0a14c445d86e909ed028631285ef02ba23ac47a88e911ee02840e68531099e2c9a0aec35308ae247c4b38b6102ba31843a287bb13f61e4c50486be88af1a8430884570cda2462350c90d120a14c4336c4cf1a6118964ad893f121224744798d51129918862678d228c3f2474233891a8c23073422145ff813620a46a5440b858200ca05fc0bf010505960b28a0d0dbe102c56744579862247a205c1650bfe189430f8a0d02be05642ef899b0b8e177436f86690cce35541588369081612542b4440b95b2102c22b80150326125c2b445ff9aaa17fa300c2c1125117fe4f086df0cd20594506815f0bbe2a0c4cd809b0b8e2bf426685b314ba0e1c1a6882904de17c444f821d0bd217fc2f78601129a253c4a88cc70a0a14c459986be8c031804233891d12b623cc49f8d5112111806300891f02ba31dc35f89ad160118063088921123a180448c46118c22243447485310e8918460e6862111e623dc47786018a6227622ffcd2b12b117be31c86531ad517a648b8931120631bc4958033125909be55b8d38843b1a0c342895c82cb1b7c35586ad02ca0874034826f15d5087636f866906e634ba04dc57f0dbe199c2f4857f0bae156413685570dbe026c334821d03ce007c1b98d190d6517a62eb86df0afe266214fc29f052218aa16cc2d9147628322eac90d0b6a242a050c0a111e111fe344847e87770eec2b4438f85a20e3a185c30b0ee5))) (q (q (ReplayFast.packedGroup 6 0x128456b8922897b00b44be44a799ce25c44be897b151a2634552416f8aea05ba245c5f118c9116e1998af488730ed445544378aea155a219c7d3104220bc34e869904c209cc28288a510d60474400442d894210cc270842c8867355421c442d8d2a1fc42f1865305ee001a155caab0ac6059420183d705560e8a17bc9e112a500be1a0802f05e5034606881e510c2124417a83c10ac5034617b80d105f5034e06980091a6d0ffe63d855b0aae06cc30e8b6e87fb2a044e840d181a2158a1a3ca83068e13e454182a903ca0ff417c8563078215721feca8303ca13e4154848b0ab90f8628184d108b6149a1ccca1b1a1e0f1c248437d89ba1c321bccc710f6506be26c81ae86eb1ad40ca4371904220bc5ee870a86b31b9438441ad94fa292c2a28699074a2eda005c4d9001503de27381aa81b312845c940798a320ffa00cc60b0c12006203ac8a70d2a01d41ba8d8a80eb1a546098075114e180c5008bf680eb01e403a88a70b661a5406c8bf7005a1b742278c8106fa18a203cc075114e16cc34a80790dba0d6421640d98d2a304c06c8c810bfe147206cc695005a01e65fb8cb70d2a304c1638353157e202c4048a4b13f6267416f84bc80eb1a54609807519aa202c4048a4b13f6267403c802d17ee32dc1bc81ad11aa259c1b88015086603dc1fe80d886e306b446a86951826335440489fb133a01e40168cb717ee0de40b4835301b106b634a8c1319aa20244fd899d00f200b465b8bf706f229c425385b5035a05a41b883e10be60f2a1b8c695005a2fdc3278353058e0cdc21d41ad8d2a304c03a8cd5101227ec4ce8079005a32dc5fb83791016292c2538015086603dc21b407980f2229c34a8075035a00541b88bf70a362f2a1b8c3710d2a132a1b8c695190201e41b888a686f30b1c16f41ad8d2a320403c88a7035a0dc6280850517962fda0d6c695114e335421985ff00f220244fd8a710c9e304c5dd81ad06e22fda0d6c4a717ba0de207bc69517ba304a03cc34d114e15ec2ea869500ea3354404899d13f6202c3c4864f1826087416384db1142235403c8a2d03ee03dc4fa8bf681ef259c2e0834d094e1a54016835f190200542198d5b066e174a03cc9670b82219c10e834d0c9e1a5460984a702d20d840168c8119aa04b403c82c7101620243c487b9133a0c941958a2d05fe1a5c19b81ad01ee05ec25a84b3073228d226dc69518260b1c10e834d0c9e129c26d8bf7005a0d7c640801508663354405880909fa1e243dc899d025a0bfc192832b02f61a5c2c984b489fb16d44688863113a16f4163864f101620243c48743133a28b40fb81f5070a2e0419b832489b70b1c1a6864f0d6a2afc1b0880914e205a44fd899d087629ac16f8337070901d634a864f1826129c13d8075069a0d7410e8bf7157e202453889fb133a29ac163801307c2013419b843b01b112f610e864f14d61af4253850b086d01d634a84bd00ea2fda265cabf101227ec1ed8c12897b229c34a85b3005a2f2c41a8c8106fb140422c84d318d2335203ac695182619cc55f880913f62f74453857b157e202c525827b06fa17542538075086f0a341f040d9914227d203acabf10261f5440489fb10221e84538867300de01d428484371a4e03642f985c112cd129e2df85bb12cd115e3278a6486f31f5c1f0437593c20dd41bc43fd8b6a16fc45088d510ce21d21bfc5130a1e00521bac8a70af2115c1ba88a70dca0ccc160821d19160dfc27083fc88af229c3728a5c889f0d7c5e5442d94320054158862a880f0b2429c41d783ae089a1f4c42908c90f861c289670b82356a1c2c5bd0b6a35621bfc9510b6a253a1bec9430b6a25021bdc6e518950de66a7891e86eb23dc2da88f486e314645e5436f858e1cb21acc6dd0c0618a422385688677180c2b98bbf0dba234c14f87fe862f1414507430f8d122712186ccd5149a0cea181c57b05720bc6222862c85bf193c1ac42d584322dba0f3c1b303cd0b4e2b1864c859f16bc69f4265838e09944c242b58ac60be2156c467155909de32f89b5115505c628581710a5109ce2858c4280172814005810684cb18fc32186470a5505f652f813e82ef05dc0be8d0084ab10bc2f5423d81ba02fa0efc673059d0766661876c8377194c5884167803e2dd209bc653185d04ce2b18272821f194c309404193c2010201ec2d10079040e3068cb481bf043c019408381be020a06ec1330105035e06b8082816f02dc04140a38146020a00dc01b020502ee489875f1291021e6ab895680cb036c47c40218d1a008201ec1dd037d00be1c581df0709007600e85d10d2200bc20187bd07ae278c1f48d7e805f1a4455587c30a990076017801d0ba22ae43488a5f0aea19340dd82d501ba32b2017c02d19be001c2e8801d15721a442e785cd163200bc0dd864c805f174400e823d15721a4452f8087010604dc06e8659091e12545ed8d64803b00b42e68d3b0b66095400e803d12fe24944aa88fb06660b04017403d803a00b42e685b3007a02ec03281f3102e001c410878102cd01964ac88ff00ca24a205dc9831a22194c49c403d8b661734016801d0ba215d41328d3b0d22297c13b803d026a07645558513057a1ef426584c71386020c2d284cd02be070405d88df032607c41a682ad1306255c49c8d570ca628da156c69910421dd415682b512b2) (ReplayFast.packedGroup 6 0x1c9c2d981d912f204141cc8a81058211541f98cdf05c21f1c23b8bde80e32a040a740039502292c33c83330d3a053c525851f0cf20ccc34e841d07fa097c327802908661e2416086f70e1a1c4439f874f0ece00ec10383f30f8e000c1be8005001206a4191832906ae04c2002c3fd1496147c12f867906661a7420e843300521c443b3870d0e9e1bdc39f87890582074c597823b016204c403b817504a1000e33c800300e200140e9898b165e145a069c3fd00520e640ec84330f122a04525867906660b04069811d12f2229447c87e10a3e1a741be8bd91106097c20e848a81a7292c199817701a6262c525867906661a74327803b040e147c20e83fd04be00a4219878915020b044798bd91106122e32f86f70e1a122c404873f0e9e2cbc25d40d39496147c2d983fd03822efc06944bb93f6074c4268b2481a712ac0bb8a4b0cf20ccc34e851f00ea162406984e115020ccc47888830915034e525851f00ea162425581770c9e00ec103867906661a7420e83fd04be00a4219878915020b0423982e1029e1bdc38883f30e4e1d9c3e380d30156122e3278a4b0a3e19e4199869d083a0ff412f802908661e2454082c117b21bdc3888ae50e7e1d9c32f81c70476202409889fb109905de52581d90a3e19e4199869d083a0ff42d98029073210cc1608c1909562f8c22a83f319be1f1c49b83fd0052292c28f867906661a7420e825f08661bdc39f81d90f120b5c1b180b1026205cc0bb84ba88ab07040e68bbf12d50df61fe8a4b0a3e097c33c83330d3a1074014843306fa292c33c83330d3a137428f841d08661e24160845509150946128871a89170fcc3e343a7915221bc4c94399873200b45408a4b0cf20ccc28f869d0b66222c1d3877112bd115625688a303521f221ccc02d07321b7401683990a7a292c28f80750bfa1a342d987890d960d3438d82330b550e9e52583a68733292c25e41d983b2122c525851f00ea0e643c4843b0cf20ccc34e84cd08aa12f21f9c25f17ae0fca22ac68d0db217f4365834d0e3608cc6be8bd483b30e640ec8a4b06662a8221dc43b073307641cc411b88aa046a25ec3a712bd07660ec8a81149626ba25dcca107b5122e1998a4b0a3e16cc540848a83b3292c047843b14960ccc34a851f0b6612ec29e81d912a617ec34886e50f6112ee52583330a3e16cc540894f091715d463c443b94961a543a08b02886710cc060843b1192122c46e8a4b0ef110ce540843289172a0419982c1179e122a253c57b1819122e21d88c9149619e4199869d099a124c221c3a519aa20443d0878e8877292c047443386662bc21f9c5410ec10e66016821887031bf4410847886f31acc5d9837181ce0aa2166c535059a1eb20a5c14b029a04521a4c349096d0a761a0802f05e6087c0448b68847b040411e40d181ca034210cc219014e25f210cc219004a25f210cc2190fe2256414e898311fe0b5c0668d3b0c020ccc292429d925227844be428f960624a2134c4a1162e12740c7839884330d644be41ad83b606fa07ec6e106120d041c1838b03060dac0d140ef88f60e9421b40eb843215aa019c0ef006625f407585f1051e25ec491802d12be019436d8c8b0f2a254a075c0ef006625f4040c309146500ce07e897b0d6a03bc040803301d608a4491403381fa25ec07780330102254c2f8893501b60b1c114844307e634ca040c0fd010225ea07ec0fd12a606b44918971126a019415f80cd0d2a1ad408e86610e92116c1a98775087506b62f880ef035a2dbc0f8893501fa1ad408e80db043a0c2457c848b0ac629b410280891af20a7410f8381065a341c41082c706a62d2c17e41ad92d203f44a98945076a25c4298869519ce15144d88823193903f607789710be617d403288d910d6229410e8a43094228fc184890f126a248c1b882bf128a1dd45a58bd900221c2c38a882514961f5451786b70dde2c1419c8c6c81030204077c433035a03f4077803312be1ad42ba8969043a25c408e85310a0a128420b892306f220bc1cd41ad81de00cc219895f0c72119c4a981ad094215f420b8268835b10cc077803312be119c4a986470c8625142ba89690afa17d42f988a510d62364032890f008a12840d68923039a1bec3ac877f042224d400881f5153906b6077803312be119c0d6895281fb129c07e82c71269129e65f843281fb254c2ba896901de08744a283b501f910fe26784ba886703bc2f8897d051f1b4c139cb5300f106b6250841681df03bc25e857501de25a44b8897b0a62179402d8ce70afa08742fa85f3114a21ac46c8065128a243c0228273151a22ac31181cb076a254c2508491035a030449a8731105a2f7408a871503322c12139c57501de25ec2f2805b19ce26c44118aa5099a2f541e440ef92e225ec2be890f0aea03bc298896881df2514139857519ce08740328575008a25a44af80ef12a610fc2198237051e129c49188690e361e1c3ee44a789422b5a21fc4d308ba140c1f6843f07c61e7452587b90e2e216434f443381de254c26988d910d6229435a85f90fee01ec21987dd10362a34311869f03960cdc3884433825a141c26987870f2612d42cc87c9099509ce2ba857d043a25a4298897d0bea17cc0328945121e257c46c886b114a25a467384d3179a141421984a7104a1df40e587d50c4609cc5c589a88997)) (q (ReplayFast.packedGroup 6 0xd401b84a1094a198c44a88810062033451c8888817b222404bc9e11149024e1bd88a4810f16040f1833f120101be001867709a62f3434e84b109660984209814715c901b625983190d7901ae308897a80ab19e4342896280a3171c34486e30d5a17ec2e386890b520c0c0258025122216ac4a380550dc6274c4928ad112aa268c1a1834510060fdc20f80510c5e119c158837306ee210c121801511f603b407f811e80ab1a242e386e313a600944b586ab13ca1e944d185810846044a028c95f004a2582027c707010e291435d404d89d2309a001c0031172013446e8d5511b1013666a880b1012267446c80bd009e0144035806d00de013404b8d591ab614c4525809303e22304327821d058e01fc3e388e500aa119c4648043192e238205eccd51012267404981f11182193c069868d0179034e46c8cd51012267404981f11182193c03f8a2d11ca0d3436e8a52817b01fc4724097812e236204cc3530375025e04b86dd11ca024c0f888c10c9e3354404899d00fd025e00188b90572160446080bd11c2034c06a85b3012e232466a880b1012292c4fd8bcd00aa026459a86308133000c45c8465088a111c62c80b10131025e27080970cbd035600188b90572034c2c08aea81a7000c45c8581012607c4460864f0bb210ac31984270abe078c66a80d3117a20242808567057e26745e940bd800622e42c085d7165a2b8400188b905722baa04cc433117902561a3849307860f0450382b481272314049809919aa20443d08a8f01a6140466a88110f42204c539809511a2000c60b88b8812b23140498095013202f41f188c9079e1264251849f01e21b4205ec09301320ed405e8cd481a7025404c8a170a59025e40987d51691000e04b88bd01a6013c037805100da013403581311ab6081c00188dd11b203546ac834b11c209d40db81ea81ab236404b88bd0006237406a85d700ee238206ac8d90006074c46e400391b2025c45e80d3004a23843728a890c96006447281d900061f4204bc251012e0c1c069820701d2035447040e98c9e025c09880d3043a0af4027806f00a201b4026806b1ab605dc66a88d90382202c53e8a4b033a2efc6ac8385047614c42a28b2f0f8e0cb423a80e905f5067666a880b149629f4037806d00d60144026804f0b661a6c19682fb01ca038446485e71ab214c41178b5081ab192c1a0819d0d5a236432582d8812f035404b88e1033b1b8c46c409783de22d404b88d881ab23640f788dd116a04c4069821d0c960af4027806f00a201b4026806b1ab6081c04b88e1142a328c58d88c913362334233872d02ca15cc468409791ba034c2b1838d0262087416b82bd009e01bc028806d009a01ac6ad820710f6025c049883f02ee3354405881114fa1d7410981a702ca15cc6ac88c50a622d4410780ab070a2bfc62780d481a7034c0ce88dc81a704c4027805100d601b4037804d0412356406981c1009e01bc028806d009a01ac6ad8c910eb229f4546825e841323640ce88dd01a6070410489e1117a009447088c5012a2c740ec84a1094a1f4c46488b50e6614ea104c02511c2025c049809501321ad4301805516de134c0f882090a5d06760ce80d284131f7c10540d3809e01bc028806d009a01ac0988d5b01a622f414388e106960824468434b839a21a454c8c90841323642b9855b0412110c46e428781a622f410488dd11b209d6027806f00a201b4026806b05ba35640e681768413082412fc8e1004a2362104c131043a034c45e804f00de0144036804d00d6356c0498095041223642bc86e514ba322c45a88c9019a138408a87370d310826037806d00d6014402685b304120e12069c0d304a307bc46e420f9522024c04a811481a7013c028806b00da01bc02680d31ab204c412888e1041e356c3f4832d05e6030412f40d3841e0304049809501a6335440988d914e6240408a80e11169097e0498095060e335453b88b484a3083c0608093012a33544098a73022a22d41a0830705e508ee027806f00a201b4026806b1ab619d40a7420f8262083c59488e0841f013c037805100da01340358d5b0cea33544058a4b05f20cb4597869b11a216cc5df88d8829f01d42fb4131829e238409881ef11ba335440987d5187a2d2428084cd09a623343488c5b05a507be4f088d883b310b45a441d3977e06760e08176826323640ce8131186a2342098c8bd029e238409881f103a610cc3ac41d3839a025c049820e826304c440a419d8262081c40281d303d607bc0d9806704ea23642fd819d0add06a62e281a90725074e10388050262074c1c988d883a7155409888d9035317ec5e285ad08421014131417799aa27c4648414f91b2009446e8131012e024c66a88110eba084c0f88814826304c446e857911b104c60698207012e024c32a8cd510221d743d0821303e2161c04980990bf620cc2b840e981ca2322069c57311b102c62b1805680ef001441c407186261b9415c858506962ebc11881b301d100160ec82d70732000c4c0864f000e01dc103839903b2000c4c0864f07fa00a42198789149619e419982c11316147c34e825f083a1bdc1f9873f0f8e01c4002800903520a1a03bca811496189a038ca4b0cf20ccc34e83fd0f121c6c66681a9095a0012001c3fd0052292c28f867906661a7420e825f0866034c00180710dee) (q (ReplayFast.packedGroup 6 0x142c284819d09c220bc4168781149627bc552869d051a055c1308d5a80b311cc032806d02360074019857504321a54270839b16ae20bc416832d06661e045258923154a088c0b28d8106120bd41d2805880db019434a8d3b09c2119c0368575156901b6032806d04321414233869508e634ec270857500de1ae42f88a490ad630740d980a30b6603ba051c2190a0a1a5469d87d70d721af423384e1179a086c410881b087a1e4c2598175036e0f6c2f882190a0a119c429892b0cd211ec49a824301460ea44f0859503d626cc48b406f80ca15d410c846709c211cc329847b074a24d44f08b871aa612941ff879a80db086428284670a7a1a5469d84e10f761e043c9882109622a9434e806d0ca6214c49a806f13c2162c6904065843201940af85050d2a34ec27080cf0372208440d878113f60f6c4958bab126106e63728579154a03a42d98d550bf62054314829f088a08140dc85ac819f086428284670d2a34ec2708cbf059e033c2c4843f126a1eec5ee8242859f20bc3c0843e819f00cc5aa80e880cb086434a8473059e01944f080cf006620c2032c47306fe0e6449a808f10421dd422d80648733227c10c8d5506f6001c32985e886ff086448b8653000e355449142cf88e6086434a8d3b09c220b4525843b01d2033c48b8d1d0ca60aae6aa8006819f278406d8049019d095639d81b6803b00741678d0d086d033e18482ab1556144412a857d1416158c1bf80ce82b70cdc104406397fe018c0ad437d85fe1cbc088404f86fa1294027896d12920efc4ab89390732244c47e8d5107ed0df61fa837d0cba244a1bec3f7040e0df44c189390ca61e7a1fbc92713c225ea1fac93911fa25244bd83bf12ae013c4b6883b1726244c6a8892687e7008c07643bf86b225ea0c7c499093a063c1c543af8f86020a1d3c67f145d013e1be898312f615fc1cc89e1156e0e9c58e86e5127205bc25087990ca6270c69d81c10ffe234c2f8804e874f029c4bd43999aaa25ea14bc29715ed0e2e00d8d0f02650e1636c860315121b3c24a8ac086fb25ec36c857915122adc560860319c6125436742d185a2319a167c01d0d220b3a111c57506da279c6a08b6d1a8a158c1df84ff0445033e3b58c5a818f031c06782d881bb067406e426f857215ec1374225860e08921bbccd513fa0352059c34101661ac21b4c1cd14390ace098876e830f05fc0c3812482bf046c4a6835912bd005e34480250dc20c241a0801711c6057c25b411b92be11cc49782b302361b9453389e10c490ace6aa895e84ab0c2437286e10b06078c379804904620acc5b689e70082095208dc11b0dca257a08dc37717ea15d4639811b12be2f2c19d860315820da42ec8c570c61046e2ba879b02361024361849514910dde10c837717ea15d451c800686ef194c49743738d0e1b5c5a98a9714f2342c366413d82fe04f20d4c57303510d8e62b85610ff100d62eb8034869708dc11a815c84b30234326825908a50d2611c825284db018c1fa826d12010a6630188d2848f039c6818068847b063c57141598c9608f20abc699051a03762de85bb01d9027e25c84b504761354090405f87b20f5c02f808301ce0a640ee809f0ab61574044856514be091c01e405f87b20f5c325805f069226ec06e849709220f0c2a98d0481bb0f5c02f83490c9602fc06e849302b2130409e40dd80be0f641eb83c301ba055a1a4c64b0202062405f405f8c96077402f42998106122404f818d0322126a04fc015013e0a6401e415780d207943258d0481bb192c05f815701ba0be42a989ba86871ce4076423f847e01a2069c7d301a50c6613385aa85b3074c07642bb833a03b2001c003074d0ad60018ae48063000c616400b8062000c005415d800600c40ae41af8062000c0d742878062000c1d742758062275a138c003006227d212fc003006232a2129c03100062e02128c03116c9008e01880030045090e0188003116d08ee01888a2845f00c45cb42138062000c3df420f80623132105c031119d0826001803118a5077e01881de83df00c40018b82801b00c400641eb80621bb20ecc0310de1074e01889a4836f00c40018990834f00c40018718833b000c018871482ef00c400186f882e700c4001870e80f700c4001807a828f000c37b413180061c42090c0030e19044e00189a681db000c58240eb8062000c57640e980ea1a62071c02d06821a1c36b834881ab19fc32786b907a6307a056c56305e5024e0cf80ff024100be00180310f12193c16383d307b60d4c18d82df002611045c1807b015e02b43b387c706c60cac1298c98802f0d0401782bb0126192c00b40d380621f5c5dd80e2817b0c8c195814702e5025e23384cf155d024e1c58271057500e61ae8014806f001440540358dc61d942b989a315d61acc15b8a82806300d401888a90c9e00e401b8b0f111900d60188a25115100c60698a57006a22044488031113a221404984a1112a102c05e409381a62a14444888d0062224444e8035110216443ab899d0eb2073401c8037057e354418088950c6e1bea01ac0d3112200c444e8039006a00dc25286eb111a222415f866b110a16440e6875913fe291c53e8637139e2252018c88d0aea025c44482bf012622c432980310cce034e37288a48127025c0498575114a1b643018c8b01d500c604985750072) (ReplayFast.packedGroup 6 0x162432786030fe609bc2b8895b029624240f88531151a188c1d5836f060202bc10940a9815201ac2c489aa815301ac4b185890bfe257c01e892f01222594054815f12c21fcc2f883768153033c40489fb17ba202c525806514fa162442f895b01d22cbc54684e704ba03b401183d281231b744f98b9900f101ae4af815f12c224bc66a8809133a00f4048806b172a0c6a035c6e312ca01ac54989b7174a2cea048c15f12c21404507896500d601e2044c6cd06be2a5400a406b81122594549835d01ad00f64af806b12c6057c4b080a912ca00f4067880b1496019453e85890c2a0244497885f07ae181c4698563127e256c64080e9023e1fa4546874109ce0c1412e890901da07140dc406b8152046401e80ef05420a4c1a68589015218544b2808d01220f3c497815f12c2193c40888090f4227ec5ee8a6b12be1b8c1eb88d30ac624fc69c895b0af6242403580d5039103be0548965007a0244497811b081e03ba08cc15f18222582077c58901de046208dc2b112bd04661a08089054634941c183870d5e1acc18381a30c9609ac0b08249036a2ca2077c15f14022582054c03d01121ad41ae80a91526035e36b819b052a1b2a054c0a9092a00f4048858912be258c0af896119aa202c5258a7d0bfe1864469814b01d20e94266848d0e8102a601e89c112bd00f649f809107b20f5c61c856301ae02a44848305007902a60d283d9187205a41eb856302be258404883cf125e162442f865f1016204452587a1007a0c1c479804503920f8c1d2845d082a257c08c89630bfe03bc08d895b190203a40548741039606e4076411b83ba17b208cc92f01aa06cc4ad40d582be258432f8809133a27ec2c483b5075605144b2861501aa17d418d836f02ee046a01ec15f12c2162401e895b023e14c41a082f30382076c628895f162a253437185b317f900f60ee803d16620bca06bc3d7127e162408081191212012c092830701ae0f7a092c15f12c20f3c1eb865f10221d743d081250202158c479804507c6257c09e80bf031606245e58693191904f6479815f12c2258c32f881314e629c4080864f10be03040418acb103e1d04291851b01362592092c1010ac60d04092830711e607244af86e3027a2ca416e808312b60ed44a6413d8ac607041778c0f017e0a940c4817f070d04961a081010ac6057c56182f30106035c0e0881f11e6303c0c8818502d504662b183050232256c08f85310279047e0af896112c633544058c9b12b502461e7892f02be25841ec83d70ace15942b1893f023e02440928909060a07fc536895b0a62197c405813d1936258a09ec56302be25841a08ac305e6020c0e08c511299049649f81f1040e0814025815f12c224bc0b4864f0cbe202c40888090e2e1d743d0899d024a23cc622804503be0a941f18283050209f422c895f0c821914612859c824b057c4b0865f10221e844058a4b14fa0c1c0cf80ff15f204944ad84a3129a1c0421c83dd12be258c2d984590dc618a208fc15f12c224fc2b181f10c9e09ec10082031212012c32f881110121d743d0899d058e28b4180835101e2077c479830701ae047c05f81a10279077e3af8c45008a095c1f1845d04e9066e1a0819b0dae34920ddc3410d12096a0dcca7d02be2584327885f0a6222ac60183a5075624740e98ac5059623cc3e380f30156209a0d9c1dd05b905d655882fc82e30b1c1a9815f12c2283c66a850b101227ec4ce816f85be09c20abca0f125d052e4ad895d00ea22aa052c0450149047615f82de823703cc38e40fb9016033a07bc2b9060a0e0a077ccd5102629cc0a580f680bb01740d340d385ce0b2417e40cf82be33544b040b585360912020c305008102ce538806d01a5006e49a80a3005a24bc05989330d0224dc021893909a61b74301801b0fe6053a059c8190dba24d2053c68d0bfa1b745ac884110920052051c935004a24e400e83591259026e33987d3104220bc5dd81de8133242401689148083078c4f38a6d0ab616cc21782bd0c96158c5f783c117fe0e7c1ce80c1016a0124603822d04621324059856903e20ae402a8d450be2183402080990146026c49681bb12b1026649c80991305028e0518a4f0bee2602051c221013224ba047c2bf051502061f584d7096101be1888be080db204c3ea880913f605c2035c809133a27ec405807f03ea00ba032c4e503d1018e49080cd11ed016617d82f300c6158a01cc02b004e120200ec01d14b200e42ba80648073007402c80190db611cc0358a39061200e430b86190ac201e400a835f0812192c24f8a5103022da41c4403986122b5c36d801b007201e428d835d160e192c2b8821f0d8100e618486db0d9e127c1af838a80370f6424a86cf06be00e200cc6db0c060e1400c835f06ba1b145608bbd00362ed2035c01d005a1842032c01d005a1b6c239805901021a5463982d50c0601aa02cc8ad003b007408e801d0432194c31c847309c2278448b808f10421e040538b86803b00744f082aa803b11cc032806d023600742ba821909c21a5401980591b020eb466d405988e60194036811b003a00cc2ba821909c20e9402c80071a3a1bcc410881b0f0227ec24183d3190623b202cc21900b21404239806500da046c00e80330aea1a541b68d3b0446168c0b7841b078a2b6c1ec840d098a27ac00a827b01f6))))) (q (q (q (ReplayFast.packedGroup 6 0x317419540b9905e20b43d38789041a074c191833101d9002604580d906a619ec29880df001208e40e3813708ce02e409581458dc6129a095c0d901c607d44498a2c817317c450c86bf02d220bc41687750f12137c1a1832a814314c406c85b3026e119c0f986e313a500760b8853d0196025c09986e30b66036c135801d0d662a0c26689c503e603f407d867b0b7216dc29880df023603641a980a10d7e20bc41687890f721c5c13e87b30b260a02050c353056e1b8c2d985f1050618ac3bf81df02e9007604b89c503e603f437180fb0cf616e42db80df065a1a941a0808b058200742f885f30b1a02e43c687b7014209bc07140b986520c8c0958208814307342f982c10b7216dc298827309aa03b4104814501421e2a00ec2c101f616e42db853101be007431c80b902bb0d4c06c401d81f616e42db80df02360072050c77d0eea15243bb82e4803b0b0433d8531017202843d9835506ae1edc3f5807302ba1684190801c817319ec35f88bb105a11b43c4832506920c8a023c0b90946127c02383d7075d0a1e127866500790a0e3dc87890a0a19ec2f985f50b1a162c13984d5022606dc096801d0c8e0caa140c647095e0caa13ec5a1096208e4236809e84e719ec2f985f50b1612d4096812b0575051633d858d028a008a135c53d002e04ca134c6170fe611445e5425d899e00ca02ac08b19aa057c4058a4b1246029c04886710d0e249c02a8bcd01d216cc36e860304de0cea12dc68701210206340808083db36240f6425789561a4a01ec4c90079093e261803c8493131c01e424593d600f2121c24f007908f6276803c846713c401e422d89ea00f209ac135007908ae277803c84530fe401e422389e600f2110c5130079087e200803c8437143c01e4219880600f2101c3fb007907ce345803c83d31a4401e41e1803e0f5c1dd413b8d0204ea0efc06706c5076e046879882b70cd40ad406b8cea01aa0ecc68306dd02ee05d80b6801f128c00741c9894620720dfc5b51a3506f61cb80b6837316040f04095868e0252040c4670101031e01380c6836b00ac143407f8ca601fa0d9c421142506b618289f68347133c5d5419b8e3e037a0cbc5d10bb506561ce8cb0831f131401e417f856218b200bc01706e505c600b883c82d7005c40f4003802e000a0b0c017054d052e00b87e2827b005c3474133802e362a08fc0171a15046e00b8cde8233005c68940fd802e2b1a071c0171221037e00b886e81b7005c4b940d9802e24da065c01712f102de00b897e815b005c4a340a3802e12a204bc01712a9022e00b8924810b005c47d4071802e25aa02dc0170b0d01661158311009101562698926809f02dc3264033876a2ab2016c0cd012d009602a802d1a75007633e84b8803311ec23e80cb050d005e00c801709422b5c10c8309082e290c00e8161010a28f450180a30232063c1a983db01ce169c2b083d70aca20b432580830f1202b40df81db00d2047c0128693023611c42d64025802e00642508309147a021456b8a030232039c0c783d70106290c2d3864b0aca158410c80a306a6058400e83db105a1e2405681bf03b601a408f8ab91735007600e801700320c240b085010942290c58b89c715ae105c10c85050aea00f450185a70ac20f5c2b2864b0d2204cc05180330bca0d4c1e9805b105a2f543c48ab9015a06b2010c341068e0de200ec9e10031005e00c89e101b600641848071003a013c01286e104520d0407e80170a6e016414e85510c9621c200bc01900e200740278025002e0084071401780e20074027802512d20064038801d009e028c10c865301be00f423380d906820c240b0845f0a62037c012801912e235cc00b407185ee006600c80710432022c6b9837481170064045817080e301c4044804e80e30064045813c80330dec18a801901160094027801d0dca246c10c816b18e6253c2bc866f06660b040b0804900e210b466381bc8117022c0278b8d0146052c044c2730111022e0bf84a1163a022c0cb8021023201d444f80c10e91022e10c84a1163a022c0ca417f8aea1e8c36d8219147e07cc05140d981b224f400e804f004a25120b8c13d009d036625080d90db62a244a240d9843205c406c894482e305c4372894482e32464520816b81460c4c2e141618caa1a1433f803d005a03ea04fc253013d057e016803c815b028c1638233052e099c1918a69065a02b204fc09f09a212d20abc499047a127209dc59d0696166a042c0850275052e0f98218828b04b4193413d803a254a092c3b102b10466250811909220f1c1ce8268823f10c418f411b8862108c2d641198942261a07dc2191301025624980950786155443c40ef8c9e29ac163802f001207ba06bc6430a862af206ac00d0e39033e16281d8807b033c4b1803d123a001407d40cf81aa09cc06740d58112033e4b280cf02be055c4b040cf925e057c4b0803d123a140466a8809133a27ec405878901122594284850b0c9e0afc33f803b06a601fc18d82df040e06dc0d3873b0ea6214405e40898d0e1b5c5a9808881530bc42d4403d807a25744af85fb01521a345a386dd089a2d6461c40a9807a02a4497896513aa05c2054c03d12ba06ec4af406b8b7a0cd4631403d8b1224bc01e895f00d6258c2ff80a912ca057c4b080cf1016292c14682c70dba20244ce8a7d127e) (ReplayFast.packedGroup 6 0x29f43ea802b171608242db86570a89000e05080cb0006042400b40038142000c02880ca80070224050816101b601c407d80cb0cf6028404b802d01c6036406f801d099e119c282817100a61ecc3b485f50be61f2c040807301d612c425983ef025e04b4001821303ea06c2050c01104b6028400b801102131b8c1a085d70d6600b407bc16715b62d8a050c017002206ec00e80a112de24ec4ac821f12ed028618b867d126624c44968505099e119c32f8b7f132e01b42f980230f5e05aa00bc0f7002e0282031c06312dd03f628485f31a4d03de008825b014300b4003406f8022005a016c06f006a00b2037c02d0c9e032a016c241057201bc01685d70b022cb437185d7089231d2037c25b0dc60d0407b8a2306d6060c5068186805b090415c86e3011215ec0168487156e09bc00a85f102d201bc0e48191089501be2bd89c5113e07cc12c82b90dc601bc5bf8877125225bc4bb88ff0a6233544058a810e2e226409d85b316b62bac69784270d660cb4084406f83e619c406f808b01f6002406d816101b2021407e83530d7e20bc41687750e2e226409d402d811202840168959125a3354507850b005100b605082410af6096404486e3005a01bc0ca8145088a08742f88a1903122dfc494896f12ee24ec2988b5c80c70c5c498402d84b2022400e8467005a24a44b789771276018c3408b5c803b1b8c00e402d849223d4016891e8493119c031824904ba2462124c67d16ba00b447640a1848215ec12c80890dc601c404580fb012e04f400480db02c2036415f867b014201bc0ca8145088a28641a9826b08ce0622050c08901f6090412c80db0cf6036415f80970dc60214124801d83e602842ef8a0d003a2b3a134c57b0f761f144ce877b00fe0bac0f8826880c714c4031426b8af61da427b89b103e2152c134c1c100b1096637185fb0b8e129a127cb4b00fd092623384cf0e89090600880ca82132a0408482e080230224008897c845b03c4145422b926a2f74418835301dd02565ee8028808f0d1c1a080950d6100460088105126a19fc1a9865f1016202422b89fb133a142c07788308023335449a88f910120b1c1a989fb133a00440238028844f1934111c05b02c905b610c8734805319fc40489fb141e0f4c1a98501005100be18d80f3005d018e031889b1285023e0f5808e81f3141c0b68528811f1ca40db80f9011d035e16d8abc818f031c06b82e2821b140c08641038c1a040c28a85ab052e21b41d082d2839717ec469417583e2234a015c5310b7200aa0b5c8130faa202c50284cf034605d2015c1cb0a8d00a6405880913f6267418d80ef01e204140b540278056009c0148c1b109d066e0cd884e843f119c0ec421794fa28143e38add139d07b607a81b6819f0b0c067409586e202520d3c23b034d05562828456821b141c0db405381b21ad408d8171117d011e3278a3103e608ac02989a3068a19fc35e8501049e0924210804680a73154518822b03e61ac4280824f04921094029810d042e0aa40aa8493173e34a42a781ed04b1085e0f9822b0492093c5e08435008f1234023849280a708ac23f805302aa10d4249420d8b3e16742f983f0833f07a42d7828705f506260cf82b90c662bac3e78429032206240c741e7860616a20c9c1e9043216a20c5cab3131a188a0c3c6e306ca334c1b086b307d2301201ec1870406263c01e824f0316064a0c3c60f030d073635c83670a4d01be15c8a0d0dc601ba0c9c015048235fa037c34500dd061e10f85a8816720244fd850509a602ca07fc0ff033e33cc0c382210325065637182b9165a177450689a300dd0576159827e821b0e84086403584b6046a004c00900e200d407d85b302ba032c2b98bbf0532180c3f98195088e31d20cac26d0c5a085c0f3415d801201c401a80fb0b66032c28a8573177e0a6430181dd189208141348c28806b002403885b3041a022c0ae803503ba2efc065415d80120834045807102ba16cc2b180cb02cf15cc0b38556806b032c004817101b600d404b820d011616cc038815d0d6a07342b98557156e19345cf825703c20eec0ca8adb02fe0884122818e839b01c42d985730aae0e9433d82230d6a073432681f308ce11ec3dd87930962163c08d8d22844716cc26684e1099e02dc0f983410d6108360ae86b5023600ea0aec0cb00121ad408d803502ba083202cc2b900b2089a106c5b3012e083427082b900e216cc28a808b0aee2adc11185f107a9088e1998c9e841b0ae40388577016e1b8c4cc4035801201c42d98035019602dc3b2857303be083405882b9011600144168573156e31d431685f107a60362106cbbf0d6a08340ee811b000d083635a820c8437095c122420d8ae62adc63a81df02360eec003817f191a049409f417f943205fc5de41df8782155a01ac00900e200d406541cd81fa193200ec22d003905d623085268173141404d401d844601a2004c53d04d603ec06581330b66002428280b88013036c29e8133019609ac00e8171001104ae110821b002902e637180a183e61ab435582231345002607d867b0b7216dc29880df0b66046c06c83530142022c00480b90b1a22ec35f820b105e03b43ba84108173002404580d906a619ec29880df01721afc2f885f30bea051407181cd02560cc44f684de8257044c07681b704161ecc324878b0f0a)) (q (ReplayFast.packedGroup 6 0x292c0cd8037122e248442683d300d601941f9401d8ae617ec00e4033846601a200ec5c5003900965e684d301f20372010c233047a01a200ec1e90151005e00b8058801b009401080a1001a057c2698071003a00cc07488210efa1dd40458033001218dc05080db15a618ec0458547038e15141d280a101be052c0608a9f010a02b45ec80c30c460eac16c4033814e032a012c02101960084050800d02be134c038801d014e058407488210efa029c0048545074a0284045802502be037c0a580c1153e02140568033019d003601080cb004203f400480db02c2008407d808b00e2028406f801d08e6052c16083330a3e0f44410811b038e1df408e88ab01560e44006871d021f043c06c40cf8efa188c2a385450242071c1d5823b019e047207ec02101f6022c05080050efe046c003857b102a005e00b80d8806b0ae42bd80348023004407e41a7802208aa017c011005d02ce00880b2832b004410640038006086a0c8c00304ad027e008809e81df004407741898022101a074c01101d1061e00882cc817b004405e414f8022053a0c1c01105bd049e00181268177000c05d416f80061fc20b5c003195d05a6001863c8267000c09941678006338a03ec00300f9058e00183c882bb0044683415580061c1a0a6c01119d1051e0088270828b004443e40138022004a09dc011111d04be0088a6a825b0044197411d80221eca08cc0110f59042600887c681eb00445ee40eb802226f206bc0030bd5033600188728193004425840c7800625d205bc0031271028600180b6813b000c47e40958006255a047c00312f50226001898280e7000c4a4406f802212d2036c01106550176001896c80ab004434f40478006244a019c01106660b0427380c90a49009e28280328043000c0238021004e0152028c86d195607c403c8bd2808f011c010807700a9011e0108047000600b44bd404d8c061b7425340478006008402a8913008e0cc45c24047800621cc4bd80a712ea18f40de85b70b7204843cb81470e4e04c43b7805517a2244c66a880b14fa1524408875d1012057c327801d08e609fc1608bb906d21d0c1dc8bde807726744fd83530f521f32010c0030076260c03b80208077000c0108cff007625b44b4857b057200d43b1403b804201dc001802119fe081c49c865f1016202401d8a7d13f62674008811d17ba193c008835300fe29ac069805c8077000c0108939101620244fd899d000600445ee8873002204745408a7d0c9e0f4c1a98a6b04e203bc0ce880d0b6e226407640358b66298403a40338022204c3ea880913f6202c5258bcd09a616cc0e6402199fe24a410380030022245c48f884f124e335440588091496008434c869b02a21394543801119aa20244ce89fb101629f432781130ea20b1c1a9807f05be034c0fd4021800600444ce89fb122e247c49385b5113e0d4c009816e803b008400e80ca804b0ce40e789de80430094010891f000600d2010c033003a00844914033800600744bd402580060092013c07712d90076001801d016e025c270808b00e202b4013815f014e119c0b08b09005a038a013c003003a03ec04b813d016e1384045811b01b2009c2bd80330c8611ac234803b020a011c40a8a8b03e216cc552824f1041011e001801100e202dc06f800901d2208440d88250efa2d2c4fd87d50a962f7419781c7011d00ee00180fb015a02dc04b84e100e20214066826918bd00ce00180b708f61e044108118804f00ec07d401d80060074012c91b00ee255a00ec003003a25b4635891e803b00cc013815f014e119c012801d005b180c36e826e804b000c327894918fa18f466a80251015009e66a880b00660014021402199aa202c5028a81149618d40168a7d004e0082016c6450059010e001801119aa20244fd8983012a24e2019c0030022193c02a8927109e24a448c84e10cbe02741da803310162024409806d0b8216fc0d58647140a27ec4ce87d509060cbc0a68113036e0b7c48b403598d625b2010c01119aa202c3278265004100b632185350a66013406340258022085a010c01119aa202c525899f14fa0c341db80ed04162d4416281b501ae27e2005c64f19aa002c405401d80ea33544058a7d1ada35dc1ad401783e201fa008c0250007000c32780cb006a000e00b800300220c3c3448047005a088c1ca4011802e000c00880210dc60902008c0030086004400e82408087010c03740118022036c0b08071001203ec06580170682000c06c802d01c62714325817114b6021434080ad00a214142f087b30ed219243e589b10f0a01cc2a3831b07660eac040c0f30425014634083530102037c0568051005608d43ee87e70f0e0a042cf40818d0217cc1f6850d0fda166a028c04500a21d643bf805280a30114236846f0d0229f43c48547115607040e283b305f207ac12980c106560df411b81ec8023000c00b8341005a004437189c5008619c43258a5b00a225bc43b893b122a310447f81d919aa11bc236880b102220244098a7d0eba26743ea802b01022e2c4a5804518fe084c0ae40818006010c00b8341138a192c52d88ff005a245449d887712de140c029804502c5014e236846f058e014c17e82ff03ee07d407a81a680a70d441a7825f04ea08540f54051862e14144298903126624c44768cd50a62202c40980fd02aa) (ReplayFast.packedGroup 6 0xcb4266815f12fa204c53989fb08e600cc0ee82d10ab60894073842f108e05f406b805b073500ce0028033085e0f042aa80b2806700140a9849303c2020a010c0050006002c0a9864f19aa202400f83811016292c1448151065a13340af897d102629cc4fd8473006600f401081dd16160b4411283c301ce211c1cd806900b7142c27285210a12093400dc12101da1c940ce806b0bea006a010c0cf00b6124a00fc00502be25f42d9803d0042007c0ee8b0b0ac627340b64021800a16cc067855d03ca016c010849280b700140418247045230fa01ec00502a615640ef813f03ba158c0418243046602fc02d848e806700140f4803d00ce00cc3e180ce8067001425f82470066124a033c00503d2155c0cb838f0c99000e002800b0ae6019c2d18003004f01042b98074800733544058a4b00062f3400580030ae6019c2d98557074a009a014c005008215cc2d383ba804f335432784d3055a009a001ccd500ce000c1c08809133a27ec0b7816b06360f6c0bd80288007019c00580510b6600142b985571a1a168c0208ab7077607842d380f718ea05fc0018221031d010600285730a2a01040f180870616179a033c00500161d9419e8573023e01a407382d102a6019c03ac6dd0532076c1024067800a002c0318765067a15cc08f806901ce0b440a980510322019c2d98381099a124c1e08c8d0775019e002806300a206442b981df05a5018e0028765067a15cc08f806901ce0b440a982330926123c1e08563048602fc02dc497077501462b9811f009b06a40a481ca8017002c028815e803701644a188f7014a2432008c005007e0132005c01112fa002c03a838119aa202c53e8117021e25c402d89688023002c00d814f00ea33544058a4b05120cd419b8a7d022e20244fd864f02de331403e85310cb6004442680c301d9006e00d8051801603ba00dcb77000a002c03a864f01d20a2426681510ca2006c66a880b14fa01444b7894b013225dc47f893b13ba2a3429882c7074a10641d581090926084c06080af104d014619a800b00ea33544058a7d022e20244ce89fb02a2014402d8931079603d42f985f509ca356202dc33519aa20244fd880b14fa054432785310cb6213400880ed004601aa028c1471265006e002804900160c142bd82b9194a08c40f881c119aa202c4048a7d133a006c4b78a8d12ed006e005807f12662a34498400b801633544058a4b0162006c02d80630c1a1a342b580671799006e0058cd510162814058801b087e254a00dc005060a002c3278cd510162024525899d00c61a3432680fd05a60af41eb80510036055a031c00b00733354404899d13f61624068897c803300142bd82b90296172432580568017018c05380b10c9e33545be880b101229c45028a4b09a62d3c130802708ce00e4005801900f1009e013895880c702c403185b316f9018e5bb80b1014e2a2c2fd815b030e03743278cd5169e11e44058811102609843ae8a7302ea018c423894b122a24ec47f85bf058e0cdc022812102621dbc13f8541038a08ec084417582ea33520c3c4d3016105d6327802682b700142d582d3052e29a2068c147126902c609a815f016205d400281e9007e089a058c005026a07a411380b101a2056a0baccd5101620244ce89fb0c9e25f40ba8105034d05d64be80a302db00ec49a415b800a07a416940d183d205b40d983cc8163001418281e9011600f4326833d01620f5c0b680d1090a055a0a6c00503d200f42d5819304ce158c68280e7047e020a0a5c0050bf600fc0f34147858e0d4c0c18013028d013e00285fb03d215ec2438b7904c619a45de85630202091402780be826b00142fd81e905a629a433482190af60a5c4df4067852e2aa201ec1e900ce08f401e412794e2193c03b897c823f350c002410f99aa29340a6410790d6002c4a940fd800a039425180dd0ca22b1404984cd01d217bc09340a99496281426c8467031206bc2de80a881df01d45be40dd800a0c1c00740d1800a08640cf40cf800a0f0c1e08553016501ae5d883d3041201ac49940c5866a03b415a80c382b6008c5d840b9901226744fd880b06a603bc1e940b38ac6020c68240ab800a0c1c25180d081530cd402a409b89d60cdc5a740198c9e119c26c8107030e031400c408b800a03943288233047a06b203cc96f00ef134c05c405985ae001600280cb000a023c0028077124500de55b86dd03b6047c006c0791795001600680050dba15cc55b81db00f2113c00a401d8322193200bc17500fd001e10082ae800b046c002800701f6022c08780a0800f001400e80fb000e028404b84e1001a01640048c9d10422d2c04580a1001a15cc27181c1002d00760028007001a0ae400e8009001a1d940dc8233014215cc55b84870256005409a818f173e124c060814a800b0014044803700cb335440489fb02aa28c201bc005006e3354044880913f6213401480b6806f00140448cd5101227ec4ce8007001a1d942b982b90372007411980b7156e121c0958015026a063c53f87f4800b0014003402789a6204c5398a710a0a02cc000809a800b001466a880b1496009c0b7828e804f003466a82b90ae6009c02c8cd51016292c146803680b30ae400e4005857200343b281b919aa202c02c80051251016666a8141001a15cc013801d006f335440489fb1016))) (q (q (ReplayFast.packedGroup 6 0x2b4022807101b2002406d877d0e66001c2a388ab0c4603041d58111022a03cc0cc8212801b000402f8005010a000c00880e30dba029c004860302be134c048864b015a01140068a6903e2312410282911796003c00387e513621c0c411821100aa0704015400f8066302c1c4802d070d003602f80010006057c053800900a6001c4d888231799001e0008003014e0584048864b00e21b7400480db0c06151c45581c1074a00f40218ba70925000e000800701c603ec002808500e203640b8811b0006017c03283530a0a0f6c417882d1696292c17e89db15662a1c14681f501e603b4090823b04a204da001c00100be0194002808501c603641a9817100e211cc00d813501b60584056818b000620843be8b4b023a22ac4ed80d3072203cc06a400380be0d4c543828d000620bc3be8b4b023a2a3445589db07220202001c06506a604bc07a8002800f00142bd80230572004c0248007194a005411840058042003c000805f01b2008401880fb00320014269850507b620b45258b71169e03a42d9832d0bf601640238318800b000400c80d901f600c401084a301ba024c006804b0246001450c81f11089006e00085b3026617ec0a640198002017c07d80d9004215ec15c8013003200fc004808b027217c400f801a80570cb4015406b8002017c032807103461e0403b40678002017c0388ab30002017c032807101362a1c076400d80be00c401084a3001a012c091882101e230ca032c00101bd017e00080a080a300cc2f38050800b1f0c002405d8b4e001202dc2d100090166112800480af0594002405381060012028c13f000900fe01f8004808f1a8c00240439166001201ecd05000900e619e80048067039c002403181ca0012017c0e1000900b6176800480570be4002402585f60012011c305000900861838004801f001400780908037001419e82b90c5a11940468cd3049620dc0d0827900d100560028021002a0ba4571818d030220da00ac005003200fc15c857b00ae006c00f80150ace040432683bd032208a41d14021800a15ec010856305d22adc1eb8015093e0f940c288368043001400c803f057215ec02b801f0ace193424f81910255007e002801b0cd218b4041842919ee124a00dc60508c618b2009c00503fe075a006c005009602ac25180dd18462b1451d80ff099a08f421a806901d213ec403400b83d216c2000c001011e000400580130ae62adc013816715be0032009c001011e000400580b7058e01740af864f014e031c0b48cd510162044404881314fa1ee43a181090eba26743ea802d008e00ac023815f08ce02542378073014e031c066809101ba027402280530a060f841f68b8b013e084c0fa80ba80170004047800101120194000800b00a2031c04480b702aa0b1c066864f0082018c023809519aa202c404878913f6267409783d30306004c03f831b02e606dc0fa873f041e02f42cb8118801700040218001011201cc66a880902aa2724005800500b2193c044805d19aa20244fd812f01d62674408875d10161c5c53e80cd109a04d4063816904ee008c2fa8547074a0ecc1d5874b00f605dc0db8ac50eaa1eac04e8195046a08e413a81d103d6311401781fc8017000466a8809133a27ec40587890112193c42680b702aa0b1c1e98147063604bc0c1858d04aa02f2001c0ed0412008c5c740018036000c005864f19aa202c4098a73003e057c5be85b3004224d40838001128a25c40548952804300143468102803f000c00d801f02c60e0200fc00312fa006c66a881314e620244fd880b1496002c29e864f003e211c010839b00be0574426828d0a120312010c0030071007e0018cd512fa20244fd864f020a24d442680b8803733544058a4b0036007c2d98bcc803f006c66a880b14962f340028059004a006c001800b02a6335440987d514e620244ce88110eba202c525853d0c9e00cc49a84d313160cb4130805f004206940ee8b0b05a208942448847066e0b1c090811301f21d3c0ea801f0a0204340a1828a80430014001800b02a60094019805f19aa202c525801b1316098449a802110261f545398809133a20443ae87890c9e033c2ae81c100b602ac423803d0061017e2dd8970806300142b184d3058e03e419b82610226007c281810d04be0a2c51680f1050a02fc094806c803f0984098876f0a52007c018828b021609fc487405b800a002c01080cf0aba07040018cd51016292c00d898b04c224d440987d514e620244ce864f01ca091c0418847081a00f626982c701f20cdc089838d187e0f5c1f3803d0a020434116849e807b0b1c26987b900de007c064809f063a190c0fc871280671834346815a804b006c0058cd50156204c5398003108e049a010c0050036000c005815319aa204c3ea8a73101226744058a4b0ab2077c09f81e503ba158c19f8a5b108e049c5f983bb016a2f34005864f126a262c130800509a60b1c2b1864d17e6039c0a0805f07b2056400a899504f635e415181f1161e28b40bc801f0a0600944b8401f845e251200dc0050006002c0a98cd5101227ec4058a4b08e6193c0af897d003e0e0414484cd065a054401080330a9e1544249822501ce297c1cd850b09ca14842848335102629cc423880913f6006a019c0050042000c00581530c9e3354404801f0702202c525828902a2) (ReplayFast.packedGroup 3 0x4ec647806708d211ac0e281d2800f017c00080050092000c09e815f01f601c404b857b00460ae401a804f046232740b081c11a99001602f8001020a000c09e8071012e00140df80db0bf607a4003805d0ae1001e0f485fb00420a5c00585ab040629ec2e58039005e324c012400580be0004001809709c2057c08d80d901f600d40278c9d02c2208440d882502e22d2c4fd87d506a60f4c0a280f5025a11ac0f74003800615cc02887650072016c01380630082047c0348ab703c20eec0148c75024a05fc2e281908007017c0008003014e00240af800510422f32002c00100be000c006806101c6001404280a702c2)) (q (ReplayFast.packedGroup 2 0x7a400480d902360d4c64e8cdb104217c45a58016800b017c0008007000204cc053811b01f6000c04b800500d602b2003c003012e001426c8479104202b40008781000a01c400181a3012d0016000805f00ca000c00280a3012e02b4270815f0236036407d8071000e038c0b8835300760e9c3ee87bb1036) (q (ReplayFast.packedGroup 1 0x14020857300ae001c0048c9d10421e040e183a507260072004c001000a15cc08f804d0011001e000805f000a01042b9805701f6000c04b84e10c9a) (ReplayFast.packedGroup 0 0x30002032a001c001000a15cc01b800100be03ec001809709c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h32 h44 h48 h52 h56 h58 h64 h91 h96 h100 h105 h107 h112 h113 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3839,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u115 Z931 115),Z1892,Z2836⟩,⟨⟨(R u71 Z303 71),Z3943,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1118 7),(R Z2142 u58 58),(R u57 Z3122 57)⟩,⟨⟨(R u107 Z513 107),Z4032,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1346 u28 28),Z2382,Z3337⟩,⟨⟨(R u71 Z717 71),Z4166,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1634 96),Z2686,Z3575⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3876,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,(R u70 Z1938 70),Z2890⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3969,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1156 71),(R u107 Z2252 107),Z3186⟩,⟨⟨Z576,Z4058,Z576,Z576⟩,(R u29 Z1442 29),(R u48 Z2439 48),Z3412⟩,⟨(R u96 Z777 96),(R u65 Z1679 65),Z2726,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3900,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1043,(R u7 Z1978 7),(R u57 Z2925 57)⟩,⟨⟨Z421,(R Z3985 u91 91),Z421,Z421⟩,(R u57 (R u29 Z1223 29) 57),Z2312,Z3239⟩,⟨⟨Z633,(R Z4106 u100 100),Z633,Z633⟩,(R u96 Z1520 96),Z2548,Z3469⟩,⟨Z845,Z1727,Z2771,Z3712⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3922,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1077 6),(R Z2034 u56 56),Z3095⟩,⟨⟨Z459,Z4011,Z459,Z459⟩,(R (R Z1292 u28 28) u58 58),(R u48 Z2341 48),(R u96 Z3303 96)⟩,⟨⟨(R u70 Z676 70),Z4137,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1586 u91 91) u93 93),(R u115 Z2626 115),Z3517⟩,⟨Z884,(R (R Z1823 u44 44) u52 52),Z2796,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,Z954,(R Z1902 u69 69),Z2840⟩,⟨⟨(R u71 Z311 71),Z3947,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1126 7),Z2158,(R u121 Z3136 121)⟩,⟨⟨Z529,Z4039,Z529,Z529⟩,(R u96 Z1414 96),(R u48 Z2390 48),Z3372⟩,⟨(R u71 Z726 71),(R u96 Z1638 96),Z2700,Z3591⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3880,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z999,(R u70 Z1946 70),Z2906⟩,⟨⟨(R u1 Z376 1),Z3973,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1187 u32 32) u56 56),(R (R Z2275 u100 100) u112 112),Z3204⟩,⟨⟨Z580,Z4062,Z580,Z580⟩,(R u29 Z1453 29),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3424⟩,⟨(R u1 Z798 1),Z1695,(R Z2747 u113 113),Z3666⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3904,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R Z1055 u69 69) u93 93),(R u71 Z1994 71),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z433,Z3993,Z433,Z433⟩,(R u57 Z1231 57),(R Z2327 u105 105),(R Z3258 u123 123)⟩,⟨⟨(R u6 Z644 6),(R Z4111 u100 100),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1526,(R (R Z2565 u52 52) u58 58),Z3483⟩,⟨Z856,(R Z1743 u100 100),Z2782,Z3735⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3930,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1091 70),(R u57 Z2072 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z468,Z4015,Z468,Z468⟩,Z1300,Z2346,Z3317⟩,⟨⟨Z686,(R Z4149 u56 56),Z686,Z686⟩,(R u96 Z1618 96),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3534⟩,⟨Z894,Z1858,Z2802,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z975 u28 28) u52 52),(R u6 Z1912 6),(R u115 Z2845 115)⟩,⟨⟨Z315,(R Z3955 u100 100),Z315,Z315⟩,(R u71 Z1142 71),(R (R Z2167 u105 105) u122 122),(R u121 Z3148 121)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4045,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u96 Z1418 96),(R u107 Z2420 107),Z3378⟩,⟨(R u71 Z732 71),(R u1 Z1649 1),Z2707,Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3884,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1003,(R u70 Z1951 70),Z2910⟩,⟨⟨(R u1 Z386 1),Z3977,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u96 Z1198 96),Z2297,(R Z3209 u122 122)⟩,⟨⟨(R Z602 u5 5),(R Z4070 u91 91),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u29 Z1487 29),(R u57 Z2493 57),Z3433⟩,⟨Z814,Z1704,(R Z2752 u113 113),Z3690⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3908,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1063 6),(R u71 Z2002 71),(R u57 Z3003 57)⟩,⟨⟨Z442,Z4001,Z442,Z442⟩,(R u121 Z1251 121),(R u48 Z2331 48),(R Z3263 u123 123)⟩,⟨⟨(R u6 Z653 6),Z4118,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u29 Z1546 29),Z2580,Z3500⟩,⟨Z866,Z1747,Z2786,Z3759⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3934,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1099 70),(R Z2086 u43 43),Z3105⟩,⟨⟨Z474,Z4021,Z474,Z474⟩,Z1312,Z2362,Z3321⟩,⟨⟨(R u7 Z695 7),(R Z4158 u56 56),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1623 96),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3563⟩,⟨Z898,(R Z1874 u5 5),Z2806,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,Z979,(R u6 Z1923 6),(R u115 Z2850 115)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3961,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1150 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z556,(R Z4051 u100 100),Z556,Z556⟩,(R u29 Z1431 29),(R u107 Z2425 107),Z3385⟩,⟨(R u48 Z752 48),(R u1 Z1658 1),Z2716,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3896,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u29 Z1022 29),(R u7 Z1967 7),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z405 65),Z3981,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1207 96),Z2302,(R Z3232 u64 64)⟩,⟨⟨Z619,(R Z4075 u91 91),Z619,Z619⟩,Z1499,(R u57 Z2506 57),Z3441⟩,⟨(R u65 Z830 65),Z1715,Z2760,Z3706⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3916 u100 100),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1071 6),Z2011,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z451,(R Z4007 u56 56),Z451,Z451⟩,Z1275,Z2335,Z3295⟩,⟨⟨(R u70 Z668 70),Z4122,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1552,(R (R Z2589 u113 113) u122 122),Z3509⟩,⟨Z875,(R u115 (R u107 Z1789 107) 115),Z2791,Z3767⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3938,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1105,Z2126,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨(R Z496 u43 43),(R Z4028 u56 56),(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1320 u122 122),Z2374,Z3328⟩,⟨⟨(R u7 Z703 7),(R Z4162 u56 56),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1628 96),(R u115 Z2678 115),Z3569⟩,⟨Z909,Z1883,(R (R Z2831 u51 51) u56 56),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3840,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u115 Z937 115),Z1895,(R u115 Z2837 115)⟩,⟨⟨(R u71 Z308 71),Z3944,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1120 7),(R (R Z2143 u44 44) u58 58),(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨(R Z521 u91 91),(R Z4033 u91 91),(R Z521 u91 91),(R Z521 u91 91)⟩,Z1348,(R u48 Z2384 48),Z3339⟩,⟨⟨(R u71 Z720 71),Z4167,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1635 96),Z2688,Z3577⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,Z992,(R u70 Z1940 70),Z2896⟩,⟨⟨Z368,Z3970,Z368,Z368⟩,Z1158,(R u107 Z2253 107),Z3192⟩,⟨⟨Z577,(R Z4059 u56 56),Z577,Z577⟩,(R u29 Z1450 29),(R u48 Z2444 48),Z3413⟩,⟨(R Z787 u112 112),(R (R Z1687 u105 105) u113 113),Z2728,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1051 u69 69) u93 93),Z1979,(R u57 Z2926 57)⟩,⟨⟨Z424,(R Z3986 u91 91),Z424,Z424⟩,(R u57 Z1225 57),(R Z2323 u105 105),Z3251⟩,⟨⟨(R u6 Z635 6),(R Z4108 u100 100),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1522 96),Z2551,Z3470⟩,⟨Z847,Z1736,(R Z2776 u56 56),Z3713⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3925,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1079,Z2040,Z3097⟩,⟨⟨Z460,Z4012,Z460,Z460⟩,(R (R Z1293 u28 28) u58 58),(R u48 Z2342 48),(R u96 Z3305 96)⟩,⟨⟨(R u70 Z677 70),Z4138,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1614 96),(R u115 Z2627 115),Z3519⟩,⟨Z886,(R (R Z1824 u44 44) u52 52),Z2797,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z972 u28 28),(R Z1903 u69 69),Z2841⟩,⟨⟨(R u71 Z312 71),Z3948,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),Z2161,(R u121 Z3137 121)⟩,⟨⟨Z532,Z4041,Z532,Z532⟩,Z1415,(R u48 Z2392 48),Z3373⟩,⟨(R u71 Z727 71),(R u96 Z1639 96),Z2703,Z3593⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3881,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1000,(R u70 Z1947 70),Z2907⟩,⟨⟨(R u1 Z377 1),Z3974,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u96 Z1191 96),Z2276,(R Z3205 u122 122)⟩,⟨⟨(R u29 Z590 29),(R (R Z4065 u91 91) u100 100),(R u29 Z590 29),(R u29 Z590 29)⟩,(R u29 Z1454 29),(R (R u48 Z2459 48) u64 64),Z3425⟩,⟨(R u1 Z802 1),Z1696,(R Z2748 u113 113),Z3670⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3905,(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R Z1056 u69 69) u93 93),(R u71 Z1997 71),(R u121 Z2941 121)⟩,⟨⟨Z434,Z3994,Z434,Z434⟩,(R u57 Z1232 57),(R Z2328 u105 105),(R Z3259 u123 123)⟩,⟨⟨(R u6 Z647 6),(R Z4112 u100 100),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1532 u93 93),(R Z2566 u58 58),Z3488⟩,⟨Z858,Z1744,Z2783,Z3737⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3931 u56 56),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1093 70),(R u57 Z2074 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z469,Z4016,Z469,Z469⟩,Z1303,Z2348,Z3318⟩,⟨⟨(R u7 Z688 7),Z4150,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1619 96),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3545⟩,⟨Z895,Z1860,Z2803,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z976 u28 28) u52 52),(R u6 Z1915 6),Z2846⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3956 u100 100),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),(R (R Z2168 u105 105) u122 122),(R Z3155 u93 93)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4046,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u96 Z1419 96),(R u107 Z2421 107),Z3380⟩,⟨Z735,(R u1 Z1650 1),Z2710,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3885,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1004,Z1958,Z2911⟩,⟨⟨(R u65 Z396 65),Z3978,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1200 96),Z2299,(R Z3210 u122 122)⟩,⟨⟨Z607,(R Z4072 u91 91),Z607,Z607⟩,(R u29 Z1488 29),(R u57 Z2496 57),Z3434⟩,⟨(R u65 Z821 65),Z1705,Z2753,Z3697⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3909 u91 91),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1065 6),(R u71 Z2003 71),(R u57 Z3012 57)⟩,⟨⟨Z443,Z4002,Z443,Z443⟩,(R u121 Z1252 121),(R u48 Z2332 48),Z3291⟩,⟨⟨(R u70 Z661 70),(R Z4119 u56 56),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u29 Z1547 29),Z2583,Z3501⟩,⟨Z868,(R (R Z1772 u43 43) u51 51),Z2787,Z3760⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3935,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1100 70),Z2117,(R u57 Z3106 57)⟩,⟨⟨Z477,Z4023,Z477,Z477⟩,(R Z1317 u122 122),Z2363,Z3322⟩,⟨⟨(R u7 Z697 7),Z4159,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1624 96),(R u115 Z2674 115),Z3564⟩,⟨Z899,(R Z1875 u5 5),Z2820,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,Z984,(R u6 Z1924 6),Z2856⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3962,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z564,Z4052,Z564,Z564⟩,(R u29 Z1434 29),(R u107 Z2427 107),Z3386⟩,⟨(R Z760 u32 32),(R u1 Z1659 1),Z2721,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3897,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1027 u5 5),(R u7 Z1968 7),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z408 65),Z3982,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1212,Z2304,(R Z3233 u64 64)⟩,⟨⟨(R (R Z627 u69 69) u93 93),(R Z4076 u91 91),(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1500,(R Z2511 u51 51),Z3443⟩,⟨(R u65 Z832 65),Z1716,Z2761,Z3707⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3917,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1073 6),(R u48 Z2013 48),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z453,(R Z4008 u56 56),Z453,Z453⟩,Z1277,Z2336,(R u96 Z3297 96)⟩,⟨⟨(R u70 Z670 70),Z4133,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1553,(R (R Z2591 u113 113) u122 122),Z3510⟩,⟨Z876,Z1803,Z2792,Z3773⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3939,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1110,(R (R Z2138 u44 44) u58 58),(R u57 Z3116 57)⟩,⟨⟨(R Z500 u43 43),Z4029,(R Z500 u43 43),(R Z500 u43 43)⟩,(R Z1321 u122 122),(R Z2377 u112 112),Z3331⟩,⟨⟨(R u7 Z704 7),(R Z4163 u56 56),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1629 96),(R u115 Z2680 115),Z3570⟩,⟨(R Z921 u51 51),Z1886,(R u115 Z2833 115),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z945 u91 91),(R Z1900 u69 69),(R u115 Z2838 115)⟩,⟨⟨(R u71 Z309 71),Z3945,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1122 7),Z2154,(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨Z527,(R Z4036 u100 100),Z527,Z527⟩,(R u96 Z1412 96),(R u48 Z2385 48),Z3341⟩,⟨(R u71 Z721 71),(R u96 Z1636 96),Z2691,Z3579⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3878,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z995,(R u70 Z1941 70),Z2901⟩,⟨⟨(R u1 Z370 1),(R Z3971 u56 56),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,(R u107 Z2259 107),Z3194⟩,⟨⟨Z578,Z4060,Z578,Z578⟩,(R u29 Z1451 29),(R u48 Z2450 48),Z3415⟩,⟨Z792,Z1693,Z2729,Z3661⟩⟩,⟨⟨⟨Z161,Z3902,Z161,Z161⟩,(R Z1053 u69 69),(R u71 Z1988 71),(R u57 Z2927 57)⟩,⟨⟨Z425,(R Z3991 u100 100),Z425,Z425⟩,(R u57 Z1226 57),(R Z2324 u105 105),Z3253⟩,⟨⟨(R u6 Z638 6),(R (R Z4109 u56 56) u100 100),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1523 96),(R (R Z2562 u52 52) u58 58),Z3472⟩,⟨Z849,(R Z1741 u100 100),Z2780,Z3715⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3926,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1086 70),(R (R Z2059 u100 100) u112 112),Z3098⟩,⟨⟨Z463,Z4013,Z463,Z463⟩,(R Z1294 u58 58),(R u48 Z2343 48),(R u96 Z3308 96)⟩,⟨⟨(R u70 Z679 70),Z4139,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1616 96),(R u115 Z2630 115),Z3522⟩,⟨Z889,(R (R Z1825 u44 44) u52 52),Z2800,Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z973 u28 28) u52 52),Z1905,(R u115 Z2843 115)⟩,⟨⟨(R u71 Z313 71),(R Z3949 u91 91),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),(R (R Z2164 u105 105) u122 122),(R u121 Z3142 121)⟩,⟨⟨Z538,Z4043,Z538,Z538⟩,Z1416,Z2396,Z3375⟩,⟨(R u71 Z729 71),Z1640,Z2704,Z3595⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3882,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1001,(R u70 Z1949 70),Z2908⟩,⟨⟨(R u1 Z379 1),Z3975,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 Z1194 96),Z2283,(R Z3206 u122 122)⟩,⟨⟨(R u29 Z596 29),(R Z4066 u91 91),(R u29 Z596 29),(R u29 Z596 29)⟩,Z1481,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3427⟩,⟨(R u1 Z804 1),Z1698,(R Z2749 u113 113),Z3684⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3906,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1057,(R u71 Z1999 71),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z437,Z3997,Z437,Z437⟩,(R u57 (R u29 Z1234 29) 57),Z2329,(R Z3260 u123 123)⟩,⟨⟨(R u6 Z650 6),Z4114,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1534,(R (R Z2567 u52 52) u58 58),Z3489⟩,⟨Z860,(R Z1745 u100 100),Z2784,Z3739⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3932 u56 56),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1095 70),(R u57 Z2081 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z472,(R Z4017 u91 91),Z472,Z472⟩,Z1307,Z2360,Z3319⟩,⟨⟨(R u7 Z691 7),Z4151,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1620 96),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3546⟩,⟨Z896,Z1866,Z2804,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z977 u28 28) u52 52),(R u6 Z1918 6),Z2847⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3957,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),(R u107 Z2201 107),Z3158⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4047,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u96 Z1420 96),Z2422,Z3382⟩,⟨Z739,(R u1 Z1655 1),Z2712,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u29 Z1013 29),(R u7 Z1962 7),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z399 65),Z3979,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1202,Z2300,Z3211⟩,⟨⟨Z610,(R (R Z4073 u56 56) u91 91),Z610,Z610⟩,(R u29 Z1490 29),(R u57 Z2497 57),Z3437⟩,⟨(R u65 Z824 65),Z1707,Z2758,Z3701⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3910 u91 91),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1067 6),(R u71 Z2004 71),Z3052⟩,⟨⟨Z446,Z4005,Z446,Z446⟩,(R (R Z1263 u91 91) u93 93),(R u48 Z2333 48),Z3292⟩,⟨⟨(R u70 Z664 70),Z4120,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u29 Z1549 29),Z2586,Z3505⟩,⟨Z870,(R u115 Z1784 115),Z2788,Z3762⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3936,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1102 70),Z2122,(R u57 Z3110 57)⟩,⟨⟨Z480,Z4025,Z480,Z480⟩,(R Z1318 u122 122),Z2365,Z3323⟩,⟨⟨(R u7 Z700 7),Z4160,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1626 96),(R u115 Z2675 115),Z3566⟩,⟨Z900,Z1880,Z2821,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,(R u6 Z1925 6),Z2887⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3965,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1153 71),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z566,Z4054,Z566,Z566⟩,(R u29 Z1436 29),(R Z2432 u112 112),Z3388⟩,⟨(R u96 Z768 96),(R u65 Z1670 65),Z2722,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3898,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1034,(R u7 Z1974 7),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z411 65),Z3983,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1216,Z2305,(R Z3234 u64 64)⟩,⟨⟨(R (R Z630 u69 69) u93 93),(R Z4102 u100 100),(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,(R u96 Z1518 96),Z2541,Z3445⟩,⟨(R u65 Z835 65),Z1724,Z2762,Z3708⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3918,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1074 6),(R u48 Z2016 48),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨Z454,Z4009,Z454,Z454⟩,Z1286,Z2339,(R u96 Z3299 96)⟩,⟨⟨(R u70 Z673 70),Z4135,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1569 96),(R (R Z2592 u113 113) u122 122),Z3512⟩,⟨Z880,(R (R Z1820 u44 44) u52 52),Z2793,Z3775⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3940,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1113 7),(R (R Z2140 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨(R u107 Z504 107),Z4030,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1344 u28 28),(R Z2379 u112 112),Z3333⟩,⟨⟨(R u7 Z706 7),(R Z4164 u56 56),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1630 96),(R u115 Z2682 115),Z3572⟩,⟨(R Z924 u51 51),Z1889,Z2834,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,Z951,(R Z1901 u69 69),(R u115 Z2839 115)⟩,⟨⟨(R u71 Z310 71),Z3946,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1124 7),Z2156,(R u121 Z3132 121)⟩,⟨⟨Z528,Z4037,Z528,Z528⟩,(R u96 Z1413 96),(R u48 Z2386 48),Z3351⟩,⟨(R u71 Z723 71),(R u96 Z1637 96),(R Z2699 u100 100),Z3589⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3879,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z998,(R u70 Z1944 70),Z2903⟩,⟨⟨(R u1 Z373 1),(R Z3972 u56 56),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1164,Z2265,Z3198⟩,⟨⟨Z579,Z4061,Z579,Z579⟩,(R u29 Z1452 29),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3417⟩,⟨(R u1 Z795 1),Z1694,Z2735,Z3665⟩⟩,⟨⟨⟨Z163,Z3903,Z163,Z163⟩,(R (R Z1054 u69 69) u93 93),(R u71 Z1991 71),(R u57 Z2928 57)⟩,⟨⟨Z431,(R Z3992 u100 100),Z431,Z431⟩,(R u57 (R u29 Z1229 29) 57),(R Z2325 u105 105),Z3257⟩,⟨⟨(R u6 Z641 6),(R Z4110 u100 100),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1525,(R (R Z2563 u52 52) u58 58),Z3479⟩,⟨Z854,(R Z1742 u100 100),Z2781,Z3733⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3929,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1089 70),(R u57 Z2070 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z466,Z4014,Z466,Z466⟩,(R (R Z1295 u28 28) u58 58),(R u48 Z2345 48),(R Z3311 u112 112)⟩,⟨⟨Z682,Z4148,Z682,Z682⟩,(R u96 Z1617 96),(R u115 Z2639 115),Z3524⟩,⟨Z892,Z1852,Z2801,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z974 u52 52),(R u6 Z1909 6),(R u115 Z2844 115)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3950 u91 91),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1130 7),(R (R Z2166 u105 105) u122 122),(R u121 Z3143 121)⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z4044 u56 56),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1417,(R u107 Z2419 107),Z3376⟩,⟨(R u71 Z730 71),(R u1 Z1644 1),Z2706,Z3596⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3883,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1002,(R u70 Z1950 70),Z2909⟩,⟨⟨(R u1 Z383 1),Z3976,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1196,Z2294,(R Z3207 u122 122)⟩,⟨⟨(R u29 Z599 29),(R Z4068 u91 91),(R u29 Z599 29),(R u29 Z599 29)⟩,(R u29 Z1486 29),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3432⟩,⟨(R u1 Z811 1),Z1701,(R Z2751 u113 113),Z3689⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3907,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1060 6),(R u71 Z2000 71),(R u57 Z3000 57)⟩,⟨⟨Z440,Z3998,Z440,Z440⟩,(R u57 (R u29 Z1235 29) 57),(R u48 Z2330 48),(R Z3262 u123 123)⟩,⟨⟨(R u6 Z651 6),Z4116,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u29 Z1545 29),Z2579,Z3491⟩,⟨Z863,Z1746,Z2785,Z3756⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3933,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1097 70),(R u57 Z2083 57),(R Z3103 u123 123)⟩,⟨⟨Z473,(R Z4020 u100 100),Z473,Z473⟩,Z1309,Z2361,Z3320⟩,⟨⟨(R u7 Z694 7),Z4152,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1622 96),(R (R u115 Z2645 115) u123 123),Z3550⟩,⟨Z897,Z1869,Z2805,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z978,(R u6 Z1921 6),(R u115 Z2849 115)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3958,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),(R u107 Z2205 107),Z3178⟩,⟨⟨Z554,(R Z4048 u91 91),Z554,Z554⟩,Z1421,Z2424,Z3384⟩,⟨(R u48 Z746 48),(R u1 Z1656 1),Z2713,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u29 Z1019 29),(R u7 Z1965 7),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z402 65),Z3980,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u96 Z1204 96),Z2301,Z3231⟩,⟨⟨Z613,(R Z4074 u91 91),Z613,Z613⟩,(R u29 Z1491 29),(R u57 Z2505 57),Z3439⟩,⟨(R u65 Z826 65),Z1710,Z2759,Z3703⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3915 u100 100),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1069 6),Z2005,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z450,Z4006,Z450,Z450⟩,Z1269,Z2334,(R u96 Z3294 96)⟩,⟨⟨(R u70 Z667 70),Z4121,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u29 Z1550 29),(R (R Z2588 u113 113) u122 122),Z3508⟩,⟨Z873,(R u115 (R u107 Z1786 107) 115),Z2790,Z3763⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3937,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1103 70),Z2124,(R u57 Z3111 57)⟩,⟨⟨Z486,Z4027,Z486,Z486⟩,(R Z1319 u122 122),Z2372,Z3327⟩,⟨⟨(R u7 Z701 7),Z4161,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1627 96),(R u115 Z2677 115),Z3568⟩,⟨Z903,Z1881,(R (R Z2829 u51 51) u56 56),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,Z989,(R u70 Z1935 70),Z2889⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3966,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R Z3183 u58 58)⟩,⟨⟨Z574,Z4056,Z574,Z574⟩,(R u29 Z1440 29),(R u48 Z2437 48),Z3390⟩,⟨(R u96 Z771 96),(R u65 Z1673 65),Z2725,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3899,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1037,(R u7 Z1977 7),(R u57 Z2924 57)⟩,⟨⟨(R Z417 u105 105),Z3984,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1220 57),Z2311,Z3237⟩,⟨⟨(R (R Z632 u69 69) u93 93),(R Z4104 u100 100),(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,(R u96 Z1519 96),Z2547,Z3446⟩,⟨(R Z840 u113 113),Z1725,Z2770,Z3710⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3921,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1076 6),(R u48 Z2022 48),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z457,Z4010,Z457,Z457⟩,(R (R Z1291 u28 28) u58 58),(R u48 Z2340 48),Z3301⟩,⟨⟨(R u70 Z674 70),(R Z4136 u56 56),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1570 96),(R Z2593 u122 122),Z3515⟩,⟨Z882,(R Z1821 u44 44),Z2794,Z3776⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3942,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1116 7),(R (R Z2141 u44 44) u58 58),(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R u107 Z507 107),Z4031,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1345 u28 28),(R Z2381 u112 112),Z3335⟩,⟨⟨(R u71 Z714 71),Z4165,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1633 96),Z2684,Z3574⟩,⟨(R u115 Z928 115),Z1890,Z2835,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
