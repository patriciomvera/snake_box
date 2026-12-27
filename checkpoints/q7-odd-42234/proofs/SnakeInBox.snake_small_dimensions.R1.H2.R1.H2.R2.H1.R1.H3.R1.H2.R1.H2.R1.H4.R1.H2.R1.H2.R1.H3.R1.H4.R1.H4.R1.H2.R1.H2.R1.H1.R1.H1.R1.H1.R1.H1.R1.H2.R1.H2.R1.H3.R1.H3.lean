import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2161839 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 117660629778496) (lf 55528894308389) (lf 55528894308389)) (lf 864796144299262110) (lf 12839352759550854397980)) (node (node (lf 385055) (lf 3162439) (lf 385055) (lf 385055)) (lf 1400875) (lf 7822338331541218279556) (lf 59380406452260)) (node (node (lf 5838659603) (lf 15435874309) (lf 5838659603) (lf 5838659603)) (lf 91882494582086001678942224) (lf 129206509461699) (lf 15906726117)) (node (node (lf 10805813397) (lf 15436226662) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 1744981) (lf 2040039))) (node (node (node (lf 73733) (lf 3293455) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 131954818023496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744829) (lf 105784551419033653416149022)) (node (node (lf 270353) (lf 3342685) (lf 270353) (lf 270353)) (lf 1053944578930204834) (lf 98531217785703672605851654) (lf 16040927463)) (node (node (lf 252219172996694024) (lf 12080021511) (lf 252219172996694024) (lf 252219172996694024)) (lf 30789882642452) (lf 15906480331) (lf 62129856897071)) (node (node (lf 14966595743) (lf 119856968712216) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 6308945942) (lf 1040443))) (node (node (node (lf 1630343) (lf 3178785) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 15705227350) (lf 127005338443943) (lf 127005338443943)) (lf 9445602263833815416992) (lf 9371954918371161194702)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 44535120453641) (lf 132506789388457)) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (lf 3825639465) (lf 16040730831) (lf 140203773485263)) (node (node (lf 53330676293657) (lf 126455112319016) (lf 53330676293657) (lf 53330676293657)) (lf 12685107357) (lf 136904298930389) (lf 17249067247))) (node (node (node (lf 630813) (lf 3309867) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 139653010145376) (lf 128104447402149) (lf 128104447402149)) (lf 55530505183301) (lf 141302345490641)) (node (node (lf 117110136283283) (lf 12482723845) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 8560262142083443769540) (lf 130307900137643)) (node (node (lf 120409073868947) (lf 12483436602) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023577) (lf 62128917192777) (lf 141303419363565)) (node (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (lf 8523358271) (lf 423388948615217178) (lf 17249018081)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260681) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 126456722931776) (lf 95119098552483) (lf 95119098552483)) (lf 1144019871287591070) (lf 69825498701915)) (node (node (lf 1302673) (lf 3342663) (lf 1302673) (lf 1302673)) (lf 102816082665643) (lf 8412670172896167501956) (lf 130307497435301)) (node (node (lf 118207768879251) (lf 16107044869) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766697) (lf 1053955576194228418) (lf 15906726061)) (node (node (lf 1302559) (lf 16107315312) (lf 1302559) (lf 1302559)) (lf 279256166205571098) (lf 5704810516) (lf 1892567))) (node (node (node (lf 1122437) (lf 3227925) (lf 1122437) (lf 1122437)) (node (lf 2751782947) (lf 119860995244116) (lf 2751782947) (lf 2751782947)) (lf 141300197744801) (lf 140202833862875)) (node (node (lf 1319057) (lf 3178861) (lf 1319057) (lf 1319057)) (lf 3288703013) (lf 127007083520195) (lf 15503777959)) (node (node (lf 119307280507029) (lf 12885426183) (lf 119307280507029) (lf 119307280507029)) (lf 103366442524836) (lf 1062963875027697860) (lf 69826438291503)) (node (node (lf 12819095703) (lf 15704719384) (lf 12819095703) (lf 12819095703)) (lf 35738221977645) (lf 14967054551) (lf 2097388))) (node (node (node (lf 79791760533807327459983364) (lf 3293473) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 123159932829786) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 40686628405315) (lf 9371950412022486253726)) (node (node (lf 46732801122323) (lf 1105925) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488486564) (lf 40136872591368) (lf 136905372803273)) (node (node (lf 10404224882845128286226) (lf 16107233392) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362543129) (lf 14966972615) (lf 9372026984762365821102)) (node (node (lf 106113677910169) (lf 139649252048936) (lf 106113677910169) (lf 106113677910169)) (lf 12953559213) (lf 136903762026649) (lf 141304358756543))) (node (node (node (lf 1417361) (lf 3260721) (lf 1417361) (lf 1417361)) (node (lf 101716705222821) (lf 136354743648356) (lf 101716705222821) (lf 101716705222821)) (lf 97926681079912863791333380) (lf 141302345441441)) (node (node (lf 117110136348821) (lf 13422362629) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 8560262142083443769480) (lf 1071986469458493610)) (node (node (lf 1286173) (lf 13422960712) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 114912858317001) (lf 132507057856721)) (node (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 122060489179290) (lf 17248821441)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 139650862661696) (lf 125905692565667) (lf 125905692565667)) (lf 35738356260897) (lf 53332690001951)) (node (node (lf 1433735) (lf 3178833) (lf 1433735) (lf 1433735)) (lf 129205167038635) (lf 47834058006599) (lf 129757741613220)) (node (node (lf 963857191810515078) (lf 17046683653) (lf 963857191810515078) (lf 963857191810515078)) (lf 8855234388183685070992) (lf 6241787981) (lf 16175177933)) (node (node (lf 6375612447) (lf 17046839422) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 118761551593620) (lf 17249018073))) (node (node (node (lf 1105927) (lf 3211543) (lf 1105927) (lf 1105927)) (node (lf 6912548903) (lf 15705210964) (lf 6912548903) (lf 6912548903)) (lf 141300197728417) (lf 123710025162911)) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (lf 7315234853) (lf 127007486173379) (lf 128108608659657)) (node (node (lf 119307280490633) (lf 14228185172) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163456660) (lf 7449747535) (lf 132507192090855)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 106115557187765) (lf 119311441764553) (lf 1933500))) (node (node (node (lf 7379382255801213173892) (lf 3309861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663433) (lf 131956025983066) (lf 26940786663433) (lf 26940786663433)) (lf 111063963566275) (lf 53332689952801)) (node (node (lf 46732801187861) (lf 1089553) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 128106595147973) (lf 9150666052579048063176)) (node (node (lf 102815008792731) (lf 17046757502) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542185) (lf 1712209) (lf 62129856946225)) (node (node (lf 123705863938201) (lf 116560312827956) (lf 123705863938201) (lf 123705863938201)) (lf 7084401006900703232156) (lf 136903761928345) (lf 17249067257))) (node (node (node (lf 1679493) (lf 3309885) (lf 1679493) (lf 1679493)) (node (lf 128105521225897) (lf 136354877866086) (lf 128105521225897) (lf 128105521225897)) (lf 125907571876035) (lf 1153045214564909216)) (node (node (lf 1237015) (lf 14362001413) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 1486237360290627659) (lf 62129722662989)) (node (node (lf 4093911069) (lf 14362484822) (lf 4093911069) (lf 4093911069)) (lf 106115288604825) (lf 132505178579145) (lf 141303419314353)) (node (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (lf 96114251527134608856825886) (lf 53332555817037) (lf 9482770504547611443392)))) (node (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 123158724870216) (lf 125906229469349) (lf 125906229469349)) (lf 292768064666533920) (lf 69825364451415)) (node (node (lf 1695919) (lf 3342673) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 56630151012419) (lf 7382818886)) (node (node (lf 18143619768329) (lf 1187975) (lf 18143619768329) (lf 18143619768329)) (lf 31339638464533) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 3468267126628559306774) (lf 105563317338136) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 103366643761306) (lf 118761551593620) (lf 141303956185305))) (node (node (node (lf 581639) (lf 3195163) (lf 581639) (lf 581639)) (node (lf 6912598055) (lf 119861129461846) (lf 6912598055) (lf 6912598055)) (lf 9445602264933595545776) (lf 140202699612375)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 12684992683) (lf 8486430125394151096454) (lf 136904835915945)) (node (node (lf 7969714099905612644488) (lf 15033491552) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3758407702) (lf 7449862223) (lf 140203907735727)) (node (node (lf 53330676293663) (lf 117659019165736) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665325) (lf 123709622509721) (lf 8523735103))) (node (node (node (lf 630801) (lf 3309863) (lf 630801) (lf 630801)) (node (lf 252227970163589128) (lf 126458870415456) (lf 252227970163589128) (lf 252227970163589128)) (lf 46734412128323) (lf 436900847076114464)) (node (node (lf 99516071190675) (lf 11274616837) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 128107668906181) (lf 9150666052579047833768)) (node (node (lf 120409073885339) (lf 11275477032) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 62128917192783) (lf 62129789829168)) (node (node (lf 8264866511433774596240) (lf 125356405981236) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356244511) (lf 9150593986187843141784) (lf 141304358904033))) (node (node (node (lf 918828892453732484) (lf 3195205) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 17047568510) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111747322053) (lf 59930162274341)) (node (node (lf 47830836387863) (lf 15033171973) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605737) (lf 120410282221763) (lf 132507057873125)) (node (node (lf 6241624093) (lf 15033573472) (lf 6241624093) (lf 6241624093)) (lf 1116998273120764072) (lf 8855378520966094717072) (lf 9445818464107209818288)) (node (node (lf 55528357404707) (lf 136351925076026) (lf 55528357404707) (lf 55528357404707)) (lf 140200686117039) (lf 53332555767885) (lf 3219847))))) (node (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 119859653066816) (lf 55528894341157) (lf 55528894341157)) (lf 1144019871287689390) (lf 1826911)) (node (node (lf 647199) (lf 3211591) (lf 647199) (lf 647199)) (lf 32438747488291) (lf 8412634141899923931268) (lf 130307766132933)) (node (node (lf 5838725143) (lf 15436128358) (lf 5838725143) (lf 5838725143)) (lf 97318524526761) (lf 129207314800843) (lf 130307900350669)) (node (node (lf 12684894365) (lf 1916945) (lf 12684894365) (lf 12684894365)) (lf 4228358203) (lf 51132995510293) (lf 2040023))) (node (node (node (lf 172037) (lf 3326223) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 136352864600136) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197744825) (lf 105785658228184424664121374)) (node (node (lf 401425) (lf 3162463) (lf 401425) (lf 401425)) (lf 1417261) (lf 98531217821735768159698950) (lf 15638257863)) (node (node (lf 252219172996677640) (lf 12080701492) (lf 252219172996677640) (lf 252219172996677640)) (lf 270246767524872212) (lf 14027432133) (lf 69826572574799)) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (lf 35738222026781) (lf 5839044630) (lf 745531))) (node (node (node (lf 1122313) (lf 3211553) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 131955757547606) (lf 127005338427555) (lf 127005338427555)) (lf 1597507) (lf 8265145767599913156766)) (node (node (lf 29138736029715) (lf 3277179) (lf 29138736029715) (lf 29138736029715)) (lf 12684992677) (lf 44535120437257) (lf 136904835899593)) (node (node (lf 32437539397651) (lf 1916935) (lf 32437539397651) (lf 32437539397651)) (lf 3825639449) (lf 13893198023) (lf 140203773485231)) (node (node (lf 87045020344130017658339344) (lf 15704850472) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557138605) (lf 123709622493337) (lf 17249067231))) (node (node (node (lf 630829) (lf 3178801) (lf 630829) (lf 630829)) (node (lf 128104984289447) (lf 126459138850916) (lf 128104984289447) (lf 128104984289447)) (lf 55531042054213) (lf 123710025113761)) (node (node (lf 99516339658901) (lf 12483338298) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 7969930299079227113608) (lf 130857723322570)) (node (node (lf 837756402579759250) (lf 12885426193) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 101553310987325458780586000) (lf 141303419363561)) (node (node (lf 2617548835) (lf 139650057355316) (lf 2617548835) (lf 2617548835)) (lf 69823350956079) (lf 122610245001371) (lf 17249018049)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 15705047104) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196232862) (lf 53332690034719)) (node (node (lf 1433745) (lf 3162443) (lf 1433745) (lf 1433745)) (lf 129204361732267) (lf 1630279) (lf 129757943210180)) (node (node (lf 118208171548823) (lf 16107217008) (lf 118208171548823) (lf 118208171548823)) (lf 132503030833321) (lf 1053962173398221003) (lf 16175177957)) (node (node (lf 2214846491) (lf 16643981329) (lf 2214846491) (lf 2214846491)) (lf 105016045559979) (lf 50583239688212) (lf 139654621610198))) (node (node (node (lf 1220741) (lf 3277077) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 123159530176596) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728441) (lf 123710025195679)) (node (node (lf 1450129) (lf 3195245) (lf 1450129) (lf 1450129)) (lf 4094042157) (lf 118211393167559) (lf 1071984270166769830)) (node (node (lf 88520954912905) (lf 12886007872) (lf 88520954912905) (lf 88520954912905)) (lf 103366442524820) (lf 1695823) (lf 13503521126143398363182)) (node (node (lf 14966579351) (lf 131951596797976) (lf 14966579351) (lf 14966579351)) (lf 35738221977629) (lf 122609976533143) (lf 17181802684))) (node (node (node (lf 79791760605864921497911300) (lf 3178789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 125358956118106) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 1843297)) (node (node (lf 29139004497941) (lf 1089543) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 43985364631560) (lf 136905372803241)) (node (node (lf 10404368998033204142098) (lf 16643981319) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120705081) (lf 16040714439) (lf 9372026984762097385646)) (node (node (lf 123705863954585) (lf 102266661453876) (lf 123705863954585) (lf 123705863954585)) (lf 12953559197) (lf 136904298930377) (lf 17114718431))) (node (node (node (lf 1679505) (lf 3309873) (lf 1679505) (lf 1679505)) (node (lf 128104984289445) (lf 139653278580836) (lf 128104984289445) (lf 128104984289445)) (lf 97926681115943859833552900) (lf 141302345375905)) (node (node (lf 6641530511650192507012) (lf 13422862408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 8560262142083443753096) (lf 129758144315562)) (node (node (lf 2214830107) (lf 14227767313) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 123709085573321) (lf 141303419347153)) (node (node (lf 11476967587) (lf 117660227125306) (lf 11476967587) (lf 11476967587)) (lf 8523341883) (lf 14698496154) (lf 141303956250849)))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 116561655005256) (lf 125906229436579) (lf 125906229436579)) (lf 35738356162593) (lf 69825498701903)) (node (node (lf 1695879) (lf 3211601) (lf 1695879) (lf 1695879)) (lf 102816082649251) (lf 56630151028807) (lf 1062977070777794724)) (node (node (lf 1253401) (lf 17046741118) (lf 1253401) (lf 1253401)) (lf 8855301943827497320592) (lf 7315529805) (lf 16175177901)) (node (node (lf 4228112407) (lf 92369177608216) (lf 4228112407) (lf 4228112407)) (lf 104466222637226) (lf 14497259668) (lf 17249018041))) (node (node (node (lf 73735) (lf 3227927) (lf 73735) (lf 73735)) (node (lf 3154436131) (lf 131955623329876) (lf 3154436131) (lf 3154436131)) (lf 141300197695665) (lf 140202833862863)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (lf 7315365933) (lf 127008023044291) (lf 128108608659625)) (node (node (lf 119309428007061) (lf 14362001415) (lf 119309428007061) (lf 119309428007061)) (lf 4228177943) (lf 5302214727) (lf 140203907735787)) (node (node (lf 53328528793629) (lf 102265856147496) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187757) (lf 136903762043093) (lf 17181802684))) (node (node (node (lf 7379454313395251101828) (lf 3162407) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 136354072559706) (lf 26940786647049) (lf 26940786647049)) (lf 1613893) (lf 53332555735073)) (node (node (lf 83417800140907063963435012) (lf 1187973) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449485359) (lf 110514274869385) (lf 9150666052579048063144)) (node (node (lf 120407194837147) (lf 10200743953) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 53331750412365) (lf 62129856716849)) (node (node (lf 123708011454621) (lf 117659824472116) (lf 123708011454621) (lf 123708011454621)) (lf 1564735) (lf 9150593986187843240136) (lf 17249067249))) (node (node (node (lf 1417373) (lf 3277119) (lf 1417373) (lf 1417373)) (node (lf 128104984289417) (lf 139653412798566) (lf 128104984289417) (lf 128104984289417)) (lf 117111747289283) (lf 1153045214564843680)) (node (node (lf 1677910035) (lf 14362386518) (lf 1677910035) (lf 1677910035)) (lf 35737416622121) (lf 1486237360290619458) (lf 62129722662957)) (node (node (lf 6241394717) (lf 14630469649) (lf 6241394717) (lf 6241394717)) (lf 136902151184553) (lf 132506252353741) (lf 9445818464107210014928)) (node (node (lf 29139809902627) (lf 126456320278586) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405487) (lf 53332555816989) (lf 3162371)))) (node (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 125357748158536) (lf 125906229502117) (lf 125906229502117)) (lf 292768064398032928) (lf 52232909938719)) (node (node (lf 927837191354318982) (lf 3195229) (lf 927837191354318982) (lf 927837191354318982)) (lf 837765199746654370) (lf 56630687883331) (lf 7382818854)) (node (node (lf 18143619751945) (lf 10201653272) (lf 18143619751945) (lf 18143619751945)) (lf 33538661720085) (lf 3984911095072614334532) (lf 1957999)) (node (node (lf 10805829787) (lf 109961363914776) (lf 10805829787) (lf 10805829787)) (lf 104466155389082) (lf 1761367) (lf 141303956054201))) (node (node (node (lf 1122439) (lf 3244315) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 123159664394326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933595545760) (lf 122610245099679)) (node (node (lf 10403094675) (lf 3162491) (lf 10403094675) (lf 10403094675)) (lf 15906218155) (lf 8486466157489704943750) (lf 128108608430249)) (node (node (lf 7969822186296669536392) (lf 15301640199) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34088618868758) (lf 14027448523) (lf 140203773485287)) (node (node (lf 35736342732825) (lf 119858042454056) (lf 35736342732825) (lf 35736342732825)) (lf 103916399665309) (lf 119311441666201) (lf 8523604031))) (node (node (node (lf 237573) (lf 3162411) (lf 237573) (lf 237573)) (node (lf 252227970163572744) (lf 15705309280) (lf 252227970163572744) (lf 252227970163572744)) (lf 55530505150531) (lf 53332622835744)) (node (node (lf 117108257235091) (lf 11275378728) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 119310502109321) (lf 9150666052578913616040)) (node (node (lf 102815008776339) (lf 12080021521) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 53331750395977) (lf 508967238280806448)) (node (node (lf 8265006124671624773776) (lf 126455917625396) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956091) (lf 9150593986187708924056) (lf 141304358904001))) (node (node (node (lf 253969) (lf 3227973) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 136355548954736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840344261) (lf 7248584772)) (node (node (lf 5838675991) (lf 15033475168) (lf 5838675991) (lf 5838675991)) (lf 62126769446957) (lf 129206375243971) (lf 16175177963)) (node (node (lf 10805813403) (lf 15301640209) (lf 10805813403) (lf 10805813403)) (lf 1116998273120764056) (lf 8855446076609906966672) (lf 9445818464106941382832)) (node (node (lf 55528894275619) (lf 139650460008506) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117023) (lf 53332555767837) (lf 3227907))))) (node (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 123158187999296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1144019871287689374) (lf 53332690034775)) (node (node (lf 647215) (lf 3227975) (lf 647215) (lf 647215)) (lf 1342097980676988962) (lf 8412670170696942895236) (lf 130307766132901)) (node (node (lf 84023517438318590189256710) (lf 1916933) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783081) (lf 129207314768067) (lf 130307900350637)) (node (node (lf 12684861589) (lf 1917073) (lf 12684861589) (lf 12684861589)) (lf 4094124075) (lf 6174711876) (lf 2089191))) (node (node (node (lf 303109) (lf 3178773) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 139651399532616) (lf 1368103) (lf 1368103)) (lf 106115691323553) (lf 123710025195735)) (node (node (lf 663569) (lf 3318163) (lf 663569) (lf 663569)) (lf 3288703019) (lf 113812943986883) (lf 15638257831)) (node (node (lf 88520954929301) (lf 12482723847) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447573) (lf 15906513101) (lf 69826572574767)) (node (node (lf 12819095707) (lf 125354526933016) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 51682885550102) (lf 207816154103866))) (node (node (node (lf 40134926082057) (lf 3244321) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035920284480454790) (lf 136353804124246) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4765294659) (lf 9371954918371161194654)) (node (node (lf 46730922074131) (lf 3309947) (lf 46730922074131) (lf 46730922074131)) (lf 15906218149) (lf 43985364631620) (lf 136904835899561)) (node (node (lf 50029725442067) (lf 1917063) (lf 50029725442067) (lf 50029725442067)) (lf 8120639541) (lf 14966972619) (lf 9372026984762366017742)) (node (node (lf 87046200935750735069642768) (lf 131952670539816) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557138589) (lf 136903762026697) (lf 17249067199))) (node (node (node (lf 9887797121271134814212) (lf 3211569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 15705342052) (lf 101716168335497) (lf 101716168335497)) (lf 55531042086981) (lf 141302345490593)) (node (node (lf 117108525703317) (lf 12885426181) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 8560226109437932765320) (lf 130857723322538)) (node (node (lf 981871590655615122) (lf 12886089792) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 101553901283135817486237712) (lf 132507192074449)) (node (node (lf 2885984291) (lf 105565599039546) (lf 2885984291) (lf 2885984291)) (lf 69823350956063) (lf 14899962058) (lf 17248952545)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 131954281152576) (lf 125905424130211) (lf 125905424130211)) (lf 1581121) (lf 53332690001999)) (node (node (lf 1695889) (lf 3195211) (lf 1695889) (lf 1695889)) (lf 102815948431523) (lf 47833655337027) (lf 129757943210148)) (node (node (lf 711652314142883974) (lf 16643981317) (lf 711652314142883974) (lf 711652314142883974)) (lf 132504104607913) (lf 1679437) (lf 132507057823949)) (node (node (lf 2214846487) (lf 16644186232) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 119311307415701) (lf 2039929))) (node (node (node (lf 1351813) (lf 3326229) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 125358553464916) (lf 3154452519) (lf 3154452519)) (lf 106115557105825) (lf 123710025162959)) (node (node (lf 1712273) (lf 3309933) (lf 1712273) (lf 1712273)) (lf 7315267629) (lf 127007486189767) (lf 132506789404901)) (node (node (lf 101715631349909) (lf 13422878792) (lf 101715631349909) (lf 101715631349909)) (lf 101167217803412) (lf 5436465223) (lf 13503584177088541343790)) (node (node (lf 14966841503) (lf 136349643374616) (lf 14966841503) (lf 14966841503)) (lf 11658630518499585654812) (lf 999917878962077846) (lf 2097340))) (node (node (node (lf 110512261243017) (lf 3195173) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663461) (lf 126458467762266) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 53332690051153)) (node (node (lf 46731190542357) (lf 1106053) (lf 46731190542357) (lf 46731190542357)) (lf 3288719403) (lf 43985364615176) (lf 132506789159081)) (node (node (lf 10404369013426501156891) (lf 16644104312) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8120639529) (lf 16040845519) (lf 1974385)) (node (node (lf 123708011454623) (lf 105565196386356) (lf 123708011454623) (lf 123708011454623)) (lf 12685058221) (lf 123709622395033) (lf 17114587327))) (node (node (node (lf 1286277) (lf 3326257) (lf 1286277) (lf 1286277)) (node (lf 128105521160357) (lf 15705358438) (lf 128105521160357) (lf 128105521160357)) (lf 112713432342723) (lf 1153045214564909264)) (node (node (lf 7822122132367603810436) (lf 14227767301) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 1663051) (lf 130857655943338)) (node (node (lf 1946378261) (lf 14228267092) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 132506252353743) (lf 141303419347121)) (node (node (lf 11476983971) (lf 119859250413626) (lf 11476983971) (lf 11476983971)) (lf 8523341871) (lf 122060489179290) (lf 141303956119745)))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 117661166649416) (lf 99517413531813) (lf 99517413531813)) (lf 35738221944865) (lf 69825498701855)) (node (node (lf 1433759) (lf 3244369) (lf 1433759) (lf 1433759)) (lf 129204361715875) (lf 56630687899719) (lf 1892455)) (node (node (lf 18143619768341) (lf 1187847) (lf 18143619768341) (lf 18143619768341)) (lf 8855301943827363070096) (lf 6241755205) (lf 15906676941)) (node (node (lf 6375596055) (lf 98966247473176) (lf 6375596055) (lf 6375596055)) (lf 104466222637210) (lf 118761551593620) (lf 16712016057))) (node (node (node (lf 188423) (lf 3277079) (lf 188423) (lf 188423)) (node (lf 56628003266595) (lf 136353669906516) (lf 56628003266595) (lf 56628003266595)) (lf 141300197630113) (lf 140202833862815)) (node (node (lf 1812127763) (lf 3309935) (lf 1812127763) (lf 1812127763)) (lf 11879686315) (lf 127008023109831) (lf 132506789404873)) (node (node (lf 119309428007049) (lf 14362402902) (lf 119309428007049) (lf 119309428007049)) (lf 4161208358) (lf 6375989319) (lf 132507192090831)) (node (node (lf 35736342749209) (lf 105564391079976) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 119311441764505) (lf 2089087))) (node (node (node (lf 237585) (lf 3211559) (lf 237585) (lf 237585)) (node (lf 252227970163589156) (lf 139652607492186) (lf 252227970163589156) (lf 252227970163589156)) (lf 46734143692867) (lf 53332622934096)) (node (node (lf 83418980732527781374738436) (lf 10200743941) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243495) (lf 128107132035271) (lf 8855486620552901755048)) (node (node (lf 102814874558611) (lf 10201735192) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 53331750412361) (lf 62129722499121)) (node (node (lf 123708011454617) (lf 119858847760436) (lf 123708011454617) (lf 123708011454617)) (lf 4362592315) (lf 8265118743802991411352) (lf 17249067233))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 16108044400) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840311491) (lf 1153045214162190496)) (node (node (lf 47830433718291) (lf 14630469637) (lf 47830433718291) (lf 47830433718291)) (lf 62125695688745) (lf 120410416455883) (lf 1639371844329504812)) (node (node (lf 4093878293) (lf 14630920282) (lf 4093878293) (lf 4093878293)) (lf 136902151184537) (lf 132506252353737) (lf 9445818464107210014896)) (node (node (lf 55528088969251) (lf 15704997946) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405471) (lf 51133398294605) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 3244303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 126457259802696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 292766964886405152) (lf 69825364418639)) (node (node (lf 1187857) (lf 3244381) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 56630687948871) (lf 6912786470)) (node (node (lf 252219172996694036) (lf 11274616839) (lf 252219172996694036) (lf 252219172996694036)) (lf 32989107363876) (lf 14027432139) (lf 69826572574823)) (node (node (lf 10805829783) (lf 116558433779736) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 52232641372183) (lf 1153058409375531192))) (node (node (node (lf 1237127) (lf 3277083) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 125358687682646) (lf 96218610196643) (lf 96218610196643)) (lf 9445602264933595480224) (lf 140202699612367)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (lf 11879686309) (lf 1646665) (lf 136905372803301)) (node (node (lf 7969822190145161576584) (lf 15301927012) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 14027448519) (lf 131407411994831)) (node (node (lf 53328528777241) (lf 123156577386536) (lf 53328528777241) (lf 53328528777241)) (lf 12685107381) (lf 136903762043033) (lf 69826438225983))) (node (node (node (lf 368645) (lf 3195179) (lf 368645) (lf 368645)) (node (lf 101716168335525) (lf 131956428636256) (lf 101716168335525) (lf 101716168335525)) (lf 55531042021443) (lf 53332488618016)) (node (node (lf 99516339626131) (lf 12080021509) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 128106595131529) (lf 131407546245323)) (node (node (lf 120407194820755) (lf 12080783412) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 62127843418185) (lf 62129789599792)) (node (node (lf 8265006124671624741008) (lf 15704948788) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4362592303) (lf 1794139) (lf 141304358772929))) (node (node (node (lf 385041) (lf 3293509) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 139654083887216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377215173) (lf 7248584740)) (node (node (lf 2080563219) (lf 15301640197) (lf 2080563219) (lf 2080563219)) (lf 62126769446953) (lf 129207314784459) (lf 132507057873101)) (node (node (lf 10537361557) (lf 15302008932) (lf 10537361557) (lf 10537361557)) (lf 1116998273120665752) (lf 8855446076609906933904) (lf 9445818463007429755056)) (node (node (lf 29140078370853) (lf 109964048269376) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 12839366271999406669852) (lf 3260675))))) (node (node (node (node (node (lf 548899) (lf 3227913) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 125357211287616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371810785588751483038) (lf 53332690034767)) (node (node (lf 9961593105864873607174) (lf 3260743) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1342104577880981547) (lf 8412670172895966150788) (lf 128108474179749)) (node (node (lf 87421443301523) (lf 1917061) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849705) (lf 981897982156300482) (lf 15906726093)) (node (node (lf 846764701413228692) (lf 16107044881) (lf 846764701413228692) (lf 846764701413228692)) (lf 4228341803) (lf 6174711828) (lf 2089175))) (node (node (node (lf 565253) (lf 3195157) (lf 565253) (lf 565253)) (node (lf 25841275035683) (lf 117661971955796) (lf 25841275035683) (lf 25841275035683)) (lf 141300197744817) (lf 123710025195727)) (node (node (lf 1187977) (lf 3342687) (lf 1187977) (lf 1187977)) (lf 3020251173) (lf 118210990497987) (lf 128108608413863)) (node (node (lf 101715094462613) (lf 12483354682) (lf 101715094462613) (lf 101715094462613)) (lf 103915996881045) (lf 15906480325) (lf 69826438291535)) (node (node (lf 14966579355) (lf 126454038577176) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 122610110881991) (lf 17248919741))) (node (node (node (lf 79790579942186610048679940) (lf 3277089) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583082487942) (lf 139652339056726) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5033730115) (lf 9371954918370892693662)) (node (node (lf 46731190509587) (lf 3342715) (lf 46731190509587) (lf 46731190509587)) (lf 15906349229) (lf 360328107062231048) (lf 128108474212521)) (node (node (lf 32437673615379) (lf 16107044871) (lf 32437673615379) (lf 32437673615379)) (lf 4362543145) (lf 16040714443) (lf 9372026984762366017710)) (node (node (lf 87046201075363972919820304) (lf 136350717116456) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12953559221) (lf 119311307448473) (lf 141304358887647))) (node (node (node (lf 1286289) (lf 3244337) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 131956697071716) (lf 128105521160359) (lf 128105521160359)) (lf 97926090784102505085681668) (lf 141302345441489)) (node (node (lf 117110136316053) (lf 12885991488) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 8560262138234951729288) (lf 1071986469458493610)) (node (node (lf 981886983818403986) (lf 13422362641) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288703129) (lf 101553901350691461298487312) (lf 141303419347177)) (node (node (lf 23092294615075) (lf 109963645616186) (lf 23092294615075) (lf 23092294615075)) (lf 4228341807) (lf 14899962010) (lf 17248952513)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 136352327729216) (lf 99517413499043) (lf 99517413499043)) (lf 35738356260913) (lf 69825498701911)) (node (node (lf 1302663) (lf 3244363) (lf 1302663) (lf 1302663)) (lf 129204227498147) (lf 56629748359235) (lf 127558718357668)) (node (node (lf 963857191877664902) (lf 16644087928) (lf 963857191877664902) (lf 963857191877664902)) (lf 7084346957107568115856) (lf 5436448837) (lf 132507057823917)) (node (node (lf 4228128799) (lf 17046683665) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 14497259716) (lf 17249018089))) (node (node (node (lf 1613957) (lf 3162391) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 126458065109076) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728433) (lf 140202833862871)) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (lf 4094009381) (lf 127008023060679) (lf 136904835916005)) (node (node (lf 119307817394325) (lf 14227767303) (lf 119307817394325) (lf 119307817394325)) (lf 103366241058964) (lf 6376005711) (lf 13503584176538181550126)) (node (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658617006051033448476) (lf 123709622509781) (lf 17181802684))) (node (node (node (lf 6198790635083801870468) (lf 3227941) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 15705260122) (lf 22542605918217) (lf 22542605918217)) (lf 13624729795) (lf 53332690051105)) (node (node (lf 46732801155093) (lf 1187845) (lf 46732801155093) (lf 46732801155093)) (lf 3288719399) (lf 119310502125765) (lf 136904835670185)) (node (node (lf 87421711769747) (lf 17046683655) (lf 87421711769747) (lf 87421711769747)) (lf 8120639513) (lf 8781650092566125297862) (lf 62129856946257)) (node (node (lf 106113677893785) (lf 109963242962996) (lf 106113677893785) (lf 106113677893785)) (lf 12685058205) (lf 136904298930329) (lf 1153061708313116862))) (node (node (node (lf 1417349) (lf 3277117) (lf 1417349) (lf 1417349)) (node (lf 128104447385737) (lf 131956831289446) (lf 128104447385737) (lf 128104447385737)) (lf 117111478853827) (lf 1013431976446263456)) (node (node (lf 7822230220957683957892) (lf 14228168788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8781505959783715651750) (lf 1486230763086635074) (lf 1941613)) (node (node (lf 2214830101) (lf 14362001425) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 123709085556937) (lf 141303419314385)) (node (node (lf 93469629776035) (lf 123157785346106) (lf 93469629776035) (lf 93469629776035)) (lf 8523341855) (lf 53332555817045) (lf 141303419248833)))) (node (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 119860189937736) (lf 125905692598437) (lf 125905692598437)) (lf 292768064666533936) (lf 52232909938767)) (node (node (lf 1695903) (lf 3260753) (lf 1695903) (lf 1695903)) (lf 129205167055019) (lf 47834057990211) (lf 61029808136231)) (node (node (lf 13745439023113) (lf 1105937) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 7315497029) (lf 15906676909)) (node (node (lf 6375858207) (lf 102264782405656) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 14295793812) (lf 16711884985))) (node (node (node (lf 319495) (lf 3162395) (lf 319495) (lf 319495)) (node (lf 6912532515) (lf 139652204838996) (lf 6912532515) (lf 6912532515)) (lf 7121298999747529801888) (lf 122610245099727)) (node (node (lf 14295127719955) (lf 3342703) (lf 14295127719955) (lf 14295127719955)) (lf 11611234469) (lf 7896134315035445444742) (lf 132506789404841)) (node (node (lf 6789122479188201341064) (lf 14630838362) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4161208342) (lf 7449731143) (lf 132507192090799)) (node (node (lf 53328528793625) (lf 116559507521576) (lf 53328528793625) (lf 53328528793625)) (lf 12953559227) (lf 123709622509769) (lf 8523735135))) (node (node (node (lf 368657) (lf 3227943) (lf 368657) (lf 368657)) (node (lf 252224121671548936) (lf 125359358771296) (lf 252224121671548936) (lf 252224121671548936)) (lf 55530236715075) (lf 53332622934048)) (node (node (lf 86321931657363) (lf 10201636888) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 128107132035269) (lf 9150634525732254580904)) (node (node (lf 120407060603027) (lf 11274616849) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 62127843434569) (lf 62129789829200)) (node (node (lf 7084274890716363292816) (lf 123157382692916) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244527) (lf 9150593986187843240088) (lf 17249067201))) (node (node (node (lf 1679533) (lf 3178821) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 16644915320) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377182403) (lf 1876069)) (node (node (lf 2080579607) (lf 14630821978) (lf 2080579607) (lf 2080579607)) (lf 62126769446959) (lf 129206509478091) (lf 1639370194458083372)) (node (node (lf 6241361941) (lf 15033171985) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 8265082710607389065360) (lf 8892402629997261095088)) (node (node (lf 29140078338083) (lf 131953878499386) (lf 29140078338083) (lf 29140078338083)) (lf 140200686117051) (lf 51133398294557) (lf 3195139)))) (node (node (node (node (lf 1089541) (lf 3260687) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 15705112648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421873) (lf 69825364418591)) (node (node (lf 139273) (lf 3277149) (lf 139273) (lf 139273)) (lf 1053944579064430763) (lf 98530627489893313900199942) (lf 60480052314150)) (node (node (lf 252215324504653832) (lf 11275395112) (lf 252215324504653832) (lf 252215324504653832)) (lf 32989107363860) (lf 13758980293) (lf 62129856897103)) (node (node (lf 12819112095) (lf 117657945423896) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 6308945990) (lf 1040475))) (node (node (node (lf 1368199) (lf 3326235) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 126458199326806) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933327044768) (lf 140202699612319)) (node (node (lf 84672462880915) (lf 3195259) (lf 84672462880915) (lf 84672462880915)) (lf 12685025453) (lf 40136939708425) (lf 132506789388489)) (node (node (lf 7969822190145161560200) (lf 15435874311) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362543157) (lf 14966989007) (lf 131407411994799)) (node (node (lf 53330676293661) (lf 125355600674856) (lf 53330676293661) (lf 53330676293661)) (lf 12685107373) (lf 123709622493385) (lf 69826371108926))) (node (node (node (lf 368669) (lf 3244331) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 136354475212896) (lf 92919941079177) (lf 92919941079177)) (lf 46734412161093) (lf 141302345490649)) (node (node (lf 117108525670547) (lf 12080685108) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 128107668971721) (lf 131407546245291)) (node (node (lf 120409073901723) (lf 12482723857) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023593) (lf 62128917192781) (lf 62129655382064)) (node (node (lf 8265006124671490523280) (lf 131953475846196) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4362592287) (lf 6376104027) (lf 17249018097))) (node (node (node (lf 647185) (lf 3342661) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 139654620758136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377247941) (lf 6778552356)) (node (node (lf 47830836371475) (lf 15301910628) (lf 47830836371475) (lf 47830836371475)) (lf 91880723694654925561987088) (lf 120410416439491) (lf 132507057873069)) (node (node (lf 12684861595) (lf 15435874321) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 8855446076609772716176) (lf 2089209)) (node (node (lf 55528357437477) (lf 116561118134336) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 12839366271999406604316) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p2161839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4c1f5843d076e25825ccc71b0d352e5e19a824d082d2e56230867a9727115c24684c897230ce4127811e971f03ec5c6c3d5066d2e2e3f287a89713039c1964b8788a6165a5c2c6ef0f612e0e118869c9703119433d4b7f8376032c08e4b7d801221543fbc8c10fed2dee0e0841c9037206c0434b7981f6168a5bbc2af055210725bac0fb06712dce2b0875696e306e41ef841a96df032c18f4b6d819e16225b5c1c10cb52da61cf841896cf0d541cf831c96cb1bbc33e480d901a01923fac27912b11fce3fa87f296c7033c2c34b61819e0c7a5afc4630cf5222e45e888a96bb113428f84868e271f9c3894afd87962bf25adc5250a461a2a5abcb5716b31c543d44b5796021ea25aacaaf0a0d2d4e3d487150e2e2d4a389c7a90e261c445a9c07907961eb25a8ca470b6628da5a7c37103aa04f25a6c3c706552d2e1868438969308f413d4b4795fe23b25a1c6050cad23e648688f916861dfc48887a111c22cfc46e833f11ca2d161db87ac968723e419e890d165e2354467801f0fc623943bf8911067e1e8446e88e1120a0ef419580e316832a8c3d848f9921a009401188f90efe24443d088e1167e0c8446e4b3f877a1eb247cc90d0fc623943f088f90f061e043bf88f1120224441f0860f0fbe242438e87be8eb71bbc3ad4b3d81ce164a59dc1b102792cbe07d8b2e9557207c459887291372aac44d4b39892a1a62597cb2f121a0d3c478802500461e1c4888afb0f4223f447089050e020c8459388dc914722f44514b3787620ca2411c8a71003021c4008822965f03ec5974b358f7e2cce20d87530cb52cc62b0865a965f1e0c4784b2d95f623f2595c56109992ca62b086030cb52c9e1de87b0964b1c3403c4b23878e1eb2590c6130f7d2c7e23e868a962b1c4458a4b1d8e3a1a6258dc71d0d352c66174809a962f122c34c4b158e2601e2589c4790b1d20de45e883696230e7420c4b0f835a1022586c39d0f5920e6460883896170ef41ca4b09864e1a42583c6370a0617b2582c6250bcd2c0e239858e96031c5c03c4aff804e008c2c44afd879201e257dc027004a19fa57cc4930d31215e45c885695ef1f5c3d44af5804a008c1904af38e021eaa578c49d0b3e2bbe29c869895db2074442c8b911092bae30b849d0b3d2ba61e3844095cf118c33f4ae58d1e1a34293870f00f12b8e347868d0a4e1202570c2990dd92b7e0f8832e95bb05640b0815f15ba0074146829300f213d404d4add82b2057c27c84ff00f20a2404d4adb8a0a0a6400e4ad98a420aec03c41df83be296a55dc2310d352abe29087a8955b040c0808a9483bf2abc53081df15b228aa3e6c1f10d21077e5578a61155a1f34370829705320a444bc893911f61ec43d48abb071e0e2c1db83c1003a01e427b851f0136165c3e180b901b6077c0d74aaf8f9a2ab414b829912f224e447d879f155e29242828503003a026c0b08ad495b32ab43e6829705320a444bc893911f62b641ce8abb071e0edc1e083bd003a281403c89d709ee026c3bf8a5f06aa0c7c06080cf017e041c4d14ad9955a1f3437087b095af03041904ad5872a2b4e0d685e695a305842f34acf87ea0e52566c0fb066d2b2e2318584959308c419a4ab381f6168254dc6e30a9a17923e6caad0f9a2acc14b829912f224e447d87b10dde2a8c380815502fa054452b801d013619ec22984510b2e129454d8a2a958f1f043d547cd95661f342f68a490f3e29841ca87c50f591f3655985eb14921e7c53087cd07292ace5598a6112f223ec55f86e30f821ea2562c0c90b0d2b0624a859e956b1a4434586c504392a96004820315492ace556838f0f3e17ac5244aad95660e6449c8979156a29845608aad0dca23ec55f4ac387fa0e6a560cab514c22acc1ff839a957f0f045514abb92f223ec27d83c1077e01e255acab312f223ec55a8399155f0f045574ab58dd62a8c1e08398956725e449c88fb156a05fc559815f15722ab45308aaf15461baa55cc6e50dda0b1c290807895672ad40bf897911f62a8c5594ab592f223ec55a815515712ad64bc88fb156a056455cc39315722a8c3724ab5957e297c47d893914921e7c5308abb003a0e4c1e98ab907ee1b9450286ef0e020d2c52b8335156a19f255dcac107262ae455d86ec958329243cf8a6107fe0e4a55fc8fb127225e41c981a515721b9437685211576007455f81590a0601e404d82c505d207ba55fca490f3e298455ec7d10f592aee4bc89390a0a1404524809b0f3e0ff45304ab9834a25e449c88fb05da026c3a0854714c21bac3cf8a4902b22a8a559ca490f3e29843758979127223ec1ce817f076e0efc1de8a0500f2275c27d84f71566056c00e86e50e361cec52c8ab90efe297a55cc355156f1a6c18e8ab5844a07c40f74ab394921e7c53089791272026c558c7430dc92abe4bc88fb0f3e29241df84fd00f12ab63a1874101352aae46088429037206c407c0650ff31fe440747f38fe60022554c5050dd52a9e0048aa580ca1fcc45e880c95471c2438380789543140c54fc63d0bc92a761d883949537118c50c4a99894a2a5e27f8450952b08dc11c8a938012021c3fb88c110352a4640d8086951f11343714a8d86962832545c0e70b292a2610c868e950f2a0c542834d069608644da4a85867a0ca4541c34506962732540c02b017605f40b1808900f1) (ReplayFast.packedGroup 6 0x92413d4cb38dce166c56d8ca1193a0c345198caf05e228d4206837f0d7609ac517878b166e27441a2875919631ed44b5892f0e361f3c30185a10b3e040c34b8c9f066932be37787ae993b2b6c6508a35009a1b9c206837f12d624bc21c839d076232744e84ca18d9e17443ce47af876e1eba640c31d067232940f88c80993b0d1418e81f104fe09d435d86cd044a28bc519833916360cd40818ca097cf1c6c3de8cae96832f9c3ac4adb968210d43738c9d15b6308c4ce80fb0fae325a657c5a509161aaa656c1eb0441308e026813695b72d042178393072a0c2418286e70fc6166c498896d11de02ec0be80ef00f22cdc105829d15b611b427d845109521f5c3c54b41984625b44778a31076e10dc0e78b409957327c34b81970b4932a60f68392992f325c51b4adb95b60072653c04d0ba204f263bcc7704fd3296021804d133a03ec1a78120993b32743eb8a36993b03c43738c978fd22f7663c8a2a8dcf289c373876b8f1228ba373ca270dce1dac5ee8c9d05e20c342178a330f0e28dc38e8c96993b1b1c64589d10f0628d41a28c9d1845328e2b7866e99431a6c64fc71f0e422aae0438aab07e132762dd804d027604f40608435064207c413f476b944e1dac5eec787146e2f74519830d076e10e25eec71d076e10e41788bdd0eb1326663f83948ed71dac5138787146e32646444c9b89fa179264cc71d18460bc42178c97970a1d62611c96d076e1fa46114c95876e2e12648c93112da32443cf809b0c7628a2649c2990725324631b8c8d8f3e28a2611c39518fe10da3b5ca2d0dce289c2dd804d027a07243b585bb009a04f434a8931086a10c461186cd04fa09fc0f4824905c60e4a611c5bb009a04f421a840d12d623b45198787146e1c7425e824b19061bc43798b1b163a089411c848b04ea07c433f8453088a119c271887b0aa222e43ae886705fd2b6e05d83948dcf289c498896d11de03c43738c8b13a21e0c51a8adb068a0ce41128c231919323e1ce8c7783e20c72611c6c7021616ec026810904fa09ec182820d013600742558c7695b71b1c64589d101e2323c4ce83430672089456d8931184604340d18394991f322c4e886c70b7601343c18a35068a0ce4112827d04f610d40f88ad7027d2b6e1ce842f15b5322e10c8b368dcf24c43738c8b191b0edc21d8c23033a0432645c6e7144e042c3b5c04d0b7624c44b688ef076e10e421d83050612073c04d8079095615a427185270f5d1b9e6428a270dce1daa644c7e714652b6e18e81f104ed1dae51b83b718461e7c5148931021a18ec0d18adb072d1b9e34a8a27126223bc2dd804d02123224519830d0d9a09fc13e81e9003a092425382e305d6139c2748b5d0ed61b9c5184c89809a28b46428a37076e2e14643c71d19052b6e49888ef0f3e28c45148adb0bc932163c38a26990719f43ac869b03e20bc4640c22504e931fe0cd817b03b131f63ac81f105e209d263dc7ef0aea1dea63cc60f0b4131de23884e698eb11ec3454c7387360e4c0bf8ab898e3021c6258802964b1bbc3af470f8e1e2c92637c2ff010e312c4314881917a2202636c07500e61c62635c7ad080b179c2f282c702fe2abc03c4403880a02542014c6985ce0a72633c60d0cb63196296859e98c701d403b83d098c30cb4194818501d92b8e571802f0d1d317e292857698bb0f5419a4c5b8f46293a62cc20d0d192c6601f8b1898af0c1c39c877a98ab00ac017859498a70afc1e84c51929a026a627c77f0f0e2912626c17f0bd5312e45e8818989311342844c478056061458a4c45805600bc2cb4c438f0a2642620c1fd187f0ea418e4c29985204da61ec7d7178530ee23184c498731bcc33e4c378c1e2f4261ac71d17a130ce3648c1898631bbc617c2fd0ebd2fb605680a7091612545f64c2d8df22612615c78312e130a61e98bea984f0e54612c7a112c12fbe1f58bef07aa26443eb896497730cf41a78bb8984702f41ca4c218ac2307e0e0865c983b1e1c4c84c1b84020c8260cc0ad014e246404684e909d611bc25d4c178efe26425cdc0ab01522e6a60ac13912a9304e5de84e298231254607c56109893036261825a981718145604c098d7e2c7a603c70b015a02ac3ef86bd0ef9301610c86b30d1d300e380898495d302ac054836915d13006359868a97ff0cdc5568334903b20740434bfd892a168a5fdc49516f12fe6356868a97870d145e1895c97ef0304078813697eb1e144c04bf38e162e925f8c60515652fbe05580a907a60f5421f896497db138c4b44beb81e20cda5f4c1f10cf92f9e377868c97632ec44aa4be584620ce25f1c74b0dc52f861e9839d086d2f7e05480a7067a0d141a7895d12aa16d4073813e97bb1bbc3d54bab89162eaa5eac0c117a92f6e070832e97b30df41964bbb8fa62eea5ebc37901ce0df25eac4530b292f4e100867c97a30f843df4bcf8f0626325e6c6ef0cf52bb657680869797033c1904bc98d9e2aec4ac4bc78ac219525e2c20106392f0e05580a9067a0d2c5748964978305bc32b4bbf846e1a6a5dec48b0b3d2eee5d78984977304f44aa4bb78382195a5dac2010cfd2ece17e82589763180c5594baf815a02ac39986fb0ef12eb617e875897571c6c34c4ba9873a1ec25d3c1b70cb52e963e987aa97471f4c3d44ba181f625525cfc46316552e762b0875e9737)) (q (ReplayFast.packedGroup 6 0x1fee45c87fa909f22e44274833917220ca414c8b91051201e45c88069177230445d48ab918222aa446c8c111192176460885c909b230442648279182209a410c8bd1041216e45e885a90a722f4429482f917a20ba3d2c8c30f4922ee45f87a4904322ec3d2481f918e1e9240bc8c50f49021e41080869027207c0434065902e0192408c81100c91ffe409806480131ffc00447fd8ffa00223fdc7fb0011327e38e8c9e955b00d45564a95806e2a52619c5c518652dfe1a98b7e99430ddc6504ca786ee329a660c34515e9041601a81048603028c18041c38142070a0e2c0a10389035601180d485ff028c17f4205804a0812103c025040d08ee01b823a893f00e424f44a38072128a250c039094111a6013846888cf009c2334563814a158a024c0210091011e01080468acf02942b34565814a1592025c0210095034e01180d2995b0adc6564cbf8fc61eba65dc0ab1975322e1b28c8a95d31f8c5744c5f815a317a5d7c7d3175d15f6056857c8977010425d44b7808212da25cc04109711216017848480a700ec029457f815a15fa2bbc0ad0aed15ee056857a8af302b42bc40eb805603aa076c02b01d903be01580ee862302ac188430f81560c3a18ac0ab0629075e05481d683bb02a40ee404f8076013a028c03b00a1043601e810c821f00f40874247807e091a088c03d022112060178480862702ac1894223805a088a0edc0a903b5091601f8244849300fc1244487805e121a241c02f090512260178488844300b4110421f805a087a10ec02d043931fe0548c7e9893147c6244b5d805e2d7265ec20b042a0a7265dc2b5062532e60e08353083132ce3f38b449957013409e43918a061792090ccab02420fdc51b893112da0fcc1fa809b14621cf41c84cab82420fdc1348a37126225b41f983f5013632ac3c54caf8ad2138a655c79f146228a4646c5030c6e17921c8cc8d0a061bb41c885ea994b1bec3d54c9997d22cda64bc22506693246281873d0dc5322638087b0990b0d0c5664c838c0619ba63dc04d027d31de37085ea8e071c0c371851f0d15312e0d3839497cf1bf437f807897bb2a8c3d54b5785220e4a090c12116892d06625808695b70aec14e4aab8aa2196a43dc6fd103313f437141218242322240ac697066911ae26584cd088a11aa354c2d905ae0cd2090c81506e2267409086a9144e1fa407d8bdc8fbb183c55946a98242205421586a882430484509881506e2267419e840d06fe25ac4978a370fba28ac2b08787144e03ec19b833905aa2064308860d1555206632d85a5036e124455548158fd21f5c51b8121142620645138a2b0ac2183c1db881490331f5c51b83b70d51205632d81b1086e0bc43becb850ebd1dae03288a5102909a63f18b4483b3114c26241c786660472090c1d906e226741b289d110f6092c20684bd067a2b6c51b826901f60cdc49788ed12d60fb41f785a10c1e1874043881f103222cc45e88471006012c08f81210196071a134ca270ed6289c0ec837110f609a4519830d0d9a25b41db839318ee15d463d877d0dbe28c2134cc830496103425e81d9067a0dc44ce836513a221ec56d8a3712da0edc5f38a2d0d8e09a421e8b5718ed09a6178826916812d5e4b688ef03a62d5a5f3cb1d163632bc11c867b088a2f9a641c24b081a12f40ec833d06e226741b289d110f62b6c51b876b0e361c745188a33061a1b34640c6fb0ee92b6e1bf896b11da24bc3da8adb190a03ec19c833705aa1e145178bbf0d32127424d8c81031e2aaa640c121023a012c06188050fef1fdc0044c77993210f25f3c40d12d623b4657867d0cf6080c3ac875705fe143c435846710fb229443e4adb8e361f3c3c387850c06289c51780fb06721a5c2d2487b83b20dc44ce887b01f6325c0ec833d06e60d944e88371133a21ec07d8337067210ac1bf896b11da24bc3ee8a2b15b61e141ca8a2f02821a6424d849d01f616843088a95018602da56ec5590eb92b6e112859b15b628dc3c586bb17cd2b6e206896b125e1ed43ed8785146632ac517487b83b210ac5138787146e1aa451347f985fe01943fc88648dcf22e443d46a98f3e28a4498896d11de28c41c982971922179456e85e6887f0b44167833483b325b447786a90d8e322c4e88c81133a0d0c0ec8309087e0e741da831d00f207c423d868e887f1b9c640899d01f61aa464589d106862b6c36381d9061210fc51a8339044a0c144b688ef08760e541c981b102f6329403c827b08f608343458703053910fe4b68c8283b31aa464589d1190226741a186e70d8e2b6c4b688ef087210fc1ce83b5076606c403c847b18ee329451a879d0b961a2c3478c7f03b21c0c106839b012a0a72640c6a9191627443638adb12da23bc0268ca1146a0d146408305061232cc03c847b0d161a3c38181f1041a0a7418e8cb7873a0e4a659c3b5039e10ea658c39d193b030418f4c818872323c13f46a995b61b9c354899d01f6327451a834f19020c345198caf05e210341bf8759196228dc2d087bd066d32c63c28cb1145d21e64608878990310e421f839d076206c464089d0993b1aa456d896d0d9e320e3ce85cb076e326421d46a9945a2b6c0268c9d05e20c341828a33195e32cc641875f0aa219f40f8827b0d52139465ac4530cf5320e517893112da23bc641871b146231cc33e829903e2) (q (ReplayFast.packedGroup 6 0x37b60608596970f29ac100832101822e1a6f5c5b10b1d36fe0588104970f2e1c6df4ad783e22b5a6f4c5b50b25379e2d885929bcb322453c4de39b6a07126f0c0c10275377e28f85ea86af0d5c5b04ddd814a336a6edccfb1b6e196a6ecc5611baf1c743ab4dd58ac21d72684c39f1a11374e2a185089b7336e42f24dd18df21a2a6e7c82901a9373634889310dd5372e2fd8dc981a2161a59dc4bd0ac2014c2e98b3b0cb5371e2af86549b8b063419b4dc38d5a1c2c3464ced8cae19540c681c30abe33b26e0c561178e05cc32d4dbf86b22f1469d8dbd873a2e126ddcdaf0bd536e60d385ea9b6f070c6dac813108d36ce32d85110cad36c628a86549b5f05f405d80ea9b5b0fac5644dab9a662a426d4c1f306412dbe3808690874f0e9c5b74da786b2351a695ccdb1a5536962e38d869b4714742bb4da1838210626cfc45f099936764ae8011002a004c4634d9b9a521a6a6ccc5550922132a6cbc1970c1a2a426cac7ff113d364e00988be9b23004c48b4d019a020352153c1e5054e0a126c7c0b10b4136364218a910386362e2aa865a965f008c0108b2f023d362626689669b0f11f42c74d8583e62a9a6c1c4770b1d360664e85929aff070c6334d7d8a6e167a6b8cb411ae22a426b3cd671af71e844f14c6b8f521eb463584049af3277c38e89da9aef2d045488d330b0e1614232845d101a031c3fb4d7581620cda6b9cb41152234cc2c380cd018a35c640684590fed35be3d08a609adb34cc5b14d6b96822a4440e87fb101a34cc22c4d6983da0a6a6b3c7a114f227246858a6b1acb33c45e94d638092095a6b0c39f1971357e357892b14e5357623185889ab7027c051825a9ab30b4c16b82549aaf2d04548880d1a6611942c54d5596822074548880d1a66116456287fa88b311642c24833866e1aa441981049aa7118c3404d518e3a28226a7c8ff0e02241a17ac7590eae0bd466d4d4d851e1b926a5c39f1a9306e420c4d47874e3516068831e9a870054008803e8e0b1c143484d41808a133269fc6f10abe1d5a69dc2010d0131ae1e58afd155e149c2f58d3b0b2d10163d684050f5131363d687a9058e31146358c4d0e021c5403c817f030a17ac2cb8d3d8a8a3122626c7ad0f520b1c6228c6b189a061403c8aaf0bd634ee05d8cc8989b0b1c62285930b2e1714293848300f211346264d398bea33a269bcaf314f134d63808a789a6717ec2fc880e874b0d641d24d218bf23482698c6ef173934be37a8065115d34b64bf893f10352f56100867f17aa0c82695c1c30cb934a6117822b1525349e5a088769a4b16d42c74d238be234862ad86549a3f07c43494d1d85fa105a1d2c3a503fa0c7268dc88110ed346617e875c9a2f29d42b08a1e9a2b222c4064d1388d2034c416887e9a23033c687c5ef0b0d343653c8d0b8e021ea2684c2fd06a2105a683c3eb066d3416380868a9a070bf45ce4d019052204267fc519101933f6489899114f233d45084cfb814a028432d497592ea00540088013117105ae234800910fd02d60c680b502d6052267cc7a119ef1e8c52a4cf58f521eb41e58aa2906720cc40e4cf38a4e1ea2678c6ef0f5133be0e18ced8ffe211a675c5f919d311942c24ce793aa18144e94ce599ca0d7c1aa89b099cb26d41ac89cc92830e7c4a04ce38f421e7c4f64ce199c2338c52486191475338e304860f147133865308a470c0a295266fc53f0a9213a266ec29918e5336e2af8559103533662d080fb1351335e07483c50655335607d85a48e1f1c3c03c847f0d21334e17382eb03dd334614c8be70dc9333e5f386e2926f02642a286ed126e0a6a666c5490a8a1142087c1ab021d332e2a484ba9993069c0b14cc793922e0c5394cc58a9a1d2c661c0950c8d1916016802b0659190632280970c8132ee049808f0c8d32b63b187670dc525460d5811080a7029c029494d81f6268215ac2b50dc9252603a8162926307ac4984945865a0cac161821e92830d445e2493d87aa0d1c20b49398a0a114249bc6e305761bb249ac1c106ba1072498c2b7043924ae1ea83471591249e0ff867c803b242c00e492391e624aa48fc8ef124d246e4738922923323ec48f4917921e246a47bc9131231234e4838916919323ac46448c791be231a462c8d71189230e48188c2918323fc46048bf91b622fa45ec8e3117922e647b88b88137234c04d48b391a622ca452c8d1114900ee014803a8063232c0184875803e21d2496c02d1959233616d8cba80a700a4029404f8052013a028c02900a1012604f8048808f027c023404b813e012a024c0330091011e0198046809700cc025409b919a026a00ac0150135004e009809a8023004404d401d92920072495c9350039249e498801c924724ac00e491f9272007248dc94d003924664a8801c922f251400e48c9925a0072463c9230039231648d801c9187250400e48c1927a007245fc91f003922f6493801c917324dc00e48b392320072452c91700390246048801c811f023c00e40418082007201fc03f003900ee01d801c806300c400e487591920072049c093003900f601e801c80cb21d4032400990ea0022436c87510d9202e43a880a905b21d4416483f90ea20fa043c8a5010d21264528848902722cc40947ff91661ffa3fec8b30ff9225e4598896910f22cc4434869916621a2404c8b31011) (ReplayFast.packedGroup 6 0x9d435b83f304912d2e3f38b4a991b0dc445a83b7068a01bc0368029001a002c01680f1066e0ce41e98225072a0e4c13a81a305b604440b2829d191a026a4a8c8b5076e00ac014800b0fd207544a8843b026e16e41fa81109997003c006800b123e17047034951805600a471248b59cde0fc61f88eb90efe243a439c88509410fc6006800b001e3b3c3c388f30c063b24006800b001e3aec4638ecf0c0639e43da8ed10f0a1e1c4618ccb11e6254473d8ec701360b2c20688d1119600bc014800f001a007c038800b0b42167c560810302020ccc24e88c91cba204c0438eb1177e21cc45a83f1070e1cb40f3874d03e607ec2bd88db11fe1b1c2724ec7801a002c0078ebb118e1f5c30188d1119600ac014801f0312072409b85a10b3e0dc408088bf0f5a0e741db831d11c607cc7634e7b8fae00343d683b71cf53b4630188d11196003c006801f00161e143c388c311e60cd419b8239046e040c0808e5d0b3d3b3e73c802b0052003c006800b005a1f5c3e783d307f20fec3bf8787122e1e1447981111d72230c1248335066e08c407d88db11ae0dc413a8425026d3b3624e86989d97040c2d04ec995662312762c787124539e673c87c11d893b1e1f38e5c9d8b0034007800b012e1ea43d683b711c639f47608ec38f4622e2760c63f0bc939f600780710dba142273cce7d1cf13afe1fb8ebd876e0e4a75dc02b005a0f1c1974eb9867a0d1432288de9d6f0ec41c94d4b87b2352a75ac35b16c12c863918b209d671c8c30e87be9d6300ac01481d50b9a04e2757c41b02e2105a756c2f70d521d72755c50f0a221612754cea7083205cc0b785869d4f05e40ba85869d4b36f420b4ea38eba104c32e4ea185ee1aa43ac4e9f8c0a2f1a74ec7e90f5930fe1018c3e9d370a5c3724e99988a247a74bc3e106693a562c183209d270c8433c858a9d231be44834e8b805200b47454e8f835a069c1cb4e8d81e206c409b4e8b861a09fa737ce6f12253a2617e82549d0f0bf4742c23104a93a0e24a8b82927b0bf449e4e818df61b8a73fc79f117139f63a189069cf724dc4834e7981361d044834e77958a080c0fd8e7581a239ce2328e7188ba2a9a737c7a111c539b62a285ea9cd706840ed4e698b5e164a733c36f1ccb039c1954e61873a0cba72ec49b093a2a4a727c3cd079e01e269bc7931a6e114c72e89af06ee393c686cd0d14d5397669b879308a639744c889131cc633e473089fa9cc73134730c7ad1cbf1ea41df83c10a4e01e272ecb6d146d396e22584ba9cb315d433a4e538c1a3352727cbb5139134de3ca8793067a393c4e48e531cb61bbc72c8d3717a629aa72dc9c91ca61eac72cc39d0639393e3c98797067a0ddc7274e5383e208047294e4f935e393c72bcb0d063d395615d83989ca71a3c5354e5194220f544fd4e4f8182033c2ca8a369c9b284449589c89c97066c3374e49872a0e641728ada9c8f08643464e459c4619ea721c3371c660f7c5a04e418342075a71fc1df0f4627ba71ec1df13dd38ee4bc801300222462552c1fb154938e601c880f1c6938de1b38b36821b068c0864e358a6a065c5484e33866e0b5419c4e31891a168a717c0c3063d38b6363804d09cd38ae34286870a5138a623c8dea9c4f004c00a803c9c4b075409f4bc586b22f12711c4530b1d2fe623f8bf89b13029404f8d889c431c2c3d44e1f8df629da70ec7e50f59386e06487fa8a37157428d4e1986a62d8270bc2c707a1208e41186209093081c0e2884910a1385644885629c2703042c44e11814a028c3ae4e0f815202b43394b018e2a2c02706cd5b040225ea705c45f09893826016802f0d21381e015802f0b3223ba702c0a9015a19d2701c039006a168a700c6250ce137fe2b18065113137f623286f11a7537ee2df8d869bf322dc3954df7844e35ea6fac35d0382106a6d3c6f30eb1359e115869a9abf163c695c44d0a3e120a676c5e7170f36bc2cb4b3b8d622c7a113c7a11392359c11387e314222cec4e487e314220d441cf831d03e229e43808d5f0d192cee4a08a6a870b1bc437982f5900e2042113c7a11392263c4a7891114c2359c53f8359170e28dc1d28da705ea29ac1008bc512820c841c28a11019e0324573867d0cfe1f9c28b845d0b0629f440887ff100e1fec423804903ce096c11387551a560d5e32a81910cb90bd63d08a7f170e359c59d87a1170e0d5c5308a7f146e359c17a87f0972f157c28b875685eb272453e86030cee369c1d28991131e253c488891319f229e43808c89073a2bf428684fd0ed61bac37185e9115a0a0438d81410dee0e240cb82f486af1e8453f8d6706ae2cee3f38a1116ce07c4385837f1bca318c53c86910d1a1d8c35f8a8f09010d5e53089c914fe28dc1ab8da7074a0d644c8891306fe1fc453e8b3b172e17bc6f28a550f4e0f2457e8a7909fa1bac37185e50bd60b9c0d3863700260a6a5cbc40d131e244467686570caa157c3ff88470386063c19b4b3b8fe229f453089c914fe28dc1ab89af06b226444898a470b4203c453c870119120e7457e842b063a2cec0f88a2508f61a421abc357073a37925c3c7a1139229fc1ac8d67170e1f9c508839f16ce0f545cb4df3891a167a6f7c1bf02ee195a5c3c7a114fe27241ac8d670fe22e1c3d08def139137c623e8dea9bdf0d644c889131bca0e7457e831f08fe)))) (q (q (ReplayFast.packedGroup 6 0x23ac12584a3000603245628589064217e42318811109e081a251c8d11196007c0828831106a34cc4078809110e156c690845f08b2011c3fb84c7046e14d42514ccb8a6a1a62483c59b00e223ec5b088d704c6239c19f88d1005600a400f833701e204e42da88ef063a0c7c20c8417033a0aa405881b91a6620c4082419d80e223ec13188e7067e10640dc84170b362d8446b8317005600a40788139026e16f42dd85b506f223ac477824b158a0414418831d066a213415481e31596081a038c00b001e00340388923033a244c48386251cfd2b0e5868418920f098c473819d12260f845b088d70016003c0068071124616e419f89070fca007419b80f1001e003400585ad0f12122c58e88c2920f098c473819d12260f845b088d70016003c0068071124616e419f802b00521e24461833711a603c409c85ad0362122c20c839d0f561bec58e801c908b0bb4204419d8016003c0068ec500e301c40ce8e6e8cd30a5c561419d80e2098c47383e1001e00340058b6111ae166c2e7819d06ee22fc19f8335091b08c43c0890280e3332c477864b16c2235c13188e7067e01c42e688eb120e244c3318d450cd20f7421f841b038a210c42288070919351619f83df1a63040c19b466984c6239c19f8ccb11de2d8446b80710b9a198c475831711a2232c01580291a62201454884910b3e168c29780f102021314265845f08aa011c1258379026e19a46a28b0d0639351646888cb003e07f46c24d3184c6239c19f8ccb11de2d8446b80710b9a241c489866311d62344465801f091a200c4038b410922167c2d1852f0202131422f845510221fdc1d481f70639198e1d58d44891b12341ce8e70891b0c7c18e80c911a2232c00f848d0fee07cc0fb80470cc51236468801f08aa12342c284c5099214446988046991b232c00f833303c63232483cb6111ae01c42e688eb199623bc325826311ce0cfc46888cb07c20cdc7548103120e367c5868419082e071421f8db49b3f18745b4c4910b3d241e18b826311ce0cfc1f08ccb11de003c006800b066e03c40158b6111ae00a40388669026e0de412581030b9a23ac32587e5003a3acc48382f71d4a3a82483cea911a2232c00f8a911682200c4208047038a10641d48663901e3aac6cf41cb836204e2038c31704c62d8446b859b033a0de41258ccb11de166c5b088d704c6239c19f88d1119600ac014801f001601c409c80f10222389471983390b42168c0c4839d0a6a0c7c18e881d0192078c42b8e5d047501c613188e7001e003400581b1013601c445e409b867e0f545b4407196c2235c0e581b104c6239c19f806f00da00340058071073a10641e983e112261f5448381650736198c3e782e701361d0414e4663805e00a4007800d0016180c331859f0916138c3c288eb092a230a483c7d50c521ea42f2866d0f9e150473e407196c2235c0e581b1199623bc13188e7067e01b40058e7908320cdc754841b0752040c21f8e7100e20e541c981650f5a19942f287b10dc2241a038c9131cf2098c46888cb00da003c006801f00e2002c204809905ca0e640b287ad0fca19942f287b1003a14243778eb319122a4447f8b81101d39e613188e707c2244c738c7d50f5938962cd826311ce0cfc007800d001603c408881a3066e06a41ea8d4f872a22f2665cb6111ae170c62a419d805600a4005813b027e06740884c8d9c621fda5b0c00b001e003413188e7067e323447d8ccb16c20eac1d4839d11a2232c015801f0f5a1ec43ea891307c20cdc19a80fb01e6248c73488ef019e0c840f18d4f0b1214547384b6191a2232c015800f001a007c0058b61123e315473485bf11e623ac07d8e2f063a0cdc71983390b4638c455981e30fee38d2665cc4516c623ba646c00f001a002c646831704c6044c1bd88e7067e00a401681c119960cd420d822505e209d445f82510246033c74c4ccb80160034007826311ce0f844898c4511de38947624c8d801e00340058c8d199623ec007800d0016389474c4e6f8efe244a712c0fb04c6239c704c1c1067e033c08e4e07875238e2665c26311ce0cfc66580cf063e0e743f087ac99e3118c45accf10cf5098e45a83b704c6243c3f187ac991b1e0c4914263916a00ac016826311be0ec41974263916a098c6464d3183fa203a646c00f001a002c45f8c8d11fe353c7044c8d86fe0edc100834517a60c8418e8175081a234400f86ef05660eb4438876b0de2242c3f387aa96530fbc07b83368aff3a44017802d0d821a4a131c8b5001e00340058263118a002c006800f06fe103474c8345019e2d8419082af0afd254632e81230ac2012a2bfc0cf11a2007c5b1858902f214542a7c3ad07e31ffc4374263801e003400583711c0e00741f8891312a223ec45a83b7068a1e34468806f00da00ac014801f005a323409b813b036207242a782f1084a0c1421a839507260a7404d8af302ca14ac281826304f615fc46186d10e3a2c6c34c85bb11e6183c24d86a7955a16822bfc6bb0e7a23ac69886e284c70bc40178029001e0034005826304921cf437186ef0ebe15442b088c9095a13922a7c00f001a002c703801d11f622d41db806f00da00a4038802d04ea09fc112833507a60e541c9816505c60a7404d82490a061aec39e86a711d615fc594854e9c0f22d41db8029001a00b41868e8b1696) (q (ReplayFast.packedGroup 6 0x128e462848d81f60cea037c00f001a002c03781cb84c6239c1ea88bd00da237c015802d033b0ef4197406f80de053603688df067a1912038c5190b0901be19a807100de243a038c78d066e0cd411280f100da237c13188e7005600a4007800d001600b4196832f073a106420b81b105e204e4462837d01f6070413c892311f60ef4471800f001a002c761802f005a189470085ad0cde1e243f287a709aa1a44368406f80da237c015800f001a002c016832d06da123445f406d80da098c473814d12260f84588406d833a01bc13188e7029a244c1f0807116c2235c19f806d005600a419b80f1026e06c448381da833b0674479807111f60534489860f04c6239c1f0833f062e2fac3cb83790f7e0cd438d859f0396122c34b84a3120609c43554beb829a244c13188e707c20cfc64b406f84c6239c0a6891307c20cfc64b8c45033e2d8446b8029005606a409b809504c6239c038819d11e6053448983e111f6183c19f806f17d60c3c13887bf066a167c38d869709161aac4814beb988a067c5b088d7005200ac0d4813917d604da622c26300e206740a68b6111ae01b401580290016076c0888409027204dc16f82e917d7128c3cb81cb833a01c40e544a3833a23cc03888fb029a244c307826311ce0f845b088d7067e0c5c014800f001a002c01685d106f209e435d88c30f7e0cd434b859e839731142e9414d8efe2fac005800f001a053462a891e829b128c13188e700e223ec0ce88f3067e2fac58881cb11a2232c00f86631b6a0ce42d085a3029a365c6d58e2501921614646845f1c0e0c726dac19d11e6002c007800d094622f413188e700e223ec19f8beb16220f4c0e58d4516c2235c46888cb00da00ac014801f01e20ccc09c8e6f0362076c0cd8c670cae0e54548839d1b6a34ca588c07116c2235c13188e7067e01b40158029066e03c4588813883972d8446b826311ce0cfc015802907ba10fc719841b01e2072a5f5c19d11e601c447d826311ce0cfc5b088d7062e31144778beb04960de473d8e8b07ba08b419a4e8b84c6239c19f819d11e601c447d8c410cc6351446888cb003e2a446aa8d33101e08a475583391cde195273dc02b005218346338e8d0b412fae13188e7067e39ec1ee833504722faa73dc8db04c6239c19f819d11e601c447d8c4511de198c6a28e7b066e0cd40808e7f1d1608dc5f54e9187fa0e4a745c8d11196007c6aa860d0b3e39745bec49716fa08ea73fc3a9063a39f615484169cf706740388c450ba612f413188e7067e23cc007800d001623bc6a284a311a2232c017801f005a053408083331cde167c3c288c31cba1274548885d1cf207ec47f86c70d1d39e618e81e707520a1a737c59d0d3a2faa0a6c26311ce0cfc0ce88f300e223ec3318d4511a2232c00f83390b42168c3028d970c1a20e440e814d110a353c7128585088a2a542504e2591a2007c3278d33075236d65bb831c9b57234400f831f1b6a161a6a7c0c9016d2fae3c28902962306c40ed819f120f066c5f548098756131e0df841889470674479807111f62d8446b826311ce0cfc46888cb001e003400583d5073e128c48f84c70b8e23ac20c81bf03720c7418f8335066e105c058824d087e0354412882b168220240238d988947128c263c263062e01bc036837f07a2239c1cf83d5033a23cc5b088d7067e00ac01484190362389409c44a38efe098c473833f073e0c740ce88f307aa0cd40f182251a8a198c03888fb0b0223444658029001e003400f800b005a174c20b82f1055210fc1268d5511b6183413c859f0d761274461419d84c6239c0ce88e307aa0e7c04d81b1120d0676007800d00162d8446b826311ce01c447d84c7110e23bc251819b02be22e42f78dab16c2235c58885bd04c601c4263810b110e23bc473833f11f62b1418b802b005204dc1bc824b0cc616ec47581890b360cdc0ce83348947131c007800d0016353c0d683ff12261e7c2f388b8833b06741d484a29a9f098c4738395073a353c6d5c3e10f0e244a6a7c26316c2235c03884c7110e23bc473833f11f60c7c064831d0312166c468801f17d60cdc20b81b1020a0aa40ce8d3310612fae13188e7067e003c006800b0832026c1ce8d4e96232d8446b84c70216098c014802b0272066c0cf81b111ce0cfc007800d00161e1c48983e10f4222f45888394898f2d8446b800f001a002c2638887123d131e3c18beb04c6239c3c3891307c201c447d806d03b6166c5b088d7067e0c5c0158029001e00340058917158a161c0688337066a067407883a9027204dc26385bb06f21054475824b0cae18542514beb8f0e244c13188e707c201c403681db16c2235c19f802b005236ac5f581389b57098c473878712260f8403888fb00da076c5b088d7067e0c5c46888cb005600a400f85bd0b7623ac19b80f1026e0de473787bf0c2a193c309841908360ea421f8daa9cdf098c47383e1067e0cd4112807111f6166c014802d0f6e39e473781b90832106c32d839d05e215843d687b104f21d9c4854e798e4e1e244814e6f84c6239c19f86a907c201c447d8b6111a2232c00f88331522032469983a9063d36d61d48d328b5716ac2714d8585ea011a443c5b518a9131e3c6859b00e223ec5b088d704c6239c19f831711a200ac014801f066e0cd420d80f1037204e409b85bb06f2) (ReplayFast.packedGroup 6 0x2c025eec00b17b910160058404991b002c6a14c6b801631aa387c00b0e1d31ce0058cf498c3002c6684c5580163372048c00b012131160058cba97d7002c667408f8016023a01ec00b0079024e0058092807f002c01f4041801601025f3c00b18e52f660058be696c3002c6304b1580162c525a9c00b16a52bf60058afc8e27002c3894ad980162b62572c00b15c92ad60058ab480f3002c03c4ab980162ae2551c00b15452afe0058abe90bb351448a809d119e1aec366898113122bc45b0849b17fe0f741ea8a9110ba22ec2f780290b0a2b141998aa71cf239725b0caf11a8a245404e88cf0d32168c34e8721066608dc73f8d76962302744678abd819e07040a681231ada20140254aab83ee203a553ce770b0d2a9629384829233120c2cb49138182098a487c5c701d5242e2e38138920f147c2834903857e0c4a47fc3611b4123ee0bf816291df0adc14d48d7878e235c3d848e7868a0c7246bc8d311a32344005870111de245c4598aa3079e1c2437787ad11ce246c47f800b0e02230437d801d11662a8c1e781690e121bbc01888a510ea1eb447387d51236246446b87570eb234fc2ac82f705f6203447d8e4291ff0cf41b0832b01c62312468c00b11ee1bbc380870911662a8c1e787ad11ce023c04884090f42234445e48e78fae239a46bc00b11de245c37d801d0e0223044598aa30dde235c1a583cf0f5a05a401888a510ea1f5448c8785118619f438f81f1065e030407180e9118a247c0e08b770e42047407b8d5691af103446b48fb801605a401e803b006221d43ab8759175a158417d88bf1192377407b8103118a248c1b580e30b7604ea477c00b11662a8c1e78abd11dd23ce3d188bc91df002c4598aa3079e1bec38487010dde023c04888f711ce102448d83e111de0cac0be8b0b11bd23be1e7801d06de0db446288bf05fa1eb43f08df51231239e47b88df079e239c1b2821f065e05f43d684231615239e64c88c08947002c25148d791ee235c46fc7a11179236e30f83e50f7d235e00588f7011e024445988d315461024468cb0b0f3e056445c48cb8c1e1952443c7d50f511e5e232845d1549191639886aa8aff168c29a85a08acf08bc6ac869a89471fa467a42f983fe07d455342f383f60c82131c0fb0239072e39f8e9a837714c42b1414d8752080c19140f98c0a167a037caab09c501b607c861b0b4100be17c81ff04a900b62a884e48057070408e40298c0a168200fc7d70f5d003616a800c801f078c18e400d859e105a005c6451216007c47f800b0afe236a005c00f0016003401488c3039605345644029803e23fc322890b005e00b4356868e803f003c006800b0c8a242c0e5814d00da237c13188e7005200b4481841708320bc40dd88c9121e23cc00f86cd0ace09fc112836b0945007e13188e7029a072c007800d001601bc48184190376232448788f3120e105c3cb82ad11a2232c00f88bf00560bcc47788871226235c2e688fb03722c4440e88110c1a144c28c86549623003c006800b029a098c47381cb120610643cb8417055a06ec4648907121e23cc45f82f3005623bc443891300da232c00f88071052012406985890cf2117412b82290ff5244e0e5814d04c6239c46888cb003e03ec0da8ab30676168c29a8229168233fc6b8490f80de098c473800f001a002c2dd85b7118a070447d49078396003c006800b00de053419b80f30202235c2dd8922910f05340e582631d52239a3cbc00f001600340dd88c9029a098c47381cb1206105c17886451216221c1128567117e093433e402b8f2e01bc03688df04c600ac01685c717b1159e014802d0d9a09e20ddc567120e2e540dd486790ae219a483c9030ace053413188e70396105c154867c8377053413188e70396240c20b8567110e0b3c20c864511a2007c4838173101e21940dd830111de09346a94567829a072c19a88d1121e146400f814d04c6239c0e58903082e0ab420c8173101e224c4328645059e06ec18088ef04a2118c26684c90ca614b42b3490f829a098c47381cb001e00340058903082e0ab420c806d11be00ac0168887120e118428984cd04a2236c196836b118a046419b4907801e00340058903110e098c473814d0396106420b8acb0376247a443c14d03960cd20ddc8d1003e06ec4078865005600b403688df065a19143cb806f04c6239c167830104960df42e18887037223ea0ddc06f04c6239c0df81bb11f6170c46b4887805600b403688df065a19143cb826311a2232c00f880d101e2d0442188650602092c128837d0226221c0e28d9911e5240e03688df005600b473048eb8cba14bc2b246458c8a23ec007800d0016098c47381cb00de053403688df005e00ac016832d065e0e7419b841708320bf446d836b118a03ec08c89230b5e16dc47788eb120e240c60288ff08c62d7c3aa84cc920f01bc0a6800f001a002c13188e70c8a23ec03688df03960cdc015802d065a0cbc1ce841705fa236c1b588c501f6248c2d788ef083204542db88eb01e606ec17d8335046e2344465801f0b0e162428a8455154d191613188e70396053403688df005600a40168645073a105c20c82f105fa06c40e088db11ae0dac09b827501e2089419d41cb801e003400581ca91c71d5420e479780de01b446f802b005a1e5c196464580da237c015802d065d))) (q (ReplayFast.packedGroup 6 0x187c3f489650c96223c3d8839d0f4225841de8d9d06aa227408983e11dd1227627987e1131a023404580890faa264444787b10f4225841de8d9d073a3ad44aa488f89e61f844c687e912ca02a405687d50fca3b84301866f132221244be86ef111e17344aa83611dd5223e5af89688bfb14142f244f39c0a1ea4777898d09e60d3c4aa85cd0b8625a4776896c89e72ec44c880ad015219cc0458089011a2fb476f8bb10f5a2644279851b9b522572279c97d015a02a43398bb1011a02242cd86490f5a0e742ee89910f521bbc3018e050c96304c4b685c30b7e25544b4867d1c5e37cc3778915119e26140fd82030df61fec4c4888f1b3e13cc18f889d12da027446780c10196165c40885fd08a6146a609c0ad015219cc3018e050b421eb41ce87a90dde2d7c48a809d119e25a42e6895501ea033c5b1858906460bcc22e879704021fdc0b988051807012c0914bb18f0a2ec25f6cc030f512ec64c08bed015a02a433986031c0a2ec42e68c1297632fb405680a9176219ca777ce050b8225b42e589690f523bb63778c0316be25f2768c0a9015a19bc03585bf1da22462424c0a9015a3b84301866f0fd22594424896d0b8616bc4aa836112e22644775c3e11599212677087e9131226144b289910c9632241ce834b07c2105c20c82fb05fa06441a5839d0cee022c044808d0f4225841de8e971b3a003c75a831d0cc62122774c915013a105c20c8ea905ee378a770c7e912ca26441f08ee09dcf033c4aa4ee193223b844be808b011202343df89850f421e7c38d870112c225d43728c89071e179c32f8625174225c2770c7e912ca2624770834b07c23b0c3df871d0e460cdc74b89811dce255407d878912e13b9e48a809d119e16e42e685c312e225a44b68103020237cc5738a9103c61fda772c1e111653b8e1de8b849dc302b4054808b011202343378ba11dbf25c43128ec69dbb238c32d4edb856234ba76cc7e716453b5e15684169dab1bbc3a88ed38f620e7420b4ec98df62e2a75dc1610731224e44985649c1f180c3028ec89b530ef46124d9b82c217aa609cac112d12fb64b8862f1c1d2ee608885a1005202f430185e712e92e865f6898117722e8435689890d6625646cd80f1182625a448a80a9014e027446780fb020604044aa813d027203046d48ebb1be6367c7618a929b530d346d44ec387da1c943df4da98116022404682291d2e25941b38da91b392e866cd8c13174225a25dccc1312d2366c5dc8ba192fa2e844b6897d01160224046806b0f3e1e844ba8961130a163c22984830cf6113437785eb0dd60e3c3d84ba181e202a4053846317413056229868a9773300c6cd80f11772022c044808d0d161a3422981f11d86367460a896d0b263b3e0608ba90645305605480a70b1203040678c149d871a34345845301e202a405382131d8625b45d0c589018204e45d04ec388ee22cc0708592977302a40538bb89b373aec2d04c139d7616845f68d9b1d8603c44c086bb12b23aec4be80ad0152029c07d895502723b3c2298c129d9f03040458089011a16244b680e7176a3672761cebb015a029c5de84e89c4704f409f80b90221366e5f68981015a029c35884e9091602b4054859f0c06183c337897897db245405680a7013a233c75d8e23158225a4761896d0b42167c245849b093a2fb427484530d8e1afc2c489591312363c38e87bf0326366a761c6950b36306435f847d13122fb458e4ebb8c1e25e40548603015a19ba711cec312f2183c4be8ec312f2166c3da808d0112191c34a809d0116233c71189551d9e164c0738d9d0b42167c24d8495093a2fb44b48453183219fc1008959155a3aea761cec31c09388e4be87b50b36022404689790c8e3b3c2c98e230226022c044808d0cf61bbc3cf89751da301a403587b10bce2a041de8dae9d9f022c044808d12da167c5f6845316ba16142f78ec98bca25d2763c79f12e93b162748e5b09d53b0e3f48965015a02a43f2866f1312180c61a4ebb8d3a12544b48b1b0d9a262275cc30d0ee93ac61e58aa29d4b0ef41c94d638672040407d833503261a6c24a86a91cba2d040fa88031ac53a6614c86ea9cf70cb419481851cf53a3619483bb87720eec03c4e8b865a0ca4346868f030a149c73dc2c700f139e640088b695630a5c5584e77852e0e4c17686e49cdf0db41b7804e9cdb0ed40ac81869cc716cc2c74e618f5a1ea41e08b149cbf2a8c1e787ac9c9f165c344832e9c4f15d42df866c9c4b009c01286809c0f038407481649b6b39b42f34dab92aa004c00a80111189368619f83349b2f157c2fc88ca9ab306fc2fd86569aa706140754d439362276c4e6892b139533fe5648a3e99eb0d840e08ba90831337617d881a9227114c2cb81c112253346222859e897f114c2c08ded088a070448a88cf023a048c2ce80f5097e2edc28a846710ee21fc3f9880b03ea012a5d7c4530b2e03040918deb097e25a25bdc6ef0ea22c463d8839d0839217619e824b097a2c444aa85bb10ba25c2547c677062e02ac0538a8f0f0a260434e822504f21a640f8892d0e3619f437786e513092a3e5fa80a7015a122c27284530cee0cf4055806b0cf619fc37781f1130a09e45d7822513121a6c38d8751151e121c3d885c7073a2dec4aa400b8016398a667c00b1cbd32ee0058e4e9933002c7134b018016) (q (ReplayFast.packedGroup 6 0x175c440859b093d24664b684f30f1a05c44c88113015a029c48c8c2912ba310c5ea8171132213cc4bc86ef0f521ec43eb83bd12ca25841ea8cf4988713cc4bc82270f1a19dc3a680ab014e022c03489690da22d7c573856108c6261437781f11a821b943d88959077a35a413c4c2992da033c6148d5d12d130a627989190f1a05c44c88113015a029c6148bd58cf6114c5ea4c2989e61e340b889910cee044c05680a70dde26143718b5d17ab138c3c385d69233089c5ea8918980713cc4bc80cf05e6245404e88cf17a619f41018d6d1ae620140db8c0297ab05c460e4919891613cc4bc808b011202344b884bb0b3e113c70748b39dde13aa43ec1e30cf91cbe48a809d06eb39e43974227988605c6046808b011221f46ce84f30f6a05c4113896112b222cc4b28c9517a508a61db87b082e31e844b0824b011a022c044887d1b3a0dd44c6822912aa0d6c45989650cee02ac05483b712322f5421e87e7131205c406080cf12da2e144a84c2784060aac18e4951996a165a0b8c08d0116022443e8d9d06ea2634114895506b62ca427989791166245404e88cf06420c7c1018b8517c2309c3ac875f0d52336c40e817102f2201c4a84c27922a027421f8c6e97c31564391875697ab22cc4b284230f592466046808b011236741db80ab0152029c034806b086e0f4c566833512e2089413a81f104420c845e5801b018225b42c985b1123108a64598965045225641b88bd484530234045808910fa36741ba898d0f4222cc1a2822912da0274467820117a60c74190867f056603445efc5170a9d2f561ba898d011a022c044887d1b3a0d144598965015602a40538bd503e208044ac8275044a0cd419c83d301e210dc658813684530234045808910fa36741ba898d068a08a4046808b011221f46ce8375131a22cc4b280ab0152029c5ea81f10402256413a8225066a0ce41e980f1086e04dc1ce8d7c97ab02ac05480a711ce0c841ce80c1185210da114c4f312f22f542da89710c1e0dd44c685c712d237cc2c08113011a022c044887d1b3a22cc4b28915013a233c1b889590402239c19081751b1e035441288270fe608a419a83ed07de36325eac08d0116022443e8d9d06ea26344598965174225c45ef8be106e22f544ac4be1815602a4053813d027e03c46be8be1066d21f64598965078e1ec443e88b312ca0f1c7788ec700ce3bcc19780ed0176309a779c6ef17d13bc64598965078e3bc43778b2308462fa41944ef19166259476cc3c70f613b1e4598965078e0d9c66ac32903e230ce5c2867c90fb22cc4b283c710fa30661b38e6490fb25544598965078e2e1476c8989183213cc4bc88b30b0221f4619898090fb1c7433e8b1d0d361d643ab8d3f088a0b3c154824d05fe1584233887d10d530ce27989790f121f744b84c19916625941e38ae9970a19ea1bac78115d225a41ba896d09e625e44c0878312e2183c24a8c190b9233544aa4c1995d219dc1ba896d0f0613cc3da808d0112191c045806b0b1e120c22685e51d8d2f2600c80ea95d30dd44b6878113022ba44c4871d0f0626042e28bc918312ba63c18c3286eb22cc4b2808b011202345748d9d1de20cf41b9837512b225541008bca9de322cc4b287e3015602a42208c25876e3092777c4e90896121a776c5190a2619726dec2ab0601362e3098d8a966b13cc6fb4b0d8de62032459cb3513021e0427988b312b20d1c1f0840d0f6a26346de89890fe20bf458684169b7b22cc4ac808b011202347768d9d04022f4c6de88e69ddb1e844b089851dd70ef4774c6fb0f612cd64598959068e2ade1f08ac8916702b40558b3513122adc38d88b3131a1b2c3ef877a9dcb02ac053827f03d209f2770c27f04fa07a411048b3966a262455b871b06962614044808b011a1e7c4ba83e10f6a103420486fb0dc61b942828ee10f420cdc4b080f105322c2c4598d9d017e32c41ca4ee18112019c77080170532058a770c08b00d222cc0b0829a9dbf113c25c4ab7966a262476f898d06960f8404587b501121034204808d0f7e1e843cf8603130a25844ba86fb0bca179c282816111660a6475286e507263674398839d156e260276fcb3513122614768c7df1c0b1bec3d44b3584960f842798979166a38144c6878312e2183c3df4e058e9a0f842798979081a1ed43c6834b0fe21efc3d487ad0dde0e743ab865108312cd627989790f6a245404e808b0112023439187250e3a26144c087810f122634323834b0f3e1e8459a897512c220742f285e71d2e215c28281611dca08ea59ac3e10c2a06e459a4ded8e4a1d726bec0c1063e039c4ae4cdd9bda0c7a616c0a9014e019c609c13f027a02e40774bed85ee33725d8cc2d12f9229e1a48eea8c4720044538622913b14e46be484984260cba28dc52f0a721d5a279c0ad015213cc3f087e50faa263477089910c0619bc42489710b7216bc4aa896d113a25f428d8a819912261244ec4f30fca1f844c687d5132202a40568ee10c0619bc42489710b7225542db89690b5e25b444787b10a370e7475a851a911f1bbc5af4849815202b427987e1131a1f543f28ee10c0619bc4c887e901160224034808d00d618644ba8849130a223c4b685c30bce16fc2f2850509063b442cb86e11b5e2a042048ea4911f13cc3f0898d0faa1f947708089011602344c889890c3a) (ReplayFast.packedGroup 6 0x255405480a701160224046809d1b3a080419b8bf7064102760b8899100ce1f5c4b2898d06961f4c4c4806b12b20bf420b839d083613cc4bc802f044e255419587b10182039c377896d185e194c2c3406b82e2264403387d712ca26341a5872f044a0cd40358961005e02744ae83bd070a0ca204ec1711322019c3eb896507be0f743978225131a0d2c01787d31312089c4aa84f312f2245405480a7013a233c19c80f1026e03040a6831f073a0eac2078cdb0ef91cbe0358961005e263433b80ab014e022c044808d04ea07c439783d3070a36744968cb711cd0e160f883848e5f029c055802f04ea07c4035896102e2264403387d712ca26341a5822712aa02a419b80f1026e0304190895d070b0ef4619406b82e2264403387d712ca26341a5802f044e255405580a9014e2fbc19a8337044a03c413a813703e22d9c4ae8327186500be4c681711322019c3eb89650fa62624113895509e625e405580a9014e022c044808d067a00bc4b083d5066a0cdc11280f100d625641b58d9d16ce0e7c04d81f103f60c7c00681bf04f2030405881390e5e21741c289688e5f019c0b889910fa6089c4aa867712da03542e388250da2214c34a823a80d70cf44b284f312f2245404e88cf127a0bf4116839d07420e8c5b887b119b630c2017c37f067a05c44c880670fae25943e98989044e25542798979122a0274035895d06d60ef44ac87b105fa1bbc3af8759173a14c42af8b71005e1cbc5a082311006012412c402f82e2264403387d712ca1f4c4c482fd013a233c1ee822d082e3abc01783af87e20eba035c37f067a05c44c880670fae259433b831706f2092c4a8896d0cc62a3c1c2896900d61aec4c088b318062f5258bcb1709c522ce0b8899100ce1f5c4b286630fa626241138955122a02a4053809d119e1bc43798bd51022203406080c9027203c419c8e43046e1c7c3fd80ad89321a62035c0ad014e01ac459438589e625e4033817113221f4c4c48227013a233c2318561099a2d7c1c28046951f05c44c880670fae259419e866309e625e418b837904961f4c4c48227013a233c5ea8c030de21bcc4078805008e21745cf896890bb05c44c880670fae2594279897910ba2a3a4a8c1711322019c3eb831706f2092c19e898d12ca1f4c4c4822712aa13cc4bc8915013a2eec1ce88e71afa164c2da85c712e225a46a285611d5a254433c84c5099a1244638804697771ec43778bbb12a3089c4aa813312a12eee3d886ef1c892ee60738596975f0a643724b7b81ce0cba033c98d16f625a4046808b01122ebc6ce80671aca2562033cbaf044e25545dc83711776019c4b684bf8b8e164a033c171011a022c0448d9d068a13cc4bc84bf1312259448a809d00d2019c4678663187a1ecc1ce83d111ce0c7c1bf82030192300c3cb86f1101a16142f78820987b198c3778c03063e0e7c5ea4c03922a027446780c9180616143cb867c9807160c33d4bd58cc613cc4bc8171013a233c0a685870bf217bc5e1c76b102d2eee046808b011236741a280c11cad2ee6046808b01122ebc6ce834517720304046808b0112395c6ce4bb9811a022c04484f312f2089c4aa80a9014e308c09f80f10b762ee44b84baf897e26240b889910fea1eb44b2839d077a258449e89591786089c4aa836b12c202ac0538baf064e09d41128c5c975f02a4113895506d6308c0788b8c97130dac2e380e718f52dee2798979097e26240b889910ac21ea43778b7b12b22f4c4ae87f5185e25925bdc98d0f5a0e743d486ef044e25540458089011a33c44b68b7b1b3a0d1433d84531afa165a5bdccf112da1ea4377822712aa0dac5f48b8892332d0424e8e529227106420e82d10601089e1138989097f05c45dd8990819b03342c34227844e2634127c171182d089e0b88991044e0d8461e8964844f13cc4bc8227130205c44c88919175e1fd44b281c1049e1a6425f86ef0f620e741de841907aa258225fc67d097e19ea3fac7d71645093e48c84f312f2089c4c0878d0cee1d3405580a703822dec33e867b03e2114c25f869d044a165c2c78913018225c409185b1049e1b443fa44bf89e612fc4bc4baf89e625e40b88991011602240468d9d17aa2ebc37787a90fae25940e08b7a975f023404580891b3a24642798979044e26043a68bd30cfa19ec4ac81f108a6300c34e8c4312ca12fe0e084bf175e25c2621c17113221f5c3d68c29873a3372601c453011a022c0448d9d044e13cc4bc878d02e2264433b80ab014e089413c86d10b2e37ac0608971122625943eb8e5697ab24642c084f312f2089c4c08915013a233c34d86991a7e2f545e9867d0cf61d5c3ac887d040611142b08559059e119c43b887f0fe62d04436806501fa2dfc17f4bd589e625e411389811a7e1a6434d81711322027446786ef0de61ec43d4839d0fae25940e08edd001a32e471c833316fd24660458089011a25b448c871b17aa367460186ef1851300e113898109e625e434d8b5f0eae1d642ac82cf180530a65d48eb497ab13cc4bc82271302246438d8d3f0d321a6c4b6817113220274467831717aa1bbc37987a90f621f5c1ce896503823b740068cf5083a38e43aa85fb0cb92f56113898109e625e434c848b0d3625b43c68113015a029c33e8b5f0cf61d5c3ac887d12d2114c22e85590552093410284e31096))))) (q (q (q (ReplayFast.packedGroup 6 0xbc7584e0f805e39ba6dbc02f1cf536a60178e8c9b4f00bc72f4da3805e39826c9c02f1d15128e01784a2801700bc0054ccf805e333a65dc02f19752c060178b0097bb00bc5ee4405805e1012626c02f189931ae0178c6a8e1f00bc3874c73805e31ca630c02f18c131560178c5497d700bc5f54013805e004a008c02f00210056017801497cf00bc5f34bd9805e2f62623c02f188d2c560178b1496a700bc5a94afd805e2bf2389c02f0e252b660178ad895cb00bc572404f805e013a028c02f00a101e60178078957300bc55c4aa3805e2a8a55fc02f157d364618e83210cfe05d428b88109b1b080c33e82b306391ba637d86e89afb0b0c1104d6d858a0cba6b4c02f002a3642628c02f0c7a18fc6284d65805e0864723868f0a4e39ea6a0ca7d07c228321ddc02f077534de0718367065534b641388429a5300bc55186e499eb00bc03c84f90bc933c601780151b25312e0d68c4a99b7164c2cb85bf090532c60178011002a234264cc6eb0dc60b9c14d4c9585f6369a646c02f0026004400a88bc98e32bc4621c3d518830d2c5ff4c3d805e397c3d44c31805e1f8c6394c2d8a86113c28345018036140414e4c2b805e13f403c81530bcd050e40787f7018e050c05b4b1983462c62612c1ad182d30760ac8398982f06942f34c15809a09d2607c5590ead301e11882370409300e4068ea116812fe602685d697ef06b43394bf58a76368a5f7c0fb13292f5611f827a979f0b0c1c94ba18c0a19525c1c33f17192cd64f8820113652c6605e81629503118c6074991805e004464c498d821203bc09f49898a7614742bd498583b607740c0804d0275260625d897d89ce13a4291848692db013413f42eb85d601a601780688e8f00bc0be80788e8b1d1404c874685f3009417c4797804a1e5a4b4c0391cb9259601b8d2892c302846db4959920234b24aac351188125463868bf8926f153449b4915807238d2477c77f1a6d0dce1718d68865b150c76f417183d623ba086c0bd0219029e017801300220054461408d805e004c0088015123502260178b1880d3004c646402f814e10344c8806912d200bc4be80890d861b1c35f86b1131a2564672898913020bf44a8823104aa07c4348845308fa1364196408b843a1a42044c0a7011a022c04489911b3a00bc4be833f02e22e84046808b011226446ce802f12fa07c43448970865b029c046808b011226446ce896d081a0de42c48c2d1dcd02ae0f884f2814f029c4c6896501561f8c5a289610efe2612055c0a7131a25941b987810659029e0348969005e25f448a89590d8e029c4b689511669029e046808b011226446ce834512ca00bc4be806912d224544ac86c7011a022c04489911b3a02ac0538a8103e209fc347837108a62db44aa4a81811a022c04489911b3a00bc4be831d073a2a02196c02f12fa01a44b486c70156029c045832c966b01a44b4802f163e25f248ac965122a25841258b83130b264459a491592ca0edc48a8984977718342cf4b9f88fa165a5cdc71d157526464c88b9f12c92646017897d173605c45d0802f12fa086434489590f620e741de89610f4224f44c88ba313112ee60e08262973700bc4be806912d21b1c35f8959131225443d8839d077a24f44b04b61982a1612459c01704262d82279c33f063901a603488b309e62e8c4c844f380d222cc2798da90f6113ce017897d00d22e6c4b2808b011202346ce84f30d821ab44ac898107c225e61188da089e700bc4be8069180e2634459868d03e213ca4b8cba9063913ce3be87b080d325c44a88b9b09e61ea43f88781131225c44c0806909e62e6c4a887a90fe225e42b08453176230aa4b8c7851302262427989790ac201a4229878712e22ec624a84c4974325443464b9f805e25f41e38a8097372e0c4a88991184a1ec25c1c95115ed2a3e1a2831e92bb030c190406980d205c6017897d12a21a2a034c02f12fa01a44b88171131a1af435789891302305c2e9c495163905c6279806912e212f4017897d0f1a05c4359895d0d0a26143c289911742174c2ec8bb912621a84372495d805e25744be495192a226120b8c02f12fa05c44aec9850d222546017870112f905c60b8802f12fa1e3425e86d9043226140f8808d011602246ce88e7073a24560178c8912f905c6034897113021254017897d0d822e0c4ac4069805e25f403489890d7a1b044c68959069a01a40b848cf802e03aa0b8c02f12fa262435689810d822564118833502e225944598af70fce2e6c4c848b3805e2ec20b8c02f12fa262435689810d8225641188e97183901a65e784f30f1a1d340b886ef00d21e1c42ec7f10f5101a60b886ef00d11df61ce88e680d313cc3a6802f12fa022c0468af7130a322403483c7076e1d2c4b086b31bed05c627989790ac21d5c3af871b02e22614034c02f12fa022c03487010dca322434881eb076e0a6a0b8c02f12fa259417e89590d6605c44c0472f819e0d0c18f432d84fa3b94124424f86d60cb20b8c71d183902a610c809d86ca0ca2035c3e11b41019e15782ab04a900be127802f02e2264403387d712ca19dc034806b013a0f4c1ea8961015225741de8ea50652089e0f5821e815305c44c880670fae25943e9898900d6256417e898d0696080412a823117e90276035895902e2264403387d712ca26341a5802f044e) (q (ReplayFast.packedGroup 6 0x17ac6dc8cc91c721b8a7fdc9fb14223fde1ea83889fd73f847f584d91c0a1c4c3d887631fee11e42c98cbb030a0f4415c8d289e8f37dc7a38ff987c227927fbcb5d0dc53fd63d089f89fe73b943724ff1851e1baa7f4c15302ba3fa403c4fef80f20a6c06f80909fdb17947ee85ea9fd734ac36b87310dc53fa66a6808e9fcf0d2c7f14fe59eea0cba7f1c3d515913f865d18f7a9fbf3cac2c98fdd834e3dd27edc3eb13e93f462f28fd116b93f6612282a105dd3f5e69585e49fab18f431f8c249fa700440b14fd18bca3dcc04b8c489f9f0f545034fcd8026234a7e5ca3116c626a27e4c34513b13f1e36086cd09053f167c382910dca1bac7e1c5030e953f061a68ac89f7f278c7decb63135d3eee4f48fb98f4228da7cac7d716a53d1e6fb89eb132e27e41a78acc9bbf183c5204c25802a305e0098f94926f32241df83c1071601e428f86ea88430d2c564440787760cba200c4010f620efc1e0838d1bbe01e2200c40108423e1c49b8c2508fe101c7c385e71f723dda49bc40108423e1c7a38c17035a24dc00a894908f6101e3d48f67080d305e20084211f0e3d1c1e985fd12921b1c23d86c30d7e305c7dc88bf122e00746448f67073a347448d4fb9872200424a4cfb31f721202210c4011e8e25246128fbb0f621ea47b98421080f1f242034f738bca179c6958f751ee53eee7c384009f033d043d0831f13953d0618f89e292932d747c08f41129224dc2f2494996ba25242f54fb980ee32627a0c2ed0dc510067a084009f6f3cac0b088d29ec300442a28d9a88033d842004fb594da1c7453a4bdb87862f6a7d9c51f089a12027d8c9f91f5f1e8453f4cff99fe26e27d6c3c3065d100620084029f07037405f4b2f965e2352200cf8308013eae4f58ab3132d3ea66fb89fa8803179c2f281a5189202642004fa7989211340494fa5966a272a7d1c34513c53e864f887a114d53e7e1b5832a9f3b135c29185769ecb287c7b28a6c9f37004400e4f999b123d6c5328a31141619ec1018f978cc634ba7c9ca83067e283a20fc7e71f26107c3d94949802a00444a484869f2b00444694f938fce1de27bfc17f16313dee7be8a789eeb02ec7bd448989ae148c2444f479e8e30940098f871eea3d067a08f2a9eeb3d1c612801305ca0bb43728c491e563dd47bf45a78b4e12da7c8c29303dd3e3e1fe83ff00253e2e5228ab313593dae7b58a3516da26b27b5cce5063e3dac7c580cf1f1b2b244db4f8b9592264a7c4c9f913d23ad44cb4f8785da0b943724f858fde1de27c1c7c90f513dfe7bf8f81835a06942f44f7f802e058c2f54f7d8f4227d27bdc17d02c53de610581ee9e8f3d1c04b80171b6a3dde0b18f7582fe1ec27b9c4d90b253dc633d89f09edf27044f98a091a12276a7b6c13b027a06040774f6b94b227cc50489db1ac2269a7b4cdf713e93d9e57e87b09ecb2b045204f63853e3d327b0c7b108421ea27afca650cfe27747aec20113853d6e33f8a649eb302647a64ef186da3bc27abc36d06513d0e7a18a3c9eab29643078a3e9ea729f4521860f14b93d4624a8a409e9f29bc24a8a209e9b091c0f74f4b83de1b1c1234f49948a183c52f4f479e8236d27a2c7b10f520edc3f84f438c1e295a7a0c38d0f613cfe194832f06d603b279ec6a503dd3cee33d8a649e730f0403c4f37952a0cd279ac07509fa2a8c3714f3380f213f45f54c1d87763072798c1a3017a0442797c3e707d22a42796c6310c5a3c2e0098f0a9ac70c3435b827c95db08c434d85371ac60ce419a86a9093e064c5764f2b9b6a31242f54f299e4e29fc1a2874d073a337423f8afd14221fc404d831f1706030408a85930b8626ba793c7ad0f521c04580817f030a3c966da85eb1892165a77cc07907863be25eac20b17a92b8e359820d15c53c8e10a83309b0b06fc0e08d849e4320140234f1f8b6a2cf268ec35f1a393c765ae84e49e371f4c7774f1980ca22bc37b4f1782be029a78ac86b12253c4e32f858e896712cc0204f11802a234a787cafd0f653c363d48ee71c393c2e008801511ed031606282f89e13213c4084f078a0a3262782c0150022004c49143138746377215ec27d04f60af41894f0380f211fc2c7411f80ea06042bc866e808b0d8c022811e9e03170c2c94eff895616b2615c62b18553bf639b83070eed3bee15d83929c173aac7054ef981c60caa1e1c3c5078601e277bc5e70bca056427e807896af0efc5ab4ef5869e0d2c4cc4e418cea39043364ba18bde2e82779c20d0d1d37d617e8df49de3082c1944eef8f5a1ea4773c71119753b9614a80129dbf1e844f54ed78f4627aa763c7a1148d3ac658087b09d5b0e640d28164876b0ed41d980789d1b0e742794e8b8f6239f61e08e7b877e01e2737c7ad0f520f045804e618f3e28e272fc79f148d39763e98da297af0ca45eb832e9caf1f946d14e53892a186450b4e4785663b5a428c2af1cf9059e2e3858f08f2164c3a382a31c6a11bc4638d8713b2039422989cb02ce058c6648405012e17946248aa3051e1ec4372839d07922734723885113c21f446bd485193ae1c6c0f0895b11ba1e844f187330e76277c4ed867f069624ac1ea8205083221440df8d3f0ed5391e2e38e350b1e164c23c80e50e8e391c1df87b115462772723c9cb1992059c20287d51af538e639a8737002138d606d84be805f) (ReplayFast.packedGroup 6 0x2a0c4ee833911ce00d419a82070326212c6c48b4107ba282a242cfb70235088e111811b08021a843d88b570dc60f0428f807889030efc3d84223823640fc24084850d6a1adc69584831e56366c03b822311a61ec41c78f3c890f0e7482b44858902046c20084851e56057c0b0878511a6121c35d8fd71e8a08fc3138013118a0a4c1359046890f3cac0ac86db08f201e4146839305861a9482c44858902046c81f8487090a2d7403b86bb1b3636e42f282230f0a234c46286271e8923167c882430025120608d868709023cac23f815f02c2056403c86a5118a416614681ee918b024c82c44818d621acc029811b0d5a1a1c81f84811f6601d46cd85eb0bca03bc30187850f121a943d487b11e8a197c3f48665071e0de409f81ef118941663528f9111a5415e53b89dd14ca3d74473426184c20bba82ac3e11411414e50f8a6d16722902828c2990735413e1d88c18918b23145598922a09b0f84505504b8b521792824c32f02660ca2123c099048d411e35082ee8ef3004c7c88cd305ba1de281fcb2702353fee0af862b0bd13e467c880129fdf3a640498fbb8dc6405c3a54bb593e22ed44d9411b82363dfe3c787a8998702646614f6f9fda164a7a8cfed1e563124794c0971ee92f8e80b8a9b17c539364fd8e4d14e5320e1ea8a0892930f5450544d7865e0ca41b780ec83e716144ff416793662aec4f9411b9ea23dec7a88fb10236059c35986ad1ea21ea43d881f309ae1fc47b3851f0d421b8a26bc7b1073a1ea43f484d708fe32ec25c89fb14fa3ca44f144d799223ecc7f786eb0c560a042f481411ff612e63d089b313ee27941f08d1c8237059c7a887a90f6207cc22984d70d82252423f8fb10f521ec457e87f1153612e47bf8cbb073a046c44dc7a113ce27cc4fb85d313d5046e53e8a73144a291c4f190351422125418f80c10b26132426285c3135e046c20e87530d31135e3d487b103e60e7434386d90e261d8c3f28cad0dca147c7d982b919761c3c0bf81850bce164c6fb89e713de27cc4fd89cb13ca135c2da899707c232e226bc603158227aa0f9c39d08a6177426c84d109ae11f435886c708f61afc65d8afd0fe23e247d8864b1f7607cc808889b0e3a40fc7b7489ba02233943d089b313d6272c4f2858516da068c17e88db1a32107475581c5113617fa0f9cce51f76263c48889fb14fa29cc4e48a4713c628446848589063a0bf41ec83d7019207cc20e89690362320c2cf4dada01e27d46d689c2a08b170c59e50438c4a1792820c34513b902f605e803ca07f27cc1ed8a08a07b3d2453f503b8f4227a281cc0e50b252a6e2818a9a9b5b0d346d6503793de183c4f5503593c60d545084d519aa22832817cc8d0f423c2a80cc64d0eb93dfe31285af1efd25267d9848112921b8c375901700ea005c80c80970e953e263128f7f8bce3dfc2d64f6b8a06189c2f24f5182ce3e543d487b11746221c7c4902f1ffe1e1c3e185e50a3e32ec3c284531ed6296c5368a1f1a2e3d442624f6b88a6136426e847d0d8e3daa7ffc5e70bd618f46244f6b873a350c0bf8f751e62076c7b54f898f521f0c3d887a90bce17940bf851f00f20ae43e08d289ed704e47c48f6b20462fbc7ff8eb5132624f44cc5033947e2acc4d34cd999b229027fbc9ef1fee2812818c75d055a1d5a817c63f012e40b662485e49d8318fc04b8ec10bce147c62487331fd140ae0088157200601e2814caf511b9409e1bc8136a04b27ac50083d519fd40765178a271582284a14dc07302ae024414d501399f625da7ffc9c714e224ac5074fef9f66252480b80129f8f3e244e54f098cfe19ec3798e4b9e1208125f7c3d51419068e2c481770b09059e7e38bef012e36e462484fd1a561ec457e84d909ae1ea40b387f10c56392c2f3416797de36e45ae8d2b09b2164c0608097189213f43d8839d09ba32ec31f85e70336068c6d78167027a0cf418f4f81820225a25f7cfc7203a2fbc80990270f621ea47b984a3073a197c313859301823fb40c284fd1a5601e465d84dd057e0b0c7f786d31ffe3fcc7d890251c6a3bd47c04fff85d609d419e8f809fdf409c3d8901d17de3dcc3d4865f0b263fb427e8cbb0c4e0e747ff8fef0022004c6ce8d6919e22f14460502797de404c243848516ba01d426c84dd0bca17ac7f68b190c0618943d48665027240267d587a1148e3ff655989ae97df40747e384011ffa1b4426c90090f6211e42c987a91ee60e747b38cbb01823dd40c287f107a236d431c87c7057e0ae47f98bef13c23e4c18f4befa04a38d400882ef044a3bd418f833917de274a812c91b118e0d2c18f40b9817200f2804cb5d20121792811c3d513fd4086500901f9566266276ec1c11db93ff680e8c911ffa3dcc3c487850c8d25161be8944a03b3f447bd901b8f861ea280cc1631dca15342f450178dc60b9c3754fef8e7e3fcc372828b1fde164a80ac7a113e1404e3148fd70bca179c26c84d716ba19bc0cd8f72a0231e844fb500f8f4227ca806c28b0122402e11e81eea013121c5ae807500ee17ac66480171931401e485813b06e2076a802c0950e95400e3a1828b0dc93f4e7e9900182ba023a7ffc6bb192234ac2418fd70dc617ac03a873f034e3f4a7fecc91090e2d7403b86eb1b723b9464c4feb842a0ca27f0c6250f153f1e7f08feb1f8e1b3403a851f1fae))) (q (ReplayFast.packedGroup 6 0x3bc8324007845e418c57d860f0c2618541158007103908be11787290d3541a628c867a84b3028c04f823104b1419e1488078a0cb1bf482e5063807200dc34e50618c06059c1d28a63137e417c4f887131256281a82fc6fb1dee0a441df8aa91d7623046498fb71d360e640d28012a0bb13f42944007910a001a1d2c3a51dde1d9c3d08b2713e9415e2df858ea07f114c5e680ee9acf203c1d78d491521089e15b8226855b391c493404986be185430987bd07c6359c115881d124e07fc15682b3100e096c49a8048845718546bb4007800e08ac24f869c9f2f34cc786c1bf0cb93b3e3f28f0c8f5f149c07743a582ce1d344c18943120a299453689dd13862f4c10083590dde03bc33f8ecf0a2e28c42b38a0b0fce36441d287af13e936461ac86f5115a1dac06883208acf08041ac867f17a6145c2b38d910e4e40fc1f28e471f2d40fe1ac8b411152363437a4e1b875610626c8c20106b219fc22e8bd31ace25546c88e1b06413b3e7678596960b1f943d948c78b2e171c6d7442190fe119a0b3c1671c562c145a987e9118e1c04210869109723ea410b820d193213f47b34b0582ce29fc7158a11118e1c04210869113f607c425c8b6713c5231e0b38a78913703842cb44b9a0ae32220b3cb051fea38ac81f87010d22231c58281670d8e083410b8c9909fa32243d48f670fe213f403c817f0bce189444d41679c5640fc3808691118e2c1425c8167078e32220b3c4a30e0224c4372871b1bee059a82dcabb136512e638087b1073a12e282bc2c30e02084c65d84fd1931412e53a8a5b1a2e1d5a823c7a1139540fe5828f7ca04f0d3c4ca4b0588422c040ac88c70e021bbc81386c714da3ed453a8a1f0eae15840ef8b39160a2902813c421118e1c046d6cfb513862e2e55d8a6c918f38ac3858421118e2e2c348821b0426326464484fd19752e2e53b870b08421b046d648c797161c2c21086c11c563da43858691118e1ea25c5c70b1715406e31285b70b592a2e2e38a8a9df73bec03c4fef868a273a7c5c0e90b2d3bee0ab85e69c571a0c07743b387663bea242c48514fd2a7e7c58a9e884303bc2108691164e1ea4463901b1c5632241e0807909fa366c7f74e2b85863222463c6c10ec624c4372442194ee03bc3488b2703e21084813820d042e1ea47a287b1073a0f0403c8e2b118e3f845684e2b9fca13e43308e2aa04f03bc3488b2708421d1436c8931204e08440f487a91e8a1ec43f4839d07820c5403c856f0a5213d41cd83d3141629d468e89c2a04f1a44593821d05861ec2210ca79084229da1cdc39b05de057c00944218e261b04536904d0841406e28284510dc6152c7dd4fff894e11427f2c5e70bca056427c8078918f239c463490f8b2e243c2c74a999532024a7e7c0ef0d2119c633984df0ce13be61b38ef89ad300446b44e9b8e6e3a6a7dbc5030e6a1b8a7cec58f0b2e039c2ec4f999482296c3078f649f1713fc0494f7f89fe00527bbc39507320b9414e4421938610845054f59802a057c2f64f3d87d63942029c053204d3afe65d90488ef33ed453c47398776135a36dc231136d1a1e020803d0b59121e0dc8a9081df3dfc07744018c6e18ec00a411b8a9a1d22077c11b089a03bc2f2427391f63f92077c11b089a006407785eb1b723dda130cfcf13e103be08d844d0bd6056439c8db9080203bc31e80150f0a397436886d308da01e41df83030f661f1c13040ef8ef23d14200811b089a088c24385eb02b21ce423687790f620e3c1ce8bcf164e00640778db90c4e189400a86030da21b6c1208b270f52197c33286a105de09cc3434e7b93a208044db4bcf8f6211cc73d47798e9a046c22685eb02b21ce4593822308a6121c286846d08e61ec41db8a77150627744828f98890f046c22685eb02b2121a39cc475090f39ec3d8448587c2283a130c28904c20b221bcc34b069a26d2111cdb91536405c00a411b9efe1ec408d822306f2147c73e43798bd60e3c375427188f639f2123c63f02c219a47b0422384e2088c242811b08020de43018d3d0bd636e412386cd0f62333c1c787630ee2121c00986371ec9121e11e82ee848f091c81f84531ebd0de61388247207e114c7eb86cd1ebd09c63d8811b080240fc1118247090a121c1bc8d3d0bd605643688db9077e01e423c83b7071e0e7426e84d90e8a1b4c7a2801701de180c3138625002608f479882ef04e23db40eb8686890f1214123811b08023ffc0af8ebf090e1b346958a9f00261ce4149823d060e0bba243cebf023612141238223207e10043bc8fd50526121c1c94779823610047c8828d179e1de275fc11b1ffe05640af8485002e091c111903f08021b4426c84dd0f0e0de4301863d0c52004c1498393073a0efc75f807903b611e407786879e62277409c8ec11f150de67c8828d077e0e4a123c223023640fc3438485002e3cf436086bf00a61de43898e570f620e741df83c10e1e3e447358fb301de17ac6dc838f03de091c3238379209604fc53b89dd1d8328c475a89a88ef3046c7608f590c7a18a43e18f9d0ef13d662f28f9118920a347ac4f3d8236088c79e8f450f620efc7f08f918bca179c28f815900f13cf608d8485044640fc2008f3d2036179279ecfff02b20784343867708a6147c6248079013214ac151828d20b23d341c9822504961b1c1ce83b314ee) (q (ReplayFast.packedGroup 6 0x12f44e4860314d629cc4a7898f14220d7c81f822b0b02165c71c8deb0b1e03041ce8a470b8e26bc0e088ff126a36cc32d8123023a064c168825304a219fc34d8cd10a62349c233422b82ce001c7928aed04563ea2576c0071422059c53f86d713920d7c51b84bd188e2bb44f14f25939229ac792871314213c9676789e30fca25046d189fa9dd31894523860315813b6e81f90569d9b1f9c3d98441039e2c52388c7130e212bb653589c9040229cc33f845d129e24444c78aec9c77171c59e4aed95da331a5d5c21f03d63b32388c00702ce29ac71c8711073a29fc71d89e3206a2f1418f89c9018240fc2cb86cd144a24444c7874d146e29e47648a61175617e476d4e3b800e08ae1158a788e2338e40038e7d0e220f041df8cf515a223dc7a38a789c731eb43b387b0975728dc4fd8a1113c60e7c5d54c47964e1d9c6d14bab93c640d4565831d144a080436689c88ed31da47ac8b148acf05642f585450ace0e524bcc2e5072921ee14483928edf1eb43b2ce050f522c54623817f1e49100600a8e3a8413005c07640eb86ca085413a4007841229dc0b38209000e03ac5328f7b0d9a10043898da30ece03bc59387b1073a282c4ee841f86aa3372200c74d0c06287c57d898314623d945738b5f0c4a0ac420040eb8412059c532820901d63dea200ca5b1a421bd456588ad0bf61daa075c167000e1b341048ad10802179c2f284051cae056469587670b1e165c59380eb0b6a3e62200c6cd0e9a287c72b8afb1306296c5188ae716be0ac420085fb0bf234ba200ca1f159628c2164c80520cd082610482c91fe908ae37d80ef20ca30f43b7905c84133ba40038167041208ac80a82c98df603bc46c807500ee41743b28f3284571b341648a1d201e24044bf86fb01de1d34593822b13b6296483b8a2f0e261ec45048597073a0d5464e42c98df603bc16487130f621ea42cb839d0ede061482e906500f20efc82387a119ba0d544f242c98d9a092c3a682c90f4223844bc42c98df603bc11590632026107c80e863b17560b2443d87371c72100448f42c980ea13f41648d9b123d21ee3718505123e3d8414b8e7d1d75107e1158e3d15f61d346758edb083e1efc1e9887b0ec6381243dcf3916ae01d4799441f8e361c9c394887b0df62c9c3a68f390dc6140c2bb841f1fdd3b6e5658b5f15ce17ec76d4fef939e3fbc4fe8d8d0cc6203c4328a9106022dc2115c6fb0fca08ac73e87b284133ba4003816720be1b34839874d1d922bec80987a11c7a08244f389e920ef118c5af8ae71a4241da104c6cd20e60822774c167000e3ba4301905fa0be405283cc39f06aa105a774c6031dd241ce37d80ef0bce17943d885fd0f52165c27e87630e8e3fa41df8f749dd31b3437d80ef1dd241cc7648f54a0e71b343a68afb1d9241d483987b71c7a2ce4513846315ce2d7c675907783463b6a83aca150c1e2862774c6030df63ba42f385e50b1e165c27e85b520ca36ba774c6030e9a2bec10487a112f3279c4f4895f08c62b9c5658b5f0346146476d42098df63ba477b83bf06160a4410489791d76247a839c0a5013e25bc24a84caa0e30ed473b506f8a6e14c461d422b8ae608aa836c2390d3541ae1dc8fea9f6f14842f24bab9f6e2eac0094f0780363c1a5d5c7371fe50b26282845117562faa104c209051e0b22833c0470999418634380d9049d3d660c186729e8f13f474c4ecd9d9a3072774c5051f6e3a6c7ac4ecd89fa1baa60ecc1d00f1387e112869a92f30b2475d81f104122b9c4644007800e387c4bc4d6799761eb24bcc00714ee1c4c00381670dae03bc6b3906513c2271c5078a71090a25e25d3c065101e22645d34e7b8e4e3b325d3ca910aca2e9a2b3c3f307ea35a21d2c5051ffd001e0b386d7074a001c2b387130df6381407787b120ca163c6f585970fca171c0c28079077e3d1a678c1810b2515c63d089ee8acf1bf427e857108f214a2156c0a10146106a003c3a502ce1b5c3a6800712fe24044e08a63145e1bec0778d671d922964675856713b608041ac9060800f001c0b383a50dae1bec0778d67055a1e844f888d99cfa3ba2156c6fb01de359c76482ad136e26f467585671362236438989b4923b004467848d992ae247446c86fb0e9a35641aa8d8d0ed622b437a867b0cfa1e5c064892797520c7a156cec90df603bc6b3874d055a25ac476856713a239ec4938bd306be0c744aa867f0756145c69745678df64192156ce3d0df61d346759013055a159a6c8c52d0d31159e3a6906520ce2bec67289cd1b1a08046c88bd2855b08bc8318ceb15f60d7c2b38d5907c20ab26b3c6fb1acd419e3f38f0e9e7339dc5ab8f38a0cb32ec3d8506197a636346c84d6789fa15c429442ad8f421efc15687271acd3c5e1dd8e77872a0e4c0ac9066800f059c1d286d70c064184003900f0df63bdc14883bf1f6e39dc78b8398800f180c00390650f4226ca832c6fb1dee0a441df8ebb1f6e39dc1cc815f19e1001e1a68007156e249e38989fe87b72d5c77b404983823bb432e850f0cf5001e37d80070142028c3898b1112c5001e11790631d921bec25e874d000e07fc33f845d0092419430786130c2a2074442849f0f6e1a62024c92720c62bec2b38e4700920f6c4eb40079d92001a832c7131409001e25e80071c7b1e8471e43db87b62c9c4f7422b8dfa) (ReplayFast.packedGroup 6 0x2c7423282a9162f14b46ff4b07806e08ac0b380070da203bc0378b071e8a3dea583d05713ba1ec41ce8ec08b573f2c4ee406f81de059c00386d100de13f458b905c80df059c00386d1045600dc0778f6700de228442e406f90ba415c3d8839d1cfa01ba29fc9cb06b6265a037c7a11f8d00de037803714ed04fe17181ed049100de0378007045627844c5894b02ce1b4c36880370b9a297c09f8a450b561bbc55181690a7e171c51a867b0cc319f43cb810118f114fe01b806f027e16ac55181cf0e121bbc5228167000e1b4c36885cd1e920dc4026813d0f42167c4fc867b09163bdc22984e30a7e06ac32345ab82ce001c36986d10b9a3d147fa413f82ce001c36986d1006e17341b8804d0b7604fc0b380070da216ec3698c7d006d01be0b380070da61b4401b822b0cc2276c53685cd06e201bc26f85c709b216ec5178f55147e16840788edb0dde2a8c0b481cf184603042c4893f12fe19f4080879680df173452c8371009a16ac7aa8a3f207e1684078859f027a122c0d8806e8b5717341b8804d18fa04fe3838aa3039e04fc09e80e502fa2c1c2d54c7d86e201343d883b715fa0f2c27e85eb1fda2c6409d466182ce001c369803706e21b44026866118fa1bbc6434c7d98fa00dc3d883b71ef531f63308167000e1b4c368803706e2013470084df09b22c6c1128c7d0dde3b6e3d8905d15f931f638e8c7d0cf938060b380070da200dc700866102ce001c36986d1009a1ec43778ee88b5715ec2f585e716ba16aa330c167000e1b4c3688037045629d43308e0195fa00bc27e80ef0a522c5e2b48fba8cc324244c385cd0cc22c5c2dd8f53148635de2d0869909361274556869a962f19842e68a5d06e201343d887071546073c09f813d02fa03c481f869918f2122c52184e3160e15ea330c5cd14ba277c4a38909130e1c9c39486610b8e16ec5198a4319d631e43d886ef154619f433d816904061e5c40780ff152119864ef8371009a1ec455181cf027a03c43dc82528b9b0dc402687e903aa17343388e010c56388a01bc66114ee19845368007162e1fc476d839d02ce1b4c368822b0cc229d47da804d1f861bbc1638c6d07a201e455785271b36277433e890f004a07ec1018a0b06aa3ba434d87570b7600dc00680a5163a29042968a5b1462236c6bb4fc3800e2c5c42e4f258b8e163a58bc66114da059c00386d10b9a3b6c369866114ea013458b87a10ade39f44fa4edb800e3c9476d4f5994b628c4520860f1196236c6ac87bf07c63772792c6610f6229b437780070cc23c9453a466182ce001c3688f590cc23f0c3f88ff5157e1ea27e1cfc3157e3fd27e1c0ef11423e2673e8ff49eb319847e18f591fde1bbc55f900f02ce001c36886d3009a3ba426f8f889fdf001c7ac885c9f131c740268b170f4216ec4f289ef186e27aa7accfc30cc23e243778abf1eb13e260b380070da217347e18661045603bc4508e7d201e1c7457d8e1116362c742458f890f4227944e589eb1cf6126c1f08aad04a53f0e3308167000e1b4481f8fc30fe23fbc3d44fc39f863fbe55f90109f8722847b0ce7d2021198600386611db71fc43d646618456059c00386d10da63b6c6a687b10dde19847acd00f1e4b059c00386d10b9a1b4c0268ee98e3a1d5c2a88b168cc31bbc0e8807302d2173402681591dee061c30186250c56030407287ad0cc2388c19e8b171412276c5179055147e3b0c19082031d66161c6a2867b0a2a256258bc71d207e2c5a76dc9df1a9a1ec4377867d0cf6080c80881d102d224244c3864b0bba05640c380c101ca28cc23287650b0d353655187b099ab28241aa89da98ef3d543df4767987a1fc45768c4684cf0f1c133422b84560f1c0b380070da6099e1b28cd4849f056463b8c1c8457001c3b38167000e1b4476d8167000e1b4c115824f077a3dea127c7b10dde31b433e81f11efa3cfc00b81611c9108ae0b3822b000e1b4c368824f188e01d483286ef0f5e2fa406ed0090c0617f403a9065079e0ca4197826701ba05f446885e90dc207ba3d7c07520ca01cc79c8c1d1dee0b9414c86270c5632c2127c36b19aa32ec3d78cbb0ade0ef402685cd09c6353429486ef17d23fb41274d4d89ea13e425d4c47954603bc56fcadf0f612bb62e6836b01c6074463d4adf987a32ec3d388a18ade41723b8c7b11f3e038c551422b82ce001c36886d30456001c3b3c7f1187a2cfc7bd46878af6138a115c6250bce08ac822905709a2043480d422b8c4a179c8218b5d04561d9c1d2810d2036122c58e8a6c874b16dc31285e720860e9427e8cbb20ca1c24551874702ae0cbc10586868ecf29d427e8cbb20ca1bbc384867d0e8e2b7a115c6250bce410c1b5822b1ef60ef459381590652148410a807884570dac2db86250bce410c27e8cbb04561d1c7cf476580ca1c4645085fe8daf0654129c345066d094614c81ee830306040c1832a845708541d290611b6e005c7f88d4d201a3f0a003c713000e29fc1288e39073a1d943b380ef0456278c81a8cdc8457094471c87650ece03bc2cb87e50ee208ac3668711000e311c193889b20ca3e7407383251fda18dc31d805104ea13e4785823d007d09460b3800714d629cc11586cd144a28dc3888ee914c22d7c3a686031a422b9c1588911131e28446ac8d2e84571c4c003816714fe1c4436b8f2514c2)))) (q (q (ReplayFast.packedGroup 6 0x363433187fe9f87179c26f85fd0bca054c27e8f8995463fa27b9cb6714153d9642181c49e933c3c2f34f419d0a26ca382c2170e093c3e7f9902b0121050e0a18a909dd30e7c18f4ee795e21174620414382861bcc33e82a90eb12a9e22e8aa7068a0c741c18bfe9db70c2421b4ec1925629c20b3c1671c02001a747ccdd13b938063858ba29bff24ac4d84db1832a188a0b3c167000e35ce53b8c9d8df62e8a0b3c71302cd321e081881a98fb004c00a88c082cf001c72e816698df281c52b8a3d17722692583cb0714810e963c3800682cf001c0b383a50d9a31bc4fa8a6513ba282c4e1820116cd0e9600381670f0e0e9463bc6031ec931be5d18ee71c710e961d28404988f298c50d8b391479304e5178a271672284a594cf7f0a112c5e2c1867e960f282c52d8bb91351107e1cf841e82cf1bec0b341d383a619ca450c3fd18aa024226fcf7304cf099c2f343a58fa6001a133cf750b2d088e282822282cf2e8c003406f81c63e7a01bc1090079001e01b8a79074a103401b806f14c2059c5358a73000e29f44a78911131e1b44369824b0bba099c4f184df0dde2a8c0b487af146e207c33e82030b5640fc6f585971b5e179c6da8647031237743ab875f0e3e31ba40fc0e5097d1ebe33e82030cf608ac232880f00ca219440f85ab05fe1d7c6ee814701fa353a3b3c04d06e216ec7b645ab8e421a6c167875889bf0e94037800701de16ac01b826713c629fc51b84df135e033c1ad876689bf099c1d28167000e1b443698c7306e201340778f670f6201d482e843109be304a3b3cba91e81199619086790b110d5e390874f06ae2a42133c3a5006e059c535800704ce1b4a1d2c03700de059c0038a7f0fe229e45088a6b129e263c61e89e3206a40fc3d486ef1546198433e867b02d227ec1cf8f41018203742cb8a3681bb03243cb406f82ce00dc5358007129e24444c786d100de1fa459189e3207e415c51b8a790c96177433286ef154605a426e406f806e29e401b8a1102ce29ac0038a7f129e24444c786d10bba01bc3778aa302d203744f190350cfa080c81f867b20ae28dc11584650192019418f839f103d03760b380070da200dc53f806f15461bbc53586d30ece1ebc33e81f101ba40fc1d2406f942203bc82b88a1146e41944f19035160e26bc03780cf13f60e7c7a04b0794fa284407788a120ca278c81a9057146e192c535894f1222263c089806f13f60e7c6a38d8d1e82032411586f1101e210c04d8b830e2306340e245cd968a31aa02dc7ad0f520ef465d85270a423fb42cb403782ce00dc02d8a648acf0aac15488e680b700dc0b3800714c6299c38e805b0e121c1c2b387bf0f420f4c79c89f08acf180c77b901480b7059c00386d30da200dc534805b0f423d144f8405b94ca016c4ec85670b9a281c3f486650cc24052332c7e901de228478745cd934a0d6c5318a670e3a1e844f8806f0dde2a8c3848abf0cc21d640ac8ef70c0619943df8187081e32722b3ca6714c61c742e68a070f4227c403787091dee180c5e8406f81de2284745405b988e1ebc80a403780b629dc02d8007006e01bc55187090e2200bc7fa85671ded1c463f88ff50cc32afc3d645ab8b2e3d147b382d189fa3fb2115c67d0f2e19ea01bc05b14e2001c53d871d0456278401b81670da20b4455185ab0b7e164c82b8daf01be11bc2f389170c061e843df89f907a641422d5caa302d21bbc32589ad131624342ee8a350b56128c50745ab8cf611941a980cf16c605343b242d180b6001c0b386d101de22847c487b080b7016c536822b00b6276c01b89a7000e29bc0b386d1160e1bbc55181690b5629645f08661145e2c5c3ac903f0e2237ac1688c76962f016c0038b0702ce1b44115803713b6269c53785ab0dde29645f08661145e2a8c0b487250e23276c52c8be1120224fc33e903f0cf6080c6f585971eaa36bc2f38db50c8e06246ee8db112b1198652c870906b629bc480893f12fe033c17987a113e63bdc3018ec316523ad45e582af1ae516ae551816913b6240449f897f0dde177432584dd145e16fc2c98daf1fc2179a26ec67d0cf6080c388405b82ce001c36986d1097a08ac01b8b070dde092c26e8fb513ba29d42d585810cc2016c03089a90cf62c741ad81bd0196111409184670096202e405887e8b573ed4125866100b616ac2fd8a3090db36bc2c9405b962e017c02a805b00c219ec3ac875720c62c7458d82cf0a5a158c2228891113222045a0886d093e0bfc1a583df17fd13760b380070da61b4425e822b160e1bbc1258aa302d2137463e86618e3a2c5c57d867d0cf638443ab8b9720c62c74101855900ca111443f888908ce198424f4c7d98fa001c0b386d10da6092c1158037160e1bbc551816909ba40fc33d8c870b2e37ac6d781850bce36d42f586470dc23a3c8084c878dde26ac33e820306b6251c4848987154605a4519901108ca1e5c1bf8abf0ed638bc3d688710fe210341d64c7d800e059c36886d3049608ac58386ef154605a426e84bd0c9631f458bc71d15f619f433d8e110eae2c74101850f162d31f632585dd130e24244a3903f0cfa19ec82b820314661c46232879700ca1c4456244dd93be35e44ad88dd09ba275c33e87591a7e2c6c154887d1c95137646e895b097a192c63e89d10b7e415c26e8ee898fb19f433d87590eae) (q (ReplayFast.packedGroup 6 0x150e2e885e51312150a016c48b0059424651389ff0ed22672847d08d0f6205fc1e8508d8a421c62845ca371fb227ea844ca37211229f27ecc9af13c63f64508508994d6291c5398a61210f41ec5124ed19da242163bf8f7aa10727bc4f589fb20ff1f744cb507d9b26086413f827b060a09226c9c2131b2540fe2e783770f3940ae37787569fb30e7c70c4fc38d161a347d98217041a32627c4cfb31dcf405c0b886ea971f0f544cc476986922e3a2a1cb5d09c2113c2a184ba8dab122c2a884e081db02ec0be80ec8d9325a42cf415d82ba17a462687990b26179c2c7817d01de2a8c7a84257940e26d4118820104ad1af64fb8fd914dd17a60ae877f02ba17a435e87e10f5a1ea47c48b008d7b05742f487830ce31af436286c30ce2401436a8fa90e3a37dc7e146718f1e1eb45ac8cba8bd3057477386c90fc21eb43d48769058e40ac63183d10e3205fc0c185e90ce6140c3388578a0571eb457e8aaf0bc91b260ae878302ba1b2436786cb0e0a304e83e90048d933b9c0ae86c90daa3dec618902a97631c74609903f048a118c2b08bb11dbd41ce3f18c731ef540fe50c8fb7967228ea36acdf713e51b260ae86d50d92401236ac15d0daa1f7c7db8e1d0ed21ea27dbc15d0daa1f7c7738df71c0a27d2773c15d1f6e41cc81f86cf1dce1c1483bd07f20ed40fe81f8704a1031e845395073a0e605727dbc7e10f5a1ea47db8cbaa0ef41dc532507fa0e630f43f0907d9f4241de83b8a47144a28dc530907b892a2a0283bc71d0f4227ac59c89e6a0e73bbc4fb8eef201941a682e9064a0c31c744fe8b39140140fe0ae8eef207e29d4815905f8fc62c8a82aca4118f2296a81fc15d1dde30c4802902ba03a27ec5cd89b2937b29845cd89bca03b40745cd8e4ca03b1e844e4500d8f4229f2777c7df1ddd40266bd89caa00b404453e500185d209227f8ca670e3a29aa7e9c09720091a1e02080930d0d3f462e0858e9f8727ac4d989e71f371254118869e9ee7004c7cd4f0f88c62892773c78302b931f60088c7c954f1dfc4fd4705a01e29ca122c7a113cd079619481f115cd05760f28a7702ba38ac0f289f914e2001c7ca8a0f048a24ac4e342458e021a44382820d193213f46ff415d83ca29dc0ae87af000d05760f28a77048a001c553815c874b17f480085e682bb0794122800714e2059c53d83a5148a27e450789e1073e1d0c3a08d6903121c6c4c5890d0bfa179c0ae891703c23e4c1ea86851dce25a434c4ee785ee105a122c1e5048a29da638c587153f034406e4245800e1ebc122468582020cda122c0070bca13f42f38aa10bfa059c36981e5080a1a1455187a702ae245c122817d04160cba122c1e50dde283c4fc8fc3146a29a44c5894b13c23e4c1cf8245054219ea122c58701920912342cfe91e1e35a2150c583063d09162c380d1045507960038ee703c907ce7b989dc83cb001c0b381f31ef231c47ca8e2b080a179c2f281e5153e1f1434287a702fe0f3465d8691062a33d427a8213048a0a841778fd28d0b1ec458086851fa13fbe2cb8f8b16022c2658487b09fb3283449589c49ec729b4505892b13852a7e2f285e7080a3e5471587c51fc201d4039817f02a6055c18a87b10d0a3f6428480991ec62a7a7ecc01b1fb23dfa7f0cb010f621a4416183d083cb001c2f3814103e63de463884051f2a38ac33b824b03ca08643488b010f4e3f460be832e859b290456689a8850b296c0e089a883cb282c4fa83d513ea27745058355073e2d9c83c8851071207941668207050a216c4254c878fae1012638c1670da6092c0f986d1000e321c18b87f50f0e3f446388f098696282a638c9f514ca29d45368983120a296c5188a0b18e20f540d18ceb066a08dc7844fd19fa2165c71d8fcb81822c1e77a8b069f8f27bc4f289eb1772265a638c02714ca29b44c189431462282c520845d18e1321e0b386d3049607cc36880071fa210142f387d70282231c3c38a8313ea27746438a0a97ff28bc497896b17fe289a6ffcc890bce0b0c0bf807883e7059c0f986d3000e3e543808e2b0d2207c425c89310dca1c6c6728f411bfe282455d89b49bff2d9c6ff89da9e8327cc4fb89b313ca0bf47a041f3800e07cc71587010e0a3e54348821919120f447c4c17f0bcd07ce00381f31ef31f5420241f3800e07cc773c7c10809321e1ea8c86918f231c2c74aa78f8230f20f9c00703e61ebe3eb8c728f4b206483246e18a2a41a211ec3d5011907ce003824b03e6179c2fe8aa10bca13f48328aa30dc2054c0ab88d1002608f47bc41f3800e3f0c0b387b50bba1e9454187870bca140c27e85050bce07cc0a98f8883e705040f989cd1b3a0b2c1ea8aa683e7050481487b50bba07cc8118bef07060e1c6a38ff707aa0984504892912c602343d786ef1e1d07ce8148c87140e2824494896313fe2814500808d03e6363419b8af1059634cc7e34c87873e41e455382cd071107ce5038a091252258c0f989fe954f40a41568ee710a22a9c4ec89db1242275c4e889d319d62bc47548c87066d3f1e0818a90954f21441569079073e106418f838902de0794142886110be216c3b5884f10c6081c18086f10cf6119422d8a2f125e31c451341f3940207cc5788aa69dcf0ab45b389d913b624844e889d31dce19fa3d2c9f111c2257c4f789e9139627943d2835519d6) (ReplayFast.packedGroup 6 0x3f0c3bf8ec1128e27141a88a5d1ea635644c3890914fa35045e98e471a5e144c28c88ca928f3b043bf8fc314ba3d4c6ac8a75128e3d3c2cf49479d821dfc7a98a6f14fa426c4a3890914ba12f46a087bf0e4e3f3c4d581c1197236cc1d48ba69f9f1b3c0d090969f873b043bf8a27145e28ac51b8a330e3a183c5e889fe9f730f8419f8f369f5f0bdc3ac48a19ab23252334c8a102c219a2450c743052e228428286ec992b167c24e8d972136236c5a08c9510193b063c680dd0fbe368a735ce7f10192ec654f831c8bd317a45d889ca8bd317a45d8cbb10c521f8461e8f7a8bd32ec43148d7a81bb17a44fc8faf01ba17a483640dd8bd227e406e8fae8ce31c0425c8fcf21310b7613f827b05ba092206ec5e901ba27845228a771cd6180c50789f90ce23b044e34671941e27e4338836b1d8f1da44d64671941e27e476387690ce226b2735c5e9148a03744f089f914e22b045118a77187a283c55989ad1d82271c7dc863d0c7e1f1c73580d901c62a8c7f98223122d39ae1b58771079e32ec73584fd18463cc42f54fb9956626b41b58ab3135a3b1c338c0e3154619c43d84ec7865619c664d8cba8bd3037433885e89cb32acc4d24671a0be272c3bf8d7a8bd303742f489f32102276c3e88c3d14d917a606e85e9139627945d886031dde42ec4fb45e98efe3b1c33880dd0bd21dfc80e900c8ce303742f4877f1af639641b68bb1198619c410c8d93049209dc48183289cb303745d885e90efe35ec806907703421e847e189ae8bd31dfc7778d7a81bb17a42bc89f901ba18a47d740dd8af227e48568579148a27e4538898b121a17a43018a0f1f5e18f431f8c510596037453b87430e023fcc8018f07122e02bc1ea8d729baf3f3c84a4d739a8a36842cf823712d103762bc8a3514be27e450785e90bba3ebc6b986031ab2169c06e4cdf9a6a29aa62fc157030d15e62f48cdf0c521c142f48cdf0c52180c2bc89eb217a0c5c3f087a90f5a0b1c1e8818318be2b044f34c5f8dde1f844fd85cb1cb219d44fb85511bad15e62f48cdf0c52189c83987e10f521eb4163839d062e318c1e88183217e3ee486085790cea173c3d08c5ea1831f842e587a11ef628443808a6b128227243678e18a17f1f843d48f878df63dea72cc5cb1cb13866477879c98bf284470c89ae82e31c0484a81710dc91dee3bd8c5f0ee9337e66f89f30efe420266fcf8719bd42f661889f49f0f1dfc8394ed1802200547c34cdf8bd2180c7688cdf13ee279485dc77f186a27ea85bc1031fb322ec5484cdf8bd242dc30183170efe37dc7ec81a11d8e1e845608a248343174402686cf19be191c0d581a1194d3f6618b87a11fb1232600880150026232285cced50cf542de3bf8fb89f0f004c48f46f98df23e1a710c7df1c4142d6562822aa16714942bd50b18612085c4b645e98bd22ec47fa8f9314fd17a65d889f9215a17a2857cceb200e203c6998dc8a0db1ebc53b50078de64016101867c92e31c8483645e9976229c452289f9062e25c4511849514be28d42f4900714f640145408f8914d1401e5d889f91f5e32748024d85809a401a49bc701126d34de0508d84878b0f1469b47798e9a1de25acc7e91d3a2d6457e4f37866e040c0808f36980738946014abd86a62af25d3ccfb174d2ffe4768bfe849f093c03c50078b8e401a343c03b0d0d3f7e7ef858e9b0b00846c24ae380362b8a658c013196122863a188a081d70c2407547798d2a1de2123c24715a10a6e0ac829a9e7b0dfc79e4f938c523de22d3c3171f2515262a485a69e5b18bc796450181321402483c44d120d42b653b87a10f5e29fa855c80f101a2a4411a87f2a1531844765496d86e225b2853c2a905622ddc328875e9a930f646a450a596ce07c41aa8d4b073e0c7c06880c9126625bc478888b015a28f484a8a40815b363411581fb0de23554406871f015a1fca851c0a10146107284ac7010d1925c64b88bb102ba28d452f89e1141e40148518dcb2129428e7c989e0a143184484fc1b90cad08d639082350d3542562ee909501b9424e849868a81bb29ec1cf8a35148a29c44c5894b121a29a406e80c9063d420e2d58d5691171c84006869a81bb0e7c18f831d040607ec06e888b0de208aa445c80d11161fcc24d9082a10b1c7c54850838892167c30684f092e32ec40ae874d2106327437d908513e627e44f489ef13d627944e589fb0c1e0d5463c859f1ab2127484d892512be238484e89f10d1a07c44b8509d9826363400180ff1aa9426e1f187290f7d42165d89083193a1bec3a6815d1f5e3ee484590851add422e3d08a10a10b35ec1cf835516ce2bd418f8d4703e2032434687a1129e263c6098a6aa10727d45188a5b14162774802839f06aa0c7c33180c914822bd43a68e031ef6260c6098e0114c940165d88a76982733ac6c68d2f04552ec660987831761304e3f0840497633b44842877f1826420c0ae8f89200a403c5d890149f131c043458f890d1942261cf84f2a1074214768815d212e304c3bf87a12105304e3bf90851da205746099099211205748428c1321323b442a1908aa1331c0425c868ca1171dfc4d79085148e30c47e1ca110ed227ea609c77f210a30c4768815d1f52422c84b8c130e023f0a609c77f1da205748428c312116425c6098a72a12f150c84ac7010d161a34849c47b1bfd))) (q (ReplayFast.packedGroup 6 0x1da451e400b8016163a7f8c05b0f5a002c6a985969fcb1c6c59c4fcf8e7e1bb20c0c18103b53f165578d9a9f87167c5214fbd8f021faa7cbca3d190a26927accfbd146d3d5e14886ff0dc93c3604c809708113bbe146839897cf0bb43a44a9789622a5a3f5c77f17cd1b2e3f586cb207d2f9e3c18578937b291c77789e28b9f2a6423880928af326f43c685cf0af126fe51e8a1b14c63a0c4df48ef852e2f9a2e7c9bd1cae173a3f6c2c5044117a647789e285132b4414982891fca02422e7c9bd0f1a173c2bcc5790bd1173e4de85cf0fda2d122e7c5cf0c063c347a7cb5b14f13c364de8ef18fc21982777cc85135d3b06339868b1d77148403c45cf8b9e26f2339c68f058a1a2a2e7c7e10f5a1ea45a283c11cfa149455786730cda3fec2e781d69cf324144a18983103524ee47e893b12f6206a716c24904f925e64bc83989c4308940f882789c1313a427385230af5341e19b8d071ff135be6b789ee9bfb27fc5d589d099f71e844f24cdf80d20af265ec33f068e26c260ec7b10a5239f25d5c33f066d2e9e204839296b7413466649bd8f060682450c2e104f9198633087a889af11d4345424f997a089a0d0c1a10f1a09a406e41a18efe135c52081a10f1a03747778487049e121c7778baa89af0684777877f09ad1ce65688fe511a5135e39c8c1d0f1a03740d083bd1de22c9c26b86ef14e6284453e89c90ef22eb226bc8a10e7206843c680dd077a3bc44de8c1d002e2c9c63684d703d63a941e9860f19991ce63c680dd03420ef460e873902c23aec7bb8e49056e2d6c3d547398f1a03740d083bd183a22845d3873902b2135c10f82c5164d26f652c89bd14b933367da87be8e733ddc1cc807700e6089c39c4ba78f1a03741de8f57042a2b4c7bb8b270a4e14840af85e5174e311260ec1a11dde1dfc60e4c379896102260ec78d01ba06844508c1d17570a6400b83bd1d4a3bc41cc81591546135c7e28baa983b1e3406e824f03412e9e6668646849f0ef461e824f16b71e4c194424f849e087c1628fc516ad093e10a8b270e0e093a386c70d18e92b4e1dd807902b23dda47bcd9b11ed22863c680dd1142068255ac3bb1b520cac10d80e300f1228645084870eb70ef45938b010e2a1c5c0ac8c1d161639241498ad30811121e3808b26845f1a44077868c83430684117878d01ba29043808c890446121c73e41a1845e06843bf8a090f1a0374539875b0e3638847da87010dc613f4745475b94b230dc539453d882e106c1ce86530eb61ec20d0c78d01ba08bc29e81a0938b33ec32a85311cf21cb24a3c3a91bb914f638d8e211142251c53e8fb50e0214f24a3c8a10e3619dc38e877919be14f629e86e30dca3ecc148829915690686117878d01ba068450288a11422183c505853d158227f229ec701138906864a3877f16720684117878d01ba14f461b89c9144a2eb437789c58d861a2c23d8e8a83431dfc0d0480b87ba0bdc20d41a1834230dc4f1453d9c420d4e53e8f531a821efa0d0cb3903410d462b0853c834308bc1a883530efe30dc3628a250ba238840d0453d97da1d721a9c77f0a7a2d8c5b685f903820d4c067824b0cee24a440581228a7b30dc4d741a18a7a114c2c480c1034114f60268e2d09d614f45ad857a928f1e340ef80dc83430ddc02681a10ba2179c798813a9017012c40584689253126c34c4351845e28bc1a8894713fe28ac61b8928928f1c74494c77f146d24860f4824891431f4473743519c4228ca117cec10efe08bc4ad892111ba276c4e989d113ae27344ec89df13c635e430788a0845f3b043bf822f14d6298c5038f431fe22f42117cfc31d821dfc1a88a091402284450288e51252258c5068d510c1e251c4da8d970f7e2f4c3798dcb0c1e167c24e880f138a08bc54849c5832631e24a3c351140228247608a0d140a1dfc508860f20c2282c7e7901e924717ec2a1c1bd0cad0d467e18ec10efe0d44478896f126628fc51d8a4714861c742a1856116e61bc4379875d05ee235430a861315223e5c5f648d591aa196a2a1cec106a2290c51f877f148e1c747e18543157626e2243c4fd1e8e121a2a1ca3b148e28544918603148628fc38e8947037e17ec1d5865d0a86267c1a988e32019150e3678542928f28ec52386130c2a290c51f871d1a7e24cc4b788f117da1d743ac864d0ca21bcc7ac8ddd1f9e0f8c4cf83530835248e5218a3f186a291a243cd9b12450d467e18ec10efe251c1a88a59090e27041008a730c1e356449f89011b2e271439287230cfa1bcc3a78959162306e432d49c585fa183c46d87bf0eba2eb41f186f31bb9121e52c8a730c1e356424385611b2e196c0dc88d50e4a1c8c4ac82fb0de62e7246ac7bf08261d72243ca59143a29b47e78ba7134d0d463c680dd03be251c7e1877f0f1a037470188d515fe0d44307871d1ab2404c64a43519c060dfc2ee8911131e2724243860d0c220d443908fd891f33c34407435185fa0d445e9875d0dde194458844879c06356447c87210e3e2f4c6fe90070e9e203c243865a91f335645e98d3f0de62f0a46acfc3128e380c3bf88d5210e183c38e8d591582404c4748c9491ab3f0c4a38e031d821dfc3c689c51f9e3d3c307871d1ab2404c64a88f91c122352806c7570c9a2d8a7a7c9af174f03ec70449c59c061de47088a790c1e35644828c94928f) (q (ReplayFast.packedGroup 6 0x11f422982930efe179c64383a5048e38d426f80bb0f0a164c2d884db02c50bae11283390cf63f2214ac2930c7a054c31f80110cd218e4301801704ca05ec3bf87af1c6a1e1414a847d08a62a0c18186ef0f6203bc1ce816305d6136c6c042eb93be275c4ca8edd1399058e1bd8163052b297c4f089f9135a283c1ea8d6082c72a0c18186ef0f620e746be82dd1a860bac5da415382f6099414a847908de0a4c20285e702a6058a175c31d05d6409410089930ed226d20b1c295190e179c132817b08f211f4229829302c6056440f817f10da1ec437785b1060719ec175cf7f13b1058e03c848102c50a563bf863902f60a4c132878508fa18fc31e84530f5e243c20f8aa106f613642c984db052a1d0c17580a70606023214ac45308fa13642c984db06f611e4237829500f22a8c3d88ff3057e0b0c461803f0122246c13a830289b3354c57484d8852b11bc23e84530b1a136c1bd829514d2245c5e68ff2852b2a0c14a8f051b56228456642959506077404882951fe61bb437785e3030e0e7459481f11692350c33d8f7e96531a0418e89d8954318e4132841f0526243c3d7817b08fa114c07786ef0cf6136220fc17b052611bc3c2863f0c7a18e42e3881f15461ea407787c71cb63fcc01d428f86f609da132c41f052605ec55085fd0bca179c27e8989165238ec7c5889b1bd6165c03c80c1178a2ee4133808f0f0a083c147815d09763d340f784e504ca36dc8324bb985261dfc0af8f171ad20fdc5dc4bc5812a19a40b14b29883e1ce40bd4af78b4e2a0c4f04a998d8e3bca545c345204d107e31c829302f61dfc2c785970b8e243c7f684fd083e3e2c5519064883f03043d78603083e27e45078ec71489107e5418fc71516107c8104a8b93ae26544e98f791399243e3e1866087733c9c60b42939f261dfc1498a76857b31fc21b429382f60a4c23e83b9057a11e47a88cc885270af41498a8a89b33fec50342bd82f6243c23e83b91ea20a4c3bf85e7190e164c2f2906d097e136c26c8c49211e025c0398163002e1e141bd824913ea0af47b146738d6219ca487c17b05261ce243dc37119551ce67928cec87730a4c57b890f02f611f43c28ad10bca179c2cb815f0e7201dc1dc887b15322ca239cc7470a421ce4109869095ef1dfc53b890f02f62bdc23c83bb08a60a4c6438b271c763e4437782c5178a2a143c380c10cf631ba43dc3fd10f535b61448e9095ef0a4c4878a8b82f62a2c6438deb1ad9243e1498af702f611f44874a99813205ec23e8a990ce608441468f4a921f179c5688159121d2bde149817b15a2179c0ac890f08a62bdc73e87b10dde3cea149c77f052629da7bcc1c10692098a6b6cfcb0b2d2ee62008f051b5602341a78bb8852705ec149847d1f2a165c0608d870b8e18e458342938efe0a4c53b4cc9a0ca2f1438c4c6b836e37723e5c75308390a4e3e58292982f016c3d487ad118e0b1c38c42938c7e18f41498c16978b419465d8d6c85273de41494b758a2a143c32a48fb89521142149c29302f623ec71a8cc908a611e47a88f2b0b26055c26c84db00f218e43bf8c6b1dea0dec4ee8a411efe19ec37787b10f520e7415f82c305721f245e282ef04fe08945ba89929eff09847cb4cc9803218f42cb8fed0a1214846358c630f6123ee149863f1f4e3cac66488fb1efd3e9e0bd8597121e06147bfcc6d0f612bde03a8479121d0a4e31f863d0526305a2c8c5c70b210a4e149863902f62bdc59387b11cfa0f0423c890f0b2e38d47e5429398da0a4c7bcc7c300b50a4e31f863d02f63de446385091cfa366c1498090918f11e429088c70bd53de600c846f121d246607d834f1c6624626edc84f180d1f062b090311baa1a6c69f8699059e20342498b4082f73de40bd46298d3a2ab45fe417b8f0a18a40ae817b080a179c2fe85e51bb613f40a9c15315461f047f44f7982f618a475fcef709031c242404ddb84ce3f5c23f8dff212932de0748fac8ef737046ed462982f61f0c79387a90f5a2a8c0bf81850bd60a7e695859682f718a47bc877f14ee1e1c3148c870efe32dc31485e70bca1e147bf815d1f9a1dec7a885930bb2147c7988fd500e6055c0bd829f1f4e282c84082131d7d42065418053041a07bc1128c5d13e93f5658080790f620b0c3464fcd9a56425a7bfc629080a32dc2f385e515a205640af8f8f0f8a3dfc1c98e7d09ea3f327c7c38f15b21ec265bc629190e026431485e5189202543bf859704ce03041fe82891d4a0ff465b90809d0706e45f6477b8b2e163c7f685d901ca3b02314d0870c7a18a43c2877f02ce1f0c3e5877b0c723a0c1838fd49d0729b45208a1f1d06270a149c01305263e3c1c950bb86d63592843d0870f863c9a843d08718d61f0c856c7a90f5a016c70bcc6d1c2d425e7ce8a7713ea277420f8a0a98d71f5c63550878efe18e431487c320e63e742cb80c1168a1eb41ce908194ee41de541831f13b941ce66787ac982f407c60b4ce599ca0c7a836c5e50132025462482668edf1f4c3b74a97952e0052681ca5b143e340c4e1506194b62f1c50f4b8f971e265a82fc2410d55337e66f8e22a07f07044cb4e5b9cb6382280fc63d0c7e005280ec011002a00ea66fccf103b5228611e8c8c90db21b42f34303923a24ac64642eb99be0bac450428b85160c0c177500d9a561bb27fdc9a513e2) (ReplayFast.packedGroup 6 0x355411b8c5c8873380c2cd90130737167c26d88c2862b10345418e0315fe25dc4f78a5713ae245c6a383d50d3213743a8907885cf1034541897f14b227cc4ed83d518ba35146a38685070e246c2cf428987aa18f20f4c66914ee10e40b3840d03d21c6c334828914ea380c334837f05961ed42ee8e1114b618443068fd885131e143538aff08720ff40b3840d03d20b9c752871b0cd20b2c2d0859f202629b44ee8d45177e3e020f4ce6f07fa02645688d6d07821e9c1df82891f2233d4348809103d20e6c106831488731e14701866906fe1034165816701761ed42ee8d6d073a0ef454190a3087229b457881df0c223f62353c0bb0ede059c35387c78fa61012353c0bb0d4e1e140b3815d146a1f1c51880bb13d2426484a89d103e22d9a413c92918851f1e05d8a350f0a1a9c4f4816702ba103451587c70c1a25ac165892f0c2220744038a2f11da166c04c8a2d2122408c1a5892b0ed2310c7c6804708862e4c25d8a13009a179440cc9891e391f1e05d87c70edf27fc3d7876e8f8f1a9c3c280bb145e28d42cd82cb081a1b22353c0bb0cd228c231fc49b093a1a9a31ecceb087b3aa421e43878c1a18441a58aff1c063aa4156881315222d0441e814b070e0cd415287690c722032152c3a1082e0a941c44639902620ac03185f90b0e35c406981e316cd10f61568bed101e0e8420b438793ee27c4675880f214e30e20b3c0bb104e059a0b5cbc70b0a33445ba85870b42167c5598d8f0cae040c24e816f12c20e1c11a816a82cf059c31e863f0f0a029c6288401017618f431f8ed10c723c14009901f0022229443a80310c061f1c00e8f1b1b3a0d146e585a10b3e040424e849b087a02347ca8c1318f910f605d8ed11e3636741a28f371b961ed42ee8c4307ba10f23e3c0bb0c7a18fc76886391e0a004c80f8011114a21d401886030b42167c3e3808d1f2a235c63e8d9d1b960e1a3e3d01f0c7e18f4008801301763b4445288750c723c1430185a10b3e127424d88d3006235646218c8d070e31f43808e6f0f6239f43e38818870f040424e849b02062a54675876d0e421a6a0b3c1670f5e0e1a364c6c9144d0e1e0b38c9d10da1e141c344df8e02375a1c3c0bb0c06059c334863901ba404c3a182cb0f6a1774461890b0072137c5028a0111ca283450485a115660404081849d093625a455683870ce2281c3d28ceb154605a43b643879522239454189cd1e6e372c1c3896103ce36cc55544df921617743da80bb0c0618e416581670cd2037480988c309be24245218a6f17de127424d834b1e6d137e01c85dd0f6a02ec30186390596059c33480dd2026230c3a18aa1147e23c451d8d5906960f544958335066e409411b869709be02b44e98671147a1e94377890e815b28541a588f1073e13cc18f8d4b214a02c405686c714792a8601c85dd0f6a02ec30186390596059c33480dd2026230c57f891709b6180c6ac85a115fe00e43a1866905960d2c1ea83350202040c48d89db0ce2298c3d28ceb0dde1bb43e18559132714dc3ab491b80720e7c73f8d09001e2df46aa49178072136c52c490b8bba1ed405d86030c720b2c0b3866901ba404c4618fc30b3e28fc4788933147628041a583d512560cd46ac82371216274c3388a3d0d323b54487c67d0cf621445ba8e4a92170f541a58d4b1cfe355438f8698918724944f989eb0b3e168424e90b690db059c334863901761e1406e82cb0c06289c51786c993d227fc4b588ed20460d2c19a8337046e040408186c889b30d2c19a41678c7229040b3871314ea059c3c2860305961dbc7ca85a12026167c7018aff14b629b45328af119d61db42fd8bc10b0d059e3bf84d90c7202ec3c2816710da230c06e890b0176289c4f58a01147e3c6c4e9839f07aa3ad47e0899f138601345b38da1060e3882485c7851186136416586031e3624144c18a0b14da27d44ee85a107aa04046b948c39cba1362436c6390f0a31da26cc4d90176209e3c287ea8edf02ec51844d98c72136452044df9ab215846908dd50926137a26cc4d90ede19dc3c2831701760b2c3018a311286260c52d8a0b14da16842cf8ac11ab2127424d8ab302060404548882710f2034c2c48b7508d11f0e2d0810102062acc701859f15222074413888501a6128466885888edf18e452080bb0c061e1480982cb14622bfc2cf85a11c0629d452d8a0b14da29946ac8af119d61db624d8103020242ac4b486f303f307e433e46ed8ac212445ce84df9d06196a26cca770c72290426c8785017628c43018aff0b3e380c8098a0b14da27d426dc49d0936310a26cc9dd0176180c31c90130f0a28c452d8a41141629b46e5859f0b420d5424e86391482250c48280bb14620dfc16587b50bba10f64108817010e42840c985f91cd510e653a89dd06fe404c3da8a31120a296c5328dcb200e33ac5e1441f8d76417a181ca2116be299a14ac7ad1c2e1ea2149c76d05b61b92132ce1f04f104b621e812d087102ee3b780ba848f0134485417b809a09e20b1c77f01822c1c53b415392b638344ab40bb9f2605ec13284790176091c1498153002e0e940b1424782f609940a980bb08f211bc149817b0efe321c8328cbb1c762a8c46880e9065e0cac105837c82c703840bd87af20ca32ec71a81dd18be2a8a0a9c0bb05261f0c61e40bb852a054c00b817b04ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe43f886030f5a0ef43f887ad073a0ad45188943130629dc7848a6513ba037447341ef946e3c3c535405b80b600e47ef90ad0cbe1fc202dca7503de0c5402d90730f5a163c2cb8e7d0b862abc6dd43158c0600e47898453056b29e415a82e797a2282a15aca7914ca282c1f08a771e1242e20f7c0390fe207bc53d8a0d0696016c83987ad1852277a0f7c0390fe20ee402d90731e8a1eb42c785970dde0e7473e80c1155e36e42f58d9b071e36bc2da8cc3152e311415a81f103de08fc4ee8d03136a080453242b593ba169c1914257869226b2116c6ff056a1dd20f0c21b0d19062600a8f7280e3145c03841678aa230ba0aec9970e5e272a0a1c66309b904d617e822d1bc6106a01ccf930071037654f831e81770d146c68dcb19d6168c854881a80731dfc3c3876f017600e43c280dc810b2ec42c2403982ce0e6c1c880390ede27ac1cd8167010a3e54500878502ba19c484a89d3015b07c48444085807228f40b3839b0ede28ec0568f05017632745218785147e05744f58189144e24cc4b788f10f5e28041a583d518ba33fc2fe84bb010a285427085e4810b2a04231869703461f0201cc39b02ce1dbc05d81350e76057401c8701212a424c7c4403987361ebc1cd8167193a04d439d876f04ae00d40ae871b0f6a177457f81e121520c5401c8963141a282450385a3177e24a434d8239155a33ac0a1403995fe078418a90a906960f5462e82ad1d520e1c5378a6319d60b9c0428233074a00e2173ca6f087a0b9a1d2caff051613c43798d14862b42a44af89f313ca168c49484491881095e05d873b0e3623b44b5892f13d228bc34c849d104e1ebc4ff41e1862a29620b8c6510eb904d62ee80bb0ede0e6c0b38c9d0f5e1e142f284ed015a141431c8189074a07840ae84bb0d9205c401a803916ba26243da83150a7a2834503907b13fa139409a84e100862a0c12b89cc8a7b17743da80bb0ede0e6c0b387af0f0a32742f2815d0a0a12ec056863903120e940f086c902e213b401a8039062a0d2c29e838707aa0ab21c3c34b0b462bfc2248335104e08e434b83870b3d14f664e87850bca141425d815d0f5e02ec4fb89f120f6279c09a84e11f4a3d02224c3d507ba3f6218aca050cd20c541a586a680732bfc4bf8a59141227cc5378c8314c60d2c7548ceb00721f1c22e8585089214f424b8bec8f8f0cdc08087fd03d220f40a582a48d9313b4476896b145627fc51789e906960f5419a8f8d066e08e408086c912d218345ff844908a6341451684e108ae284a31cc8a1191a3b4400880130802029c046801d10ea00c4452834b1d521da462e83370b4642a411c8101104e18e401c476f82ce0e6c3308ef70f8a2d5a381c92112d907a6408880d0ff607a40808e328d4f08e419a439b82ce321c1cd46858fae2d1231ec2b705390e6e53b878501760e6c51889051286260c52d8a41141629d47848a6d1e3627746e585a31cba27d47008c5d1706299411c909c87371e1405d8a31120a250c4c18a5b1482282c7848a6d2152168c1cd89f507aa209c3b4833518861aa47548039000a18e22d1c49d17750e6e1bf8a6d1416296c3da85dd073610e611c83dd06690e6e854898312863f62145ce1115fe1d643ab8eab17d90a266ee875c83d32d043f981010afd00e61ea86a9113a10e201ac039006a168c49940ad8efe07a4627878702ce0a243e3863d03d21d0c05d878502ba0e6c5138a3b148627ac3d78a01147a28fc1a583d5066e0cd40568685044a3f044dc86a7051513865ae898910322fe427046a78f8a1012145c7430bca0a2c27e8efa8d0b17f404840ad87aa3f044dc834b126625bc47882cb012a02647728ff31a521bbc0b4867b0cfa2d7c2328851015a376c408466993de0f54502463d8f0e07a452044db8f0e2902144c78703d219a4520420595ca085c03c41e982ce1e143e381e9040a05741448f950736282a144c1670f8e07a41448a0d0f5e29d2144c0bb0b361e14353820501ba059c3e38e0302ba07a4165809905121ebc50489e5140a281c83d8af113fa04d44b18aff139a2a0c8578a911e5e34c2144c2890fea282a144c59b017603747018aff0596296c4c189f514ca29b44ee90af15e22a4408183e904a508160b387c703d219a450583b71ad907ce426820483d31e140b381e902ba0a240f9839b812a02643a187010e06400c7838f4883e702ec2cd878503d20374144816702ba10344fa839b03e207cc10c8f62873702640b3902d0d1d0a2635387850b3602ec0f480dd05961ed42ee8aff1c060c54144898714de27dc1a58c5d070e18fc2cf42898176166c3c281e901ba0a2405280a31c22257c3af834b07aa3b52144c5dd059602ec2cd87850d4e07a40b3815d01ba1ed418a8289087a380c57f839b0c2218340438387102d04d605d85e513122d7428284fd097632ec40c84e10bae04c409a832a870f18341ea8c43000a0e1a1cdc5dd0f6a0b2c05d859b0f0a1a9c06e8e0315fe0e6a21ece0312fe27cc5318ceb06960f543b48c5d066e269c112810302020e1c2cf84390ab2124429b8d190eba28744e082f1009a0dac13e443995fe10f454843159c062bfc52c897713de245c2cf85a315e236c2144caff05ce0c5421c82890142256c04d895e85131834308840d1506380c57f80871522205c26d828913b1136e6a38b67214e) (q (ReplayFast.packedGroup 6 0x4a62368015094a1b2201ec03d06e2038c0e78c22824b0dc4026870304f9042e10a830912d9042632180390c8d02e605c803d009a0dc409d80d901ce142c29188d710f607242528015078e04241fc842907e62f747bd4109807a21ec026837102760364073850b0a46235c0e484a5002a0c1425384a9078e04b43eb87e30f1502e60268371007a04ec06c80e70a16148c46b83c7169e02e403c82151e7d02e623684e709c61b342b490b30f6100f61b8804d025212b427486c70d9e134405c8e3b0212142c1e38523007a129c5a68329024a08541358079086e11b4085848909c5042e05c810b021212b427486cf09a204a4285816506e201343c383b1060a0ba413a80eb041601e401e846d09f63ffa1d8c991081612ac1d8839905220a6403c803d08da32ba285c37101c613560e78c7a89131224228851d0a76142a05cce3b02520dc402680b91c4604945a644d18072001a05cc4e9095a04a41b8804d012e041c0e48c7b01c602e426884d50976113c0d487451e6214a43fa8b0b15463dea05cc1a90e8a148c05c846d09c618e62928ed88a47082c1e38f3e89d312b40948371009a13a404b810b039241f45c4852300362602291c12906e213a40e48c7b01c6042c256804d012e3b1416e8215064e01e429287b089d3173c256812906e2013407380d901c6049429180b909d2139c25381108a47006c1058d931692004c08884ab12f913a605c846d078601e418486a6895b04a41b8804d0d761bfc2748991095a18e406c8789022113a635d8371009a2f540948107035207240478c7b0952038c27484e70a461d161e18edb00f11bfe120830504f91b262b484e482d718140b5402d8bde181401641298252173a353ce2d0113026404a830504fa022421b463986e2013463d84e909ce073c29185fd87863c8c03c45cf86e22d322e6c35b12b9159e358868a805b161407c865508a600b229ec1f10cfd13c632584e1948e338456044498fc21ea21a4c36d0bd1068650881c10c960d240d08a7f0fe2098c2248a37019e278c26ecc3d14f11126737866101b9068650881c10c9603ec2cd8349034217142c980c1023910f64fd859b07aa26f220fc32b1b5203a41628078880b078c16782a90476219c17f43a58f5a1d843d843918476215442c87f7010e183424b859e851316340be8daf154641a2139c7e51c4d037653a805b080a179c2f28273074a037452d8a650512183c52083911bd6114c28f8bcd1ecd0e461d285e51a56163c2da8ced078e1ec4173c6ef20961e247da428994ca10142f385e504e60e9401c8f7d1e8a1bbc144843d074a0b9a144c4050bce179413983a500723d14377904b07223ed2139c0390fe20a24695858f0b863bd42d7803914f241341394289807216fc82b85931892147c7a8817d012e026473e8f8f174d09ce695858f0b860b32095c3711845046e753831e80b729dc53a812b00b62d64139805b0256180c144841f078e03747be8c8b143e270c1a6811b1f6a2e2a20fc0dd0c060a2401c8f7d1d860edc51889051286296c4ee8a1f068a046c7da8ccd07de372c7a286ef0eae1d642b38ddc8237180c01c86b10f12330c520811b0b3e122c355822518960cd432383d319520e540b085ce877342a4523428996a6103401c8289078e29e47be87b116021c5c38a815915a63be454e842311650a2625e8a791efa3b0c518894314b6277468b90611a420d1432d85fb07360a247a287230dde258473c875f05563ad21cdc18f1b8909ce095805b01ba180c1398fb50072296c1448e11143e24145368d871aee16c452042898ac21d5c7be86ef1e8909ce3018289078e3fbc3d8847f1a7a3cac3448b0117b636e40ac8272851300e452d89dd068a0a247be8d171e8a196c58081b102b239b479580e50b1e1e242ec42898d6211f43478ad70b2d04ae02d83b9073629d4532841f0072001c206860301ba3ed451889051286260c52d8f7b14da0edc55d8d771386290431d863712e21a6c6668c25044a0f4c1f78305051227741b28b0b086e09f45a6812b18fd0a2669f90071b961fe4144441f94ca03747da80390e8a180c482898314da2aec4e18d77148218ec31b8c25060a107c1e387b10dde412c21ec67b08a637aa20fc0390d3608947bd83f31e8a0bbc37782bb2096231c38c43b980b603743f48b451ef90e963f485cc8737016c1cd8a7500721a543c4840d0c06404c53c8f7d076e28c452d8a65148241547618ab3020633641d289dd06ce312c5a68647018214ac2c4858708c617ec3e143a59b2e24146e583a50de6203c73c88431afd0e965f090051cf10e6e53a860300b603741c8c78905cf103401c8f7d1e8a296c5328a410dde2f848548e451d86336452d89430226171c50f8d170ef5016e02d860316b6037202dca7500b60ad206ec03914f1016e02d80dd007239bc3f8864b0c4a1d6c53b805b0c0600e45418a311286260c53c8a0b209a0b9c52089dd159a3acc6d0871b1a8a08942cf8ea9091604d435586b313850e1e02184cc81bb00e479387f10cbe3c4c7ef847f1e5638ac0ac8fd480b729d45328a7700b6037431586270c4a192c34a8603007228c44a1898314f2282c784904d05ce2904612871b0e461c945668ea90b42167c081848b066a207409a8857138608ec20f81e3062b2b9c50f40dd81ba0ad601c8f7a81bb) (ReplayFast.packedGroup 6 0x4963da8015002600443018609117210243d088bd07b63092003c011002a004c46b888f1ad236741a281251e16005400980110f4222f41db80150022004c0928f0b02d6001c3d088bd117204a461281251e160a6c3df86031d7d0a6e1e98f390e0e1ec2094c1251e161ee400a801300222b34782871310ce0072003cd9d0022004c00a803b132201a46d5800706e20e7418e831f03e2030413a842d026d001e0098015002236ac1b88d9d02d622e4436888f024a3c2c01d8069000e2d2c3d088bd07260e5414d8309053a01e46448aa30252134435d80ef0afa4172003c011002600544368401111e35a40928f0b07a6001c30a87bf0e3630946448432800f049420583d30022004c00a816b117221b42008f0b184a001c3df86030c1e3c1477b878909ce1c4c3a54007824a3c2c4368c25111e35a419a8dab06e20044009801502d622e402088a5007600c4034871b0f6e1094003859f0d2e029c35586b3086710cc4604425824a3c2c00a8013002200ec03487270e46029c6b18188800f1aa419a8337049620cc40e80030162215c190823b03e21a54003827a86130c2415b827482d71a1c092c8bf024a242c464803912ea21b4200890f132200e44ba886d080200540098011007621ec1b881370b8e0304687891e824b242c4648069007225d44368401111e35a400a80130022229401d887502d636ac01e83711b3a0d1409280c106421e1c0f88f05021209d407c802915d6109421a849b155a2e643e74125802a004c008890b119200f46ce81cf132221b4200888f1ad2229443a8031122e23046c281250ece247c3668f05017625c400e416b807225d40b58400922f00e44ba886d08021b1c092890f9b5605ae5f888d2824b1a544c8803912ea21b4200840d002a004c00888a510ea00c401e8125039e36143b3830d123e3c1400e85ef02d5242e01c897510da23de2008c0b11a71e1c78248c7802600540088041132216dc80d85ad12ea1e7c796462995d6125431448c3984a191635b8644911f1dfc785888f0802004c00880151e221e8477888bc917f1e14053488f8efe1e0c785864b0212005400980110f3e1e8445c8c251d7e22f2446ce051849209e73882c7110d206600a801100263c2c3d088bd08121e7c79c88b887f737ec1fd46878f3e3c2a1fdc3fb0126023c048847d0d0e01d403b871501722cec34886c70d86029c48e821d0edb35a446b8b27011a3f9c45e46878126023c048847d008200ec2bd868709ca171435884d10a0e30943808691183a3b9a2d4c4010f0a029c3c38f05007225d40148aeb0022004c00a8875114a03e424d8aad0d361c6c85486050f6a0dfc01885a9016a1c840c486fb0fa613be5aa86e2816b195432b89c51522157c41c888d016a13bc2f045a990ea229424d8aad0d3600c42f985f11cba0074390876c88671e343da8015002600443d0879f117a22e427388bf0f12001c21944e780e60a44694443380260054008878d080219dc020901d1dee16a4413843310321c4c273891f1e8a223c46448bf8022005400981090f3e22ce77b88b891431f9c652486d89463092429ce571179209e32581090f06005400980111182192c08480391e1602341f086031ad2209c48f902f0f7e214c433c71d0f12029a429c0391e16180c1a58c251d2e33ac1f087bf0d52356400980150022229443a803103121bec5938d9d1cfe20344078d2f10a6219433d867d10fa2f4c11d8301153e1c9c5b88d56904f005400980111ad202341a5864b021200e478583e10bba229443a86030b0220642da8dab03822edc20d84191b6605e430082ab1b29206608480390b1e1e2400384339e16005400980111182114c33d867f0f421bbc45e81f1002640746b4801500d200445938d9d068a080445f827904f60bc4219808d07c23b4a219c3b708661eca3e3cb711016251c20e47c387c20cdc3df80f10c061a6424585ac8f832ab434e477b962a03a4734476f86ca35923b0c0e91c9d1d6e83f89ea8e8b03040738587146d1c0e1b2906a8d93088c47b46a792e600e44c746478b82164a142c2851415190e50289a30ed227ba31cc79f134117f61cc8393034a21122e7ce511e7a3fe22b4c94d1471142e1f08a0289d33cf419a414f829e3e0a0cdc1830336076a256ce7d072912ae53c84a78f3e293a252cce319ee27ea244cfeb00f110a63788b0c87f71c2c60443f9891e124c54943058be6150a174c445093d0b9633e875910fa0aa41268e4a84d730f43d883c70fe1092671f8a48844318b477f41ab83560422097c589146d04a613e827b06120882085c4a908e2139205cc079160231d201ec03d021601e405c8371009a1aec5ea86390b9e036446b84a908da1392085c0b90d76042a05cc03d0172171c2e88371009a04b409482490bfa01e406c812f01d6148c800874484930dc45a683c706e204bc1248305086e0bb417283f307f234a47bd424981b2148c46b812f09a20f1c1b8824906520ba404b874b04d610dc1fa8f7b15460ec627d86e284930364291812f00ee0f1c1b88165209209ac21b83c706e209ac22087d708161dc47bb4129878e00f405c85bb0b8e17441b8804d04920c2418280790b9e0364097852311ae04a43c582e98fae0fec21d424986e22d344b6820b06e2013413e83c7017204bc0448248825b0f1c1b8830d1d99))) (q (ReplayFast.packedGroup 6 0x1063bf808d0b26092404b8f750081092634a859301d2092403b8e670af609f41948feb058a013c3d5878f1d8909f634a859301d2092403b857b1c1e1e5476240418b2603a412480e103120104107832906d21a543d88db50e1233847a7424980f20a6c3d8418988de163a053c79f1499023659f87d10fc202340538fbd0f06062472f8a38831333841248ffd0fba18e20c0c7bf0f3e1c7452840a7964e2cfc1de80a716021c54074841f033a1e6c3448598814f029c593818103122cfc59387df04fa1c6414dc5270b1d09f6551820781d2164a0c4cb3f0fbe1f8c466808d077a1e6c3cc85c50652107c02881eb044e1c1c14e82e304f9060659f8b270fa21f8c3f083bd1d4a0e640d287930656107c70385210a4e17947318cc3081105ae2c785930a4e1d1a053cb27167e0ef403b8793083d02361de87ad077a0dbc19580e31cca3ef406c8015065207ac15b87e30fa2023404a801d053902360b2897908120e52020c0930122023c4474015877a005200ecaa3164d00567568ea480271e7c50140118f46265a003c0071e16007445f4007802a004c00888df002200540098041011a235c6ce8007123a029c4608201111e35a41ac88a510ea0dfc092412986420c740ba82b30a9d049618e867d0cfe0c840ba82b317bd02d61db8c88814f30940038015002600443d0879f117a22e424384df043a0efc6444041984a00440098015081a1ed4020871b02d50106612840d002a004c00887a102521e7c45e86031d7e22e201dcb750b0900764478d69000e247401d808d06be007455b8f0a807700747858007123a223c6b480150026004446b8d9d06b22aec3dc8ac8803b00540098011003a23044478d69000e247401d8d9d06b208045e9831d0dde0e743d587d7011a08c46d0840f04a900ee14d801500260044003891d111e1db200ec03912ea001c48e888f1ad200540098011003a247c01d834d0462010420085ef0b0e030405388d7077a067404681f104aa0bf45f98188814f004c00a8011003a247c01c8975000e010420085ef0b0a114c612870100d21a442838077043901a63808dcc808300ec3ea8661184900ee01c8975002a004400988f2803b007400a801100260fec464803912ea1f5447b401d9a163092003c0411e161e1405380690302223c6b480b5000e02346d082370472094c0208f0b002a004c008801d18fa00e44ba88a510ea3514080896901f2100461280318faa342a00ec88f1ad2004c00a8011016a0104785803912ea001c046824b114a21d40188207003a06041aa803b0f6239c4377840100d2181401480f91b423a846a2810110fa18fc1c840698082234c785403b802a004c0088181000e02344478d6906aa0c5c103801d0cee02d401d8069073a35f4481831f082e106418e827904ea030417b81fb06f606c400a80130022001c046888f1ad20d54092891f016a092c452803b10ea00c44c8824702721b442e185b51b42094c1cd869508023c1411ec10107210606003801300220054092891f007626446ce8309073a08f46d5836b01ce04ec09b85c3030108f6003808d111e35a405a80411e160d8420c81c108021f5411e43099b3a1ec414dccb11849081e0208f0b0fa62232092c0411e1600e44ba81250bde10043ea82071b3a08f661e8c24840f223c6b48007011a0d2c0208f0b007225d409285ef080217dc2fa80b5049600540098011114a21d40188da104a639fc408884f047a0c842c481e3040e1e5c23181011192231c782423d80823c2c01c8975024a17dc00a8013002221d445285f5016a001c046888f1ad20d2c73f880f1086094c2f784010faa033c3888ac2824b00540088013024a22f40208f0b00721e8c4ba4125802a0a6c6ce8007011a049400980110b0e03042c283091182118c46483bd1f3e36ac5598bb704790c266ce821903390a6e003808d111e35a41a5812500823c2c2c080b50026005400888a5007621d40188991062e30943c2829b014e00742c38ac50b0a2d8c06884531b56368473f8239046e35cc7828e7318fa1c0434586910d8e09b44648f6d178e16e4200429b8fa61ccc01c86fb09dd0496092888f1ad2001c046834b016a105c20c819100823c2c2c3816f0362030400980150022229401d88750062264419a8337087e02c408a87851b56029c09b823706d6367473f829a824b223c6b48007011a0d2c0208f0b0b0e03040098015002202d44528875006205d40928335066e06540588785014e08e411b829b9ae214d4577423d9e0a231c2004125873a010478580b5000e02341d482ab1b3a106c7cf8dab038239c420040b580823c2c46980411e16004c00a8011007225d4003808d114a21d40188125117a0f741ef8c250f0a029c57586610faa100407c80291816181431f849b11921a6c05a85ef0b52247c1fd8c7c824b001c11e4041824a10040038041014e0a6c0c48015002600443d08852853702341f0888f1ad20d2c00a801300222294018871d02520cdc3cf81950d321a6c29a859d0472208a020c0070612010414d416b8f3e05ac45c40418f6a102435087b500260054008804100d21aac38d87490f121e840948f05117a180c30c8b5711650c2600980150022010403488c2824b049438d800705371ed400a801300221e7c45c8c2502d73cd440c4125800e0494094cbd10119) (q (ReplayFast.packedGroup 6 0x23a0b0c161011d02be057808e803300640b24017802e05921aec35d1d111a962f7909e8beb17d422f85848d4717d428785848d0f186c765464794aa29445268a491bb2285a322cac1142d190617189e482af055c0474635841a402a319c7a11f5517a63238fbc8ba325e400342218b6e08822d9c59b0c9618142e88f5287db0fb435487be8b5322042504421944229bc325859b1816294401c8f531581025e3c085b30b9217a42108a512072025c0778aa30221025e2e4842114a240e401c85e90b521e0404b81108c330e746a645e98b92163a2e8c03914a116a62d4842114a200e43c087eb103e29f43d0811113ee2a8c65f45cd812a06922d4c7810b5216ce3f58a5108431e7c3bf8a7c8013002421045a98f0216a465086bd0cc229d22d4c5d10fa229f42c7857d08f23d82040c08101061caa2bec5c90222164c0728d4c8af706fc32d45738b922cf22a7c9cd07c2278a0edc18505860c9c1e841118a9e00e47bd84b31f7a09a42b987e103be282c08885b30b8a1e0453a8a791482345c7da860f11a904462a780391ef609a404685730fc23ef4259858f0b26114c795815902c2057c6d781db0af63d7c3c18781034229d45208a6d0ba6287c0888ca68af711fc5808e8a8ae73ef400587ad0b9239f47e28ff08a9f1dfc25545238f3e285a278c7410e86001a0ecc1d9146d13be0a88c4b072a06a42d6436f86de27aa25dc79f137502fe05f808e896712cc3ef8da31f0e1f7c6d184b30df600e425b415d82ba27a225bcc5b13e912ce3ef87a887b3257c492808687431afc386431387ae0f641d083128963195c6358654860f0f3c183448993a6339c307803913c511464958a4c887b06b408444359ce20f3c580888683c31c5c0f044258c661092219c54d02110c4621d844105be0c42216ce7d1911109631a800681bf1a2c346847f08ee085c1068079011e037c2c9440f920e151c372440b8e6a1cdc0034401985636e21fdc0cf0de61624067835b05e619e42e6832302f239ca1edc71f1b221d5a1e1c7f708b6203a1c5c6cd051d0db637285470dd506865308041144a29cc0d083498fd613c20ecc5ef14a9068602085c9148e2894539849514fa29842b081d90b1d025e5518be30a3e3f5469540418d9e01044f1838b069228dc3c185c51c321f7c3f183c30f0206840268cdf012e396c2c741a1869228dc2e286cf0f0201044f18e190fc628443ef8783148e0e2c53089af06da068421e43c3808217a21b6ca6107b6291a1a4c3490b023ef42c087830d9e01044f1838b14c2295467085ef078628443f18ca11eb10106367836d011a27ec02087810f3a17141fd40418f061f843ef8401146e1e042e28a7300822c4c65d4401811a27ec3c0858107f71fac67c43c38b0210343c087eb0f06291c36789e307160f0c65087df07f603c42d043fb8ba201343678f6d194e00644c28097097638221e1ca5514c217bc7df438b8fc2172c70c42e5a00e1bcc17241a587320e4c0d2840886171e7c53c430798da1eaa177c79f13c5093e2e08f030b26360c121c0df011d08f62c7859308f236bc1da839483a70a641cc41cd8fde074a0bdc47d1531053e00382431dca1cfc177412d858a087a087ca190c122892075c7a313d101be1fa839280b70fd4003401581d604b400a806f154500561b283c706562c8c3eb836501d61e041e3809101c603642918b0106520b148468f7b1c92005402d85e4802b00540b28095049d03ae59187890fae073435d80510d661fa43f383c701220d9437786a506561a8c19480eb01da07c4105817b0bd6179c2908b5d211a330c2a2810f00f224e40a741cd8fd21f9c3eb83c701220d94377878906561dbc19480ed03e20b14105817b0bd6179c290908d1986151408780790a0a053e003814f11a105ee670867d020f396451e409186ca024c29385210a4a226c1e383291cca082c04788fb08a2163c02884b10966024437f8007020e1e047ce41078fd207345fb843a81230d941e38e650d723a742ec408f811e0242049c36519ae0f0c244409181260244003403f8df61cc435b803f0eea0c2c3b98eb9060e1a5453f86e30a3a01e43c4823c807f1bec39886e30fce0c1c35b8a7f02f62fd43bb82f1007e01d41c589e31d16041a1c5c07520c9041e50889fb0b9e41e201fc6fb0e621adc18386e302f62fd43bb830b05e23bf43c48a4714fe1f9c508834b0dca01e479984fb09ee338432087b1096e001c1ce8645047e0dcc01f8f8f071610740d881af020e3ff20bdc3070f12291c53f87e714220d2c37d87310dca298435b8695047a0fec4d7804d08020c2c27382b70b9e325c0bd4401948e1bec37180791e66147c28e8ce1177a13921fdc6fb0dca1ec415c8f3307b72fc452a423d847a1ec403a83cf1cfa173c4de423d80ea291c508834b14c2092c4c7894f122201bc4f18d450f620e7473e89fb09d22e34006800f047901be03a8cbb00dd0c1e3f286b70e620fec18383db000e15b437d877287b70fec18587310d6e102c200864507b63a02205c6fd0ae61dca200c3fb06161adc39886fb0dca1b8c3b987b306e6147473e43fb8d6e1cc464043db985630b21b7c7a10f46291c01c8a38851f05ec147436998c6120a184c1fb00060bcc18e81751a010b8e3d087a30567284401c8a02853b1b1c85d427d8d8e2c7a124c7510839) (ReplayFast.packedGroup 6 0x1a2c1a0c40f0dd502363c985cb0d8629e43ce868d0682023425c8778868327242598a7d0f26172c3618a791a161f8c50882fd0f3a1a2c23d89e3085a0d043b3479d9a6a172e3c085cb14e627243ce89e3096629f41a08fa904d228444e482fd14d6278c1008e848f3b1e043c1879c8f4b023415f479d8f261e743d2808d0ef11f0e0738e650b2a11e41dd47a59c761faa3ceca470f3a28444e48a73135e03ec1a38be48f3b30c453c479b8b26163c072879995462f3a1a4c34914e51e562298b6e8ecf0afc2e787668b97172c3c9ca250f0229cc3c18a47092a331a3c7c677144a0a5c806871b0e7e2ce4539477999f20afa2e5c78114e6172c7788a788b971a542e582bf0fc2002c67c476f94f21dfc67c8ef102851d2e669874a8017002c3f5476d9d12282a3b3c39f082d1d863bc8a728eb71cc437247498e9225e42f385eb0a8a001a3a4c15f15a91cde56d83968e6b1d5c3af82a905a61fe2159c6050c1e0aca395c72b160203a41e78e4e8e571cd43958b088e6b165c395c47f20c91b3659387611601154e30385f10aa61952045c0770e2a022a246c9b1091a278436689db0e561cd44ea89b10d9a26544e68cbd0e6e275c5f887418f0e274a39bc9db139a1f5439b8fe313951cee3ea87378cc2277239ac6cd13b612344f089b100721cae2a78fc08d9b1b343c282ee8d9b275436689950072278c45389cc8d9b1e244e9448d8f0226c44ed8231132a273465e877f0f06153c24689d28ce31e8415f46678e424212318c34f024517a60888a768bab18b431880068a3337dc15f45118e3e1d3c47c83568593018c28c8511078634ec164457393960afc54789f88a7f1c9c57c45298b0e16145628e74897f185458842bf8f020afa224c9eb0c0a3eaa1ecc7830ba90afe3bf84b313f627cc4fb871d07e227b41ec8c4d0fc227bc4f9905b057e1e0c3ad43f18f3e27ea1ecc7eb19c62a9a1bbc9e7181627aa15fc7eb056a42f4077c5c920720ddc088857d0b1e164c7b78aa303b60f4407782bf212a09fc0268d2a856b15cc3f5428999c627ea135c6cd18ad050e0a181bb856a12da0a1c1bb13f6050c44341bb8946050c671844913f209ac3f282670f620a244e581bb0ce227c20ddcce30286128c22489f904d61f9413387b10512272c83284fd13d206ec2c2845308c614a42b789e685130c5c63184be84d71ea40a1c4a3154605a438089f10df61bbc325828913f21cd413587d5028509ae4fb89e50cf619f44af892513f6173c13383d91a0e21444f481950a36119460141438dde1c044f8828913f21cd437d89e5187a272c0a1826b13f5050e470895f124a192c3cf8267028627a2144caa30fc21eb40c2877f13f617a4671426b8f5a0e7461e88870dde1c04551818513e2272c4af89250efe27e4541867d063e19ec2298a9f0b2e27a20ddc6e111c2257c32581bb034619fc33d86ef05621d943cf888713f506ee22984630b0606ec4e5826b06aa1caa0ddc9e711c2257c3258c3d1d9e128c3ea89f713ca27ec671879f037605a45518ade83771d942ff86f305f6227c3af8759112e06ea135c26b063e1e7c1ce8e7113f509ae08d88e112be192c4f680391ef609ac4f884df05121d941018e950cfd0a2601c8f7b04d627c44fd811b12be24942c38ac50b0a02143cb839d0cfa1bbc3d9828919360fc226fc6e119d1046e068811a897f1e841f889e888031c743e143f199c61e8422489f920ca272c3da8f7b0fd227941aa826b13e21f944fb8663200e192c470895f124a1e7c0a186f10cca1d945d4808485131e843f489e50c96180c1ec426b89be323c64442678f421ed47bd8ce304d627bc25182670f621ea414483f109be11fc6ff81db0cbe164a1f8c7b1073a1ea411184a313ca12fc7f6840109fa0d541f844bf99b6164c32f8c9a880303047f6831f09fa0fc683289ca8513165c2c78f130b86199c14485e684cf1bbc3808709154627c4200867b08a6165c2c78267030a197c3d6426b99c61e84470895f0f6a3dec3c6864b097e09ac2cb858f01823fb427e89890512179c30186fd0dde1c04551874113e205a40c28f8b0cfa1eb44e5853f063e1fc4101840d075a2dd41f8426b9ef61e34229874104d61ec43d480ef0e76272c29f839d0fe20c7457e842f03e211e423f805104fe3e9225fc64b19c627dc3da8f7b0f1a1cdc2cb84bf0b26114c4f385b50ac227ac3078b31099a16840d8804301e204dc39d87418dde1c047b8473b8f621ea421587f08e6f03947f68aa309fa1bf67b3885c87b327bc3da8f7b1d920f843df840d0e6e272c4f78ce30f6a3dec39a89f71d861d044f886fd200e1c8c1f088e112be249439d885510b20f6476a80fd031a386c1e1474189be32240f8877c8e771c741f08e971daa21f45e9823a8e6f27bc67187b51ef61cd4470895f124a3b3c25189f713ca173c5e8871b0e461e943778701154627c40b4867d0cf6341c74b885108a621f47c589e91ce6119407e8c028e6b0d2c395c4a313c91c3629c82d316810a1e14381e6878719f433d81fb07851bf65418d06826b0d1c09a46cfa0c642aa172c06305c9068625981a08d9300e436446bd862e3392170c03917c50a4e17082928d731cc45f54579807215e20b2c73b0dc503866188110811f0384047415582aa023a0adc15b011d035e06b808e81b7036c04740d981b2)))) (q (q (ReplayFast.packedGroup 6 0x2c9c0dbd0950e021a2c773851f20c906ce125809f02a625ec380868b212a103c49885dd0dd61a9c28f87a112be24dc79c415382a606863c0898a82a70d340d089870cee092c05180a502a5068604f824b0966262c0d087d30fce263c4b1835f014602841f0841a83431cc437d86e50dc61dd43b9822d05b614741878afd1141027e0d0824b014602943c08789131625bc1a6809f12ce1ad44c381539c221d7c0a986ef0f6202841ce83c70492258a04fc34d00ae016403d807d00fe015449d824b013e02940a984cd08a6118c4b5859701420304073826312a5068635889670d5a06844c380a3013e02946ad84cd03e2114c592869083431abc1a6898a833323ac32b41918a063a6c003412b86ca2cda030c7d1025613f428183b500c2001a06fcb1300f102360ac874880830234020819101be1e043f5876e8323037c3b7819114d634d404680df045e083410b824e8323037c7e885c10cee04446958f6b1ede36e4821888f0f1e291a095ce990d91037e3c0819114f204ac046819914d61b1438080de83331e0c5398191096629e4095808d0cee010451284e10b1e34ac2f285eb1ede33140ac8ae10f3205820c8c7810f060234530834900822892095c7810255051e3308c4c8257051c2e4812a828f023402083d90b7a02343c081a0825729cc4d785810b8a2d445fd8a2481ff252c4868a9281bb0a041a040c588d2346c250409d958a16146e58e72812305841cc406182be2b3a027c5590c0e1952022c4dd008a0f1c3d886ef0011011653f8a7d146e278c0278061131e24444a78009008a0fec4d74061946e19dc0f78588809f278c51b8a6114fa263c48880cf0b0626bc004867f0de608046998805008e01145958a24808b002426e8a7f14fa12f40228a3713c61bc4206898f12223e8c02785bb012204a41008061139102464f18df700c30dc40268de10cc9013e4f18fa3022628dc53c86f10de61bbc2068a61131e24444a78a470772372c214876b0cca33bc43880c118ce2d04165897114e6013c0ec85ef1922205c0038df7039204aa027c585010a14a433c83ad04660a0c0f34045944a01140048a7f09ba29840278009008a278c3778a7f1f461ec437e839d08f23372027c0f113c629f437886f3081a263c488894f146e013c2ee80610cfe08040fd85850bf634cc3b588550b120c6440b833904a638cc11d8f2f07d21fe43338adc80c3103453e80f10de219e44f1898f12223e8c4738253070604a2027ca3713c6263c48881d90b0a19e47d18cf90249011600486ef1db21372004ca7f14fa19dc26e8a610cfa19ec0f88453008a05a404e85510ac21564512800900c2278c1e38091135e06f432b80dd009e0314670404f8b62013a06ec4dd078e02444d780cd146d013e1948365009e138c27584af0da501864c7894f18e20c5c512845314c228dc06e8deb0bba0184530898f129e291c67080f919a2195c3bc8467036616ac69340dd94aa163c39c85c70c06150c4d7400994fa1584512816900c2114c53f86771222253c32685f30bf6295451b85970b1e03146f585c713c62f2452388cf03f633440578008813b05a402f8a7f14fa19ec229867d0cee10344c7894f0ebe1d5c169809d02e617cc2fd865b14aa28dc301858f018a278c67682010b6a0bfc52388630c221c32062c3c71a9a037204ec7570ebe0b4c02f867d03e210344c7894f0cba19540de81b30a3626bc043886b05fe2f4c4f183c701230d9c3a28330808b29f453f867d0cf613742068a61131e24444a7804500c6145422d850f1a7e2dd432e875f0a3606441698961103a021c43582ff03ea0d8c12687fb01e60ce2022ca7f14fa19ec229867d09ba1034530898f1222253c02282010406272439a880d1022203c2a885610ab222044038a250096024451b845d153e1e5c2c385ef0c9a194c04e8a47018a29cc35d84af09ca01344d7835b024503162d58b411042051c79780fd033102762cf85a101fe420c25040918ac22894488898f10221b9c229858108ce165c06080911e4a26ba048c35b1222253c09181b70ca2377466885ab0fbe291a022ca7d14fe19f40f8867b09ba29844f183c7013a01142228c19065226bc1b28cc70f122de452340458b02263c488894f008a0cf41b28367139226bc0ff82f9102203cc373833908ce09345ce404583e20f1c2c0840d131e24444a783310182039c04889af10221b9c23385610e6a0be4079804481230f1c0f882a903fe1d644e487b101220d943b0833101d2353204ec9e309ba0f1c53e8a7f0cfa07c406281ff013a2722062c67b146e11745af867703de278c33e898f1222204440383c7146e03142068a61131e24442c387e313921cd4025803d0ca618c44d747e3878e28dc06287b103e2263c4a782f90fc626bc71b83c5154606ea3f1c36301e62e42062c1f1131e253c060833106ca0d9c4e480c5135d1f7e3c48a728fa30fcc80b84fd20e1172e2e5822e8f3b36e408485e48f2717bc2c247798942346c23346a58c161a9226ec7790fe213723bcc7f10ef2278c53f90350f2628dc4fd8a1114f2342c535839f063e03042cb845311691e4e4fd8a11073e0c7c0648d0d142227ec53f8d4716ce263c4a7879711691de653c87678fe21982361c2c3030a01e22e5c20d042e01e40ab85e6897326ac50687691485103e84a87011262) (q (ReplayFast.packedGroup 6 0x297c522903d0c0a00e45294013977e0a0c34c400b8966002c3bf80410f3e294467187830f0229340098ce104d21c7407fcbd11405029e3228a4c80b3190c51d40138026128c0884013814e004c005877f00821e0c3c680ff1472142c3f080590a1e27545cd89bb1942144664289a08a1f1dfc020800b0fc203ba07fc77f0f3e010204bc21102ad004e04b800b0efe010407f80130efe010400586390efe01041f08c8500161dfc020879f13aa1e843d240ff8f06002c3bf8e610081025e3c1800b0efe0104730877f0082002c29180ff014e1b2c04b877f0ba60102053c00b0efe01043c080a681ff002c3bf80410f061e0425980fe897707640ab40ff812e029c38e80ff140226d47cd89fc81ff398425d871d04621a7c7298bd0813b301c33f405580aa03fa01ac03500aa0272275c05519dd0b2601a80550591138e02a80350a21138602a80350a5112c601a80550ccd0f0e02a803507850b9602a82e4862700d418943fb806a01541fd442980aa10a2257c03500aa42d2184c0550611129e01a84b087f300d402a83f889030154314412580aa04921bac055006a0dd2220c0350f8d10f602a87c0881f00d402a8e72872300d402a83908253015409443ff80aa00d448c43f580aa392a1ecc0550c7d07a601a805503d10f1601a80551ad50ed601a80550c4504d602a80350269021602a803501090ebe02a80350dd902ee01a805501750a2e01a828a8707015479b436380aa42ba1a8c03500aa0d421adc0550d9d0d5e02a87f8869f0154697434d80aa3c621a4c03500aa32521a0c0551f710cc601a805517d90c6602a8035153d0c4601a805506ad0c3e02a87648457015401a822a861b015401a8c4285f3015455e42f580aa00d441142e180aa00d460142b780aa0eba15ac03500aa1e5a159c055006a31c2156c055006a390a154c05512290a0e02a896884b30154699424f806a01546aa424980aa00d46ab422f806a2582116c0351bb9088e01a80551065087601a87fc843700d43fb4217806a1fea108c0350fe507fe01a80551521079e01a80551039076602a80351681075601a80551001073601a80551025021e01a8055010d06ce02a87fe835701543b5406580aa01920d0c0551021056e02a880e82af0154406415380aa25920a3c03500aa327a05fc0551559024602a8a94801702443c0800a81231e0c3c085790122171458981110efe0104338815302a1028e50282b31401024608881470f061e042bc8701045e02441118a9b0f3a13f403c80bf01d2084c05181570356179a05fc7830f0215e40a3870101222a6c3ce84fd044608bc05f80790efe087428c8ef702b210f48284091828e1c04117877f042e086c15b821105862aa40488518828f1e0c3c08579096604440a387910b1e34ac17085eb0e1205aa0a9c3c1011905462408078817f172c10b820d0356178c03c8243017d00260048a6a807b1fd471d803d008b0f1c1e28d4c807b00f41e3804506ce1e844fa8e37169a07c40718eb118662992022c78d14f21c4c1e38367008a1d145a64045808a322453540ef987a129a070c7a313f500f63f483c7007a0d9c0ea8ecf0f5611041608310814b170c3ea88271ce241142c79039199e0f4201ad063127e1e2401a400b8fd617043f0800a8147055c05f40a187fe0e4c1ca815100fa2a8c56386e2813f05446a6407f8912275a03ec2990522056c0a884fb00f1016652884b314a5012e49687ed0dc9008602a802105ea012a019c055004200cc40d405580fa01544c5809f12ae028402c897301c204440a3807f12a60ad42be85c901de39f43d385930f363d1c06d407f80fe25bc02a898b00b225cc0508111028e1f844bb87dd0d4d016602a80591315028602a898b00fa1fac4b980598efe016203fc0550f06262a03ec055034101ee40a87be80b31e7c4c740578b2e11fc65d832e80ab015402b86a70f46257a02bc15300ab02841e981ff12c60fdc4c783f307ea001c3c680550f161e7c4b980570e26261a02bc0a3014a1d7c3778c91130501560ff8963013e255c03f807d00f6016402a80570f1225640f38987061a260c2058f5703b218b42b68f85039a2f62050c0a103650766809879f0c063bdc4b941bd81e2094a0d9c1bd03660ab44b141b3876e0e545a287e70fae261c4c781e712fe260c0d981d883ff06f4156419182aa01e2050c0a1131e1a9c3c3896f0322221c4bb86052025064637780a3014a1d7c4c386fb1305028605080a507c2258c0ff89770cb6180c30487bd12e6179c0ac85e503220ecc75d41918bca179c0af80a300fe01f403d805900aa029402b875d130e064473c41ff87c2258c3f48b44837b06f41a58962837b027c4ab81bd130e07fc3eb898f068a256c1e38e110e3a25fc00ac0150f6107fe11683c703fd08b60de89870146029459287aa837b06f40ffc34512b506f60de87db164506f60de834f12a506f64c78153013e255c01e896700fe01f403d805900aa015c645904f127625ac2318d88813f027c4c5834d0379027e04f877f131d027e03d807d00ae01fc02a8059013e2564259898703cf1c7470841d98f3e25ca0dec07b00fa015c03f805500b2027c12c8958813f01fc03e807b00b2015402b809f1cf106ce1c98297192639dc0b0815f152e001c2938c9082a71e844af409f82a625ec04f87010366) (ReplayFast.packedGroup 6 0x40c7598ea903ce073474b8857108e089409a81c50d5626ec11d841b0d66078c3a8867d14950e2e31687a113da03fc0d68c55042e28e4330865f0a16164c56689a10f36036a10bc2170c5a280c1c589d5001a0ff672b89ec87173b3c10bc62f14aa18b450183e10c0616f20d6c60307a606b41c58099042e0ff452a86490b7b060432243fd87161f241fe82ca85bf1e1452642cb8c5a280c4f6800d0c62275210bc38b07a6184452985bd0f92085c50b857504d61e144dd8fc11499085e3088a5301fe0e2c2de87c90c5e28e43288a4b07fa27b43168a0306960b7c16583d30c0623d425e8b8d0206040410b866713761adc05346678c5a280c4f689410ca73b3c4ea42179be61dd437780b3042e2da40f346518df2293a2dec62d1cae100a1c5c1ad0c5a109420440ff81fe0e2c52a45018c5a280c21a8e6f13aa00344f644f78cc2293a07fc71b0c0618b407f438b884a1d0c52741918d0a06ea03ec297052201f400384f70a0206421c4c8ef149d016e1f9805a86032c0c2e242a782020a0a0c5c0f703b1052e1ef81fe81bb1e1452a40b390fa0cd2006c3d50c22294c5b381f106aa0e7c18f800d06fe39fc20c84171a1226ec17b81bb054e292c84a870116de1acc3638a4d142e02cc06e8388816705bc0c580b3029620f441c81cd09622be2153c16f073e23d40fd8301054e0e240c580b3029620ec41e8837042e06cc214845b0cf50c063088a5306aa23d4430885f10b606ac214867b08b6085c0588b8c801b29441cf837f0c22294c1aa809b07aa0e2c2d98b67063e31745c68e7f082e003412680b1022a0c022a3c75d0eb20ac4289815a871727b41cf861114a60d543a6838b094a1e142a38a4d14920f542d984391f82183473f85bd082d0e2e1c58a490a8f1f947028a4e843b0874423438b93da0e2c2cd85468c8b1e2452645478c22294c4f6839f06aa1d345b3831f1a960f5462e8b8d1cfe105c6b0824d001a02c4180c105060221a441a438b8c22294c1cf831707aa0d2c20688f5147235245b3831f18ba105c0f88d8f044a078c126800d05e226ec1c8838b0c8914ee308834b14a5146e1a5824305c1097e44e851b18ca1d5a121c103066e05ee0cb85a082171ac458f87010a7605ec23e86b10ce62e7c08582430171042e0dd8d870b8e11f429d8c050ce6194c5cf8daf02f623ec5e4810b0ca231a42a383970f0a2f9a085c53b0d6211f434784a90216097c35546538d621c2c58f4651830a2e7a326c6030e72338229dc7850d62361c58f8b0108fa165c38087150b8e37ec34780e912621b0c6d783991ed1042e6fd847d0d622c7c08588fb0a7642ca323c58f0b2611e412180788b1b015c2c686908c7f1f546d3445788ae19ea314c5930b1e039423f8fd48b670f7c1cd84188ae71d442588417031e10722a9c15b1ec913461a5831f1cfe094c65c81a10162373a220c0f7055905e6329841d02f21102169c0630aa634fc378855f0be21d7c32a865d05a6182c0e082ff08e7021c435444d9c8e10ae428867c82db02cc0b6814888432f2455242d18ac6019444c4289889a1a2a113c3dd03b10836328841c825b16cc52e40978192034404b409398761d3c5af406180c208343808aa30e0e03a465b85970906006c049812c841b3b64030408d8f5e128c61887131e8a31cc3808aa30e0e335c0748093084606741138ea480c31c4c2518061041a0edc04687af18623d14377879f0c8d02360468d4c841b0184618871304ce3fd205ac3c9085e10ac7704061816a01443d784a318621c4c0308277041a1bbc3808008841b30c43d7871309463d12030cc310f5e31cc251871309a218e400486ef0f6201841e4842f08563b847d440b58f5e128c618871303da083405a8a61144a29cc5238c111816114c52a859701ca2a8c03082d10df90836521842114b902d638981ed016a273c4ed8d791672274a05ac71303da044c6188289041a02d450d879f0c72134450b40b5986202d4534879f0c72134452940b58e3a1c4c59c8267016a28f2106c7af094630c43898a7114c61c047a2820c8513128c20682891202296450e8f55147e15845e38b3102e6367c2398725045e13ee0c685a088e716848188d3f0c510a26251871d051241d450a88e90b422bc458d8929017d0a2638e84a31f6e1c743d78c3109461c4c2e98b730dde3d1476f420d98621c4c380863919121b641ce8afd08fe2dbc0f88ee7041a13ec2cb80c101b62a2c19142778f5e12920f6c5b503da16d42e087af094630c47a285b50c9a1ebc31f828883db17043d784a318621ec42c98f45073a03040f68df70ae507b61b88c7318621ec42c78593085e2bf4239847f0a3e036c3758ee703da09dc3c486d08c9b19343218d4d1c522bf2326c7af094637da321c0e509a918fe81c8f6f1a9a13f457e4015878e005231cc7010d1611fc2e542c7830a0b1c14d807886b30d6460d44d586e21352318cc3d149d11463c284508c5b128c5274629831a13aa311c72303fd18463c6800b14a5042604c80950211178e3eb8c3c8b972bf464445c98ef62c122e2c08f0b25170681c8aa28b6716cc52145bd810e21ac180457d9052068209cc037027115e635483748adb3b9c348454383b23852294c1db0d21148e0dc83308a3b275475289ec8a33082c095450fa08229da259c69b14e509a63908fae8223))) (q (ReplayFast.packedGroup 6 0x22840c040bf817e012c524823d145206d41db8695008a275447a878719660e541c98a5514a2050438e8bbf04ee1efc7618a4f07de324c5ab86990d362aec03e83331376353c1fc8a1704c614ac2ac902b1f75098e0258a4911ea07fc04883630886292c0aa826284ef295438e804b149223d430a8613149e1a6c11c81ff06c609ce6448a4a84c71b1c05c40bf836a02fc1db88a1149d02fe527804b14a206d405f868514aa33840c040bf847a28a451c804b1492168c0da83b706fe01144ea840d11ea05ec0a380bf14aa1f5c5798a4b0d360d8c16a81fe817f28e40258a49081a05ec0da837f028e24a42d188f518f202fc34d423d836a1c4c528868514aa1c7402588f50d361a64245823d1472338424d8e7b017e168211eca4f0d2a01840da868514aa1c4c02289d503da16c40de818107a608f20dec61114a6180c3dd81bd0b59084e231856115ce19ec10082030b0a13341fd82591e4107ce4b880ba836b09dc52741678e3e0c42022ca4f02ce06d452a80450f12012c5248a390ad231e20b3c1b514aa293c0b38a51149a1c740f98abb137507ce0da8a5503e6292c6458ce283e70d940da8a5519c60e1459b41b58bc6293a0b3c3c7114103de380821320ca11fc5b7404b81ee012a06ec3550cc5029e80381b4809729543088a530c5a280c0b3804b13aa0d54053859b0e9a192c1f0833704c6293406e8439030216dc0ca8a170a7e0bd20dac46316da16242c280c905920c3a025c61114a618b4501804b13760d7c1318a4d01ee29542858ac881ef1e1c053404b858e292c02589ed0f4229543ea8c3d096d012e1318a4d04960c5c3088a530c5a280c0b3804b0b020ef41c2819d06520304542836b12e2268407680f716160f4c2268ee30cfa0f6c05981f303fd03de0da80f70239098e3c480a784c627541398a4b014e143465d82cb9912293a139c0a70096059c3788b80814f1844529862d14060d2c13986ef0c22294c0258a390c5a280c0b382cb1496029c754825f0cfa214428d427384c6275444382728597098c4ea82c7886a293c3808272851f0e746444273964e1292131c62d1406184452983550096029c0b38a391d5200344f6864b1756351464282630a1a3aac73e82730e2221043d687d514aa3acc0ec82f71bd909ce3088a530c5a280c0b3800d13da098c2868e7d009628e41aa80a71cfe2eac0808d451d52202c1398a551d6607fc5278c8911ea292c37883c284e7012c3088a530c5a280c0b38a3906aa098c0538bab02023aa43ea850114961bc4115426380961844529862d1406059c51c8355014e39fc5d58101190a3514754864b11ea056c42181c50836202c1988eb3113a295400982de848307c412a823105bd05ee0c9817a814f18b405387d504c5029e3168a0302ce28e41e980a70c9623d41398a550f9e221c38d86ef0f0a1d6412f8a4d05ee1a6c34c83df048109ce316850a84d7068c06886790641098e2858a5484830ed41ec414d8cc6137c0c4814d0b0e0acc042867d07520d3a0a6c583029a0c3a0c4c5850cfe080c187404b848227545148189009629543168a031ce21f541ce800d13da41cc66e4241809629544438e710c7e067e1de81ba831318b429d8a02823f0bf469d8201181a30ba025ca4f0096275408f8aa30311047e671819f149628a402589d501d201d483286ef17d20672025c62d1406184452983e102ce0d2c0cf8a4b149e28a43a6804b014e192c47a800d200e2eac4f680f1022a353410b85690b5e100473485ad149a12d408f421780ea170c07285990f36120a08acbab073a39f420c831f0b66143408a816f0aa5067e3088a530c5a280c1a58a29033e275400689ed149e081e3808c89035f0e7473e831d08fe1f320cfca4f0e0206265938ce282cf18b45018a511cae27b40068652809728a4053804b149a059c1398a5082cf18b42df80dd058e29520a7c787147103763088a5314060d2c285871d17a21a6419b84010b3a28e204fc1890c8d012e514804b0d76027a025ca290096037431685bf014e221c2018a4f0f62072c73e8409033e328a06ec3d30f1228e42df8a4f1546081c2e0851113a9012e514804b013f26ec2df80a704e6294406e862d14060bf43088a530696029c2858d1d08360e740d887b10cde1bbc0b3404b8c22294c3168a0306961e243c28a550a16012c0788f31171a2eac4f68b0b13a9012e527804b0cc20b2a025c61114a618b450182170aea2944285810b0696293c2b7856b0aa2029c3c485bf0cd6098c20b82f1013e25d40a782410e7e06b4025828e813f06bc3d089ed1cfa027a131c62d14060e743d886ef0ebe10543088a530c5a280c1a58a390b26170406082631341085e3088a530c5a280c1a585bf014e19bc33681b10faa29542858419149e0e746788d4c835b06242e241358e9a03fe0ea8df8814f029c52a81350f420ff2053c217147203fc3018785014d03fe3088a530c5a280c1a581350fb210940d680ff0aea09ac3c289bb149a08c462e838913d90e2e6f984950d32169438f843c826b1844529862d140604d452a82171472180c47a87d50f0a29342cf8af109360c3427b89ec858f39c444385bf058e164a09aca510c0618b45018135186a293209ac62d140614ec52886950c5a280c10b8a3901fe180c3258a4f071628a42cf85a10916142c7618bd1159a) (q (ReplayFast.packedGroup 6 0x71e2788844832f0eec20f417583720f9420c404b80460094191404586620cfc20e880b075212ea020c2bf13f100760208a7e801b0084255801d13aa01145018611009600344f6817514961c040cb8f44837b07c45b74197804212ac0228a030c22294c00e89d5001a27b40ba8a4b0e020d540cb839d1cfa0c741d0823d03e242545b78fb3195a39ba0cbc021095609cc0bac04b008a280c308801d13aa0084255800d13da1d9c3088a53008a280c00e89d503020084255800d13da1bec0ba850d1d1506061aa8c3e82eb05d4022802114aa142c0258a49008a280c3088a53003a27541aa802114aa05dc47a81570e9a06040cb8333097e07620cbc02114aa012c52486130f7e22743938645147106060108a55003a27543088a53008a280c1aa804b07da10e43228ce082ef0eac404831f0f7637ba0bac021095600744ea804514061844529804b149200344f6835511ea053c51486610fe21bec0ba8453036905d602280210096184425588f514a62924501801d13aa29540a78a29001a27b433087f10e9a0d5433f867b040605d4370855b183e232c32a84c5134228e424585b5037905d61a786f5101206fc45683e507c6362c043414f9b9633ac5af846315ce2b2c1588b6d040209641a788050ac2419a010c01d13aa0114501800d13da008413b8a5080430084525861114a61ed400e89d5008a280c1aa804b1492003447a882111761e14526814f08520eac40481bf063e222c20e857302ee1d5434c82a90cb1053e3c28a4d11ea1844529804b14920114501801d13aa0d540108a4b0f6a003441088bb200e16ac18881ff0372053c0b3cdb30cae055c0bb83ab063d053e00e89d5008a280c0ca8197175503be1008bd306b20c740ba8428805719542bd86e102ad00863da8045140600744ea800d13da293c0c088211176294416f87010096292401089bb01de00ac2b08a1704fa1b1c5b08a2881df1c0400e89d5008a280c3088a530096292400689ed06aa23d43d8839d1cfa0c7418f850d03e205dc84a81570d8e0ac417d8b9d142d00ae0258a49008a280c01586550cba0bdc0dc81ff0962332a015c04b14921d7c0b3875c804300744ea804514061844529804b149200344f6835511ea255417e87b1073a39f420e850d037e055a00ec045140618445298021005600744dd835f01de294417e814f048206720a7c02b003a26ec0228a0308a227b2077cf1b00550076015861114a6012c524801d14520c5c0228a0311ea0d2c0e3814f0b0a16242fc85fb1aea03bc1ce83250832105c5d181c114a2034c17d857c81df071c0a780ef0f6206ec37787010cf6292a0e3c02b062e011450183d307aa0f741ef851d13da0ef452789ed0f6a028414b88bb12ea14ac0ff414f8c22294c00e8a29008a280c0258a49069600ac01088f5066e03c40a7839d077a32ec2d98419082e06ec28681b1038206fc61e89a10fa60dac611813714a2285c02182fb0662118c2b084cb069a264a0a7c01d145200ac07789ed0596292c0dd8c3d0fa629443088a53008a280c0258a4906960cdc19a802111ea0cbc7cf81f1134215a461c81c101e61e2420c8a4d074608dc20740ef8c22294c00e8a29008a280c0258a490696008418b88f506fe06747cf82191342292c0e08ceb0832106c1558ea7056d00ae308804b008a00aa010c61100960114010802b94aa129425580ef1dd61fc2010c0c10c22294c0258a49003a28a40228a03005617e42fd834b0b12114c0e38a4b08c6099437783250cfa07c40a7832904960dac4d081c102462ddc0104325877a32ec38381ba84cb007451480c10c22294c0258a49008a280c2c48453038e292c2318a1706962c9c3d889ed073a0c940ed8c5d07aa053c1128419082e07041788c151341071e0e38b270f6206ec0ed8b6e838f2c04380871502fa06ec6b387c51615059633e8b77081d053e3088a53008a280c0258a49069603044dd816504ca1eb4194814f0fa607c40718a51134237d41ae81c1038d09960228a03073a0ef44f681bb127a30f43e98a5082cb1844022832506fa038c0a7cd4d149d00ae00e8587145100763088a53009629240228a03005628e478f89a106c2070400e85970b26015c22985b114960cec6958051164e1ec425281bb073a19ec29e8f1b02ca10745288a4d0da20bc43a882fd04ca26ea00ec0e9029e129400e84aa829f053c015c61114a60114501838901ce26841b0894d00550e260258a490b2e114c02b833b164e419425281bb08f2147c78d8a1702ca29446088a4c86772f3452540578b2e015c23f868920c90cce0ad889286231c7c60742d785ae20946ba80d302ea131a16bc82f03b236fc16b833a8593039c7cf402b808a280c0258a490182039c01589a0858f2dd423342778302293a11ec47f036b30a43d841818e661f4c37d8ba51cfa0f045578bea817f08040924045847a01144ea861114a60d1405f8a4d036a1e1452a83ed030228e40258a4921521e844f683b7081a23d45288a4f1912292c3d88d4d0dde05a4802822d0cb61d5c3918ab3045d098e11684eb0cb508f605f8a4d0f0a29543d08cb313d906d605f8a4d00961e1467081818c8a02fe3088a53008a27540258a4911ea06d41db823d145202fc1e983f700b629542958345066a293c11b8239030218546e5824f1b1a09ca0c0c3d3076e) (ReplayFast.packedGroup 6 0x14722edc7250c45169639e85a48a27180c28e443b8dc60d2403c43f78fd21ea21a2c34507ee144c01689e30f42272c1a18345005a12da1fbc3450a2200b44f18cb3208d0d0e0058342820732742f44055800e3b947e7402f8206040402a400b8016176c19e85110bba00843eb8aa3005e073c21d83f70bc71e8c02045dd8a22176c29e87a10f3e17a40208aa3005e073c06b45db80160d142888aa3005e073c2ed85dd01ae272a2eec02d1af5176e01682ee81af05640e9818701ae13f40064513868a144c28845d98b7621ea2ebcc890a3a0d2457e45c582b215f22dec5030ad614720c7c3d30ac210343dd8bc7166206c40b9818f086e0bc43af875d0de61bc439282628b4f1444251800a81730f2c05c45a58a061b8a2d1c159001916762bd810b1b5a29e22bdc57b173e11f4363868f03e22a24060832113b915ee6d286c708fa2a242bd434395160ff41a183f88af72a2c2f445519d16099a272c1610af9113e2278dd289af0e2413e8abb0969132e195832f04320df225dc1610f62135c73e42898d8231642be81610512147223bc4770d151286076849f873225e40f54095812a07ac03744938ae6141400340cd8bf60332228c51d1fba00321d7cd3d18923ca42be43518b8e2c4a16cc1bf037212ea163c3bd16f5064e24d859e81eb17c407a4067966206e42b0857b0042348c3da80f909220ebc1a8837505b23b52016c785005900c625080d3105a2222016c0210062275c4ed806708a200b4010803113ae276c46e869b0d321d040a9c60507b100b6010803113ae00b43028740805b008401889d713ba32744ef802d13b216744e6815313b623743a080f9093607e4015818d03262cca015c7210e3e12c40ec8879058e19ec379874f005507e607c849b0e42343c5d086a51ab2363c3a7822d096207e410d4451804200c44eb80290e81031e68785ef0b0a1174352849f0626222444080c703aa10a42d54313893e220c444821b046a0752018c0210e761692016c5a3005a275c01889dc82a71674288407f8d161a4436389308067158468c87570eba0bdc019849300fe182c0f3880702a60b2c0e08b9720cd054e32e8eed01eb17cc19840338ac21d7417b90311a32132c2628b971a6e2cc432e860b0c0e17cc019407f8ac2196c69182ca805b008401689cf13b6019e6058740805b00b42ce89cd13be019c03f89b1008614444ed8231176501fe01085a70b3a273402686c7132a07043c3864b13a601fc07c86d50cb5019e01680430b3a2734325851100ce01344ca81c1024603043c38b9f08a100b6010859d139a169c2de80670d8e1e1c32589d300fe03e4016848b13a213942e3855116d62652033c59d139a277c3258511097a19dc4ed88dd004226c417e85c513a601fc07c802915d6126c2eb85c7132a07046fa893500da0c1407a865b1b660c4c0a98067056d175e4e9864b00fe274422885ef1a1e2e842c28d590d46044c2e6cd8f1a2517162ce85bb091916f601085a70b7a276c4ee859d139a277c4d882fd0a2226c45b781f11d0916f601086c71b0e274401687408b4f114c23e879313a116963d189ca8b4732744ee459d857e1a144e54513894627721a3c34b068e12d2172c7590a261d7202fc60f05c9017602f805c8b33095c637433b975e0cea00bc5dd002d00662ee80188a0f1774283400d8bd600322bec5e7001905860b0800c89ff13fc006415982b200320afc15f001913e627c800c8ae718ec006456f8c5600322b5c627001915a6312800c8a07140c00645058c6e003227ac4f5001913f6282800c869313f400642e58e3a0d2202ec05d05c90c263a6904a800300041844085810a161a2a3c0250a8d0f0e2e387c2854f38941e1420582060a9a06fc5bf01bd025e36082048047008c04b440f888a1de2037c06f0b99009e013840e87eb00941fa455b8b8e190a14cc6c7216101f614c807c8aa72a34221403f993a00fa2a0ccd5071114fe78485e88a7b3e8c00e453ba06a0072291ccc1094914762f2800c8a3717b4006433f9f6a0cfa287c7a10081002e005850e8a23002c57b411180160442285c00b1289137600584dc80ab002c02a40098016002201fc00b007d014e0058052890b002c242450180163e7227bc00b0b4d13c60058bd6898f002c7d844b780163d121bec00b06f912d600589c68957002c52f44a58016243224ec00b141d120e00587f088a3002c2eb437b80160dea221c00b14f510f60058a22884b002c2ec441f80162912202c00b0bb5100e0058a3487fb002c4f043f9801626b21ddc00b0f150e8600586d88713002c538436180161b421aec00b14d10d662c985970b622a9212bc00b1dea095c507433f8d3629b2141c56f09c9051634d8699177e08e4141409d847208dc00982a7093a126c0ea81d910fe226442585630eae40c4214809d028a119c06380b6802725c4009433b8dca01f437143118e5a075445b424d849a29f43898a11135e00741a58f1f13c60c4406080e5063e2c545d443119bd226ba16fc3bd0d9909364d7801d0e9a0b7c7d1824c85bf002c827904509b909364f189af1bd20304072831f0c3229e201cc24d0809008601c8020859706fc29142bf80721e8c01041eb83d618f2154ca0117e2266213bca4117e226a2139c9ff0bde2812132c6df0bf909062a685410cdd08f651e8e9f1435))))) (q (q (q (ReplayFast.packedGroup 6 0x39a40ed81d682c71e7c074ca1101d226ba03bccbb077a0d24228807682ab284447f89ae81bf037c2c940e993f61da452340e7833e01d203bc59706b233ca03ac1971c7601d473880771a9a03a43d886ef19120cf40aa87870b2e114c19781f10d02269451e8261159901d603a8077832e0b7c03b80e70b8e2dec0f8859508a63d6a03bc16300ee0b7c78d81970f62165c23c80f30e31058e03b878700ee39c40b1412393523de4520407780ee38ec0cb407780ee065c6f3819700ee048c1d28e390b26165c267832f06560df412e86ab0775048e0d68122842b003469e857c835b16fc2c9407780ee03a4107407781d2065c03b85b1035a29e43cf821484430a34777806f002d08566f58e2900f216c42b480df1dde147408682211891083e107812389061eb203bc07701d2015c08e80590b9e048c107cb150f61048e00584dc823b113c5934077832e16fc03b830b01bf11441d7858e80ef395c0cb85bf035a03a406f801b00ee083c1468eef00de069400b80990a12231428e86031e9d043e3cf80e081e70cbc107821481232cbc304860b0c0e043c50889af14e6070460f811d024603cc26080910d39085619782150a1507763028609148d065e14d819703ba065c7388f1f0a020a6c64487b10dde065c7388f1f0042114c3c283cd0cf6286c51e8c0b14c507767388d4d01d21e1c1604197853601d664487b1187a1bec24190451a9a03a473486ef00ea07742cb8cdb089609940cb83ba84cb114c33d8fa0832f065c203850b04ba09b413286aa853706ec14d878705361ec437782df1ce20c0416482c70f0a07c433e89be86031bbc16080c10b3232d4280429b86020a6c19e9045064e29e219fc4b913ed0c9e82682cc860329e414d83270f621eb42418b150a0234ac21b42c1884a164a14dc30114f23c7c26885af0b9201443d8829b017a0b14160878909e20d8413c8225067d134673480e91d610c0619387ad0f62120c3778301162a114c69583f7086f06ec3cf85a287ef19ec53543cd8cf6295a193c7ad064e120a180c5970b1e03a42d784368483039c1fb40f799760ef438a847f0a52165a02bc0f7208a17a407b80570b7e06b40ee83cd079e037a0eecd4d01d20cbc195820b06f9015e2f48c3d01ee1f5400e805703ba03a46a683bd19761e7c10fc34908a1075e2d7858f060234ac37187890e963f4c0eb824083bb1f5400e879f0b26165c32f8d2b0a3903de07b85e9187a015c24181dd01ce12ac6f4841f043e32ec1fb843d004212b63c28c0b0711087e71d87b11a9a01cc07382c916f6087c00d8aa50b2d077607b85e9187a120c0aa85e3004105561de8b27014235343848707032e0774074837d030e101c105815502d6165c3c3846f084903de78d801d0bd21bec593850e80af17a4644870100ae03dc1de8cbb03b6163418042df80ae0b7c0748b0120ca1ec423f8528864f1c2c83280570f6201d403b83270e1d11ae20586e8889f1eb421bcb150905103e508835f13910fde23c8590867b10dc12b833d07ee010420782bf003910de12b833d07ee0d2c320440f84ae0cf41fb840f067a095c1fb850e881f0d2c67d43f7877a39921a3c34706f212721e1c71f15f10e5e1ac8daf001a15f428f8f1286b3164c2cb865f0a3e1472192c6ef07ee1c4c52d85e900161ed437784b71fb50bae600847f1ecd05f6377892682e70e7418f40d59aea03520a5c60b03fd049e1ee814a82130d5440484d0817b1c6402dc0790b2606143d8405580ee01d46a68aa3076e0152005c32500160edc133400b8f3e0c942c087b10dde02f42f58267001612f401c8ccd14ea1a540858b2118da2994084805b0a0a103a084c0390f62046475e82bb00f20d4423c8e290b2e04246d781eb166e0cf41664119801a2b641cb40398f62353438381590b46151402d84ac801702f413385eb0f3e1ec41928581001600e46a6870702b212b201cc7bf0dde10346668a1f14ea241468b869516422cc45e3875f036205cc1788437067a1c941cd8337066a176c1178119007221e4266867d16ea11aa05ec79f0f62180c307851d0afa02f40be8a4105d6049c58042eb8afa14741928c6d1a562b642c785970b6a0d646d78ea504cd05f66a68c8902fa0a7a05ec7b10afa147405e8d4d024f056413340bd8a42113c3778267148205642d88df11bd601e42d6859308a611bc16280f1021a02f4093905907860baa2f5c79f0a3a1ec429086ef0afa16043df826702b22c046a6807914ca3ed453a82a30d2a2c842f584bd0f12103e520867b0b3e2dd420745eb94ea241450f8b31178e05cc37085e78c0213fe0d9889e80170f4c3cf832506b210343da860304ce12dc1db805b209e1bbc00585050a8a168c5808d4d14ca287c53a89051a2e29041c5867d0ebe00e419a43258f6a120c3d687a9073a0c9413383f38a2241cc3308e8e86b31ed413384b700b60fcc5a2842306b210942c9829b032e36bc2be854500190d66249851d0afa13d427f8159032e139458088cf06b11796281851c8bb319f451645a786921baa29ec159068a31840b0401f8a221c4c00f434589fa1b8a1a1c5bb009a26342ec401f868a007c2d384aa80ab16941a48c99001a14740d38054803f007c29e83450c960d0c25b850e875b17ec2fc83ad036621ba00fc3430a22007c01083450bc5177680b80070ade) (q (ReplayFast.packedGroup 6 0x102c37d83450f620da40da409180a2004400780db0262278c29d824d003a29845128a11038203d426e874d14d624440c0878914e610e4099809102ce062c15640918226182c0ff88ab02b61bd406585f308ae0242099c5f1009104c63cf80db80a2004400780530ae6124c0988a79001e014400880530ae6124c09880db0bd104c63308297090611ac37d83491d15036e008800f0a22014402986030b02282c4ee81df120a29940c0817701aa0a146f480e50182083c1ce907681ab195c6d985e6817b423425b405383ae15f428e85b51b5e0a7a028c05300a203843cf805181b6014c05e800f0022381437d87b1073a01441e88c5305720b0c06a85970b1e0304212813102662ae43b1827f1bee3e944e585110645036e0dd8053817a003c02986fb0f6239f41e0800d02e629845128a4703ba302c53987310d722ebc1d88ffd1a56036c2cb41738f3e00361a4800d023f14f40af840a80a717a453c879f0022003c05e80e9162a083c0b985930b2e10946958215179e14740cd815f02c215242198f3100a63e6435b811e82e7003c074820f073a00440609076823f08fc35540f7884a36bc10a858e81d3056410a85970b1e039421240bd817a003c24184dd01d21eb43d48aa30f3e0142074c011052902f6008800f09061eb41ce83f280e7163c23c80731b5e067a052c159160101460c2817f0b2e34ac006400f801e1e1c08f800f110e39c40108051157e01be3d1814280a3003c0528011001e1f5400f80511cde03dc4fa4051801e39c41ce8011005a221c413801f0e32149c66e400f801e170c028806f0fca15d433a81d1162a1ea2037c0bd00de0074028800f0b86026428740bd8bd201be0078011003e01bc4f18a791e02030407281731a9902661a885c11d1501be00780511bf601bc780835101ca2a8c2a8406f801e170c0748051001e170c78083510b1e039473e80bd08de1ec416282bb01b601bc0d2822101322314624851316b50146028800f00223b242e189dd0b26004400f80c101ca2c540b98b0480a30144007801d0bd2143c2e180e702f9035669586ea80a3003c2e18011003e014406a8c89073a085c6c089e2842f003c2e180d501ce099a06ac051001e044c008801f0c96160410f89e31422085c2e789fb17560e7c04d831f02de1c4469680d4842f170c10b8d4d073a360210fc051001e05f413341d79abe14720bec5c3042e1e6c3308d4d154639f43cf834906b23a6406d4051801e170c0288a7901ce03a63cf80de81cf163c314847f0d063a2a028c011001e170c00f8f010b1e030422989dd14ca05f433d400f801e16fc02887e50aea390433a81831c3901460088051001e16fc008801f01d239a407380c1061601cc3cf8240833f39f405e8e550f6103a610f800f0b7e00440cf80e900e6164a0cfc79f033d01ce6d78073030a0efc467809e80e735340e98073013d067e10f800f0b7e00442c98daf001a15f4281856f000e075c0cf8978843f003c2df80110616163c0cbc5931b5e0852007c00f023f3b24036ce570375003e008800f00a3121400e80510f3e039a028c01107fa0fe4642841e801f065c10f800f1cd216bc2c7805119121c046c1847f030a01e415c86eb06da141a028c0c100a200441bd806d073a06144678d7d0f120d8416e86bd091901b6008858f00a20dec00f87b10dde2a9400d87ed0f120d8416e848d0f3e28445358a2514fa047c4e4400f843e065c008801f165e01b4644839d0f3e278c50889af144a291c4de8e2f01f6015c19c8e31024e003c10d406d8022007c597819704ba1e7c4f18a1114d626bc53e8a4701d226f4803806d00ae03ec1ee8e7d03b22dfc286815684bb004410f81971a9a1ec40b486ef0f3e007c4f18a1114d626bc5128a7d148e26f48038bfb00da015c1ee82e106ea15743ab424193c6284477489fa843f0c2c0cb41ad98da10820cbc01101ce065c0d6821f191106b600880e7035a087e0cf81d6835b065c00880e70f5a35340d681d784ce03a20d6c5a302b234ac789857c834f06140bf82150b2d067e73e8397155e333c5c3800c832f004407380751481039e73485691b5e15f203ac9dd135229e407d904d04a5004603a80e700420ef400881638f462792008c075077a00440738f1f00423b5c19e80751976004412080e71e3641141de80211c7e0afc0aac0210c0a23844fb89e7021f0e2c03340e780ea32ec0aa83bd01ce30f4241810f0e0e0d2428e800d034e102c3714155a08a004207ac5550c0e196a03bc0df043e164a02bc79f144a291c24886170b3d004603a8cbb077a0e7419e80770042055402b8e2900b200440cb866880b30aa4502401180b210640e0801080af01d41de864100ea0ef403b8f1b067a015c1ce8cbb02aa067c0b18b8f0cd22cbc01081c1083a0f7c1ea89e718422cc430380f4833f00842868787165e016419f82a91a3a105c20c82fb03820b2c69b899b1b32267a0cbc3d50891058e5f789f682ab01dc03a8cbb079e0ef419e87d5110e30f429289f51c8216bc07bc949059901de03b8075077a173c1ce805701ee1e7c0aa8a6081ef01dc0738c3d090601d465d83bd0b9e0e7402b833d0692147400681a7028211ac1408ff702aa33ec3d0903f083101de0738075077a32ec03b80f71c52058a07bc07501ce01dc7648cbb0e0e03dc1e783bd02c6) (ReplayFast.packedGroup 6 0x198c0534051841203b47244011800a2994007c3bd0f621bbc50f8b5f14610016008800500a2003c23e85e90e0201fc372871b0216135a007c051001e016c3c28787071210f420f81111581016e028801d0266143a028c05b0022001428880511416025c320405b802201440168511000a016c091847d02163804033870116de09f40f88b6713e627dc74389b28247016c028812302fa1e1c01087a306ee27ca091c05102e60082033c1bb00b700440288511000a025c02d800500ce37c423e8d870b2e171c060812280cf001400880510a22025c50f80110a2201440be81311cba136c0108605181624040338a6e82fb1e14028413180a20044288800500b6025e103802c80b7003c52d405180a204cc3204051800a01443858c09026604c400280510022003c02d879f012d016e0998131000a0144008800f00b6025e4fd8fa916ce1b040f8909514f1016e008800f00b604c4099800500a21c2c3d8817d030a318c3d48511201e025c2b984930a0a1e840dd840b0aee0a4c3bb86c11366173c564409798c60e742be851d02fe0cb458c85ad0b6a025c2e78df711fe265a0c2c51115ea032c3d089f313ce27ac59c8df30e4e0d020bec133001e35ba0b9c00f1c7d04ce098800500a21c2c0088511035e1ec2098c13100224022098c01105de04c202dc00500a2370c0f8813302e6016c5b383f082e7001438589511d1504ce00280510e16254400889e31d161e7c02dc6ad0e1611dc6e1895102161ec47ea82c3034e05fc02d875b0e6215f42a483730d55014600780050906342c73781ba800b00140288021026605563d189f0826b00cc39081348267001432080510f0e04ca09ac561026a0f0c0154133800a0044099800f0a22014401680210a4605cc64e8e3f02f21e8c010858113d605544f9860501f200a425e817c82f31e8c4fb4173800a06ea04cc971040a00a2048c25f0cf62dd4170400580a21e1c002402b85b2197432d85f302b6052a002c00f0122001420f85e902222acc04c83f8800b02440288e5d002200b4010800f0a22001406f802b140228f4521900714821e1451f88f1087203bc04c899e81df059c0e080ef0cb61a643a9817882cf195c32a804f0abe0b62077c1c1060a196c0b3822d0a5a1102015c00f00a2024406f8021005629945f88099134900ae0b98051026600440078511205203bc01080050b3e00b404880df00520dfc0c2802b024a07ec4b882048057004428880510042167c24d9029005212f401685810055061604c903282e701440998011001e1444814802101de00b4048800501be00a42cf84bd0b02282c0be8a6c82671e1402840ef801e00440288021000a00b404880df097a39744848a67141a060453a878514de2bac09980991355001600780110a2202440288e5d005a0084051812d01be18143058607147a177c5208785147e25c480388f1097a07640ff81e710ee03bc442810f0cfa19ec0f882e90d321a7438d822504a205cc002845b054e0b641d587cb0cb905ce25e858108ce0b4c4cf85c709ce027a087c4290de2138c40481bf0756238c75140df9c7e0082048c0510042003c048843d095612b420f4091801e014472e837f002200b401085111c7e40a40b98091140e28044fe8a0d024a00a46f98b311b8207ec06f409182e60044007851100a2397481480211c7e024450d8a3d021e299a048c1730022003c28880511cba40a40108e3f005a06040488a151486348c5e38b310be606e40ad8785147e12c4019409183023974010858101f200a406d8091021e1e1450e817d893600ae6a281010056004a048ca211be6348c248815b069e049c059809082e70044007851100a2397481480211c7e00b4051812d0bbe1814305823d142a06042b0865d037e1e1451f80330962056c09ac6f11729037e0c68a0111ca01640898101043a070a06dc1bf0be62d0a048cd4503d10146028809101b629ac008853b13c627ec508839f063e03046f380110a76278c4fd8a11073e003c18f80c1003a060426e874d1f52092c5308a470f46352c1cf89110b02164c2e389af038235841d380d512260f5c306847281b7036c048850e81b71e7c02880db0b620044288809101be164c06082670f421bec49389ca81b71e7c008800f0a22024402885810376032c8048af504ce38f43d086fb13d627944f887b10b4205dc0c0839d01e2035418e831f0362070459a80c1048e265a065c7a1206d0246065809100a238a473e8deb0f62114c37783f68123003c0658a6b14c2014404880db14f104ce0e08133060a0ccc32d40db83ba291c7fe80998b8e0262048ca47003a003c5308a11122200444f18581012205cc4d781c101f606045bf80d48197003c06d879f0195036e2f4879f00a2003c00880cb02e6036c2d881971bd5036e007805101960244098813501b505ce2e383510b2639f4072820e826b0044007851114162904826859f1a8a0fb43df800b00f614dc09a4131801e032c00889dc8197198424186fb01961ec206dc00f1c79032e0068e7c81230044301857d02b2083c73e84790c990146008800f00a2024406d89e3003a284429d89fb14d60e7c18f81810f46298448889e30b0204c402989af0c06070406580d481b71e7c06d41319bd2349407acd2b08a1036e048850f002202440288053003e06ec2b982672012))) (q (ReplayFast.packedGroup 6 0x31b41de8005002201440ce80f3093e082c03c908d0f3e058429388fa80231aec1b58f9f009a0ca45ea849f058a03643a384a908da0a0a007c047004a0074007879f0f42010403e8011030a15a42be85e509fa0efc148815f000e05841c982ed1fe501f6384818a808f009421e841f0886007402385d30711011e012801d001e054401bc79f014d0096007800500fa2844012804701ba042c64487890b9e0e743808a37077a39f44f18b6d135e00dc0558b6e806f16e47d984750dc6405c7dd8e99006e17542a585ac8217011c00780250e0201f4508845316de1a2c0f88789074208644f18e8d19110376023800f004a01f453e8a2501ba322408589fb0f461c0400280110ad2049c2be8fb302fe3f82085ca11000a28dc644839d1222192c09881a3077a17d44f1853b16da105c20c82fb0366211c3888baa81bb003c012870100fa29f42298b6f0d1607c40e183a10432278c02dc77d1911011e012800500fa28dc53e8a2514222444007864b148e016c5398ac117fa12540ca8e0b01ba042c09781a3098a132408b855719120cc41ce82271006210402381c506be1072085c0dd000a01f451b8a47144a29f4007802500b629cc48884550b9e120409840dd80fa291c0028a7d144a003c012805b14e61c0406e8fb31fca1b8a06ec07d148e001451b8a7d144a003c012805b14e612547058bfd158206543808a1112222dbc34581f1074208644f1853b01ba2d9c64489fb073a04c4085841680b7016c2e78a47000a28dc512805b02f61c0450889110c9604c42fa81af03463224593839d13c614ec5b68057066210740e28227108106be5238a2502f61a543808a1108a62dbc60081f1081e272402b82fd04aa096c16a84c306ea1d7202dc0051422016c7c486b3035d016e52380050e0228dc5128a11122204c42fa81c303463224593839d0a76106420b805700b60cc20e1c7011422114c60081af93920a3c68e41278022035e1a4906481272ce424a8092804b192c03e80d713f600145358a3714fa0094512410b80ae0cc2012c7a30049035e002807d03de28dc53e800f024e06bc3c480d7024e00140f78a6b146e28444888a47034605ec05383dd00ae042a06bc78901ad06be5358a7d144a29cc1fb86990d361bcc3788ae7091e07c40f18d5d0182008c0ce89e281af049c1bf800503de29ac51b8a2514222444523812f03462ce453980a71a720d2c02b868706620a2c20b86f3056e0c6c57340a781ae029a093c00503de29ac51b8a251422244483781af07ee1bcc37881a302b6049a0d7ca25000a07bc0028a3714d60dfc5088911069606bc3c48a7307ee113437887510126105c75786971b420ada0d7ca6b146e291c0d78a7307ee12543a78c3a835f0d2c83781a58e361a5405386870af1029e27381af032e15bc2b583c102b2174203ec00f00fa27f40538a070c9600144ff8a0d0f3e009203ec3e100f9035e39f873d01ae06920a1c1d9066210a43ac410b83b210a414540d78ade001a03ec00f00fa029e099815080fb003c06b80a70f421efc4f8879f0c0606bc03e8c46814f003c05380d70216070c3d087bf0f3e050c301807d802215f41a484fd00fa05640b08e7d154617f45d741c38c961e843cf84df028600944748a151d66236c0da81691d522a8c1aa8b27139d06d614583310de606c6168875c804b137c2318acb16be2b9c0d185ff0de6009427f410b8362001481d87bf0f3e180c08541b1800a284c5138b3920761efc3cf8a2f0c0606be0d284e702e5069639f873d000e057c28d83490dba3a2a06bc00f01ae048c0a8417d8852158c198875e81af001400780a701ae05f20a8c7a10285035e00280d7033e054480a419f834e3b7a0a8c7250e46067c12240d78e36054451e879f09ce065c1e088a701ae26920a8c1a502a2069c50a41518f3e192c2318b470b0a137c573815116bd069e30f8eca834b1c9439185db03b2067c474834b1d52137c0cd419f869607645a38ea908522d7a0cdc4290856056a0cbcaa3087505f60be903b0e36139c0c5c79f030b15a40b9417d8e3a28bc38d8a270f3e40ec27381730ade15ac4538007133a0a5c0e58d29157e035e0e880d682e714741a484fd1cfa01e4272815903a5029e8088d41014d05460d182b1061d029e00780050aa6029c099c79f02631c042de87b10bba0d2473e41238f3e15a4085c0110afa0d240ac8150814f28845198a6708c63aa42c28a671442242457383030dc221441a740a584861aa407f400f801e06ea02dc61b09f5003e00785e8802315a428e400f8022001453c800f14ca1e7c02d400f800a28c453a8a1f141629e4482864b001e277406e879f014d003e002800e80b715a402d857d071a025e0ac8eb080b739bc05287b10a3a15f473e83c1071e3ecc0af84f509f21e2400384e50c6a0e8476040118bd229e43cf80970022001402d864b13ba282c2888905143e29d45188a4101ba042c3d8839d1cfa0c7428681f10d221a3422986b30b0a270c4aa830e8217001451880dd1b3e144473786ef16021e9c0ac904d00ea39fc1218ea103a239e40c3845f1c25029658087a702b20e5202dca7900b6025e7da905280cf0294593405b80221e7c00283bd164e1c5c58081591eee127c57188490652038c1be40118c96001400889dd0a2229e43cf8a0b2052299450f8a751462) (q (ReplayFast.packedGroup 6 0x97c85482e0802f003c1de811c802317dc6e4400f801e1f94702806d001f011c00b801b0b9e1e24007815114e63f044e4400f806e005c00780110036008c38085b7000a1b1c62c87b1212a1a2c1ce8c6303b607c42388fd5030601440ae88e71af501460268138806f003c008801b002e008c3c481b70d8e054472640238376005e008800f00a21c0401b8b2700463f4c0e380750262322473e83c108f6022c00b905080a3003c00d85b700220274028801f01360d1a028ca79141629d404e800f003616dc028409d8f12006a04dc3bd000a1b1c14e8219099603b4585839912f23c3458788cd027e001c13c81a90b5a134c54c8e490d2501d638086c718ea10b2033c0051461006e008800f0036007c12b829d068d006e00d8047803a054400e8011026617a200dc011001e006c0238067142201c435886c71c9901c64fd81b7212a02b44f1406782a2011e008801b0e0219dc00784bd0c9600140988b27006e011c5398a11146e29f452389e30cc6090c21c8aeb03b2224445480230e360a2c03886f70ac640c2011c7010dca008c03f4047803604cc008403780221c040078567004711ec216401b941606ec53c800500363ed45368a4116b62d1c494861d0f760e0a00dc79f0022003c3588e6f0c96001400d802316021e9c0b4815913ba24145188a41209a39fc03a81d1030e03042c385890a2a0c3a011c7b104e2159a00dc3bd03c2019c5938b0b1eee25e438a8b0f1e1a006c284851a8023004404e801c8023003c00880370046011c508851104ae0de45768aa30f3e049a023c34b0047008c5088011006e1e8409189e48047008c02389fb001e00dc2db8b8d01e2026c3c48a730d32122c2d687a30ad1026e0078037000a008c02389fb18ba2e342e78a6b146e244406c84bd0c961aa43c48a73046e1c7c3d185690afa050476a82a50cf619f404d839b0b6603f41d18164813707fc012884d1a8e301a023c1510047026c53580dd14e6004401b8005146e244400780d90b6e12f43258971008e12cc34c8abb00ba122c4e480f313c6198c011802507be0cdc08a80fd170a08aa011c699177e0f6c24c86ef0de2008c49340f3800a0ef41c2819d06520dac0768b0b12f210242778d4c808f026c535800f0022001406c80dd14e625c451b8911097a192c38f8047004a0f7c1cd85b309b20cdc20d82ab046e03f43a880270cf5011e0028a3702d2198c02340dd8f1200da06cca7d013b054404dc0370246004203cc41b1b7a106201bc037003a28441a58079006e00145358a7d148e28dc325809d04be15fc37986f10135029e296852f0b3d026e4fd8a111222173c75487690202056c0d0884310521e8c388830f0136034c2c3409d806e29ac03c809d000a29f45238a37001e12f43258a111222173c7548243036a1bc4145409d800a29f45238a37113a0272012c1d90156018c012409d942224442e78ea904861aa422680aa80f300dc508801d069600140078011006e284453e8a6b00f2291c51b8911097a192c0538a7309661a644948971177e2bc41ec805d09be090c0f483b502360272053c37f000a29f451b8a111222003c25e864b014e1a1c69c80d9036a185c12f857f0b3e1bbc21481010a66125c59388370422278c0a481fb05e62c5c2f040d9814e001451b81690bee2a8c2c38b2701a2278a03cca47146e12f444e89110c960694539872109be090c0ec802502d2046c023caa3164e278a01bc151008e107c01b807907fa0014201835d08861274008800f09ee1e7c05383891cf6129425e864b11b6401c33180ab05ee0b940d840ab83fe07640ad8429170101f61f182f711163abc17282b6806f004402384430e3a00dc1c4404786fe0044325800500fa23944ff8a0d140e1e7c0238511139a401c092811b09be07ec18784e080fb004403e80ab01b201e406e88fd147a2764288879f11b6029c531811b1cf60a2c038834d07520ac418e40dd80f20364055807d0022192c06e88f113a614443cf8663014e28fc34c80f30a6a2f42079c0f307ca1b5c3df40f381e6426c2d58621114610a2079c2f517a103763cf88db09be14440538005168e003c25e864b01ba276c73d81b50a9e3aa206ec663036a18745e840d98156004400288ed144e01e44e8879f014e28bc73d8929068102ae03e8011001e1c7403c80ab01b200dc53140d98e461c7425e864b0f3e1edc3dc80a7147e24046bc85411d52401c2cf84df0312068422e88728157001401b8a2e80fb192c00289091466299c03c89df0a221e7c0a6407980221e7c023c3bd164e3534384815902e625e4625856b000d00460dd8a79001e00442db80470f12282c2888a7500a3100453640479dc6003c00887891f6a29d42cd84bd0c9600145188a6514da19ec3ab8b1d07b611941748563110a2252008ca7900220014325804113ba14445188a7514ca2bfc377864b0de61bc4135879f061e2ea4042404194f229d45328b471462277428890070f3e137c08d867d0cf60c3c1594011964e29e4008800f000a282c25e8a7514823ed463686ef0c9601041e983e507c63a9415d80790a1a1d5c12f854280833ed43258a310eae1d6446d8eb31d560bdc2a14011964e29e4505904d0dde003c25e864b000a29d40088a41168e0d1c518825f14ca3aa44e18bad034e30bc3928eab03b20096448817c8023) (ReplayFast.packedGroup 6 0xdfc77589e31b96363440b84df035500de00d8017001e00fc025805f1f51000e00b874d001e001401b807d0006173c81d86410a2201d471e87a113e2272c4f9806b066a0cdc564844d19d6372c21c823700820d3c01a87bf0cf608ac2c1872701fa0922001c005001e00dc2888075002e1d341bf800313fe281450389cd1b1a049426f8dcb03f60d3c01a867b075a0a82001c3e1001e077c00d80170df6047c03e80370a221d3402480030036005c37d811f0e9a01ac5648337087201043df871b068a2ebc272800d1cfa0e544bc8c368083184c30a81cd010e20d443580790382193c6df8586800701d453189db19d601ac19a83371b9639fc0ad834f106221544588bd3008201443df83ed0102000c11d40518c0615f2024c00f03be006c00b86fb023e01f400280370a2201d43a68a2d145e27446fe8ac9089a10e4404804901aa01ec3df81b90382167c38d872704460d145d780ae8093180c309860f0c2a01440e6850d0dc2012441a8e7d020a146c0e984fd015d01f600780370a22005c02f85cf0e9a38f43d0806b0f1227aa02fc01b002e1bec39886e306920d1408f81cb175e39f41ca8b0f09c900de00d80171dd633ec00b801b1dd6173c002800f0e9a012c81d83171c7a1e844f888e113e60d2c7e084d90472137c22680510f7e356439382d9006d0146309861500a1012e00b801b0df61cc406b8e808037006c2f4403b8bf200ea00dc30b0376003c00b874d14f2296c826853f141601ac520801b0f1229b402589dd00be3f044e1406b8c1e069c3df859f113a1aa403d80fe8007000c082405f8e160a243608c59092612ec4bc839d09e6085468f404b802e006c3858b268037006c2f44045912e159200dc01b14f101060678d5d05f100de15b81ab1e29006e5058005001e006c01b80170e9a28c40dd81df1ab22414532853f209a29b467587bf089a0fb43938fc10356012a01bc01b0f121a5400b874d148214fc826859f00821efa00dca0b14ca001400b874d003600dc02285111462183c3db890513ba027453640458036184c30a8037000a003c51880170e9a011400b874d209a2994482853f14da113455d843919d60146043804b85b221ac03c4045862e241453287bd0c2a184c307853f14da1ca40ff844d04b2011408982d70b0d011622686130c2a075444c8087115a26a4142804903321bd45af40378f12377c00d4017806e003c26e850f002e003c2418660806f003c24180171a1600dc00b800f09061374002804511ca27fc5028a0d140e35445048c3d0a22273458d9007008e1e843df812505aa372c1b1820110ca0bfc3ae83ef0459011e8038b1b0c2618543d081251b9607ec0558035059e4062022c037002e003c24184dd000a012c2888b2d1c7a0244028805f008a298c4ec8dcb008e1efc46a909b07ca01ac2ac81ff045a0cc42a383a911cd011e6e586130c2a1eec73f804705ee09a4172834c808f07fc0238259172e1612035c5f90abe3a8a023c93b066240c41d4820c808b001400784dd002e00dc02585111c7a120c048805100be2cb469f808b0b36011c69f8b2d0c26185402286150c2634fc3d08b2d13b61a6c58e805d00fa02ac0ff81d500d622242b082e90345017e02f8a2c80a338f45968a3314ce29bc4ef80510b362f4404ec6990c26137c0a781771b1a056c1a7888301370ba433d4051946604b4521909b1cf60142048c00f09ba005c01b848301221c743d0866113e5024600784dd002e120c3d0866113ed01460968a43158235646758d8d0666014201bc017001e120c685803680c71c0437286e312623ecc5b74037806e003c00b848309ba1e8433089e48097005c0078483187900de3c48036808f1efc46a8d5907ca0f8c2ac8142806f018c01b804b008e003c26e808b1e862f42045c017001e120c26e8c3d0a22022c309855911a9022e69f8aff17a21854244804587c20112031c78900c501d629188dc80c7011c00784dd0e4a1c8c01b804b002e120c0318a3d07c20d2c8548d971d5230f449d8e7f13b1018e57f800f09ba1c94391803700c61bcc378874f097e176c035c2d904b21972031c00f09ba00dc71287250e460f841a580b30f6e356433e867b066e2144013802301fa0762025c047006e005c007848309ba0014516804b00bf23b41f0834b17a22c8430a8c3d13a234fc022c809008a0cc40b8404b800a28b40238005001e137400b80370f12012c513405185b2196a025c71b0c1e1e844f484e70e4a1c8c47683e10f3e0d2c85481970bb607640b4819b0852018c0484047801e011c3c48352808f1e2434a800f025a290c2a9859f008314dc0524037801e38f426e4017802e17a2011cd5902ae17e46e34017802e003c26e84830f4239bc4fa401b801e296a00bca0b001e13743d089f50a7e003c26e80171f6a2cb453a801b0b36296c0338a6514da1a6c02e86991a7e008c4ee866304260d8c441803707ca0f8c3dd822d11a900de6668b210c2a0cc4174841b0c9e1612011c00f09060ef4183811c8037003c26e801714ea2cb40338a5b14822994536860f1ab2017a00bc1bb0f12003c2418e6f001e120c00b8b270f660e745328511141613744ee869514b629040ba8c790c1e012c279806b07da040410081fb0721005e03380050dde31b400b89dd003e282c5328a41008229d46758dcb200e)))) (q (q (ReplayFast.packedGroup 6 0x3243528439045a093c5d0865d177e1044111402b8bde013c2c28d0f01923444018857900362e5c0ad4025800600340168511001e000401080130bde161422980412052008c5b781f1063a0ea41ce8b670e02343c06486a51b961ed453789f708722ac40128bbf078a14ac0508006804b00dc01d86570caa14c416c40238bde161468780c90d4a34446e58a75009e29b421c87a303fe076441c816d004a008c1168e790c0a19745cb85170446104c3af4013800200140018021001a00b4020800f0a2240a45178a310e0228cc3d189e900560c740f88b6f212a00bc38d86e306763ecc28f86c71cfa0e541e98012805f1a6c01986db0d8e284a015c001000a0a3c518400f800600840078e3e804f182c1cd8656803720c40ff81051c65003e00187d5000239bc037802080030004001810300020d7402080030042006c2558005093a003401684430712100c2f7801f080637244b884a5010a12bc8038ac50b0a0e7c2148027056a216c11b82868003003400d8003000a00bc64e8511005a008403a8785000200440078a0714ae299c53185ef1a1e1a940278439158a16140e681ff107a1e8c0b680251276093c0b384590bea08dc30283130d3900961d4831d03ee429c10d84470bc1003e00080111a72003c50282731a1e1614257831905c604a2007cd39002238fc0c085ef1a1e1a940328ac50b0a00d418c88af08ba19f437a804f06b625641ee823309b1000651589ff145a28bc5198025026a000421c81bf0be6036c40483ab0cba107402783df0ea61d540f386990cf62214174400188720094000804f02ce182c00781d9045a043c32e875f054e104c20a8d75063d0006012813508721b842ef815701de2204000803f008a020c5b8802b0ea61d5404d8698808b056c11684b10eba196c2098415021100fe04c80f8806317bc02785850c0a03e474f8cd100760312017c00d0036000c0168021000a1e1c2888a3115fe38fc0178a0b14ca290421c80ba805f38fc2f78905141629945208acb0b0e1614562860501a2119422e82b50b3e0c741d48ba10342029c439402584060ea4279401b8006008400d806f0faa198200dc0030f0e01040068003005a192c010800500da2cb4518801114ea29945208a6d01261a1c4b88aeb004a282a00bc4530379003600187870019003e303814a801b003c0018021001a178c1de8c89002d0036007800d0956000c010800508061274088835d003612d400b8c9d088601041c485ef094a25c401786f302cd00be1c48971083e064c5d6871f0b4200bc0fa867c8037003c20f800d000600840888ab307f2005c2f183bd0ee1005e00785e8802728bc7e089b6801f000c3c380030042005c00780130e021e1421a8c9d0cee006c0db8e3f0bde343c2c284530ada2dbc2768219068e0e8481284bd01f200a45d08605168611140c680b10d4617840b784690f46052441f887e8037003c2438012802f000c3c380050006003c0098785145e10d44ff8a2b11da008451380f915d6126c186848713d1004e0dd80130082019c007800300420ef45f98a871a1e03040ce81f1043229b453a89c304621db2009c003001e10d452d400f8006008400b8155002e0034001800f062e0084002801b007e058c0018021193a38fc3c386a515fe00c40bc87a313d61814014810103f2004a018c58508ba161c5658179009e0dbc5f880f90052036c08080308037005c00680030042001400d803f81d6008200bc00d0006003c64e83170042001400b8a5714ce28b43c385ef0b0a281c687823d147a12f43028bf101b6334401d85cc802f000c3c38017001a01145028003001e32740108a0d1a1e00fc02780590146280402081130cae42a4504816f12e208ba022c0030f0e005c001800f193a008401f83170092161c060819d03e201042c2845d0b0e2bfc69c8acb0cfa012c0228a43009e1bcc06384e30d3101163028bf101f22e8406d8af11b1e054c069869b10561d3c022404b959629bc51f804f0de6181407c85a90045012600680df000501063c28002807f005c001800d0042006e2f78e3e802f0014006800f1456005c3c38002802f2c9c37783bd1a9a00140018021144e1814559899d01c606740f885d8801f299400680030042001471f81bb1462343c06083850339003600187d5187a000c0dd87d5167d000e020801b0092000c00b800f000a00fc5088a3714c2278c2f7858508a62dbc6e881f10d7e1b042798063073a0032020c041000501260018017001e001402480418f460102024c01f0e9a1e7c4888a11146e298453589e31a1e17bc06880c9010a161415a83a908ca0122020c00307e2005c775801a807f1e7c001400d8ec62bca001c00d098e005c00d8003001a00fc020908b002e006c001800d007e003c0208df70d821e840384041801e14442e7801b002e1d3400289fb11c227944f489ef139639fc3318e97066e01ac4f5878913e63f0421c82371366010436087bf1f121c9c25e803b049e0ccc25f403f8df630f40db80d71959000e001801d0a1e003600b801b0df6003400d88d9002d00de29c83108007006c00b874d001e00140018911142228dc5308a6b069600dc539803f0b9e27ec22684e9125608dc028804b073e137c04282a1069e19ea025cceb009501460df83a30831012e1fa8049869e19f201fc34b1222) (q (ReplayFast.packedGroup 6 0x6400180231efa00041b38ab50e2a12da011c001004600660168a75000600bc6fb802d13ea00041db80190056000c0178df7005a007c3cf80050016103425b8b01039e056448289dd138628c40c380c1063e0c840fe83ad0b0d00be0168f7d0f3e0014000800b005e01343638371005a007c00183b71cde12dc58081cf02b202240c380c113ba0c840f8827f04f6109c6548736805f00b47be8001005604841db837f003e000c03a8019049600b43cf80050016103425b86ef160205a40e7815913ba287c68b818716e61d7c060831f0e4a0aac1ab83ad08be162a00cc019005b1e7c007901100161e7c007801f00560014001802d1bee272c0178031991200041ce8afd063a11ec0de402f801e018c7c486a1074100b60008371005a0a643638038805b003c38087a91f1209142b880178ac200b400b8c88805b010c1378795099900ae002800b1b4a1e7c005802b000600147be84b701ce2c042da80e8805700040128c8915fa11fc1a48068802f000457e83c9085e169c1a483731dce09d2009c28f0e5d00160028a7500264042002c00b0006005c002802d0f3e3df400083c7167e00ac211839502b22c0425b402d80020014011c3c71912002a002c0310006005c0028df7004600b4301802f001600ec4fa403180460062017c0230006005c0198a5a8047001400b80031bee002c3cf8c89001e0e740ae401780161cac00580170b3a008c00b8003084a00bc07b8592805f09dc52d4023806e005e005800300021c0400b802300c211f403f86e5198a1e7c2eb40238016000431c80030d6210943cf800f00ee172a00bc00b000200bc00580010f3e322402a8afc800b002c0028003002e008c01a8a5b1bbe00c201ac0230006005c005857b1efa00f47da8034807b002c2bd800300020bac580879f01d1008e0018017004500e605c8c88804b1c04000827d05d6018200bc017004a00e401886030f3e002c0dd803b80020edc04b857c806300c40004039802e00de3c48fb50016000c6f8803580020c9482540319efa1e840188120806718243d0802d806228c2012c019002f002c0168025002e07c400f800b051e0c7200bc00b00661c040018b6f212a1b1c2028fb31f761b8c2a6854b0f3e005c2d64033800200be6f88060805b1acc84a81f100b600963d0879f001e272a00cc00314b5003657e8d4c8017002c808800d00164052006c00b003200041e3800d007a0d9c0128001078e3062012c7a113d207944f34019801606ec001800b003e2bec000840d003237dc7d2812513950066001800b003e00340898afb1c7a0064000840d06e21e844e589e9029e049426f8dcb13ce07ec101804d006a0eb463982a10cf61bbc3d88025079610c435d8343005e067c1f682628033099c005c00b002629d2005c01314ca004c00680010016006401e8e37209e07c450f8ae7146100661bf801f15f6000420689dd1eba0492005c013001a0004005803d1c6e413c0f883150241002e009800d003e000c1bf8a5b00022bec3cf800b024210344ee812503f6080c01a83ad054219ec37784b6801700041b883b70226000c00587b107a6063c6368119143e171c1d9816a801b00b4808800d000600b400c87a113661e245cd8704805b004c006800314b626a46d687890fba2902006c033202200cc0018019000600cc016800d0f1215c4309861520761e8459689f1132e27cc38e89710d36017406680aa805b00cc8088003006600640198003001a15c40168001078e40ec18b824b0f4200ec4f8899712461e24382871d177e1a6c02e87b107ea2d92019c001005a0d940068013005500b60168f7d005a0034001800106fe048452d80330c1e29d4520802d13ba000c006801f005a0dfc000812114b600cc03a87891f6a00042068a65008e29b2019ca75006301d400f8001081a26a44ee83ed1d6a2f2c49182af075a129a017c001081a27c44fb89cb13e61c74023402d80260034001801f00ea000420685710f4227c44e589e9132e05740928b63055e0eb2015c001078e2cdc2508b4c804b000463980b50f61008e3cf800f0033032c3194017821a146a007c001076e003a006c267001a000c00083b7002e0d940468703025614645a680bd03e2127c04a808f013e335c25b80190b621bbc28e867d0c06041a00bc00d0006004c00b81df00161eec66c40178b6201cc2c9401380020edc3cf800f807217146a6400d84ce003400780130f3e00041db803900a5004e0098266802b163c07a85928027000c212879f00020edc01c81d6801f0004006808d04cd0036007800d000610947be84b70b1e06b42c9400f9efa000c17384b6801b00340018f7d000212dc00a86ef1f6a0c22006c00106ca0f1c0018a5d00160f4c1f589f702563adc58581eb05b60af2002c001078e02a2001c0010fd22d142518f7a8003008c0018021000a004c201800f0bde009400180050026100c24e8001001a00b42c2801709e50096000828f004717a4009c013000238040014013800a0034001802d0a22003c3258021002627fc1398a0d009e2b140208a09004e008c0b1401b8436006a011c02106fe239401187871401008e07c849b0706051c0a24013801a000c0168511001e008400985ef0b0a114c3528d111b9640a402080010cee1ed40118b6f03e20c741d48025005617bc02783a91a1e) (ReplayFast.packedGroup 4 0x1bcc21485a509d619940038c67018207240ec8c2301e238ca014c25f0af21d62011c24b05e210fc77082a306ad00364fd8d4714fa29ac53089110b761e2453980091b1a25c43788665018201341b88113081a04ec26a80f11632094c2be83e90c06098a005c019000a29f44f18003003e298400081ed001e3ea412583710016156c1a8800c80172444000840d144a01842b0805515fa1ec46a686ef02d2073c072818700163cc42308387026d0066001800513c600644e4801f040237dc4888001081a049200cc00513c6000c00f8a61122200042068019146e004468785ef0192161415a87a302490066000837102260014001801f14c229f42068cfd03da291c01480f10032156c2e3804d027a10c46a64019948e42a40ee8911144a015c2b08c0b1b822cc46918579206213aa00ac0050006006400a800f1f5100560018005135e29f453589e3003e244400a8a370012033c1fd8e92802b00144f18a7d14d6000c00f89af0032003c4fd83a70496298448880150046291c4de80fb07d20f9c19c802b005a29cc00483ff085100b6000869500aa0e4457e8b8510f900ae0618e2f070202da011c0011c52002457e8b84802b003c0008061002a1e242124019800a000c00480e10dde08a4000400b8ac22dcc3af86a9184e0d5a002c00b000a))) (q (ReplayFast.packedGroup 3 0x1c1e380030f621bbc0044007800a29e4003800500061c0400584b71f51002e0058113000e1c0400289e3003e000c5308001081a00941b88a37001a00c438087a9001e000c002802514c229f451280171f11003653e89110022343c2f785850192013c013845318021a2c53986c7144a158422a8c0b0cba006c11a822e8017001c00f800513c6000c4d78013146e00941038fa8800f001453c800514d6278c001801f122200042068007139237dc05f4007800600145358015001628dc00c811314fa278c00f8a61122200042068371001e27ec6a3814f144a01340068a47077207cc6758a730d761bfc01180290dde) (q (ReplayFast.packedGroup 1 0xc0008005003a008434285e2800b000c00240078e260002002c79f001e143a001c00300021ebc0c840038006000400383c7000a3792001c0050002) (ReplayFast.packedGroup 0 0x380030bd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2161839 : (runProg 6 (evenMask 217) (s2161839,get4 s2161839 0) p2161839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h52 h53 h58 h59 h61 h64 h91 h110 h122 h123 h125 h126 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u126 Z3158 126)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2161839 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z860,Z4092,Z860,Z860⟩,(R Z1581 u91 91),(R Z2354 u62 62)⟩,⟨⟨(R u7 Z295 7),Z3642,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1004,Z1741,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u27 Z490 27),Z3927,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1186,Z1890,(R u126 Z2784 126)⟩,⟨⟨(R u70 Z670 70),Z4004,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,Z2117,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3388,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z4109,Z896,Z896⟩,Z1617,Z2404⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3749,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1055 u69 69),Z1769,(R u123 Z2625 123)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3947,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u70 Z1941 70),Z2813⟩,⟨⟨(R u71 Z721 71),Z4023,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3469,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,(R Z4127 u53 53),Z931,Z931⟩,Z1639,Z2429⟩,⟨⟨Z421,Z3868,Z421,Z421⟩,(R u70 Z1099 70),Z1806,Z2686⟩,⟨⟨Z580,Z3968,Z580,Z580⟩,(R u27 Z1377 27),(R u71 Z1994 71),Z2846⟩,⟨⟨Z758,Z4042,Z758,Z758⟩,(R u126 Z1517 126),Z2261,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3524,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z4146,Z981,Z981⟩,Z1705,Z2469⟩,⟨⟨Z457,Z3911,Z457,Z457⟩,(R u71 Z1146 71),Z1846,Z2736⟩,⟨⟨Z625,Z3988,Z625,Z625⟩,Z1394,Z2028,Z2887⟩,⟨⟨Z792,Z4060,Z792,Z792⟩,(R u27 Z1541 27),(R (R Z2298 u41 41) u173 173),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3355,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z4096,Z872,Z872⟩,(R Z1585 u91 91),Z2385⟩,⟨⟨(R u71 Z301 71),Z3651,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1032,Z1745,Z2586⟩,⟨⟨Z504,Z3931,Z504,Z504⟩,Z1200,(R Z1901 u69 69),(R u126 Z2788 126)⟩,⟨⟨Z686,Z4008,Z686,Z686⟩,(R (R Z1449 u25 25) u157 157),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3415,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z900 27),Z4114,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1623,Z2411⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3810,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1069 6),Z1775,(R u123 Z2640 123)⟩,⟨⟨Z557,Z3953,Z557,Z557⟩,(R (R Z1317 u89 89) u122 122),(R Z1952 u110 110),Z2824⟩,⟨⟨(R u71 Z729 71),(R Z4027 u53 53),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1492,(R u123 Z2202 123),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z163,Z3473,Z163,Z163⟩,⟨(R Z950 u91 91),Z4132,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2434⟩,⟨⟨Z431,Z3896,Z431,Z431⟩,Z1105,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2690⟩,⟨⟨(R Z601 u5 5),Z3972,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1381 27),(R u71 Z2002 71),Z2856⟩,⟨⟨Z771,Z4047,Z771,Z771⟩,(R u126 Z1522 126),Z2265,Z3247⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3548,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z988,Z4150,Z988,Z988⟩,Z1716,Z2480⟩,⟨⟨Z466,Z3915,Z466,Z466⟩,(R u71 Z1153 71),Z1850,(R Z2750 u125 125)⟩,⟨⟨Z633,Z3992,Z633,Z633⟩,Z1414,Z2038,Z2897⟩,⟨⟨(R u65 Z821 65),Z4079,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1546 27),(R (R Z2326 u110 110) u125 125),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z4101,Z878,Z878⟩,Z1590,Z2389⟩,⟨⟨(R u71 Z309 71),Z3689,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1039,Z1751,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z526 u91 91),Z3937,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1212,(R u6 Z1920 6),(R u126 Z2793 126)⟩,⟨⟨(R u7 Z695 7),Z4014,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R (R Z2165 u105 105) u110 110),(R u123 Z3084 123)⟩⟩,⟨⟨⟨Z88,Z3424,Z88,Z88⟩,⟨(R u27 Z907 27),(R Z4118 u53 53),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1629,Z2415⟩,⟨⟨(R u1 Z370 1),Z3820,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1076 6),Z1784,Z2676⟩,⟨⟨Z568,Z3958,Z568,Z568⟩,(R Z1321 u122 122),(R u7 Z1968 7),Z2833⟩,⟨⟨Z739,Z4032,Z739,Z739⟩,Z1508,Z2251,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z189,Z3495,Z189,Z189⟩,⟨Z957,Z4136,Z957,Z957⟩,(R (R Z1687 u105 105) u113 113),Z2444⟩,⟨⟨Z440,Z3901,Z440,Z440⟩,(R u7 Z1118 7),Z1828,Z2694⟩,⟨⟨Z609,Z3978,Z609,Z609⟩,Z1386,Z2011,Z2863⟩,⟨⟨Z778,Z4052,Z778,Z778⟩,Z1528,Z2269,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3603,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z995,Z4155,Z995,Z995⟩,Z1722,(R Z2484 u110 110)⟩,⟨⟨Z474,Z3919,Z474,Z474⟩,Z1163,(R (R Z1876 u5 5) u53 53),Z2765⟩,⟨⟨(R u6 Z647 6),Z3996,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1418,Z2049,Z2903⟩,⟨⟨Z845,Z4083,Z845,Z845⟩,Z1558,Z2331,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z4105,Z886,Z886⟩,(R (R Z1610 u64 64) u160 160),Z2394⟩,⟨⟨(R u71 Z313 71),Z3696,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1048,Z1758,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z532,Z3942,Z532,Z532⟩,Z1283,(R u6 Z1925 6),Z2802⟩,⟨⟨(R Z709 u143 143),Z4019,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2169 u110 110) u122 122),Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3443,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z916 27),Z4123,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1635,Z2420⟩,⟨⟨(R u65 Z396 65),Z3854,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1091 70),Z1795,Z2682⟩,⟨⟨Z575,Z3964,Z575,Z575⟩,(R (R (R u27 (R Z1346 u25 25) 27) u59 59) u155 155),(R u7 Z1978 7),Z2841⟩,⟨⟨Z749,Z4038,Z749,Z749⟩,Z1512,Z2256,(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3505,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z4141,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1698,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z450,Z3905,Z450,Z450⟩,(R u7 Z1130 7),Z1839,Z2698⟩,⟨⟨Z616,Z3982,Z616,Z616⟩,Z1390,Z2019,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z787,Z4056,Z787,Z787⟩,Z1537,Z2274,Z3298⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3633,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,(R Z4161 u53 53),Z1000,Z1000⟩,Z1730,Z2560⟩,⟨⟨Z481,Z3923,Z481,Z481⟩,Z1174,Z1883,Z2780⟩,⟨⟨(R u6 Z653 6),Z4000,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1423 u91 91),Z2060,Z2909⟩,⟨⟨Z852,Z4087,Z852,Z852⟩,Z1569,Z2340,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z4093,Z863,Z863⟩,(R Z1582 u91 91),Z2382⟩,⟨⟨(R u7 Z296 7),Z3644,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1015,Z1742,Z2579⟩,⟨⟨(R u27 Z493 27),Z3928,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1190,Z1892,Z2785⟩,⟨⟨(R u70 Z673 70),(R Z4005 u53 53),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u61 Z1432 61),Z2135,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3390,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z4110,Z897,Z897⟩,Z1620,Z2406⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3750,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1057,Z1772,(R u123 Z2628 123)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3948,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1944 70),Z2814⟩,⟨⟨(R u71 Z723 71),Z4024,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1484,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨Z141,Z3470,Z141,Z141⟩,⟨Z937,Z4128,Z937,Z937⟩,Z1640,Z2430⟩,⟨⟨Z424,Z3870,Z424,Z424⟩,(R u70 Z1100 70),Z1812,Z2687⟩,⟨⟨Z586,(R Z3969 u53 53),Z586,Z586⟩,(R u27 Z1378 27),(R u71 Z1997 71),Z2847⟩,⟨⟨Z760,(R Z4043 u53 53),Z760,Z760⟩,Z1518,Z2262,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3545,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z984,Z4147,Z984,Z984⟩,Z1707,Z2470⟩,⟨⟨Z459,Z3912,Z459,Z459⟩,(R u71 Z1148 71),Z1847,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3989,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,Z2033,Z2890⟩,⟨⟨(R u1 Z795 1),Z4062,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1543,Z2317,(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R Z4097 u53 53),Z873,Z873⟩,(R Z1586 u91 91),Z2386⟩,⟨⟨(R u71 Z302 71),Z3661,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1034,Z1746,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z507,Z3932,Z507,Z507⟩,Z1202,(R Z1902 u69 69),(R u126 Z2790 126)⟩,⟨⟨(R u7 Z688 7),Z4009,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1456,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u123 (R Z3050 u91 91) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3417,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z4115,Z902,Z902⟩,Z1626,Z2412⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3811,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1071 6),Z1777,(R Z2643 u113 113)⟩,⟨⟨Z564,Z3954,Z564,Z564⟩,(R (R Z1318 u89 89) u122 122),Z1958,(R Z2829 u53 53)⟩,⟨⟨(R u71 Z730 71),Z4028,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1493,Z2214,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z164,Z3488,Z164,Z164⟩,⟨Z951,Z4133,Z951,Z951⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨Z433,Z3897,Z433,Z433⟩,Z1110,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2691⟩,⟨⟨(R Z602 u5 5),Z3973,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1382 27),(R u71 Z2003 71),Z2857⟩,⟨⟨Z772,Z4049,Z772,Z772⟩,(R u126 Z1523 126),Z2266,(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3550,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z990,Z4152,Z990,Z990⟩,Z1718,Z2481⟩,⟨⟨Z468,Z3916,Z468,Z468⟩,(R u71 Z1155 71),Z1851,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3993,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,Z2042,Z2899⟩,⟨⟨(R u65 Z824 65),Z4080,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1547 27),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z4102,Z880,Z880⟩,Z1595,Z2390⟩,⟨⟨(R u71 Z310 71),Z3690,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1041,Z1752,(R Z2593 u122 122)⟩,⟨⟨Z527,Z3938,Z527,Z527⟩,Z1213,(R u6 Z1921 6),(R u126 Z2794 126)⟩,⟨⟨(R u7 Z703 7),Z4015,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2166 u105 105) u110 110) u122 122),(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3425,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z909 27),Z4119,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1631,Z2416⟩,⟨⟨(R u1 Z373 1),Z3823,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1077 6),Z1786,Z2677⟩,⟨⟨Z569,Z3959,Z569,Z569⟩,(R u27 Z1339 27),(R u7 Z1971 7),Z2834⟩,⟨⟨Z743,Z4034,Z743,Z743⟩,Z1509,Z2252,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨⟨Z190,Z3498,Z190,Z190⟩,⟨Z963,Z4137,Z963,Z963⟩,Z1693,Z2450⟩,⟨⟨Z442,Z3902,Z442,Z442⟩,(R u7 Z1120 7),Z1829,Z2695⟩,⟨⟨Z610,Z3979,Z610,Z610⟩,Z1387,Z2013,Z2869⟩,⟨⟨Z781,Z4053,Z781,Z781⟩,Z1534,Z2270,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3610,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z996,Z4157,Z996,Z996⟩,Z1724,(R Z2485 u110 110)⟩,⟨⟨(R u27 Z477 27),Z3920,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1168,(R (R Z1878 u5 5) u53 53),Z2766⟩,⟨⟨(R u6 Z648 6),Z3997,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1419,Z2051,Z2906⟩,⟨⟨Z847,Z4084,Z847,Z847⟩,Z1562,Z2333,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z4106,Z889,Z889⟩,(R (R Z1612 u64 64) u160 160),Z2395⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3743,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1051 u69 69),Z1760,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z538,Z3944,Z538,Z538⟩,Z1286,(R Z1926 u166 166),Z2806⟩,⟨⟨(R u71 Z714 71),Z4020,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1480 u89 89) u125 125),Z2170,Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3445,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z4124,Z921,Z921⟩,Z1636,Z2421⟩,⟨⟨(R u65 Z399 65),Z3865,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1093 70),Z1798,Z2683⟩,⟨⟨Z577,Z3965,Z577,Z577⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u71 Z1988 71),Z2843⟩,⟨⟨Z751,Z4039,Z751,Z751⟩,Z1513,Z2258,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3517,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z977 u52 52) u148 148),(R Z4142 u53 53),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1699,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z451,Z3906,Z451,Z451⟩,(R u71 Z1139 71),Z1840,Z2699⟩,⟨⟨Z618,Z3983,Z618,Z618⟩,Z1391,Z2022,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z789,Z4057,Z789,Z789⟩,Z1538,Z2275,Z3299⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3635,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z4162,Z1001,Z1001⟩,Z1731,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R u27 Z484 27),Z3924,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1178,Z1884,(R u126 Z2781 126)⟩,⟨⟨(R u70 Z661 70),Z4001,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1424 u91 91),Z2061,Z2910⟩,⟨⟨Z854,Z4089,Z854,Z854⟩,Z1570,Z2342,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z4094,Z866,Z866⟩,(R Z1583 u91 91),Z2383⟩,⟨⟨(R u7 Z297 7),Z3645,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R Z1027 u5 5) u53 53),Z1743,Z2580⟩,⟨⟨Z496,(R Z3929 u53 53),Z496,Z496⟩,Z1194,Z1895,Z2786⟩,⟨⟨(R u70 Z676 70),(R Z4006 u53 53),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u61 Z1437 61),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3412,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z4112,Z898,Z898⟩,Z1621,Z2409⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3756,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1060 6),Z1773,(R u123 Z2629 123)⟩,⟨⟨Z554,Z3951,Z554,Z554⟩,Z1307,(R u70 Z1947 70),Z2815⟩,⟨⟨(R u71 Z726 71),Z4025,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R u61 (R Z3129 u53 53) 61) u62 62)⟩⟩,⟨⟨⟨Z161,Z3471,Z161,Z161⟩,⟨(R Z948 u91 91),Z4129,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1644 1),Z2431⟩,⟨⟨Z425,Z3871,Z425,Z425⟩,(R u70 Z1102 70),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2688⟩,⟨⟨Z587,(R Z3970 u53 53),Z587,Z587⟩,(R u27 Z1379 27),(R u71 Z1999 71),Z2853⟩,⟨⟨Z761,Z4044,Z761,Z761⟩,Z1519,Z2263,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3546,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,(R Z4148 u53 53),Z985,Z985⟩,Z1710,Z2471⟩,⟨⟨Z460,Z3913,Z460,Z460⟩,(R u71 Z1150 71),Z1848,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3990,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1412,Z2034,Z2891⟩,⟨⟨(R u1 Z798 1),Z4077,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1544,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z4098,Z875,Z875⟩,Z1587,Z2387⟩,⟨⟨(R u71 Z303 71),Z3663,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1035,Z1748,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z521 u91 91),Z3933,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1207,Z1905,Z2791⟩,⟨⟨(R u7 Z691 7),Z4010,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,Z2158,Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3420,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z903 27),Z4116,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1627,Z2413⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3816,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1073 6),Z1778,Z2674⟩,⟨⟨Z565,Z3956,Z565,Z565⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1965 7),(R Z2830 u53 53)⟩,⟨⟨(R u71 Z732 71),Z4029,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1505 u62 62),(R Z2218 u105 105),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z187,Z3489,Z187,Z187⟩,⟨Z952,Z4134,Z952,Z952⟩,(R u65 Z1673 65),Z2437⟩,⟨⟨Z434,Z3898,Z434,Z434⟩,(R u7 Z1113 7),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2692⟩,⟨⟨(R Z604 u5 5),Z3974,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1384 27),(R u71 Z2004 71),Z2859⟩,⟨⟨Z775,Z4050,Z775,Z775⟩,(R u126 Z1525 126),Z2267,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3551,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z992,(R Z4153 u53 53),Z992,Z992⟩,Z1720,(R Z2482 u110 110)⟩,⟨⟨Z469,Z3917,Z469,Z469⟩,(R u71 Z1156 71),Z1852,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3994,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,Z2045,Z2900⟩,⟨⟨(R u65 Z830 65),Z4081,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1552 27),(R (R Z2328 u105 105) u125 125),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z4103,Z882,Z882⟩,Z1601,Z2392⟩,⟨⟨(R u71 Z311 71),Z3691,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1043,Z1754,Z2594⟩,⟨⟨Z528,Z3940,Z528,Z528⟩,Z1215,(R u6 Z1923 6),(R u126 Z2796 126)⟩,⟨⟨(R u7 Z704 7),Z4016,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2167 u105 105) u122 122),(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3427,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z4120,Z911,Z911⟩,Z1633,Z2418⟩,⟨⟨(R u1 Z379 1),Z3824,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1086 70),Z1789,Z2679⟩,⟨⟨Z573,Z3960,Z573,Z573⟩,(R (R (R u27 (R Z1344 u25 25) 27) u59 59) u155 155),(R u7 Z1976 7),Z2835⟩,⟨⟨Z745,Z4035,Z745,Z745⟩,Z1510,Z2253,Z3211⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3500,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4139,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1695,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z443,Z3903,Z443,Z443⟩,(R u7 Z1127 7),Z1831,Z2696⟩,⟨⟨Z612,Z3980,Z612,Z612⟩,Z1388,Z2016,Z2875⟩,⟨⟨Z784,Z4054,Z784,Z784⟩,(R u27 Z1535 27),Z2271,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,(R Z4158 u53 53),Z998,Z998⟩,Z1725,(R Z2487 u110 110)⟩,⟨⟨Z478,Z3921,Z478,Z478⟩,Z1170,Z1880,(R (R Z2777 u53 53) u62 62)⟩,⟨⟨(R u6 Z650 6),Z3998,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1420,Z2054,Z2907⟩,⟨⟨Z849,(R Z4085 u53 53),Z849,Z849⟩,Z1563,Z2334,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3385,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z4107,Z892,Z892⟩,(R (R Z1613 u64 64) u160 160),Z2399⟩,⟨⟨Z315,Z3745,Z315,Z315⟩,(R Z1053 u69 69),Z1763,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3945,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u70 Z1935 70),Z2811⟩,⟨⟨(R u71 Z717 71),Z4021,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2188,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3446,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z4125,Z925,Z925⟩,Z1637,Z2422⟩,⟨⟨(R u65 Z405 65),Z3866,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1095 70),Z1799,Z2684⟩,⟨⟨Z578,Z3966,Z578,Z578⟩,Z1375,(R u71 Z1991 71),Z2844⟩,⟨⟨Z752,Z4040,Z752,Z752⟩,(R u126 Z1514 126),Z2259,Z3231⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3519,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z979,Z4143,Z979,Z979⟩,Z1701,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z453,Z3907,Z453,Z453⟩,(R u71 Z1142 71),Z1841,Z2729⟩,⟨⟨Z619,Z3984,Z619,Z619⟩,Z1392,Z2023,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z790,(R Z4058 u53 53),Z790,Z790⟩,(R u27 Z1539 27),Z2276,Z3300⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3639,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z4164,Z1002,Z1002⟩,Z1733,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R u27 Z486 27),Z3925,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1181,Z1886,Z2782⟩,⟨⟨(R u70 Z664 70),Z4002,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1426 u91 91),Z2062,Z2911⟩,⟨⟨Z856,Z4090,Z856,Z856⟩,Z1575,(R Z2352 u62 62),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z4095,Z868,Z868⟩,Z1584,Z2384⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3647,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1028 u5 5) u53 53),Z1744,Z2583⟩,⟨⟨Z501,(R Z3930 u53 53),Z501,Z501⟩,Z1196,(R Z1900 u69 69),(R u126 Z2787 126)⟩,⟨⟨(R Z682 u110 110),Z4007,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u61 Z1443 61),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3413,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z899,Z4113,Z899,Z899⟩,Z1622,Z2410⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3757,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1063 6),Z1774,Z2630⟩,⟨⟨Z556,Z3952,Z556,Z556⟩,Z1312,(R u70 Z1950 70),Z2823⟩,⟨⟨(R u71 Z727 71),Z4026,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2201,(R u126 Z3199 126)⟩⟩,⟨⟨⟨Z162,Z3472,Z162,Z162⟩,⟨(R Z949 u91 91),Z4131,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1647 1),Z2433⟩,⟨⟨Z428,Z3872,Z428,Z428⟩,(R u70 Z1103 70),(R (R Z1821 u44 44) u164 164),Z2689⟩,⟨⟨Z592,Z3971,Z592,Z592⟩,(R u27 Z1380 27),(R u71 Z2000 71),Z2854⟩,⟨⟨Z763,Z4045,Z763,Z763⟩,(R u126 Z1520 126),Z2264,Z3245⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3547,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z4149,Z986,Z986⟩,Z1715,Z2478⟩,⟨⟨Z463,Z3914,Z463,Z463⟩,(R u71 Z1152 71),Z1849,(R Z2749 u113 113)⟩,⟨⟨(R Z631 u69 69),Z3991,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1413,Z2035,Z2896⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4078,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,(R u27 Z1545 27),(R (R (R Z2325 u105 105) u110 110) u125 125),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z4099,Z876,Z876⟩,Z1589,Z2388⟩,⟨⟨(R u71 Z308 71),Z3665,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1037,Z1749,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z525 u91 91),Z3934,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1210,(R u6 Z1918 6),Z2792⟩,⟨⟨(R u7 Z694 7),Z4013,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3422,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z4117,Z905,Z905⟩,Z1628,Z2414⟩,⟨⟨Z368,Z3817,Z368,Z368⟩,(R u6 Z1074 6),Z1780,Z2675⟩,⟨⟨Z566,Z3957,Z566,Z566⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1967 7),(R Z2832 u53 53)⟩,⟨⟨Z735,Z4031,Z735,Z735⟩,(R Z1506 u62 62),Z2250,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨⟨Z188,Z3491,Z188,Z188⟩,⟨Z954,(R Z4135 u53 53),Z954,Z954⟩,(R u65 Z1679 65),Z2439⟩,⟨⟨Z437,Z3900,Z437,Z437⟩,(R u7 Z1116 7),Z1827,Z2693⟩,⟨⟨Z607,Z3977,Z607,Z607⟩,(R u27 Z1385 27),Z2005,Z2862⟩,⟨⟨Z777,Z4051,Z777,Z777⟩,(R u126 Z1526 126),Z2268,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3602,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z993,Z4154,Z993,Z993⟩,Z1721,(R Z2483 u110 110)⟩,⟨⟨Z472,Z3918,Z472,Z472⟩,Z1158,(R (R Z1875 u5 5) u53 53),Z2753⟩,⟨⟨(R u6 Z644 6),Z3995,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,Z2048,Z2902⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4082,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u27 Z1553 27),Z2330,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z4104,Z884,Z884⟩,(R (R Z1609 u64 64) u160 160),Z2393⟩,⟨⟨(R u71 Z312 71),Z3692,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1045,Z1757,Z2613⟩,⟨⟨Z529,Z3941,Z529,Z529⟩,Z1269,(R u6 Z1924 6),(R u126 Z2797 126)⟩,⟨⟨(R u7 Z706 7),Z4018,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1478 u125 125),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3441,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z913 27),Z4122,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1634,Z2419⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3825,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u70 Z1089 70),Z1794,Z2680⟩,⟨⟨Z574,Z3962,Z574,Z574⟩,(R (R (R u27 (R Z1345 u25 25) 27) u59 59) u155 155),(R u7 Z1977 7),Z2836⟩,⟨⟨Z746,Z4037,Z746,Z746⟩,(R u126 Z1511 126),Z2254,(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3501,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z4140,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1696,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z448,Z3904,Z448,Z448⟩,(R u7 Z1129 7),Z1837,Z2697⟩,⟨⟨Z613,Z3981,Z613,Z613⟩,Z1389,Z2017,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z786,Z4055,Z786,Z786⟩,Z1536,Z2272,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3632,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,(R Z4159 u53 53),Z999,Z999⟩,Z1727,Z2541⟩,⟨⟨(R u27 Z480 27),Z3922,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1172,Z1881,(R (R Z2778 u53 53) u62 62)⟩,⟨⟨(R u6 Z651 6),Z3999,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,Z2059,Z2908⟩,⟨⟨Z850,Z4086,Z850,Z850⟩,Z1564,Z2336,Z3319⟩⟩⟩,⟨⟨⟨⟨Z35,Z3386,Z35,Z35⟩,⟨Z894,(R Z4108 u53 53),Z894,Z894⟩,Z1615,Z2401⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3746,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1054 u69 69),Z1768,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3946,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u70 Z1938 70),Z2812⟩,⟨⟨(R u71 Z720 71),Z4022,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3449,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z4126,Z928,Z928⟩,Z1638,Z2424⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3867,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1097 70),Z1803,Z2685⟩,⟨⟨Z579,Z3967,Z579,Z579⟩,(R u27 Z1376 27),(R u71 Z1993 71),Z2845⟩,⟨⟨Z755,Z4041,Z755,Z755⟩,(R u126 Z1516 126),Z2260,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3521,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z4144,Z980,Z980⟩,Z1704,Z2467⟩,⟨⟨Z454,Z3908,Z454,Z454⟩,(R u71 Z1144 71),Z1842,Z2730⟩,⟨⟨Z622,Z3987,Z622,Z622⟩,Z1393,Z2025,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z791,Z4059,Z791,Z791⟩,(R u27 Z1540 27),(R u61 Z2279 61),(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3641,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z4166,Z1003,Z1003⟩,Z1736,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z487,Z3926,Z487,Z487⟩,Z1184,Z1889,Z2783⟩,⟨⟨(R u70 Z667 70),Z4003,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2063,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z858,Z4091,Z858,Z858⟩,Z1576,(R Z2353 u62 62),Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2161839 ok2161839)
