import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2458864 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178765) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 15301640199) (lf 55528357437477) (lf 55528357437477)) (lf 4765294659) (lf 778327)) (node (node (lf 918828892453732484) (lf 3473717) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438613270563) (lf 116559507521576) (lf 32438613270563) (lf 32438613270563)) (lf 44535120437257) (lf 1071984270166769830)) (node (node (lf 6641530511650192507012) (lf 3440987) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 14227783764) (lf 3691421747) (lf 3691421747)) (lf 15906611405) (lf 132507057873101)) (node (node (lf 1946378261) (lf 3506557) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 120960776315076) (lf 811059))) (node (node (node (lf 1335443) (lf 3195157) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 12080021521) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734412128323) (lf 193520355475488)) (node (node (lf 1433759) (lf 3522875) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 125356405981236) (lf 7315267629) (lf 7315267629)) (lf 128107668906181) (lf 132506789388457)) (node (node (lf 100615582834835) (lf 3424613) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538930286629) (lf 126458467762266) (lf 33538930286629) (lf 33538930286629)) (lf 16040730831) (lf 1957999)) (node (node (lf 14832345237) (lf 12214902838) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 136903762026649) (lf 1794235))) (node (node (node (lf 319495) (lf 3178785) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 15301640209) (lf 100616656707747) (lf 100616656707747)) (lf 117111747322053) (lf 59930162520101)) (node (node (lf 5570207763) (lf 3342663) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (lf 120410416455883) (lf 61030211084363)) (node (node (lf 10330428896601853558792) (lf 3162479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1499191) (lf 138554169589866) (lf 1499191) (lf 1499191)) (lf 114912858317001) (lf 132507192090799)) (node (node (lf 12819095707) (lf 15436128358) (lf 12819095707) (lf 12819095707)) (lf 139101174472861) (lf 14967070875) (lf 7449862207))) (node (node (node (lf 368657) (lf 3408169) (lf 368657) (lf 368657)) (node (lf 10920724719606218145828) (lf 12886147096) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 56630687883331) (lf 1062977070777794724)) (node (node (lf 29139004497941) (lf 3227987) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 14631305306) (lf 1450033) (lf 1450033)) (lf 7315497035) (lf 68726792478821)) (node (node (lf 1269787) (lf 3506547) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 6107586579) (lf 13577312605488510795824)) (node (node (lf 2617548835) (lf 12080021511) (lf 2617548835) (lf 2617548835)) (lf 105015911309471) (lf 68725718556749) (lf 3187075)))) (node (node (node (node (lf 286727) (lf 3293453) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 15704342535) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033746499) (lf 6376087639)) (node (node (lf 253959) (lf 3408183) (lf 253959) (lf 253959)) (node (lf 10994736881380318609451) (lf 126455112319016) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1477220814650114056) (lf 132506789404901)) (node (node (lf 30238247673875) (lf 3318163) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959873587) (lf 128657088397396) (lf 3959873587) (lf 3959873587)) (lf 5436465223) (lf 130307900350637)) (node (node (lf 4093911069) (lf 1105925) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 990910679573102740) (lf 3080313))) (node (node (node (lf 1089541) (lf 3211543) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 12482723857) (lf 1368103) (lf 1368103)) (lf 55530505183301) (lf 6913040483)) (node (node (lf 1187857) (lf 3162431) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 136351522422836) (lf 97318390292645) (lf 97318390292645)) (lf 7969930299079227113608) (lf 136905372803273)) (node (node (lf 819738705199775878) (lf 3359079) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11363464596172608782372) (lf 138553095848026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714439) (lf 62129856897071)) (node (node (lf 2214846487) (lf 1572997) (lf 2214846487) (lf 2214846487)) (lf 11658900734477227884572) (lf 136354006204568) (lf 208915598770268))) (node (node (node (lf 1368199) (lf 3293473) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 15704342545) (lf 127005875314855) (lf 127005875314855)) (lf 7822338331541218279556) (lf 1603340847750594596)) (node (node (lf 3422773267) (lf 3457353) (lf 3422773267) (lf 3422773267)) (node (lf 7449600047) (lf 116560715481146) (lf 7449600047) (lf 7449600047)) (lf 120410416439491) (lf 61030076801099)) (node (node (lf 84122774184073) (lf 3342703) (lf 84122774184073) (lf 84122774184073)) (lf 34638307680279) (lf 941365585509941392) (lf 131407411994799)) (node (node (lf 8191210140627843104918) (lf 16107217008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 6241869901) (lf 7382745150))) (node (node (node (lf 368669) (lf 3522857) (lf 368669) (lf 368669)) (node (lf 10920724719606218129416) (lf 119856968712216) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 98531217821735768159698950) (lf 61029808136231)) (node (node (lf 83417800140907063963435012) (lf 3424597) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 16107700336) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6241755205) (lf 68726792478765)) (node (node (lf 10404224882845128286226) (lf 3424633) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772715033) (lf 51132995624981) (lf 132507192107217)) (node (node (lf 2886000675) (lf 12482723847) (lf 2886000675) (lf 2886000675)) (lf 860289795624386718) (lf 139103053766869) (lf 3260675)))) (node (node (node (node (lf 548899) (lf 3244303) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 16643981319) (lf 99517145063587) (lf 99517145063587)) (lf 13356277955) (lf 6376054815)) (node (node (lf 647199) (lf 3522871) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 138549740404776) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119310502125765) (lf 136905372803303)) (node (node (lf 47832447000599) (lf 3473761) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840787) (lf 14630469718) (lf 3959840787) (lf 3959840787)) (lf 6375989323) (lf 139104396091597)) (node (node (lf 6241624093) (lf 1187973) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 52232641372183) (lf 25233924152))) (node (node (node (lf 565253) (lf 3375385) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 13422362641) (lf 56628540153895) (lf 56628540153895)) (lf 97926681079912863791333380) (lf 7181492323)) (node (node (lf 663569) (lf 3547567) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 109963377180726) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443753096) (lf 9150666052579048063176)) (node (node (lf 18143619768341) (lf 3506535) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464596172608667668) (lf 136354743648356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465225) (lf 61030076833839)) (node (node (lf 4228112411) (lf 14228168788) (lf 4228112411) (lf 4228112411)) (lf 139101174472891) (lf 51133398278171) (lf 1711436585126035516))) (node (node (node (lf 79790579942186610048679940) (lf 3178789) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 16643981329) (lf 127005875364007) (lf 127005875364007)) (lf 8412670172896167501956) (lf 130307766132933)) (node (node (lf 10403094675) (lf 3195211) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (lf 981897982156300482) (lf 13355938164155175485482)) (node (node (lf 88520954912905) (lf 3457393) (lf 88520954912905) (lf 88520954912905)) (lf 11437233557518980268054) (lf 5839167571) (lf 1080995317645164718)) (node (node (lf 10625473221738958618640) (lf 16912523388) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228309039) (lf 68725718605909) (lf 16980517057))) (node (node (node (lf 1286289) (lf 3260715) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 131951596797976) (lf 128104984289445) (lf 128104984289445)) (lf 127007486173379) (lf 1612349146650951718)) (node (node (lf 117108257235091) (lf 3359063) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607919) (lf 13422477384) (lf 132504104607919) (lf 132504104607919)) (lf 13758980293) (lf 68727060930637)) (node (node (lf 102814874558611) (lf 3539321) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119913) (lf 1531274456545771540) (lf 16175177937)) (node (node (lf 11476967587) (lf 13422362631) (lf 11476967587) (lf 11476967587)) (lf 12953575601) (lf 1135028616763703500) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 3358995) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 10200743953) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 6376104017)) (node (node (lf 1695889) (lf 3359035) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 109963242962996) (lf 4094009387) (lf 4094009387)) (lf 128107668906183) (lf 136904835915945)) (node (node (lf 84023517438318590189256710) (lf 3228003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638579221) (lf 16107044950) (lf 31339638579221) (lf 31339638579221)) (lf 7449862223) (lf 9298240007368016167084)) (node (node (lf 10805813397) (lf 11275378728) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 1540282755446259734) (lf 2072795))) (node (node (node (lf 1613957) (lf 3162395) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 704529) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125907571876035) (lf 7181459491)) (node (node (lf 1712273) (lf 3342661) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 125356540198966) (lf 3288719399) (lf 3288719399)) (lf 58829979607107) (lf 9150666052579047833768)) (node (node (lf 18143619751945) (lf 3457387) (lf 18143619751945) (lf 18143619751945)) (node (lf 12617949332) (lf 136354877866086) (lf 12617949332) (lf 12617949332)) (lf 62127843418185) (lf 7449927727)) (node (node (lf 10805829787) (lf 14630821978) (lf 10805829787) (lf 10805829787)) (lf 106115557138605) (lf 12765561280206010400794) (lf 2072765))) (node (node (node (lf 6198790635083801870468) (lf 3211559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (lf 56629748359235) (lf 129757943210180)) (node (node (lf 15944596496403) (lf 3178833) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819226791) (lf 138550948364346) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 1941613)) (node (node (lf 972865490711134356) (lf 3359091) (lf 972865490711134356) (lf 972865490711134356)) (lf 12752183462) (lf 6107619411) (lf 62129856716849)) (node (node (lf 725166411895472272) (lf 10200743943) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115691405487) (lf 8389369941) (lf 16913465536))) (node (node (node (lf 1679493) (lf 3309873) (lf 1679493) (lf 1679493)) (node (lf 1044931881915957412) (lf 100066832859176) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1646665) (lf 128108608413863)) (node (node (lf 99516339658901) (lf 3490135) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607913) (lf 128656283091016) (lf 132504104607913) (lf 132504104607913)) (lf 14832771277) (lf 110016382146554406048989228)) (node (node (lf 981871590655615122) (lf 3391869) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511308765289750364184) (lf 121510599237829) (lf 16175145137)) (node (node (lf 29139809902627) (lf 704519) (lf 29139809902627) (lf 29139809902627)) (lf 12953559201) (lf 1826911) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 15301927012) (lf 55528894308389) (lf 55528894308389)) (lf 5033730115) (lf 6376054815)) (node (node (lf 253969) (lf 3506485) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 11274993704) (lf 58827831861283) (lf 58827831861283)) (lf 1477224663142154308) (lf 127558852591782)) (node (node (lf 7822122132367603810436) (lf 3490139) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 119860995244116) (lf 3959857203) (lf 3959857203)) (lf 8707854109071898132676) (lf 132507057873069)) (node (node (lf 4093878299) (lf 3539325) (lf 4093878299) (lf 4093878299)) (lf 33539064487979) (lf 120960776315028) (lf 679987))) (node (node (node (lf 1597587) (lf 3227925) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 12080783412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530505150531) (lf 1585318752055590944)) (node (node (lf 1695903) (lf 3178813) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 126455917625396) (lf 4094009381) (lf 4094009381)) (lf 128106595131529) (lf 136904835899593)) (node (node (lf 100615985504407) (lf 3457381) (lf 100615985504407) (lf 100615985504407)) (node (lf 33538930286613) (lf 128657491050586) (lf 33538930286613) (lf 33538930286613)) (lf 13893198023) (lf 62129856929895)) (node (node (lf 14832607389) (lf 12482723845) (lf 14832607389) (lf 14832607389)) (lf 11658617006051033448476) (lf 136903761928345) (lf 138554170359994))) (node (node (node (lf 581639) (lf 3211553) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 15302008932) (lf 127004935774371) (lf 127004935774371)) (lf 125907840344261) (lf 55531981545509)) (node (node (lf 1812127763) (lf 3375433) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 138550679928886) (lf 7449468971) (lf 7449468971)) (lf 129206509478091) (lf 61030211084331)) (node (node (lf 10330428900450345598984) (lf 3211631) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 34638441930791) (lf 136355548954736) (lf 34638441930791) (lf 34638441930791)) (lf 132505178595533) (lf 132507192058063)) (node (node (lf 12819095703) (lf 15704342533) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 999920078253801626) (lf 901214))) (node (node (node (lf 630801) (lf 3424553) (lf 630801) (lf 630801)) (node (lf 10920688686960707141640) (lf 109961363914776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 56630687948871) (lf 1892455)) (node (node (lf 46731190542357) (lf 3277139) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688745) (lf 15302393956) (lf 62125695688745) (lf 62125695688745)) (lf 5436448837) (lf 59930565189709)) (node (node (lf 32437539397651) (lf 3252619) (lf 32437539397651) (lf 32437539397651)) (lf 31339772813353) (lf 102157552558725185994768402) (lf 1657386792661942320)) (node (node (lf 2885984291) (lf 12080701492) (lf 2885984291) (lf 2885984291)) (lf 864796144299327662) (lf 68725718556701) (lf 3195139)))) (node (node (node (node (lf 548871) (lf 3326221) (lf 548871) (lf 548871)) (node (lf 88255274414894044026257412) (lf 15704580202) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5570617411) (lf 6376087631)) (node (node (lf 385031) (lf 3424567) (lf 385031) (lf 385031)) (node (lf 837765199746654370) (lf 128654135607336) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142154248) (lf 136904835916005)) (node (node (lf 47830433718291) (lf 3375457) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405347) (lf 131955623329876) (lf 3691405347) (lf 3691405347)) (lf 6376005711) (lf 139104396091621)) (node (node (lf 6241394717) (lf 1089543) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051482) (lf 52232641470535) (lf 25233924152))) (node (node (node (lf 73733) (lf 3227927) (lf 73733) (lf 73733)) (node (lf 30239321546787) (lf 12483436602) (lf 30239321546787) (lf 30239321546787)) (lf 55531042054213) (lf 7181475939)) (node (node (lf 139273) (lf 3277119) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 138550545711156) (lf 11879686315) (lf 11879686315)) (lf 8560226109437932765320) (lf 136905372803241)) (node (node (lf 819742003801809030) (lf 3408231) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11363464596172608782356) (lf 126459138850916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040845519) (lf 7584211023)) (node (node (lf 4228128799) (lf 13422362629) (lf 4228128799) (lf 4228128799)) (lf 106115557187765) (lf 136354006106264) (lf 208915598770236))) (node (node (node (lf 1630343) (lf 3359011) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 15704662122) (lf 100617059360931) (lf 100617059360931)) (lf 8412634141899923931268) (lf 1603336999258325028)) (node (node (lf 5570256915) (lf 3490121) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 12482953274) (lf 11879702699) (lf 11879702699)) (lf 129206509461699) (lf 61030076801067)) (node (node (lf 119307280507029) (lf 3375473) (lf 119307280507029) (lf 119307280507029)) (lf 34638307581975) (lf 1080978823360118928) (lf 1080995317913796814)) (node (node (lf 1318945) (lf 16643981317) (lf 1318945) (lf 1318945)) (lf 4228341815) (lf 8389369947) (lf 7382745150))) (node (node (node (lf 630813) (lf 3162411) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 125354526933016) (lf 97318121824421) (lf 97318121824421)) (lf 113812943986883) (lf 1612349146651181126)) (node (node (lf 83418980732527781374738436) (lf 3473749) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914660876304) (lf 16644571256) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 7315497029) (lf 68727060930661)) (node (node (lf 10404368998033204142098) (lf 3449251) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136297) (lf 46734814781461) (lf 16175194345)) (node (node (lf 6644129827) (lf 12483354682) (lf 6644129827) (lf 6644129827)) (lf 106115691421873) (lf 121510733455517) (lf 3293443)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 16644104312) (lf 125905424130211) (lf 125905424130211)) (lf 13624713411) (lf 14967062734)) (node (node (lf 9961593105864873607174) (lf 3178809) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064422562) (lf 100067638165556) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128106595147973) (lf 132506789404873)) (node (node (lf 47832446984211) (lf 3490145) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 15301640278) (lf 1482805) (lf 1482805)) (lf 7449731147) (lf 139104127590605)) (node (node (lf 10805813403) (lf 10200743941) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 1540282755446358086) (lf 16712016089))) (node (node (node (lf 1122437) (lf 3408153) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 13422960712) (lf 56628003266595) (lf 56628003266595)) (lf 97926681115943859833552900) (lf 6913024067)) (node (node (lf 1187977) (lf 3178821) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 116560447045686) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 9150666052579048063144)) (node (node (lf 13745439023113) (lf 3359083) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996881045) (lf 138553766936676) (lf 103915996881045) (lf 103915996881045)) (lf 62127843434569) (lf 7449960527)) (node (node (lf 4228112407) (lf 704517) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 12765570287955625001034) (lf 1711436585126035516))) (node (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 16644186232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1630279) (lf 130307766132901)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (lf 1053955576194228418) (lf 16040960235)) (node (node (lf 119307817394325) (lf 3482023) (lf 119307817394325) (lf 119307817394325)) (lf 11437260579666835849238) (lf 6107603027) (lf 1974385)) (node (node (lf 88521357631641) (lf 1187847) (lf 88521357631641) (lf 88521357631641)) (lf 4228309023) (lf 68725718605901) (lf 16712081601))) (node (node (node (lf 1417361) (lf 3309867) (lf 1417361) (lf 1417361)) (node (lf 128104447385737) (lf 136349643374616) (lf 128104447385737) (lf 128104447385737)) (lf 927851487757353094) (lf 13208364209366475784230)) (node (node (lf 99516339626131) (lf 3408215) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 119860189937736) (lf 106114751766697) (lf 106114751766697)) (lf 14832738507) (lf 68727060930605)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 1531270608053633044) (lf 16175177905)) (node (node (lf 11476983971) (lf 13422878792) (lf 11476983971) (lf 11476983971)) (lf 12953575585) (lf 1135028616763703452) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 3424531) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 10201735192) (lf 125905692598437) (lf 125905692598437)) (lf 42336097181763) (lf 6376103969)) (node (node (lf 1302663) (lf 3391803) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 116560312827956) (lf 7315234859) (lf 7315234859)) (lf 119310502125705) (lf 128108608430249)) (node (node (lf 84023517546404981246148614) (lf 3309923) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538661834789) (lf 16643981398) (lf 33538661834789) (lf 33538661834789)) (lf 14027448523) (lf 8855504637150434525356)) (node (node (lf 12684894365) (lf 12080021509) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 12617996332616565440534) (lf 2072763))) (node (node (node (lf 1105927) (lf 3195163) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 1187926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111747289283) (lf 106993846205060452603936802)) (node (node (lf 1543675923) (lf 3162439) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 126456051843126) (lf 4228259887) (lf 4228259887)) (lf 12175256455500821782594) (lf 9150666052578913616040)) (node (node (lf 31338296188949) (lf 3244397) (lf 31338296188949) (lf 31338296188949)) (node (lf 12148048020) (lf 138553901154406) (lf 12148048020) (lf 12148048020)) (lf 7583965261) (lf 110620845065368920025317422)) (node (node (lf 10805829783) (lf 15301640197) (lf 10805829783) (lf 10805829783)) (lf 106115557138589) (lf 12765570287405265141786) (lf 16980484317))) (node (node (node (lf 7379382255801213173892) (lf 3227943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061863) (lf 98966247473176) (lf 31339370061863) (lf 31339370061863)) (lf 47834058006599) (lf 129757943210148)) (node (node (lf 29138736029715) (lf 3211601) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 13423345736) (lf 16040452263) (lf 16040452263)) (lf 5436448843) (lf 62129722712165)) (node (node (lf 972861642219094152) (lf 3391859) (lf 972861642219094152) (lf 972861642219094152)) (lf 12752183446) (lf 5839151171) (lf 1657386792662171728)) (node (node (lf 864779649745649808) (lf 10201653272) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115691405471) (lf 6241820701) (lf 16913400000))) (node (node (node (lf 1417373) (lf 3375413) (lf 1417373) (lf 1417373)) (node (lf 1044928033423917192) (lf 102265856147496) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 117108525703317) (lf 3539287) (lf 117108525703317) (lf 117108525703317)) (node (lf 7084346957107568115856) (lf 131954818023496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906513101) (lf 110016824881924623630434348)) (node (node (lf 981886983818403986) (lf 3416479) (lf 981886983818403986) (lf 981886983818403986)) (lf 11511308765289750265880) (lf 121510599237781) (lf 132506789224625)) (node (node (lf 55528088969251) (lf 1106006) (lf 55528088969251) (lf 55528088969251)) (lf 12953460897) (lf 6376087639) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 3244301) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 15435874311) (lf 55528894341157) (lf 55528894341157)) (lf 5570601027) (lf 778319)) (node (node (lf 385041) (lf 3522869) (lf 385041) (lf 385041)) (node (lf 10994520702001000833058) (lf 119858042454056) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12101424440460528091144) (lf 1071984270166769830)) (node (node (lf 7822230220957683957892) (lf 3178845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 125358553464916) (lf 3557187619) (lf 3557187619)) (lf 1695823) (lf 139104127639781)) (node (node (lf 6241361947) (lf 3383707) (lf 6241361947) (lf 6241361947)) (lf 34638576115755) (lf 118761551593620) (lf 203416228479026))) (node (node (node (lf 1597603) (lf 3277077) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 12214255633) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 55531042021443) (lf 193520355377184)) (node (node (lf 1695919) (lf 3277117) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 128654940913716) (lf 7315234853) (lf 7315234853)) (lf 128107668971721) (lf 136904835899561)) (node (node (lf 100615985488019) (lf 3506533) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638464533) (lf 131956025983066) (lf 31339638464533) (lf 31339638464533)) (lf 16040714443) (lf 7584211051)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 11658900734477227950124) (lf 136354006204616) (lf 2072701))) (node (node (node (lf 1122439) (lf 3244321) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 15435874321) (lf 100617059377319) (lf 100617059377319)) (lf 125908377215173) (lf 59930162274341)) (node (node (lf 3422740499) (lf 3408201) (lf 3422740499) (lf 3422740499)) (node (lf 4228243495) (lf 12886425658) (lf 4228243495) (lf 4228243495)) (lf 120410282221763) (lf 59930565173323)) (node (node (lf 10330428900450345582600) (lf 3285391) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 34638441930775) (lf 138554572243056) (lf 34638441930775) (lf 34638441930775)) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 14966579351) (lf 15704563818) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 1810525) (lf 901182))) (node (node (node (lf 237573) (lf 3457321) (lf 237573) (lf 237573)) (node (lf 10920724715757726105608) (lf 116558433779736) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 98530627489893313900199942) (lf 61029808365639)) (node (node (lf 46732801155093) (lf 3375445) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 15436611686) (lf 62125695672361) (lf 62125695672361)) (lf 6241787981) (lf 59930565189677)) (node (node (lf 50031738724379) (lf 3375481) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813337) (lf 1744981) (lf 1657386792527724592)) (node (node (lf 3422855203) (lf 12214255623) (lf 3422855203) (lf 3422855203)) (lf 864796144299327646) (lf 105181121517887267174711324) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (node (lf 88255274414894044227608580) (lf 16107044871) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 6644359235) (lf 6376087583)) (node (node (lf 647175) (lf 3473719) (lf 647175) (lf 647175)) (node (lf 1053937981860438178) (lf 131952670539816) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142137864) (lf 128108608659657)) (node (node (lf 30238650343447) (lf 3408225) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405331) (lf 136353669906516) (lf 3691405331) (lf 3691405331)) (lf 7449747535) (lf 132507057823949)) (node (node (lf 4093878293) (lf 1187845) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 52232641470487) (lf 25233924152))) (node (node (node (lf 172037) (lf 3277079) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 1572881) (lf 56627600613411) (lf 56627600613411)) (lf 55531042086981) (lf 6778806339)) (node (node (lf 270353) (lf 3309887) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 102266795671606) (lf 11611234469) (lf 11611234469)) (lf 8560262138234951729288) (lf 132506789159081)) (node (node (lf 819742003734659206) (lf 3424615) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11363446580124630417428) (lf 128658162139236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8781650092566125297862) (lf 7584210991)) (node (node (lf 6375612447) (lf 13422862408) (lf 6375612447) (lf 6375612447)) (lf 106115557187757) (lf 1794139) (lf 208915598639164))) (node (node (node (lf 1122313) (lf 3457315) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 16107044881) (lf 127005338427555) (lf 127005338427555)) (lf 8412670170696942895236) (lf 13134568224772871192612)) (node (node (lf 82814444134824463330082835) (lf 3539273) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702695) (lf 119859250413626) (lf 11879702695) (lf 11879702695)) (lf 129207314800843) (lf 13355938164705535475786)) (node (node (lf 119307817394327) (lf 3408241) (lf 119307817394327) (lf 119307817394327)) (lf 11437260579666835947558) (lf 1080978823360086160) (lf 1080995317913796782)) (node (node (lf 2214846489) (lf 16644087928) (lf 2214846489) (lf 2214846489)) (lf 4228341807) (lf 6241869853) (lf 16980582641))) (node (node (node (lf 630829) (lf 3195179) (lf 630829) (lf 630829)) (node (lf 92919941079177) (lf 126454038577176) (lf 92919941079177) (lf 92919941079177)) (lf 127007083520195) (lf 1612349146651181094)) (node (node (lf 86321931657363) (lf 3490133) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783081) (lf 16913006716) (lf 106114751783081) (lf 106114751783081)) (lf 7315628109) (lf 62129722662989)) (node (node (lf 87421711769747) (lf 3473785) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136281) (lf 51132995510293) (lf 16175194321)) (node (node (lf 87650737709102135901454371) (lf 1572871) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691421857) (lf 139103053717709) (lf 3326211)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 16912449543) (lf 99517413499043) (lf 99517413499043)) (lf 13624729795) (lf 14967062686)) (node (node (lf 1302673) (lf 3211577) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (lf 119311039013063) (lf 132506789404841)) (node (node (lf 47832447049751) (lf 3514795) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538930286643) (lf 15435874390) (lf 33538930286643) (lf 33538930286643)) (lf 6375989319) (lf 139104127590573)) (node (node (lf 10537361557) (lf 10201636888) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 1540282755446358038) (lf 16712007896))) (node (node (node (lf 1220741) (lf 3424537) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 14227767313) (lf 56628540137507) (lf 56628540137507)) (lf 112713432342723) (lf 6913024035)) (node (node (lf 1319057) (lf 3195205) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 12214517814) (lf 15906349229) (lf 15906349229)) (lf 58829040083011) (lf 8855486620552901755048)) (node (node (lf 18143619768329) (lf 3391851) (lf 18143619768329) (lf 18143619768329)) (node (lf 103366241058964) (lf 128658296356966) (lf 103366241058964) (lf 103366241058964)) (lf 7583965263) (lf 7449960495)) (node (node (lf 6375596055) (lf 1089622) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 12765570287955625000986) (lf 2072813))) (node (node (node (lf 79791760605864921497911300) (lf 3227941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 16912449553) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 43435608825923) (lf 128108474179749)) (node (node (lf 84672462880915) (lf 3293515) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226795) (lf 131953878499386) (lf 12819226795) (lf 12819226795)) (lf 1053962173398221003) (lf 15906726059)) (node (node (lf 119307280490633) (lf 3506545) (lf 119307280490633) (lf 119307280490633)) (lf 11437260579116744491030) (lf 5704933443) (lf 62129856946257)) (node (node (lf 106113677910169) (lf 1105937) (lf 106113677910169) (lf 106113677910169)) (lf 11732412989545260630046) (lf 68725718605853) (lf 16913465584))) (node (node (node (lf 1679505) (lf 3178801) (lf 1679505) (lf 1679505)) (node (lf 128104984289417) (lf 138548666662936) (lf 128104984289417) (lf 128104984289417)) (lf 1035941177416278150) (lf 131407277777095)) (node (node (lf 117108525670547) (lf 3424599) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 125357748158536) (lf 132503030833321) (lf 132503030833321)) (lf 15906480331) (lf 68726792429645)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (lf 66524279021593) (lf 12544200348022960848916) (lf 132507057660081)) (node (node (lf 93469629776035) (lf 14227767303) (lf 93469629776035) (lf 93469629776035)) (lf 106115557105825) (lf 1135028616763637916) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3522835) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 11274616849) (lf 125906229469349) (lf 125906229469349)) (lf 46734143692867) (lf 6241787937)) (node (node (lf 1433735) (lf 3440955) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 12080300084) (lf 3288703013) (lf 3288703013)) (lf 119311039013061) (lf 136905372803301)) (node (node (lf 84023517546408279781031942) (lf 3375461) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33538661834773) (lf 16912449622) (lf 33538661834773) (lf 33538661834773)) (lf 14027448519) (lf 9298240007368015970476)) (node (node (lf 14832378013) (lf 12080685108) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 136903762026697) (lf 1925339))) (node (node (node (lf 73735) (lf 3244315) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 14630469649) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125907840311491) (lf 1876069)) (node (node (lf 1812111379) (lf 3211591) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 128655075131446) (lf 7449485359) (lf 7449485359)) (lf 12175328513094859710530) (lf 1925227)) (node (node (lf 10330320810210796666888) (lf 3309933) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103366241058964) (lf 131957099724906) (lf 103366241058964) (lf 103366241058964)) (lf 7583965257) (lf 132507192090855)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 139101174472885) (lf 14967087323) (lf 16980484285))) (node (node (node (lf 7379454313395251101828) (lf 3309863) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 100065759117336) (lf 31338833158153) (lf 31338833158153)) (lf 56630151028807) (lf 127558718357668)) (node (node (lf 46730922074131) (lf 3244369) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 14228652116) (lf 16040583343) (lf 16040583343)) (lf 5167996997) (lf 68727060930667)) (node (node (lf 972865490711134344) (lf 3424627) (lf 972865490711134344) (lf 972865490711134344)) (lf 12282282134) (lf 5839151123) (lf 1657386792662171696)) (node (node (lf 864779649611399312) (lf 11274616839) (lf 864779649611399312) (lf 864779649611399312)) (lf 106115691372719) (lf 8389369933) (lf 16644964544))) (node (node (node (lf 1679517) (lf 3391797) (lf 1679517) (lf 1679517)) (node (lf 1044931881915957384) (lf 12886278184) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 40136939708425) (lf 130857454854342)) (node (node (lf 117110136316053) (lf 3359067) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855234388183685070992) (lf 136352864600136) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832738501) (lf 132507057873125)) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 119311307415701) (lf 8892402629997261095088)) (node (node (lf 55528894275619) (lf 14630469639) (lf 55528894275619) (lf 55528894275619)) (lf 869299194305052832) (lf 778331) (lf 3178761))))) (node (node (node (node (node (lf 155655) (lf 3260685) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 15436144742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644342851) (lf 778271)) (node (node (lf 647185) (lf 3359031) (lf 647185) (lf 647185)) (node (lf 10994736874783114616866) (lf 125355600674856) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12101424440460528091144) (lf 130857387475110)) (node (node (lf 1237015) (lf 3342685) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 126458065109076) (lf 3557187603) (lf 3557187603)) (lf 5436465227) (lf 130307900350669)) (node (node (lf 2214830101) (lf 57349) (lf 2214830101) (lf 2214830101)) (lf 34638576115739) (lf 120960574849172) (lf 2039929))) (node (node (node (lf 873787397950718084) (lf 3162391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 12215001142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734412161093) (lf 193520221159456)) (node (node (lf 927837191354318982) (lf 3309885) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 131953475846196) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 711652314142883974) (lf 3539301) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538661720085) (lf 136354072559706) (lf 33538661720085) (lf 33538661720085)) (lf 14966972615) (lf 7584211047)) (node (node (lf 2214846491) (lf 1572869) (lf 2214846491) (lf 2214846491)) (lf 11658900734477227950108) (lf 119311240331416) (lf 68726792364093))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 15436226662) (lf 127005338443943) (lf 127005338443943)) (lf 125908377247941) (lf 1603340847750594628)) (node (node (lf 5570224147) (lf 3424585) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 109963645616186) (lf 7449468967) (lf 7449468967)) (lf 129206375243971) (lf 59930565173291)) (node (node (lf 88520954929301) (lf 3309935) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307680295) (lf 138555109113976) (lf 34638307680295) (lf 34638307680295)) (lf 132505178579145) (lf 131407411994831)) (node (node (lf 14966841503) (lf 16107044869) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401632412) (lf 6241869909) (lf 770110))) (node (node (node (lf 368645) (lf 3506473) (lf 368645) (lf 368645)) (node (lf 10920724719606218145800) (lf 10201251864) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 98531217785703672605851654) (lf 61029808365607)) (node (node (lf 46732801187861) (lf 3391829) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 15705047146) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315529805) (lf 68726792478797)) (node (node (lf 50031738707987) (lf 3408249) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136309) (lf 51132995625029) (lf 16175194349)) (node (node (lf 6644080675) (lf 12214919222) (lf 6644080675) (lf 6644080675)) (lf 864796144299262110) (lf 121510733455565) (lf 3227907)))) (node (node (node (node (lf 548883) (lf 3211535) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 16107233392) (lf 95119098552483) (lf 95119098552483)) (lf 6644392003) (lf 6376054863)) (node (node (lf 385055) (lf 3506487) (lf 385055) (lf 385055)) (node (lf 1053944579064430763) (lf 136350717116456) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 114912455614661) (lf 128108608659625)) (node (node (lf 47830836387863) (lf 3440993) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840803) (lf 138552693194836) (lf 3959840803) (lf 3959840803)) (lf 5302214727) (lf 132507057823917)) (node (node (lf 6241361941) (lf 1089553) (lf 6241361941) (lf 6241361941)) (lf 11584834533905444192282) (lf 47834326425623) (lf 25233924152))) (node (node (node (lf 303109) (lf 3293463) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 1573009) (lf 56628003282983) (lf 56628003282983)) (lf 97926090784102505085681668) (lf 6778806307)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 12886392886) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769480) (lf 136904835670185)) (node (node (lf 1253401) (lf 3457383) (lf 1253401) (lf 1253401)) (node (lf 11363464594523139899412) (lf 131956697071716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712209) (lf 7449960551)) (node (node (lf 2080595991) (lf 14227767301) (lf 2080595991) (lf 2080595991)) (lf 106115557187741) (lf 52233044189259) (lf 1711436585126035516))) (node (node (node (lf 40134926082057) (lf 3522851) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 16107315312) (lf 127005875298467) (lf 127005875298467)) (lf 8412670172895966150788) (lf 1603340847750348836)) (node (node (lf 10134659219) (lf 3162443) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 125356808634426) (lf 12819243183) (lf 12819243183)) (lf 129207314768067) (lf 13355938164705535475754)) (node (node (lf 119307280507017) (lf 3441009) (lf 119307280507017) (lf 119307280507017)) (lf 11437260579666835947542) (lf 1080978823225868432) (lf 1080995317913600174)) (node (node (lf 2214830105) (lf 16912449541) (lf 2214830105) (lf 2214830105)) (lf 4228341791) (lf 51133398294605) (lf 16980582593))) (node (node (node (lf 9887797121271134814212) (lf 3244331) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 128653061865496) (lf 128104447402149) (lf 128104447402149)) (lf 127007486189767) (lf 1612345298024710182)) (node (node (lf 99516071190675) (lf 3539285) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849705) (lf 116561655005256) (lf 132503030849705) (lf 132503030849705)) (lf 14027432139) (lf 62129722662957)) (node (node (lf 102815008792731) (lf 3506553) (lf 102815008792731) (lf 102815008792731)) (lf 31339638497305) (lf 1531274456545771588) (lf 16175177961)) (node (node (lf 11208532131) (lf 1572999) (lf 11208532131) (lf 11208532131)) (lf 12953575613) (lf 139103053717661) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 16912539772) (lf 125906229436579) (lf 125906229436579)) (lf 111063963566275) (lf 14966964382)) (node (node (lf 1433745) (lf 3309881) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 12886376500) (lf 3020251173) (lf 3020251173)) (lf 114912455614601) (lf 136904835915977)) (node (node (lf 84022336846697872777953286) (lf 3195235) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638579237) (lf 15704342614) (lf 31339638579237) (lf 31339638579237)) (lf 7449731143) (lf 9298240007368016167116)) (node (node (lf 12684861595) (lf 11274616837) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 1540278906820018198) (lf 2072811))) (node (node (node (lf 1351813) (lf 3490073) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 14228267092) (lf 56628540203047) (lf 56628540203047)) (lf 117111478853827) (lf 7181459523)) (node (node (lf 1450129) (lf 3227973) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 119858981978166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979623499) (lf 9150634525732254580904)) (node (node (lf 31338296188951) (lf 3441003) (lf 31338296188951) (lf 31338296188951)) (node (lf 12617949348) (lf 131956831289446) (lf 12617949348) (lf 12617949348)) (lf 5436448841) (lf 7449927759)) (node (node (lf 6375858207) (lf 14630469637) (lf 6375858207) (lf 6375858207)) (lf 139100906021045) (lf 12765570287955624935450) (lf 2072797))) (node (node (node (lf 110512261243017) (lf 3309861) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 16912621692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 47833655337027) (lf 130307497435301)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (lf 1053962173398212802) (lf 1071986469458493610)) (node (node (lf 720660063086346376) (lf 3539313) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 5704933395) (lf 62129856946225)) (node (node (lf 106113677893785) (lf 1187975) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405495) (lf 6241820749) (lf 138555110064320))) (node (node (node (lf 1417349) (lf 3211569) (lf 1417349) (lf 1417349)) (node (lf 792726454291169416) (lf 98967321215016) (lf 792726454291169416) (lf 792726454291169416)) (lf 1035941177349128326) (lf 131407277777063)) (node (node (lf 117110136283283) (lf 3473751) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 126457259802696) (lf 132504104607917) (lf 132504104607917)) (lf 14027432133) (lf 68726792429613)) (node (node (lf 837756402579759250) (lf 3375485) (lf 837756402579759250) (lf 837756402579759250)) (lf 11511025036863824265240) (lf 1531274456545656852) (lf 16175145169)) (node (node (lf 1351717) (lf 14228185172) (lf 1351717) (lf 1351717)) (lf 12953559217) (lf 1135028616360984732) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 11275477032) (lf 125906229502117) (lf 125906229502117)) (lf 55530236715075) (lf 193520355475536)) (node (node (lf 1695879) (lf 3506491) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 119858847760436) (lf 4094042157) (lf 4094042157)) (lf 128107132035269) (lf 132506789388489)) (node (node (lf 87421443301523) (lf 3391845) (lf 87421443301523) (lf 87421443301523)) (node (lf 29140480991253) (lf 125358956118106) (lf 29140480991253) (lf 29140480991253)) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 12684861589) (lf 12214255621) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 119311307448473) (lf 1925307))) (node (node (node (lf 188423) (lf 3277083) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 14630920282) (lf 96218610196643) (lf 96218610196643)) (lf 125908377182403) (lf 59930162520133)) (node (node (lf 3422724115) (lf 3227975) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 131953610063926) (lf 3154468903) (lf 3154468903)) (lf 113813212455107) (lf 61030211084387)) (node (node (lf 10330428900450345598996) (lf 3342701) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103366241058964) (lf 136355146301546) (lf 103366241058964) (lf 103366241058964)) (lf 101553901283135817486237712) (lf 132507192090831)) (node (node (lf 10671579287) (lf 15435874309) (lf 10671579287) (lf 10671579287)) (lf 139101174472877) (lf 14832853195) (lf 16980353213))) (node (node (node (lf 237585) (lf 3375401) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 102264782405656) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687899719) (lf 129757741613220)) (node (node (lf 46732801122323) (lf 3342673) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 1572950) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241755211) (lf 62129722712141)) (node (node (lf 972865490711117960) (lf 3473779) (lf 972865490711117960) (lf 972865490711117960)) (lf 104465886920854) (lf 6107586627) (lf 13577312605488510795824)) (node (node (lf 1335331) (lf 11275395112) (lf 1335331) (lf 1335331)) (lf 106115691372703) (lf 8389369885) (lf 3162371))) (node (node (node (lf 1679533) (lf 3424565) (lf 1679533) (lf 1679533)) (node (lf 1044931881915941000) (lf 109962437656616) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 44535120453641) (lf 130857454854310)) (node (node (lf 117110136348821) (lf 3391835) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497320592) (lf 138551887888456) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906480325) (lf 139104396091627)) (node (node (lf 2214830107) (lf 3473789) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 121510330671253) (lf 811091)) (node (node (lf 29140078370853) (lf 14630838362) (lf 29140078370853) (lf 29140078370853)) (lf 1597507) (lf 6376054863) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p2458864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f462298686930f0f2c618493193861b844dd492397b6259a3fac3f906710de6114867e82371fec478859280032f9c4e58001020e00c4017802d0056309c4d387cf0fa6273c4e3811b133e31a44d1830307320cbc43e88810fe21fd44628923187e2f4208dc3631802265a000c99b17ce272c60a8993020e26344c48029184e1e4c00089a70fa631544e3899f0c020d6c1ae8c8312620fcc02e815c8003272c5f3899b184e30540008987134e315408d8379104e25cc4494c558fa6271c3c98c151326041c4c6898900520d146008c550d2e328a61fc6a30d2e3282613cc1513261e544d989a70f9e1f4c4e789c70c0230fa5f3c9cb1366309c4cd8c151326041c4d387cf0fa6273c4e38601187e1804018802f00561e5464189ab17ce14f44cf848d18d223144d187f110fa2e7a641c697190530ce4bd886097cf00bc016830117ce30ca655c96b11e932a610e827a994f2dc42c94ca5930a23c2613c9a7136630544c98107131a262401487cf0fa6273c4e38601187e1e54644899f194a265c6138c55935601740ae815b039603f462a89ae987f16842d189af135630942ec853d11d223b430f4c278d2e30fc6134ca58d4a1a6461e89bb137e26ac63b8c4f186530063528699194a26ec4df834b0c521c9c6008c7698fb2e7448e4c278d461a5c63e8c26994332844df4ca58d32328e5eb89be98fb26fc63e89ba994331dc4dd48ab81260f5440989451155327e10e86a10cb53276318845f0cd5326e017802d19330c045f44c978dfa196a64ac82712e62102286c50b0a193066018802d1831324e1d5833699230be41fe47ef81261fbc40b4c8f87320e2a646c53d0c49322e3008c5a926300c40158c3d0d3226ac49889be982b26cc0888107182932261ad8c8787921f1a62ac031005a1f3c3e989cf138e176429e8c550aed3216473897b1219310647688c6986723144308031005e00ac6208265091a265c29e8c329907316c4df4c818e6e1f0a63fc6a30f292f465e889aa98fb319463b48698e1a02023fcc7f910d131ee37e877c90c725ac4314c79975a1eb262ecc5d186131de018802f178131d6114826498df111432c4bad96a621fa498cc6f08be2eb44984c7396a623a2638c7270c5219aa637c22904921abc35289bf135626ec22f8c6d8c5219ba635c6290e4e19b2634c3d706b5319e124867e98cb313c4304c6387923186083835a98bf1ce43e24c5d87920d6a62dc7270f853166017802d005605141988c511065315e16c80a698ab23a431388ed8fe6243a3fbc8ed0f5a1fdc4c04c538c0a1894286c50d0f85309e017802b0d5e309a628c97b10f93106018802b1882123429e89c6989f25ec48f4c4d92de312e48a8836989317e43e346738e5e19ca623c4410b0131163c58c438fe625a241cc9731071310634886ab137e08c44cb4c3f846226fa61ec6af0f2930ee3e385190f8930e6049816b101e20ee4ba883a982b305461bc3c9186130d63758b9898671aac4e34c318c021f1a617c43f097e105a616c7c305920f52615c72b0f8530a630487c6984f09944cb4c25806200b460f4c2392da2dec3364c21888e020260fc5510ae521963fa8864983b10ec2c04c1b8e2a020260cc5d90aed0aa61d583fd07220cdc3cf82a90596305e0f8828c982b0d6c4cf4c138f36304617c87d4981f259c606c97b12f1302e2e587f112f21eb2604c1ef180f0fbc19b4ba3806200b45d14c058d161e52601cb6310f5300648f866d17ff1fc44954bfd8bfa1f1a5fdc24906b92eae5d58264977f2efc4324bf990be09925fbc7210cfd2fd65d08328976708a45d94bf384520d725f8c7f911092fbe17c827c97db259c3c643bf877e02025f5c02f005a2fa63c7896717cf25ec43e832c97cb1fdc4764be38ae62f86491895311d52f7e1968bdd91da24544414bdb92f6239a5eccb7711012f5e39387c497ab0eac5e94bcb8c522f2a5e9c21d066d2f4629e848c979f19ac5e6cb9d12c92f2e018802f0c962f265bf878e978f25a44b5894e978b172c3d64bc388ba19aa5e0c6290c952efe4a9896c90b7258c42d4bbd871222663fd8898977725943c84bb98b26145c3e14bb786062ed6017802d06592ece1e4835e97572eac4324bb1888a12c25d7c72b0f892eb624488cb8fee232a5d5c7f5175325b43c84ba7902222fe4b188be974b117c2444ba38aa615ca5d0c78f16fb2df443e4871928a21c25cfc30307320ca25cec98512512e6e215864a973318a43244b97888e15f419e83bb172b0ee40404b938806137425d84311723233c4b988b2971f197432d84ff0e1e02025c6c65d0cb613fc2244b838a522e0a5c5c62b0db61b3a5c4c2430d321a0a5c3c743014d2e1631586e10d9924ce4bb898512652e0e16e80a6970318ac3684b7f923e2df64bd8966846f0454089823696f7254c4974b7981ae15c25bbc7f512452dd6088834e96e710ac2b74b7191e21fec4724b69802608145b44b6f901e2db603787e58fca200a3efc7df00252dae0098b6980de1f7c4b9880096cf1e3c1a68b6592ca2d8e4c2888696c323c43fd89650f112d7e3f788de96bb0f2c3e24b5b8992105a11bc235046e2d6600980930fc625d44074b57901e024a5aac7a916a71fcc4be4b5184921a0a5a7c0fd0b092d3610e865c96972d245578b4b06d6087453e4b4b866e2d265578367152d) (q (ReplayFast.packedGroup 6 0x1a4c6e84e139bbe295c6d48a53148628ec054898d0b8a18043c4896712d225ec4b58979121e1eb43d4861f0c4234ac6188189054e1bac37086f50a1a0b24708c06f0e7620044a0c9731281383e0498117102625144164e0d86060ca2705c56f17c32f843254e098dc21ea2703c2290cdd2d56323892196aa24826cfc0b90166114c22f8d9e98f702e405b873d18f537262ce8dc89c0b1bac70248e992d623a2702c42b1c0715bc700cb5511d137ee4be87a89b5336a46fd47f18eb61fc44a64dfb9a9e292c6fd8a3a9a5f34bc3d44dff92d624826feca4b1bf734c4527483592d620d26fcca4f0e4a37826fbc7830ae131c63758c711b1a1ea26fac6311bc137ce4b588c69b430f246d04df18f4228aa6f7c1890c4137b6318872f1ae137ae07b8338912322c44484da98f3a36a26f4c7870fa9379e10e82769bcb1bac3d44de3885615da6f0c79d1495377e3cc8da89bbb0f243e24ddb88be37662c9866b1baf2dec47b4dd5817202cc4eb8099095e12c421b84769ba71bac66f48f58f5223d44be4dd1817202dc36c86e10efa1cf45254dcf8f3e292a6e6c3c906b1372e345867e91eb25ac47a85929b931a8c5d8c0b901662ec26e3c5fd0f8537164a989509b87057c50d4dc18f12248c2b74dbf8d1a31ba6dec21d1b771a3c32e4db98db634e26dbc34b0ce12046408809299bf337c3c44db59b4636ce60787889b631a2432c4da9947e01c403a8da90be936be6d28d6e9b5b1a8450f4dab8126204c4a2884703a136a62fe87bf145e02dc05a87c707920ff26d3c90f0c4d3696476879099bb0dd466e8a1e922724544894da38dba1ea26cfc4a914651fc63f88d9e9b43041c1a74d9f92f21ea233ac43f0cb219d420b4d9d816a02cc2d08d8698f331e41944d9b9b2218826ccc6d90cb5365e1cc87ac9b2b041c2ca4d9387261eb26c8cca51215363e3c586eb19bd36365ce89769b1726144a54d8987260ff26c3c0fd02bd361666f878a9b0718843d68d81981a24326bfc7230c6219aa6bec0d7083216126bdc203173135e639087c2974f2e9c0494d779ade35d647687889ae703941964d71846219b26b7c53d0c3d2ffe11887850cda2ffc4ad4d6d92d6222a496c96b125935ae0728d6999a61e3a447c8f9122a223a6b3c8f312f6256a6b2c55108be10ac2c98b710add358e0ae8a1a9ac31e344918d4c91db23b44b44ca7994e35326afc2031781357665289649ab704442ca47fb91ca04443fd88f10b29356620c8d170f51340e52587930c7a180469e8a4f017202dc03a80731a05355e390877c9aab15442b74d53816e02cc1e04d038f861c84681877c996f32dc5cd4d51949e353e3e98a2e9a9b15442b84d4b8a7a1c943ad4d49839a18926a3c06f0976233c4004cdd816e02cc1b68cdc9a8b18ac6a1ccb70c9135063c88b7f0c9134fe12786869a7b1c943e14d3b923a192269cc62b0c912f8e66b842b17c534de1ae8a269a6b1f3c5174d338e5e19aa698c7251a5534be4be87f38fe624843244d2d8e4234ae30087c29a5315442ec8d270ae119163228a2e9a4f31cc3d84645949619145298d231a4b1f4c5274d238e4a34863e18d1f8c0228ea5a9cb531241347629e875a996314f43b246459962191268dc45f0cdd33d605b80b319e934661d88a2a9a2f17142c34d158852191a244c41f08ae1222689c55b0fbd34463708d0f8bb21ea2686c7d1149d342e37087aa9a0f08c433746458c8a287c1018a2312f207dc5258d0714ae1b8467f4d098aaa155c5b54d078c8a287c1018a2303ee0cdc1de8a2e9a0b035c19d4d038f9a1c7a67fc7ab19df0e4c19b464583ee02dc0598cef148e1914529869904fd19163228a4b145e247c67e8a4f0c5633fc3234d018e4219f267fc6e10fa2295a67ec62b19f71b6c3234cf78db6293a322ccef148e07dc05b80b30c8a289c67ac24904ed1f8e4ba87e28c8b291c0fb80b7016633cc51d878912ca1fec47888870c8a1e1c4bc81f7016e02d40598cf5020e044450d8cf706ce09fc0ab8a230d3633e607e85a499ef28ec0fb89790c8a1e244b287fb110e23c467a81111436041c3c3887d19ee33e41a64b6f96de024a67cc3c9016e02d4059827f02ae1a6c06b85a501fa288c195839307fa28ba67bc1f706120c045158a23192628ba67aca3b19ea18042ca4cf5816e02d43c1835106aa0d9c1e48a2f14460ff41c983bd0f56295a679c22904ed33be0fb8cef149533c636886cf09c212ea677c62b016e02cc13b827f04521e4c529878912ca1fec4948ced8e5e19b2675c0e10655307e0728c1e99d320040374ce786ce289a672c0b7016a0d9c1fe83d7144d338e3d68ce1981e1e3266fcb5512d1337613e8249144d336e2a88cd981ca15c266bc42b0c8d1f861b9878c8fbf1f843ef4cd588be164a669c96f17ca15c2668c0e50655333e049873b102a24244a34b878d262e1c33e48cf92e6233a666c41309e2113a665c1ef06750f06124827c877f0f041df4cc989f613dc32c4cc78e8a093433f4cc589fa1122661c4fd089d33060278144997f1e6465ec5fd164d32ee1de8338997311bc33e4c33986621f25c3c745170d32de5bf8788996b239c6124cb38ae6239e4738cb18fe232be4b38788995b310c3c44ca392a62322641c47118ab1a1c61fc7210f890fce1f9835a984f1b6432c4c0184521a1a5f3c5fb0c41) (ReplayFast.packedGroup 6 0x21f412c8a35135e27d46298093101e20344ba8973100622d43fe8e990db23a7c58286a10efa14bc31286270f8217743d38ea1069e0cac09980509d43122c246840108653a7e37a86f700dd3a762ef8e9b87421eb274cc7ab0f520e841cf85dd00dd3a5e16482c706993a561e98e938c0e1f1a5c3cbd5160a2e1c3708e5e9d2303841d0832a9ceb063c1954e739cea39ca404c06f1212202273ac7531cba39d2747c6091d1315642c94e858efe191a73fccad129d39e636c865e9cef1b743d54e5b8b962c0a72ac30102220d941a8888f0b31394e60688f2918f25ac463848a9b3317f469e4c13820e0d42601c5dd0f512e1e3d485cb1cb51f8e3f1801296bf172c6d1495185ce1f9603787e510ed24be6e38e5a923f01bc2178805116f258c45b488b85760ae41a6488592ea22d241bc0d1032a0412418c05702ad1a163758e6085530aa46c58ab316021a1417c888b160a39e435382f916160fec23c87cf106e2c3c532888504d6366441848858d4e322c4428b069117362c5598b0105521a14744888b182523c639088bb88a619f2445c2f916160fec23c87cf161e322c3758b07106e2994418888597ee34aa418c11105f22c2c1708259146a26bc4fa822904d6324c54d830106ca0d44444888d106225ec4a9897912a21ea430e8764906f015c2d1815c902f172c3d446859b162acc5808a371362205c3538bd515360c0441b839307620ebc1fc83ad161e020422188bb06021a9c3ca85a314ca04441b2888b09361a14114826d06a2198444486d91d191a16300830104f207dc194888510fa22c44bd88fb1112166469583510cd21c84342488b860209fc13e81f704520ca46018350906f362c559881717aa2a6c18086a7160228d44d78a3713620ff40e5888b161a0d9c3c4896712ca25bc4bd8985122a21f44438837170e09fc13e81f7043608a4194832d06a20634088811314ca03ac0eb88230102258c26c880500de0e7c739488b86021a9c23c8259146a26bc4fa87d30f2a2c2c2d18a6502220d944188351045209f424d8d2b0e421c9c342c685160d20c60888601110e261448588310c4a050c6958e3d0a6a01543968e52902f362c5598b011d12205c1c983ab07620fe454d8b0f0602222c45dcb0d1caa1e244b3896512f6261443e8887065239dc0fb822904fe0d4402b811114c9222e6c58ab306022c143e98e8b16162994375811106ca1eac4be896b10fe222c194835103ee08a413c4817960a3a246c58ab3160211e451a89f507fa072c72e8b0d0f1225a44b7896b122a243c41b8b8704fe09f40fb88bb16161f445878d2b0c02314c71e8c310592189431080930bba205c5af853e917708a43c4896f122a20dc4b2898511e2221c4b68953125e259c4bd891f039611e412c8a35135e27d46358b07048e39fc532811106da050c1a880550f021e0c3fe864b0b2a165c4b9860f080222ec2334e7f93ee28dc0ea80a70c0211bc69e8b090e8e19f272ece7f16012e1e026805714ca04441b681428553362c15486a713ee3a1417c82ed05e60fdc5c38e5d02513a166c58ab305522f5454d83010d4e041c58089f71cfe2c341b3878b12ce25944bd898510fa221c1a8822904fa39dc02b83fd037604aa73fc7d3161618043cf8d3d16110aa615482ed05e60fdc4fb8d8b170e04a417c8e891cbb3a2c73c4b878042034c1c8879f05190aa67448e7f160e0aa44fb8b011d12041c51b8b0d1d0a2c2c69586010f121c844b3896512f626144bc88f11cba16640dd8453170d3a364bd89790f550aa658281071b162acc4fb89b10fa61f3c5858b0f0dd63a2c53281290256008406981bb05520ff454d8393075a0c041b287ab044e25f413c896b0452222c1a84e8b8b461e52744c6ad16161a6c5838e8799162c02742c79b1d071d4c3ea4e8189ea1c7273fc7a10f3e2c0c5848e7d8bfa39ee39787c29cf31e6c3ea4e7787260fdc19481f704f139d63d287d49ce71e6c5874e718372064c0ec4e6f83961892736cbcd0f11398e731866a9cd71064734c52f095139861c987aa9c9b1bac3d54d8b960239847268b0c9253362c4944e618f1225b44a9892f06b208a41248b071cc219b43188e5e9ccf132c20b4e619cc20d62732c5591605398e3bf85969cc30924583872f1cbf1e7c5844e5d946e26c41fe87d107260ebc1d68b0f0f56020436c85470ef9396e3d08b029cb330344a64e578886196272ac36715360eac1fe4e538126387c3fe48698db21d9238cc70f10d11c5e38b807f0e3139464b988ba9c9f1924327862d085d39363e98b0b1a5630c439383c9160e392e12483589c930c241e5838a9c8f2d745574e45849e0d8238dc07d00f61c6a1f2c46f0d050f8e1f280a107c5390e22f8e3f9c7e1e22720c78d1c7f35742cc4def92fa243c2ef8def0f5938f61e986110f8d38ee239851d0a521df271cc3910f3e0b5c1464e378bde17b40404e3587de0d62719c1c707cd38c629e87230dba1d6a717c78b179a19ba716c33b066e067c0814e2b87be38a6091835a971b2e3401c865c92b7256c3c24e278426196a62bc04918ad389601a80390b092dce2a98b729c470c0c1808aac97b3080c5ec8d7a9c4318a43158b349c3f25cc4064bd997b20ca270ec41309a5386e593859d15e531f63358c7d0c8d359e3c28d670b25386601a80390b0d385e66f8a529c2b))) (q (ReplayFast.packedGroup 6 0x2a4a76bca7706ce29e276ac5fd0c022c42769c30906993b462e58b269d9f147c29384ae9d9b272c5088a51168629cc310861f039e073429ac53b0a6a2dba24ec49d09421df2765cc0f1a153b2607f83bb06713b1e08885989d8b3b1453c837514b93b161b6836b14b13b0e55e86e115713b061ba804f04d13afe38c8081088e197a75ec24d0d0d3aee5608e9f15ad3ae634f86589d6f1a4c33e4eb594be3a7c52e4ced8c6233b2759c5cb16453abe7578ac49d630f2c5574eaf9d3e2aba756ce9f1d572afc69e8abc9d531c8c3664ea79c423a9637086469d4718ac3234a07940e2cf43708b2e9d3f0f2c3e34a178a7a013c2454a138142185a30ac037006a0cea309c6150146184a507c09f0136185a505c1c5024d0176059805c940f1b743758b2c93ff29a40888ab692f725ec4ff87a8940716140d0858093ff1eac1cc85cb153d27ee07e815893b700844ed49f79b2e1ea43758aa093e70e6437589e313df2eb43d549eb80fa05da4f3c04b00921a1a2c7c58f06a126160f8898493c7080c5cf49df925a32ac22f85930b321dfc083866f045208c41af8abe93b703dc4ebc33b06720ac411149d5889616024bdc97b0f5126e62ce89918d2e1e52267c43f099e105a4c4c59d18fd2616156822092f7172c566497584022e62013c9c9004d25ce4da897492d726c44b94963935225aa4b0c9a112c5257e4e8896092bb27344af495b938a25724acc9ad12b5254e4ce8958928b26544a9491b9382251248cc9bd1235245e4cc8918922b269448b490993722452481c991121122be4c78902808b00cc022403b931600ea053c029115d0176019805c80b300cc02c405b8066016a029c0ab00a50146055805080ab02ac02a4053807a014a028c03d00a1015601e8054803f007c053401d803a029a00dc01b014d009e507802692eb27ec013497393ee009a4b5c9ef004d258e4f3802692c3285c013495f9426009a4aeca0b004d256e4f9802692b3278c013495393b6009a4a2ca07004d246e50180269233277c013491793d6009a48ac9ff004d24264eb802692072754013409d813a009a04dc09b004d012e0258026809301240134045808a009a01dc03b004d22be4c48026813f027c0134047808e009a037c8af00dd004e45780128127242404947eb92121faa46ac90911a921264848848905f24244174807928a201a3f6c9450fd91fa64a287e89097258c425481b92c6206a3f3c9630fcd21564b188549057258c415482392c6208a3ffc9630ffd18ee4ba863a91a325d4468486d92ea21b2429c97510a520864ba8820915325cc454486b92e621aa413c973104d23864b588e0819b25ac06648ff92f6256a47ec97b11fd226e4bd889a909f26144274815930a2052405c985101522c64c288fc903322c440c48139162204a450c8b1114123e648a890291c7245447c41ed92a607b23c2c9610f0923864ae8784909f25643c2484d92be1e1231dc9170c75212e48c863a903b246c31d456391c6158a40dc8e10ac507b642681ec9033213c0f64815909607b2066c81b0199204e40e80cc901720640664093902a024a403c813012501be405806e900b201403747ed900e01ba009c7ed00251fae3f580128fd31fa400947e78fce004a5cbc039172d34be3758d2e98fb18a463e4237807e08da71dc04b1c7535ae1b98d6a9c5f18a47174e998e463272339c6310ce50f9634683e499370d9c64d4119807e0462174c0af05d10bae05782ea83a302b40e840eb805a03aa173c0af05cd082e017820a840f00bc103420d805e0832104c02f0411047601f811c822f00fc08b423b808208ea11cc041047108f6020823c88cb010c2324469808611a2233c04308cd10c60188430972700c45c9442f806210ba219c0310865014e015805280a300ac028453f816214fa02ac02b00a903a601680e898f71a2463d4cc580723312739c6991aa5330e01c8cc28a9b02e42a64477809611da239c04b08e511d60258474889b00e4226405d808a01722a7c0b90a9d152605c85488a9702e42a54101806a0402081c0350205041601a810485fb02dc17e42fb816e0bea02cc04500b1077605a81dc80b7011402d41d9816a07625c1c04b1705049e02381268257011c0954129808e04a2129c04904a504b6023812c889300e422442ff816e0bfa0edc0b503b5095e024825684ab012412a444f8072113a225c0390895114601c8450844f00dc1134223806e088a112c0370449088601b82209ce302d47384837806a20da70ec4f11c39333601c8ccc9cbb1a943ca4e1f8e0e196a6c5c05702b92e1e2a084a8826704cc1e4897998622c0249cc953127125a613684aa926b0f443e2492f80ae057a43fc96b10fd232610d865a916b25ec49a480f8c023952401ce9d0e66024c407897510063a6437486e700dd221e3c68e8d12cd21f62ac8b00827f036c09f47038e021c0c040480d831e1eb2400ce1f01250aa623f8598826724bc6c58ab31cba2c347398b0b0fa22c3c1548aef0f123a544b28985110e25b44a988c912ce25ec43e897905f228d44d789f5170e2a6c18083671d2e3a7409981cb07fa0e4c3d587ad06560ca42ee861d054a01bc400880712e6251440688470126074428b8139091504ce3c4896712f625e474e8965130a221c18083671d2e1c844b4896b1d2a243c4b689531192) (q (ReplayFast.packedGroup 6 0x259c6288f2516da2d5c3028fda9fcf10fc2c04fe586063c9419587ed017a20fc0b54fe38f3a2cfa7f0c00d0022158a7edc90f10863f6c5ab4fdf97423d4a7eec90f107e20e440388410c0a3f6e28681d10c493f660d586209faf0c0c4be897710fe238444c838b071207ac365828700d207fc0b580df065d2ef6792829b177a21ea7eac0e7065d3f4e30286071f4e10862d684209fa30c0c7bd832b01be05aa210c5d91b2e25f443f88e906060e6460c842106e228445288b5710763f2c0b580e71f9f0cbc2b88fcd83f23eba7e5c55701be15c2210c5d91b2e25f44748c191302244c621887f06060e643c68e0d1ef63c941958a1114a207e406f84209f932dec4264bb98c1e2ee27e3c5170b253f163078c809f871bdc37a8b6a9f83180458d4fbf8bb2365c4c0891312fa310c43f88e9079a0f3c18183991c1a3dec7928bb5065607e406f878d14222944210c4211f1318147c44421900210845ab4fbd8a6a187a7ddcaa70e4e2a8a7dccaa50e4a2a9a7dbc80116ae3d547db8faf1ad13ede07180dd084333a421087e29f6b18bc31687e29f6718047bf4fb19eaa33647d7c5550aae1f8a7d6c0c302393eae0f9828a9deb0f3c77a4fa998622c727cac78d12ce31447928f7b12de244c0fc8f991f2a0f3c1e687c11db534ee4278d3a9f4f18045414f8b8fde2044460882b022e037c233842b0ae53b6e7c581d11db53e96181878d12ce314419680e501be3c947bd8bb512de244c4b6886511361f143e386070c0a3e7c7c9880116ae1ff4420887519d220ec7aa81d102d6189c1c785370a7607a402982e904bd3e8e05580af04d13e86215856f0efe2e6a7cfc2bd058e09827cec2c316dd207647f8573080e20727c9c78d12ce2f6c7c94f998f1a1f1c30286070f8a259c6288f7b11362f6c0fc802f06063e6444d8bdb03fe07e4101802f0606175c7aa8f4510122d5c47f87350e720b0c40e840707120c9c2b94f999f223e642aa856f1f37101c47f4f998fd21f9c41f881102d60b0c1c74f8f83fa1e344b38c511ef6226c1818f911f320c9c7c74f998f1a259c5ed8d691f2f15dc79f842d19d13e563c6896718a23dec5ed87c30f8a181c30283cd1f2720044088b5719d23d5421087e71f23155c06f8d6888431554210856e9de70d3c74b8ef302313e3e1c58c3907113e3620c865e9f17210442188011eaa3e26286861e9f0f1c9c5724f3d95c63cf434e872715d13e16597872516593e0e573872515d13e062aa863711c13dfe2a885949efb15444704f7b86060e5c073832a9ef3007c00d80489eef180458e4f75865606041c546d18d9e13843684f73980209927b5c83b10da0a1c1c680bd02d53d9658789cf14aa28542d687331eca2d5c40085eb16da21047b585869edf2a440fb8f6f1ee31e745a04f6f8e42295450a8d3d0e5e1ccc5a28b3b10021a2443a867f05d208a41304f6d8dfa3d827b5cb0f0832111457f8537120e123402781d09ed31c844e88d3d0e5e3d945a28b3b01ea1a2433f865d049e10fc0244f67809e12327b2ca5713a234f43978b4516763d8e38c8f618d12196a79dc2030c5235ec39c8f3a9e0f18ac39a8f069ebf07443114f5d84062e847064f5b8406193a483c9cf14aa188431284e500de241c2f24c39858630e27acc73d0cf93d5e3928b5c9eab176c2eb8b6c9ea70dc4792c3031e493d461968f4f8efe15ac3254f4d8b922db27a5c77f0c913d263938b5c9e8f101c2184f4583f207fc68448ef8b8e154c181836f01ca336447288ef11622fc42da838106553d0e1b78bdf81ca2f7c66c4f418d16197279fc5550aae1f7a79ecae30d162b922b0c5610fcd3cee3258b5709d62db2234c04f1022122c24688bf080211a279cca45140a2dba79bc47b0c3d3cd631b855f11fd3cce0e886269e6308bc1168b589e5f1724796c5370c3d3cae0fb865a9e530dc43c64f278cba196415982209e4b0e540ff83289e4709a413381e104793c8659e853d15f13c7e642856e8237046c4b24f1d9226187a78dcb091a7a2c2a78cc41903ee197278bc253004a07bc5c64f158c62376a789c68b0d462bda788c3cb069d3c3e29484729e1b1a2c33e4efb887e105a425c371176e1f1c1e683cf0f861dfc3c6896512de329448985930b2a3be4021840d0cca145c77e881103f23bec4254f0b8a3a1522784c2e30ec53bee3f386c91df53c1e3248b570dc62db2782c3cf079a2dba781c0eb0fd220923f2c7e505d13c0641188049dfb06cc77c8043079a1f0c28b8807100220944238f010b6a18840b28efc9e030c0c2e685c919d20e541978e0d01760dbc0754eff8a7a122a77ec38103a20dbc7064efb818616ea5d3c043079a1f0c28b8ba708cd3be605880ad0c4928fe51f801f0036007448448d391a612f2728c40d0a1215c42b780df08f6138c7284ef7860623fa770cee102d1394621888b31ca21f7c31a84669deb0f347074ef39056204264ac1a902ca059c0e88c95022d004e317862d0c52010c2b78d4d0856037c0094ef183a21fb44234eef8086143c009c46700262302776c5d71dd710b42b74ee9960617ec5804edf8c5a3b7a773c5c71a993b9642081d09dc7154c2e3861f0c421434403884703a205fc0c385b50ae223a44804ee190762d5a76fc62f16b13b762ac85949db7188462985d716dd3b6653e8371152d3b5e76b836b06e2) (ReplayFast.packedGroup 6 0x369e4768f2880cf019c82b80b1015a369a82cc799168d415630085ad16363e964d989f91f2b0dc47ca8fa480cf415c82a8066a0af310c7948fc0a0ab180458d905386e21e345be8f7aa09f1f444e44067921e1804827806700da2c6c4fc83711fb93f7e1b88fdea0a31f44575504f879a18043028607163a26cc4fc8adf0fa220048278b189e6714d4799504f8a6a2104799504d95b61f4457d504b87361eac14d83889e131cb47845049879e0f345ab50478a1a145c24549758dee25d2788c3091e2141163e383cd079e1eb43d4861f1f120e6c2738b6ea08728844f0899b079a2d5c5b6904187361eac374879d154940fe6ba90389dbf25f44bb88b10b6a16cc0b383870a263b7c470503d89de152281dca230036007c00e8952a0733e24400900b1082139c79950378262188281acc0d1b2d396e2ec8e5aa0670f341e78303161a2c9c7688a1114a2154c2fe8d9712fa25dc4c088e11162244c2d985b50f86144c364840f02ca1fbc40388d7108e12f40e884db0c4540c677c8f890c423b9640081871dc940be74880db188b17f47c4861f16ae2db43f184db0abe16ca0cec19d02bd2e865938ce1147a27f44db8ba1188a3fa2816c5d91b2e32f64be8c430f1a32f43e3502b9f7e2c0c58690298b96409a061c1af018605aa813cce11b2d40965ab90238a62116c245501f836606ac0a144858a62116c2424f9d836e17fc5ab4c3383fe3c941508c3304d13dd60c78ba106553d7600e891698730c0c4b38c51113638341c487c5054a3e725dec01d12b91b2e30089b31472180408e89f91779047618183991ee9002e2d68303073204747ae897d12ee21fc6218899176a3834792832b07160e2461887c50f8e07e405e82c30c0e05ac41e883f104621c407582870d96238440d800b18721f845284f5d8b5a365c2e28f5d0f8e407c4e590219936267a08ec5ad06060e641a0902112fa25dc41a887f11322ed47068f2506560e2c1c48c310f8a1f1c0fc80bd0586181c0b5883d107e208c415887101d6047414386cb11c2206c0058c39015a02ac0a150218b5a365c2e28f5d0f8e18044d9901f9fca2ef43c68a109eeb3a744be897710fe22647ba4e919d3a2eb47484c398c0a181c1818399177a25f44bb887f11320cac1c583890f8a036c61c4bbd8c0a181c1cc8d970f5617745de8b6d10122d5c49e87c506060e6439a82c30e5a0e2437c889d10fe278a5dec30317793c0678080eaa03b28d44d785ad161a0dc43c68fe586060e644b38c0d18a2226c6cb8e9d07161f1c2ee86071fc9406e4c089130c413cb62ee8f2ca0333e9c3e189dd132e287440190178f3a2a2a7edc8291fb62d5c65590158a2e404e2cc8593018e045a09fc9dd132e28741e683cf06060e64809878d12ce25bc6068c511136312c6cb8e9d0f56383419585dd054a036c09f8b6d0fda33a440487c316ae20fc435893d10061cac0b586f9071a07f4143501393ba265c50e83990f1a259c4b78c0d18a2244c6cb8e9d0f5638342ee82a520154046197900d01d5403e5a987aaa01b02ec2ae8594a0172db47fe8b56a0131bac72750078e5e2ce2802c1ff065d400e4218b5703a214c43124ff59f82294450889cb079a0f3c4be8ff4a00327c44c48a00896b0f341e78303073218143e0881116ae1f9c5b68f6b096a1b9c31b86cc9fff16845334ffd8c0a3e2428685dd1de218927fdc6c7050d3eb6016802b182a05025f5c3cd079e201c5ab883f17d504fe1e683cb079e0c0c30286010c36201c5ab8c59107e20b45b6829b071a05ac7d6813e97d7365c2ee83990f563a741e683cf06062db440181ff05361bdc150838d02d6032c006800f109e18ec333826088ab25f46cb85dd07321eac74e889d079a0f3c1818bb51c1a3c947f48fe503f233a41c6886b050e27e43618d2a82732fac4be8c4302721e34528413997d625f443f8981122625dc44c8c43195637cc431839906060cac3c681390bbe061c7e0862082731e341cc8e0d03f20c0c1958f250b5a04e42e285dd08a904e61e58a11079a0f3c18183991f12201c0498b57108e217443c8f6b1f8218843e18d3d03a204e439782e9047a099a5f5cd971d3a17142ee8f5d17d621fc6f98cab188611567ae8303176a3c943f6882507320cac06b8b6d13c60f341e7878d161a28445988b570c0a161c20c844515fa14c47fc80db009e3fbc22a84849ff303ac06080bb0b2a2c6a7aec3030732294451a8f5d148202ac058878d12ce25b46288ca30656035c2c38419088a3fae2468a3097d70c0c5f58feb005a00ac60a8bb51fef220c62581409fd72fac44e8d970bba0e643d58e9d079a0f3c2d683031fd600fc004803d14221e344b3896f18a2312c7928fe5028620241c6861b10e61f0c36182869fd716b47f48bf112e20e643d58d970bba3a741e683cf0f1a3fac7fac7c310063f8a7f5c3cd079e18145ab8b6d0dd23f8a7f4c89d1b2e177474e83cd079e0c0c1cc8e0d1e4a3f940fc8b6d10120e345ab88730c0a0a1c40187c297d72fac7f54fdd879a0f3c7f44beb860618047f98fdd17d6272a7f9c043007e39045084fdd9b2e17741cc87ab1d3a16b47ee4ff1888a16027f7ce0d1e4a07e45b54fdd8c0222741e683cf06063f747ed8b6d1e4a0a6c43d838d194a05ac7f6c55d018616527f5cd970bba3a741e683cf163626cc4fc8fe98f1a)))) (q (q (ReplayFast.packedGroup 6 0x244c40e890703a221044139015100102364258a9106e2273c52a8a150c76019c2b287e11fbe259c4b6896f18a2328c4898ceb011a2ca47b2866516393d963e187c7009e3cbc7d2408d95220dc43f0896718a233ac4b7891312da328c4328fdf1d3e2b0c3e383cd079e0c0c6288c4f0f862a441b889cf14aa28542b2879d16823da40468b331ede3d92046c73301193da606b832d03ee080c7b48b32909718ec4258a7d0fa22a3469e879715153d7e29a8f5e9ea70dc43e383cd079e3ca44b3896f18863144489881d1fba17243108f891b553d1631284e50c413d0e3e88ae49dfb013c8234e7584a21a1a425c3710c761f1c033856506061e647a28f431cea3f8c3c6855912ce25944b788ff18a223f4652891310962edc2c9859504063bf27a1c3711f321e2c4b3896f18a2244c5db8f531df23d0a7a2c3710f8e0f343e187e11fbe259c4b6896f18a221946518913176e33ac77c8fd11fc63fcc826804f208e3cbc7a24ff38aca11e43328e748497092c1ac4fe395c22e9e3e88b248ccb1f844b789131df22594652896711fa31443e383cf0f860c0c2ac88ff0b26212c3168665174d3f461b887e112ce31446758bb712de244c7ef87c30f8e34f43958f991df20f341e785352092187c5b685c91f1d3ede0ca80d102013e968238f049e871f0c39587c7079a0f3c7a1481d8f8e0f341e78303072e2074818832a9e873d0c403881d108e3ef27c7c79716453d36021803d1dfe27c27a2cb6d10ee4124174804104cd3b6e3e88abe9d9b1e6476a4e7596321f4456f481d860639d231dced50c021e6458e408d84063c1a045cf8b001a18ea033c30300ce022c3e387c3079e0f340468a91143a27745428a8f150229f42a985c70fa22a3469e872b209223446b58eda811b1f1c1e683cf0f8620741b7808d161e26bc51a89f5161a2c0c56e87e10fa23f7c4b3896f16163144489872b19d641245b685350b92187a046c7c711de3b3459385db0bae023240ec7c70f86207458789af146a27d45868b0315ba0dc43e88b0b0e561e2c824896712de31444898f531e8a17347a64f4593ea28d44d78f438f8e0f341e787c30e56201c42383031f7a40c41cb832a903b1f1c40e85c70bb6175c4db89fd147a2c9c1b88f2918863f7240ec7c7079a0f3c3e18303103a2d1c5938a1114a22bac3e88b431a7a1cac8248ee391a23b6e2a98ee3121e243447488e111fa15bc2d9840709ba12f240ecf2920ae25bc4898ef8811717f43038605136e27f451e8a8516522c0c593808b1fbe3ca48298f4312de0f348248913100e2b847aa88470fa2074459285350c4d019e18185ad00ce3e3c3e387c3079e0f3440e8a91143a265c4ee8a8f150229f42ed87d1151a1cac5ab883b1eaa3d141b987e116fa3b6a7a2c7c3143a1f1c1e683cf13ba1cac403884703a22a0c2a887890f861c9c3e383cf12ce25944b788ff194a3e9276dc39506061e347068fd112ce0a5c44d838c903b3b6c82a85db0bae416c046c0e506de1f1c1e683cf0f860c0c3f08fdf12ce25bc5ed8c5112262edc1968ef9040607e47db8809011a32043998f4510393b6e3e383cd079e1f0c1818edb161e26bc51a89f5161a2b741b887d116161cac3c5880712ce25bc4238c5112263d4c7de8e75872e39d27dec1d10a6a189276dc5db1db6416a7d8c7c30e4e1f1c1e7887b110632944278fa59226164c312840d0a7a2e9a76dc7c7079a0f3c1b88fdf1e52259c4b78c5112262edc77c8edb1f333fcc4fc4f8fa0ba3e3c82a836f0c3603947cc80ab14a205146268f289f3316b404590589f1f3e3c82a4f9588a6122a7c7c60120b228e430086050b5a0dc47ef8f2912ce31445db8f551f4a41243cc8a14811718143038fb7079a022a7a1c3711e52259c6288bb71f29019e2d6830300ce3e3c3e383cf079a3d0c5488a1d132e27745478a8114fa0dcc3f080e50fa2259c4b78a8d18a2244c7bd832b0c3e0e5429a4f438f8e0f341e7836f1d9a2c3c4d78a3513ea2c3456e87e11fbe1f444b3896f161631444898ceb1f793b361b787c7079a0f3c3e1830301ca41847cc8b471396284457587d116861cac824883b1d9a0e540ff8f251e8621ec2ab8faf11320a041c6806902d53b3650889cb06de0394830812f1d9a243c474887f1f6207e41964f9986de039483087e11f6e25bc4898f889f1f16b418186070c0a3e645488a1d132e27745478a8106e61f84072896712da2f6c6288dc50aee3dec195832d08320e540fb8a7d0fa22a347f187c50e4a3e3c5458a870e0a197a7f1c6050c0e0f343e09049100214d45b6887509d60b9c3b04f999f324152675c303072e33aa7ccc36f0b5a0394830905f0f8a022c5a38aeb0fa22d0c2d6836f01ca418404587251fc5022e072836f0c0a181c18187e11f6e259c0458c511f320cb2830c0b1015a02ac3138145106a243a82fc3cd0c0a181c82c8fb781ca0dbc18187e11fbe259c4b78bdb18a2312c5db832d03f23edc01f803d0281019e033905d95223e9c53e87d1202f2a3469e90169b4f1f4453e406780ce369c5878add0fa21e7478d4da7a0ba29446d38ef8a0bb415c82dcb4715d61f445a18d3d1fc5415e3e383cd079e0dc47ef90531e52259c4b78c5112262edc76d86210c3e28544f681d10fa2210c506853b16d9019e03390558f322c3a033c06720aa02c40568a510c4e) (q (ReplayFast.packedGroup 6 0x24327dec3990606412441085651f7a080c8084fbd9f7a1e745964fbd8f2a1a2c7d8c79d16693e963e1872b0f8e0f341e78399121e25f474e87ab0eaa3be46d586249f2b26ec34589be9ec70f341e7856507320c0c23c859d137226fc5229049100231fc4428b2b04061bac20d897d12ee37fc43f88991c9e1924197806d00d618bc7b54537963229c42d087950f8e0f341e783c90f860e64181848500ba2bec29b8dff10fe32ac4ef8b370d162cbc101832f01ae056c2c281070832165478ec77f0c9514de52689c712fa200c3ce8b3c890b168452689c70f8e0f341e78565060611e44c88c7f166e2cbc64082030c5241244008885083625f46ff88e11af6192c2ad86f5085d106e1cc8d971d3a1eac2ee86f719d104762d6800b0fa6022c24289f90016022c3e985ad090a1f0c08e872b1a7a0dbc3e38beb106a21fc7d68a39113d04763e187c706060dbc7488399138e293408e8afb009e23bc43f8df3173e0cac82381f901b641243f18f99083614dc24644858f861f1c181836f1d2204742428043007e28342cc88f719463d32242c36f06063a443e387c3023a1c8424289f31a7a1cac3938beb106a21fc6f98fad113e02c40558a45146229047ca8f0c913f0dbc5cf81f91e4a0e64181832b079a0f3c74890490a6a3e647b585dd1e3a227a5f5c3cd079e0c0c1b78e910732243c4be8ef91b2e1eac40084550bba1bcc4418ce918963eb2242c36f06063a443e387c3023a1c841e48399138e293457d804f17d63d8c43f8df31956277c5cf89e306562cdc0fb81f9165e036c786865d08a610642c984850ab627727b1ca4d138e23ba5f5ca4d138e1f1c1e487c311de21fc4ef89e3166e1a2c59748ef913a25f47f4888110f62194651904717d504762ce89b918fe23bc506811c91df27cc3938b2a823b0e6418189c7149a2cdc5978c8117b2412437a86f716d9022e005808b15221f3c53e408b801604744778b0f01162bb27aac4531deb15442c949d18e4e1d6a045cf77011504fe1e58fa881171f4c5a289cf14aa285418187c71d3e1f0c69e83c9079e0f3456187210e561c9c5ab88071676211c4e88aff027e2c742a88665121e23a465588e11efe164c77a840d0115274652b89d10d2e19f433f846d08de093c128895f1dc73de4619c12506b523be3e787cd0f322ba456e8ae10b8e17f44f68a2d06061f1c3e18d3d079e0f34477872b1dc62d5a4c8c5a31321199629e86251096074209fc53d009e0dbc3e1872b209204fc43f8df31f32109c7b3413f8a7a243c4a78d6f1eaa0b946198764823b047409f8aed0016047409f8b291ec61f4c5a285fd139e295450a85650f861c9c59d8b1d1372156457f866502ca212c7b9c8b112153d8e1b787d3168a17f44e78a55142a15943e387c3079e0f34390872b0e4e1fbc8248b3b117226e457f804f0a7a3dcc7cc888110ca328c2458f631d413e661b78ceb1e4a2db27b9c04f1e5e243c6f98f67091610a42298f0d166504fe09f800a9ee318947978f6f839a2dba7b4c51d0a9504fe3e687cf15c22ba42fe813e9ec7114c1018f729873114c20b4ba18fa62bb208ec11d001510861818395200904fe69e81398f2e2b9a08ec11d0c022b7c3e78b1c823b04743cc8aec823b1f4c3e78b451a7a3dc2033c7cf1585002e033811d151e002c1b78139161a04fc593903317f904fe2ec8d971302244c4bb889912fa21fc4748399060604fc3e387c507160e2461d86070586108209fca511422272c18183cf079a3f048188f89065e15c47e690488273047454780670f4a002c1b787d507323f0409c8ed1027d07fe37e86588273047454780670f4a002c1b78fc10faa0e6409c813f9b2e25f44bb898110fe226448987c7079a0f3c3e18a511422294c4e6830320623e24310832f209220040fb81f903fe080c4368841166207440be817f071a0a1c3978f63167104e608e8067151e002c1b1836f1636177c2ee8fc10f8e0f341e787c30aca294450889cb07320c0c7fa8fdb10fe32ac4108b6d03fe3fe4197400b951e0e64181800b02722c3481685d91b2e25dc44c838b07121f1409f87c68017294450889cb151e0e64181800b164e3b442fe8bfd1b2e0f3c1e6897d12ee260443f88b112262e7c1958f2503f240bc81849dd8fc6412209fc2c31fa5047608e837100ce04fc54285cb13b904fe1b88fa7027d27766d98d96827f1f1c1e683cf1b66406208ec067174204748148a84823b27744cb8a1d0b5a04fc3e38c3b0c0e1e3408e839912ce30346cb87ab0bba30e25d0c0671eca2e8409c8bfd203a2c0a7b2c5d9204d04e68158fbf02712e860338f650bfa002c5d0878d136e28f47f2400b8aca04e408e85650272002a7b2c5650f8e04e48148ba09ea71a24385865a82cb17340b24907967e18ac598484b8a7a35bc0c586248dbf14e436f875a82cb05942da408d8b6a137c2dd40678c76019c0468b46904f12f42dd46658f8e0f3c1e687c30e56201c42381d10ab2412446888211a7a3a7c18186651f6201b41ca81ff065e03ac0078167201a12f447988fd0b7519962ac83cf079a201c42390491f7a2db4487890d0b9232ac47e85b50b2a059c77a408d95d61f445a18d3d0f2e2cfa033c63b00ce15944258a1514aa273c548808d163a3d4c1b88a55142a1f1c1e683cf0f863a7c3c68fdf12ce25944b78c51194a) (ReplayFast.packedGroup 6 0x25f443f859b0126201c5ab8873107e3f5c2ab8faf02d607e47ea42818cb6197c351844882ff2eb46cb411d87320c0c1e783cd023a2b744d38a2d13da17646cb897d130223a443f891302fe3e248248fcf08aa40c20bfc36f19a104763e9811d0c0205fc12e8b01147227e42fe860116320c0c1cc8d9712fa21fc2cd8977113223a430283cd079e4124408883b096a037c073816b071a14dc1408faf0fce2384203856e8a6f0c0c6cb8399079e039c30283cd100e211c4be887f0b3626044898f32896b166c7e7425d8bb22c020bfc39906060dbc12e817f13ea17640728d9708432eb4195425d946a1764072906082ff0c0c1b78e910bfa0e640bf8d9712fa25fc4bb887f127222642cd8b9f06563c9429b417f86060dbc74887c10c0a17742ec8619135e1994585411d896a207408e87c31302244c4bd811d1302244c47787c312fa32ac43f83cd079e05fc034842120621764585872b20922084075900d160105fe08e8981122623bc4bb87c306060e644be887f0b3622646f988e91bfe227c0bf89d900d6039c197825d03f2080c4fe8beb1f1241225f5c8e9110a3ebc4708f470ae927f682385711f5e41224ecc303073221fc2cd83cd079e3ff46d5862082ff1f0c181859b079a0f3c5858a651a7a1cac824880710da22144238f5f1ade01ac0bf8aef0c46168c3aa8c7f160a080c727489f8bbe227a40ec11d1302244c47787c312fa21fc792881d12f727d44ec8a0d0bb21c9c6b78a05132227c2477ca350bb225ea40ec399060621fc195859b103a1f0c1e683cf2062227e2ee85d91e0a1cac585411d8732365c74e811c896b0f341e7839906060dbc74884b512fa25dc4c0887f113222c4489859b173e0cac79287c303f2039406d8a3513ea2c2c69e872b20923c147b585d3188912d6181836f1d220e646cb811d8f5617742ec89af146a27d458586f318563c1201ec08b0f4a002c01e87db023a11563008ade823b04743e3839906060f3c1e689a7145a27b453085a10f2a1a743488ae315ca080c3148c811002106c4be8dff10fe192c6be832e823b1f1c181836f1d220e641e783cd134e28b44f6845515c2172c08e8d9688ab16b43e189ed145a269c181836f1d220e6425a87950b3a2b7c56d845512fa260443f8cab12260cac7928f2d01b63c147f785170d97156c2c94455809e27b451689a706de115443f88ee88ab365c2ee804f079a0f3c1b784551f3237cc81244b593da28b44d3839906061a4479e8ae517b21bdc39b86f51e0901965728e7b15cd00f6005808b00ca3b543e9803d096a121430086050c0e17f41cc8303147227e43658d9712fa25dc43f889907160e243e2872d0e4a024c4038873107e227c0b5806903020a1c0fc832e913f003405e8421050d1b2e3008fff13f228e430286070b8a17742ef858301ae1f141cc83030e5a1c9c5ab87950d961eac4be898110fe244c2cd842120151b2e37986eb1f2a2db225ac6011ffe1f0458c89f9096a365c4be897f1bfe371436586dd10e31e7458b46cb8c023ffc3ad853d15e226e463f8b151af62c4a2cdc02d005e0cba25ac601136618642ef85dd14721f0430290491e0a166c746403d8c0e17f43e9839906060dbc7488485007a1b2c4be897710fe22641958b9f1e4a0e2c1c480db03f205ac41f88710f8a1cb43928286807b0dbc4f983031d220e6444f8d9712fa25fc4bb887f1be6371449c8899176a0cac5cf8f2501b607e425a8043007a3bfc80044b58f820f3430385fd0a6a12d44efc0af0ec5227e3e0830306de3a4430086050732177430d861918b228e44fc8665a0923c147cc859b85ca1bcc4408dc50ec114de06d81f9096912163008b1880cb022c0328485008600fc4fe85cb13f2365c2ac897d1956166a242c4850f861c9c39587c7079a0f3c69e800b0116019444f83990a6e25f44bb898110fe2264489866512f64124436862102fe36aa4bdc0b1015a188a332c5371302244c1e683cf0b9628f47b1880715e6211c332453786fa365c74e897b0bba172c37989b7147a3c12242c00b0116019444f87d3141a271c5268a71164a16842e58bfd1b2e0f241e783cd12fa1f0c3ca8b190ab2121476f8afb165e277c29b489f8fa63c4c1b789f30f8e1f0c69e872b113e27f480085cb1ade36046cb489f879a0f3c181836f1d222fac41a887f1f5a3c9429a889f0b963e966cb8d810c3d227e51e889e97d725f45f585cb1b2d3c4e181836f1d220e6450689c7149a2c942e58bfd1b2e0f3c1e6811d92fa25dc4c0887f1162244c1958b9f1e4a036c0fc8c4480cb002c045811d00c920b63ce8a488a6b02c429a45378d162cda032c7d30f860194021803f007a27645068727140a26444f889f90a7a122c2cc8ca5118501963e383cd079e1f0c3e985371a7a1cac39380651ffe20b44be8977130221fc44c891314720f341e78399209221b478985df0c4205fe0348303030e05fc197838d03f20a1a789cdab0c423a362e285dd0b0626cc06b842116d920b67ff87950732365c74e87ab0bba1bcc37589b31e721a2c58940659d3e1f4c29b87c71a7a1f0c39587271f4a32ac43f8dff0e420f341e780650b421e4c50c8a6d100e20b433e8453202501962d68f630aca0e643ca8e8d20923ef4442806500d6177c74e8981122635bc7898af504064022746ca450d16290477c86eb1d1a))) (q (q (ReplayFast.packedGroup 6 0x3da601c803300f212b47b484b0a0fb32143104e0b8856080c70549fd93fa35ba83dc66f021e3cc283cc42d084a2daa83bc84f12ed2dc62a88d5b16e233626ecc6311bb134e61028d38a0eb1c243838080a0e708c4319835102261f9a838c0fd067141be03e807b0e3d375e6eb866ea0db11842318b58a0d70f0c1e28080a0d3104423b50678bfe3b1a832c75b178e1e2a15fc2bf03d20a12831c21d0cb54186627894ca0bf18ac7cc8db8a0bb37fc43f905b8c9241663c08328a0af137421750559f32191a829c21d0e121c1c19b833b033e0202826c62f060a23825b4c1fd16d1411e3e28dcd84523732821c39f206f1bdc3d54c718c5e0c1447f49298dd618a439387c3125219ac638892d129e40ce30c875a92531c9c3e2892907921f0c31486eb008640cc28a9037129e25346ff892d181a2e643238c7718d61ea43d58401045213a40c882a3205e411c45e84650b16410a823c4e9045207841e488850fc610bc2ab904391c20d1c820c359144940be021902ea06f1c9c3e185152066010c3e28929036e18a437589df0eb61fbc46090370c8e2ddc4bf86190f5140de28a84010c021192819c7270f86117c51c87270dd6347402187270c521bac4a7894d1bfe30345cc864718ee1ea43d587c5054610a40c88929205f2db481649298e4e1bac16282bb18d624a43ae502d8a2a06dc5ab502b869e0b141a844578ab6115c2cb5029849209ea610c5830b0a068c6104b959d922e52813c6530caa140a812c01d003e011a4eec45708b6277280ec60b1901406639e867ea02f00d401c8588a02b10642c05011888e36c27f5c0b101563faa804c60b0f8540161748f22a003154c2da4b7d81ca1f845be832a9ffb078c14b82869ff7119c2cb4ff983ce08227f4c79d150921c64388b10913b22747f44ff7805a00ac0008bb51fee264a7fac47b0ae53fce375875a9fd30e2436187c49fcb17146cb4fe38ba61754782498392ee22c42d9411b8f16154408d48a19142260a7efc79d164d3f763c58bbf04cd3f6e74f8abe9faf2f943c24fd58aa22a027e9c4930822112a7e8cb571f9f3ed44274f03925a32ac7814fcd8c721f9a6dcc2031b712f765ee85729f7f1f0c69e872716693ef620c80d70ae53e9e1bf87c49f332ddc42649df8162277a60dc3cd1dbd1c4e3898c1a9f2b3e8c1018a409f1b1c1401b80390cbd3dbe7da88fe9ed7010c01f85969ec71ff40294f5f84d23d5613282b905d13d1e31888fe9e7b01bc46f4f33885a1bb47ad4f258a1a14542454f139db21e2a40ec00b0cd220743e98a969e07117c77fc66b0efe164a771c6910f29207600587e510393b7e39687c49d231e4c32c4beb99a227dc67485dd0de21ea24fbc5df073a1eb240ec81d0f8d278629e8d6f1e5a18942ef8f6e903b1f0c0058a77103a19a45538beb153a1cac29e8a2113c2266c4fb897f13023714489884b1e5a3c143798e8d85ca1d924fbc3cd079e2784510872b102220ac400872715461c841e5899b19a235f46f98cab1d22404c2298f0d13ee17747464e9199a21c9c551872b0e4214f451089e11336013c7b3848b08a63c3455089f708523a362ef8f049afb243c6f78f2d19d133461cd8c598de61eaa5f5ca9917d61f1a622ccab11d23dfc0988d4c97d70f241e58a930f86288c4ce87210e4e2a8c34b867f0cfa093c128846d08de3b8c0244bad91d232ac4898d4d206e3dfa4fecd810f5119a640e87a500161f643ea87e50f8e19a43f2c601153919a61e683cf155228844f0899b14ee19a43c4896712de310c60689131bde411479685cb153e1f94820900a8fcb266c510878912de244c4f08c431bde259c60690450b962a7c79687c312da328c1e78efd208519a653b87c315320f341e78aa9144227844cd866906ea296c3c4896712de310c60689131bde41142e285dd0bb2402c54d839b0b3e1eac7f886f7154119a654c83cb079a0f3c3a98aa9144227843c5896712da25946068865194a1f944fe8737100220443fe88751056014c334829d84ce099414e82e88cd319a48098a9c93fb296c54c83cb15260f341e78753144227844cd8aa3175a200440887fd10ea216c0298f2305d201a403689fc975b1a4c3908a23133a141433f824f04a238ac7bc47e58f1625bc4898967181a310c51089e1133637bc82285dd0bb22a6c3f287371e0a0e6c3d586d90dee2a844bdc69f18dd1f964cd8a210f1625bc48989e1188637bc4b38c0d208a17744b28ca512da219439083cd0ea62a8c34989fd18a6145c4bd867f153a08a42cc813504ca0a743f249fd879a0f3c3f78f0512920e6c39d89d98dd21eaa4bdc72118a6145c33f8a9d0452166409a8266903b002c40e8aaa92f308c476948ef8c6a08b4336489f882613c4225481d8016227c3e88aa7103a34f43cb8aa4913f002c54b481d8bfa1e6454f4665a036365a2cdc7ff100914de0fb8f8c896b154c2b742c388ae1b2a0f5d00d1e05047615d8266811707ac7fd403d8b4631fa005c00b011600f408e8a810bb2365c4be89811956244c53e87d3151a3e9c3e18d6f0e421c9c53f8a890d2e2a0c7aa867c823b00f40058a7d0fa6022c7d38a8d023a365c4c089130f8635bc3938a7f13722a2208ec5cb202e2a1201ec08b001600f408e8bfd07321f1c30386050c0225e42ec8d970f8a27e451c830312ee22641c482c30716) (ReplayFast.packedGroup 6 0x19aa5eec60f08b6164a4d0c7250f89241631687e6911706ec09648418d321e5222bc5fb1ab501b600c8017002a01b44e6845721ad1fee2a98cdb0c121fea22bc017002a0064869806d139a2684420896b1c32005c00a8019006e324c4a98e250b4225141b289b50c0204442ce89ad060217143c9888b122e115c487897d1e5a3e243d68c311a560e7c84b4457809e1804088898f131600a441a8d6d1be632ac0a0853906a240ac811859508ae03041158b58911700cc00c8017002a00dc43d827b004e08a44458d6e9083005c00a8019006e434c6498953108225144d085d9120a25ca493c5fd21c924163008b70908321044de806d139a26844c5812f0bb224142d189ad136a15443008e9518620f4449388e5121640c42b84927807200dc6528cd51e822702482c015006a00cc0ad815f03aa04b2445c35116c6242a420c017002a006401b90d300da2734649895313420c044208925124e2ddc5f28bf112fe222c48b836304060cb40728995110626b421585d91aaa25ca445c019002e005443d80270dd6343a420c017002a006401b90d300da27346498953134221044ca8883135a10ac445899910f6009c37586470efe1764702488b88560c044c7898b00520d8c1018b9b11463d6c317862d01ce037c7e148838032005c00a85a30fa6009c7b48929210521064d08017002a006401b90d300da2734649895310822704445891711061b8486f48a384062f72441c30106ca039410188830659222e07283650602263c4c58019002e00a400a8699212a009c37589ef07420e7c441832d03fa17643d4897d11d23e5c2b8488390fe22064be8d0e908324a44e48841133221ee3559094908318a407283650602080c1188d7b065a1bdc37a888110f6220c43f8b7b16c6213c489866d069a342439b909680db434c01a803700da2674409c3ab067917963928b8a84d3094c343406da1a6268400c8017002a42a448b806d137a1e6c134895e8a671ccc400426986ce0c044c7898b0072006400b8029002a00dc3c5896712da25946068dc516c643a413489c10cba1a34344865f135a009c36c8c590f521eac2e283a10a661cac74b8b5716da1784850426986ce1e2c4b28b6312da2dec4b38c0d0602263c01c8019002e00a400a803704620d3467683d112b6197c36c86fd0f521eac01383a1073e1c9c83287c30ce21394817406d86fa204c445890511462104101836706021e2c4b3896d12ca25bc6278c5110ca2d8c489832d065206341d4806d053e0a9c13490931eb618b487490391d8210ac24081d10c4e18942fe85e4a07322cc3fe805301ca10ba445c015002e00644af820306ce0c044c7898b00521e2c4b3896518a223f45b1832d065243a444590930efe18bc31687df017a037c05d896b2056427c40089090bfa1f0c28985ba9117063400a80170032257c4c78029054e0ea445388090dda413a409c20306ce0c041be898f00521e2c4b3896d12ca25c46278c0d18a221945b19043065a0ca41d090e716da33a44028877107222dc874903901ca036c0b488130efe424c32586eb080a10bc760888b05d143a61e9834f036a1f1a873c6f51eb6426e27487a8a073080c87383670f16259c606904300520c0462883290742263c3d486f5100a208c4b2832d12de244c5b1898b213603ac05d902b2071426e6278f4f2135439e1b3820306021e2c4b38c510652006400b80150f4e424c31590df8f3e256a409c301131600a447f8c710c5a1f7c08480db102542a685485c51c32437c85490d30032005c00a89b10ba243963d0890898b30e7c62c453987a604341a74533931e262c01487c30f8a1d6c0db83d10a6614e45b750e38f1a43866ae8596a153437c4d090e306ce0c044c7898b00521e344b3896512de30345b189130f5a1ea474e8e951f120e7c36c90e1137a1bd485450e386ce00e400c8017002a00dc0138d8f137a1e2c4b38c0d1cf21ea2870c039006e1a8433050dfa1a6005400b801921bb1e6c4af509f807200d484f50db87521fb445250d988de12aa86bc7cf12bd43562f087a8a1a726944d083cb0032005c00a90d1986225ca867c3671ec9433620184ba87db00d401983ed02ad3f663018fd8a19704542ca50c98fda22941d150c788be26b2862cb7b1751430e3c590c1909e2592611c23106d6308c3c550bf806a00dc1de833ca17b18544ce50bb8e4618c45ff4e93879e3a4a85cc72b0c1e1f2285bc4e309ca355285ac191031a3532859c72b0c0a1f0a615c60f18550b7e12382ed05bd42c6170852f0ec942be2fd8d6ea15b0e6444350ab848a0f741af50a996da429e5ab90a587a23a5c3e25097931e262c01487c1059237bc84b8620a147006400b80150b8a1764850ce1912d5427e2f48586a13b303484d87a89a131dfc4c7898b005217842f185670c8e192c37b81fb1a1115b67ad82030ada0cb284dcbdb11fe18fc2b750998f52257a84bc1ab16dd425601980372121424e1018d40a1230be413f50878d061d141294f338406263c4c580291e66421c5cd508f8c5a18bc3ef508d80ee00cc01b827b04fe0b3417f508b8aae15545b44bdd88562e6c196877f17b9357e00c8017002a1a44355891b1abe245a840d081004d42263bf8572a10f18b43178b6a93df27bc195508592fa1eaa841c69713814206494891aa0ff057c0ad81bb03b5)) (q (ReplayFast.packedGroup 6 0x259c6288c0d189e26a400c8017002a080c80b88d3085209945cc8649138218ac730895b2086425c37f895e84cb01e44de82030626006400b80150db209944e286e10fa2257a23ec72f0f89099600a8019002e01e44de89ad04b201b484b891b21420d641148e2f08fa0992850c78700da0f5c33489a4a12f006439e8f590cfe08a413082e11c75398603c89bd131e262c00c8017005200543bf87810c5e18a43158329065a27044ad818d1eb233a422987df0176165c4b948d380f226f41018019002e00547ad864b17821b6431589c112b61cf47ac867f08a608a424182610a5e0b843be407784b200e403c89bd0f22259c47e8c51189e006400b8015004e39844b5861512a6080c6dc80770dda1bac377895f213e234c80bc41f0c5a192a469c0150032005c484895f12a6262c0149017212e0cb41988783060e0c140c181910b6a16e43f3851111a5425e00c8017002a0634706879b1229405e00a80170032254c4c7802919d21fb44529097202e0ca284bc98b00520c1c18287dea02f20741d440778032005c00a8079137a009c01c879112ce313c730896b0c2a254c6dc895b040609646288c0d1352193c5cc8649083e10a44e087810c5e0ca419680770f2e257a03bc18d0726005c00a80190c2a254c0138079137a01b44c7898b00ee00a41cc90431b1e245467485c507ae31a43ef901706b2036c128899505fa05341fe4e61807201e44de879112ce30345ed8c4f135200d400c8017002a00dc21590971eb6267485f83351cc2257a84bc079137a10ac00c8017002a1bac377895f217e254c1018b9b0efe15cc06f80e71e6539a629784aa97e7041c5f94e078f0633621f6c0390f210c5e2ac85fb0b2900e64d48019002e005418b896b07da257430a895306e626541b8899900f226f40198037212e246c314878912da2dec7038277045219bc01c859f135a117c4da403980f226f400c8017002a0c5c4b583ed12ba425c48d878912da2dec30a895306e226643148033006e0dcc4ca8e0704ee08a4337845312de244c01c803502be405c0e589b50b8a117c3138e6912b1381e01a803305f20fec703815ea12f006400b8015062e25ac1f6895d0c2a254c1b8899900da42247254e0780f226f43148663006600dc2cf89ad0d6226d422f8e0704f50fb600c8017002a18544a983ed128a0dbc4cc8963211b0fac43d891b004e40a603c89bd0032005c00a909687db16847124317862e25f465583ec862f0c5c47983ed8032005c00a83ed00da0d6c0838fb313690c962ec8d54862f26a41928017002a006418b89cd0c2a254c03c89bd00da0f5c4d287cf12be0e646cb8d0b0ba2256c441c79d12110c9600b801500320c5c4e6861512a601e44de8325122e0dbc1018963132a435c5ed8c4f00f226f444185d91f4226b2192c06d062e273403c89bd0032005c00a8e4b064a246c8148027211a425e49490d6a05342544d4432580f226f400c8015002e0fac48d862917b6313c4c7898b00521aac3578027135a10ac5cd8647054a1bb430a895303fa0c942bb85731e7e176c67443eb80da00cc01b869920510c5e3c4896713520fac00b8015003200dc01a833512a60dc44cc8bdb189e01e44de806d131e262c01490891c96428448d87810f060c1c182831706322e64325857109da10942ec85db0fce257c40287d10dde009a844c019002e00541f6c3c921a10fae84489950032005c00a909712a60dc44cc8f8d12be0ec44d28303214201b4019803707d60fb41ab8276a14301e44de806d0032005c00a8e4b123618a44da855111fd425e1c98019002e005485f903112bd422601a8019002e005401b837312c6267485f833512be3e361c990309cf315442cb41ad835606b43e349c9859e0bfa3dec2d904a91eee3e789cc80f3005c00a80190f76273430a8039006e39e484b86a5103a245403c865e8f7700e401b89c91382197c32e86890f7600d403c89a51f1a1ef419e881c9f1b006400b80151f193fd62cb89b49f1b257c7c68039006e197c36c8019002e00543dd89171fea221a03cc07700f21e7c3cd871c9f1b27244e080370072197434689ad0032005c00a86890cbe1eec48b803507260cf44a9908912b63e344af839921331e7c48a5089802e005400c86d9004e3fd43c8896d1b8a352a6ddc22906c127266dd89c91cf300e401b865f0ede19726ddc019002e00543dd89171fea18543c5896d1b8a00e401b8727103a42246dd8e7920c9422600c8017002a1eec48b8039006e0b8c73c875c9feb0dc485e4dbb80da0d044c7898b0f8a14343e181b711551eee3c48967181a36ec00c8015002e00e401b8e190b8a197c36c87bb213136ee84b86a70f0e26c42d28017002a00646dd891b12c64284013878912ca32944b68dc5006a00cc7fa899502b626d408390890aa2431c2cb4ff5802e006400a89630c2a254c6dd891b0fc225b46e290a1004e42244d68b7b12ce2f6c1b980e5007200dc32f86d90e4e3fd2850c6a121293fd60198037214209dc114866d20ca19c43bf8ff4a1430b84393875ca12f00e401b865ca11300e401980370d4e198413f84b10db242c26ddc039006e36ea841c6270a1614fa827c41d16d540e6215908919ad40c62ec87ac9f8704447bf4f978ba21eb27b4c5530ba215c2036c06d13513d062ec8d969a1321541044bf18a2a) (ReplayFast.packedGroup 6 0x18a480a864b211a07dc3148663016e02cc0fe8203143e42a422f8a331baa1ab45278cf318d542a665289d3015226342c985990cde3bfc2ae855b058e1cdc61887e7214706cc40841e594861e244b28ca512ce2f6c84f90150f1225bc4898967189e310c31489d30152025c04a898d0132191c32582a503ca28fc3cc8a571a5624a46f786f51f8a30c439c806f16da237c5ab81b3035a390c850c53f0c4907963c48965194a259c31489d3015226342ac8c29062e371c47f85930592043c08581e520d9427e04b8095013228dc2a885931b3e10642b785d90b8e295c84bc799147d425630089d3015226343c4896712de310c60689131bde1ea46958fc518621bdc37a87391fb22dba846ca23211703f42c150898c961e041965081895e41a42584c178f1638bc4b6845f16f628cc63586ad149d0b2e1eb807b067206540cc839107fa1e7c1658c17066d41ee36d86cc8b1f1e0c2c75075955a37b4569506b86ba1ef41ad50538046040a7fac33b066e067c7fa5039866e40a61d983b50101409619d83370cb619740cf84ff1feb0ad40404fe5859218047d985510366164c28b8cce9f1b18043e185930a2e119a76fc2bb1dbd3de63d487ad0de20e746744f33973a329477f85930b321cdc3bf855b0aba41ea77fcb9d194a3bfa2b0c6db19ad157e28081a3010106e62af85608327170c3d081b9032605da770c8fd0b6640043e38513036202f40c082c9100e20445ab883f0fce3ed40b4830f11fd3afe2dd85b3036206147704e618d2a38de123867e9a2b1bd468a4e2d87320e7c1ea88a919d13896796861f0c4214c40c48b6e9c33289c00e801b003e25826afc031005e193a697c67f0cfa11b4127804a984301bc49f86f89803190482c4bf58f162dfc67e4b9587962d741a687211801251650d801d003e006c4a2453b8a76175c2b64b8f8e462a924bccb1512f22b2a365c4010d95005600a8b9496d300548354a0f802a4092389c0150e25279e00a9074939b005482949c5802a30824e0c0151ef126f600a8ebe813b005404e49b5802a283a04dc0150135011e00a8046813f005404f4049802a0122025c015009526c600a89e6935b005471b4719802a1c62381c0150e0526a600a8e2c877f00541df49a5802a2e3a040c0150101247e60688ff0f523a7420285dd0bb2247a4cac6090f85263e86087889317065c0bb49538e421a1a43dc7d110f5245e156828a8dff005437f487b804e1e643cb89091b32256a409c79b07d11eee1b3830117e91bfe390872713ce246a30ac38f03d208ea2b6c6010c3d0fb6216842516d10fae2cb85150b290cd61178f9f0cd9099610081fb16d505fe2a88573040601dc212832d06621e0418390b50c921f9c153880480f30f5c725407783fa0c14196406d82fe2e7a01cc1bf024d00ce3048d3c80531a54633401988be3a3a00bc5d50f59005603c89bd04ca01dc4d480390032005c00a802900da25743c6896d16f600cc356869b210101b603c89bd0032005c00a83eb10f6420201bc929004d00a61328079137a01dc4d4803900da006400b8015122e0fb401386eb1252270401489cd0c2a26e44a989b113e6245463481070bb21ea44da897d006b32ac7d940298032005c00a891700f226f41f6802704ca1bac03b84790072263c01a8029006e1e446c7888712ce0e4c0c88c4f181a314419a89532086439c8498f5b00de1e0431688b90ada10ba1f6c019002e005448b86ff12da26a41f687ba8dff1d4c13289a9007201b400c8017002a1bfc48a83d706b208a43e9895d07da259c60688131316254a409c035006e204a4c5c079137a21945bb898f0052080c87390431d3a0984404887905d20af415d87c48dff26a437f87bb8fa6273237fc26500f226f401c878d12ce31444f190bc84cb006400b80150dfe257a019c079137a01b40198019002e005401b82648dff26a43dd80390f2225946528017002a0064036908906b6041c4da83171f66242484f896a80ef00e401a80330032005c00a89ad00ee25743c88965194a1bfc4d889b50b4a262c4ca815b133b041c7d9498b80f226f421580390f22259c5ed8c4f1352263c4c58019002e00a400a899d12be42fc4a980e5207215dc2b984ed0bb61dfc8458b9a933b30345ed8079137a00d400c8017002a00dc2ec8f8d1bc60cd40728952933317446e048d39a2e1eb237fc019002e005403b895d136a00e43c88965194a259c60686ff020e234c18b90e491a7005c00a80190c2a254c4d28019002e005418b8909213e38647f2895e8dff3174036407780ee26b44d480390032005c00a86ff12d61e4c71246ff80f226f400b8015003218544a9842b0dfe245c4cc88d3124a2f942b785d921ad234e03c89bd0856006400b80151abe228c7ad802701ce037c3778f329147080c4518781173501de4d48077139a1f4c4694999802e005400c855112e5234e00a8017003226a43e7895f00da18544a98079137a1bfc48b8039004e27cc48a8c692052270446981070dd6080c8518d2f0f521dfc4be867d1956114c7fa48d38e42005c00a80191a5625ca37fc019002e00548464077935200e403c89bd00da00cc00c8017002a00dc3c8896d16f601dc4cc826584f6092484a8229123631ac0134077806a00dc03b833b133901de4d68077007201e44de879112ca32944b68ca310ca))))) (q (q (q (ReplayFast.packedGroup 6 0x274c054898d0f060c1c1828c310f862ee42ca87e70592428a0f5c601217e2594652896718a2026404b80950c8a40ec517863d016e02d40f58c17143e002c1018a2b06520f5c6c441eb8132025c04a903b13a601cc4c681f7044e0ca419681df031a07aa60bc9d514a602dc0598cf504fe09dc5238229182d442e85f896516c6259c6288099012e0254322903b13aa294c51780b7016a02cc18090f103ee080c50f827704520d341a883c9020e0ff40ab8393221543c618080b7016a02cc3dd832d0726035c1fe8da102ad40de4ea8a5303ca28ea322c9d514a619146575015873640da322c095012e02648788a572252172c51f879d21e2295c52586e10c56448c51b91290b8a313c4ea8a531a86191c3229014a25330348788a570f5a38241c98a4b145e02dc05a8097012a02641fe83c921de1f1a891ca2f016e02d489183ab07fa025c04a809907921f1c2fe91278f4228fa891d0f114ae176451589d30152025c04a898d013242fc4b3896f181a244c70489f714964114877c5fd21dd42fe4ea90bea23336cc3d650f193aa294c51783bd0f2e1f445258a4f066e3b9631586db03ee350a681c9670c52313c3234cf78f2e1f4467b8a4a93ab28bc8938d030fa627545278a3b1a561c945258099012e025481d87950d32367600590f093ab448c51780750c7a36a47728a371a0627546ce8a3b016e02d404a8601024e446461b83fca2330fbc1d5835b14563a7c5134d03947618048939123146628bc04b809501321f3c3e98a57149e44644fe85cb21de340a893d127148d275601189d4a24728bc8949123148d44a677289b9146d3b964e980a9224e291c69a8a57223217643d4897d130223a44898a3b0c0230c46958d4d0c423e247ec82c9188a3b92742ce850add449e5179123a24644963e78a56a24728bc4948d24a243049c835511f8b423b8a47ac6010aa2176447a511d89da139c313511b8c5219b288cc6eb149e1a446e851178dc218ac6858649072607dc19b511583de088a889c6ef19d1444605b80b304fe07bc13e510f84fe09f40f78226a21b18045ba888f1d8d442e06b832b01fa288a884c0b9016e1b64370877d0d12290a883c5d50ba62db2882c04f203d398e22f8e62a207274c05488aaa20300840bb50ff8f8e43f60d98594a1f715446e050f98bc61eb2213c5e1084e15ba87bc0b5016601c40af815d019e041287ac72d126943ce08786110b293f1e28c8fc6977332945dc4c7398e63da2878c79f145543be3ce8a3e8a17142c28c875a9f9f1cb45ab4f8b8aa232942c9859513a602a44c68629081a1f0c3e3872d0e5606cc5ab8fb51f9e042c7c54b518d1e2d42876c6db1a8543ae19d80cf135143960e68620a1bf0c4447f50d781de055a869c78916fe192a868c0b9016611142554e6d9cda3a62863c6e10c91379e05b80b50166025c0ab8121144e095c1b58367143e379c51150c18dea1ea240cc5d30f5120364c680a9100a274c40c822d0fcd0cc66288c0d07422034198481993a602a44c6880519d21f9c43583050512206285fc78914a542f62d986c10f853cf679e853e91b7236c29f50b1827618825aac6eb16a942a62ec8e038dba380a84fc5d10f5142562ec8da2a11b38c42ec894d181a368a709c53d08561d6c83086469ac710ac5aa4bb18d1a2ec20f2c1e5020e02d40598e130222358a709ce13144d3f3e4e9898d02260d247e74e138c0207946fccc630f8d3786239867c9bbf106432c4dc38f3628aa613c15f02ba033c09648e38832309c3d441e591c60794523860116c216646d6c45319e734043e148e391c618045b0859493bb17143008d7691c718040f28a4711c6025404b80990ab228fc3448a4f1a7a3782471c8e303ca291c04b8095013218043c487c312ca32942cc8595062e3dfc3bf855d147e28dc4ee8a1f0d2a37e24eec1e50f12384c30087c712ce313c2c08a331486274c054898d0832192c0fd89dd1be1238e0f28a4713a602e4059898d08f2238c521860119e61a6c3498789143e293c4b38965189e32946d685990b2a1f0c229877f0aba156c39584a908ce106445e864b03f61f8a6d6c1e511c633cc3c48967189e041c6e18dad1435370e0838a470c02290c05c80b30222043c0858a271bbe370c2544ddf8cf2375664383609b871a4c5278d3d149610643e189d301522634396872b16ae3ed432386eb0f2e295a679c1e511c618045218a4713a602e405b80b30152263403a84af0962114c2088419089e33cc3c6896712ca313c65285930b321dfc2ae855b020e1f0c3e3872107920b240d98dad14363b1c51383610492287c323864b0db207ec3be87e3149e1cac5ab4dad816a02cc0ae4cf3816e02d40598097012a026466e8a1b02ba057c067812d01fa240c127903b04fa0dc450f48e383ca291c05c80b501661a345d884af096228dc22984190aa233cc47988e317b625bc2b9878d01ae33746e14cf38aa218042c941e5817202cc300878912da25945bd8ca503ca367c5198cf3146e15442c98453095e1a7c62d8a4e9b3f32944e980b9016e02a44c6845f19aa166477f877f0aba156c39087270e5e1cdc3e3866f149e292c0d986fd1e6236b43be41e5948607942e28ddf212a295a679c6631baa1a7c2228a4f1b3e1c9c77f41e58c02290c3c48965194a25b45bd896717b6313c0f28a1b213e) (q (ReplayFast.packedGroup 6 0x3a6452584cf147e172c2ac85fb0b65339e5118a47118e002c52180b70166197413e81f7045219bc3c087ab17620cb41c98a2b19ca28ba5c4c5c519bd288e4638b891456288c5298e73144e347c74f4c99843a09fa5d8c3990f55288e463800b14861a3c05b80b3012e025404c8a2304fe09f410e824919ce40ea511c8c70016290c44390ad07262f4c5114b899762231c0058a430d1e02dc05a80b3012e025404c8dd114762e2452981e50b56354c513812d04fe055c0fb821d01ae40ec1b38c989713002c52180991b5238542c3843f120611cc5c44e158016290c0388e150b4215f46de81009c2b002c6028a429ba3008c5d8800b1486026451d84730c02337466f8a531af23c326a7c5a10f29337604b80950132172c8934bb1918e002c521868f0152025c04a898d013237245d8844521a2294c2cf865d1b7a114c51d8a1b03ee40ec66e87e112ce25946068331194a18043d48d2b1862221c2cc8ec70bba0b240d98e2c918f231c52989d3016e02d4054898d1ba228ac6a7879d14961e244b38c0d0f561ea44fb8e9307260e6c2ee8a2f16da0ff41e487c518761cd45ab4d4f812e025404c8d4e9ba3025c04a80990f42353e51f85cb19bd274632b833e918f287c4638a4713a2114c6a74d518b1e356a6a7c00b14861a2c33e87211a4127466a88a1f118e291c0058a430d1628ec6e48a331ba2286c0278097012a026429e848b1be6253c3ad87211e1a19fc2398023004a049c62e8252918f28ec0058a431b9228cc6e88a1b009e117c6a78a4f0a7a231c29e894f13a137466a885a10016290c3ca868b1b87291c6c4c7271a41346e2a88e049a1b041c18b4cf783e2088a67ac59f0b05300607e858693ab2f6c6278e8492e3167c07e892e920b313c628905a901b00840f789a88c8b0c041a84481885617645aa441b821a050a0f0c62f03c219220f5c62b21d9002e85f896d10ca259c6288099012e0254322903b13aa294c51780a9131a07ac50d83730836287c101800b0efe1e0c84990d306520cb46b982a709d61014070806f101233dc45c887914ae10bc375804f1eaa3b02005c481148e026404b80950c8a40ec20d8a1f0406275452981eb14360dcc85f8967181a313c4e980a9131a002c52b8e9d2086439c6388805101a1e0418390930fce1bac80b8a4f1c2a28ca406c98d015227545298099012e0254322903b03d6286c1b990bf12ce30340058a5720863a74627841b143e439c4028c71040631444e9832d11fe036c482400b8132025c04a86452076106c0058dc28903026404b80950c8a40ec20d800b1456120430ac79b14ad120624090bf12ce313c04c8097012a191481d841b143e35ec1018bc109d618a40f58a1b12de244c4b68b7b181a274c054898d1d3a410c4948c7111fe33a403783070fbe237c20090170cd61cdc79d853f039a181c3124481a17e259c6278099012e0254322903b0836287c6bd820313aa294c5e084eb12da21945bd81eb14360dcc3148335001631444b88a2f0f061014194832d054e038406d880d19ee1b8452b441ba17e25b45bd8967181a026404b80950c8a40ec51789d3015226342408e931802185467a8a5708363f944004cf599ea1f0c3938d0c99eb025c04a809919d717f484b461593aa294c85f8965090230040f58a1b12ce314404c8097012a191481d837319d63a4c181825916c6226c4e980a9148e33d451383cb1d3e2d741a78ed30bfa3a5c5ab88111076216c061861499eb275452990bf090230047498099012e0254322903b060607ac50d837312ce3144627863d13a602dc05980a900e626341e08cf50d361a540fb82271466293c196901703be306c06d8b58980302dc059860519023a7c3e18a47144e1cac1e08695149d120604c8097012a191481d89d514a607ac50d8373145e02dc05a8a2b0f36295c2408605187632043e183c9148e1cac52786951ba23624443448193aa294c04c8097012a191481d81eb14360dcc85f8967181a1e6c52b90431d3a09644b78913189625945b1896d16f6314451789d30152263468d8f8b0dea01bc4048b6d11be21747418a2707ae202c7258393148e30047f28b57039a181c31287c70a7e407c240847f21a619bc0fe82389fcb1ce43e282c522353a0e1b989d301523a0a7c5ce9d06e6274c054898d110e1ea41c985dd10162db45138e83860214e48534d1b93aa3a0a68cc205053e0ca2405c0b7016a0f5c1fe41eb83d628ec51b90bf12ca329404c8097012a191481d86010aa23dfc61887c31772202c1a481b305920c0c881480b8aa2180485f8965194a259c5ed8099012e0254322903b13a602a461887c311fe18a43158f8b1fc907ae85f8965194a25b45bd8099012e0254322903b13aa294c31e80b7016601cc81b859f147628cc30082c3182e07ac1b38371144e287c4058d1903be18bc1138cf504ee291c1148d1a901732942ae900d1fda33544058a47020e2fea68cc9d514a6026404b80950c8a40ec0f58371206e28ec30090bf12ca32942cf8a33058604bc4b68ca3145e274c4c687df0fc61ff402890232146295c61889d3016e02d405483c9209234641fe50a3a17e259c6068c430132025c04a8645207602a44c690431af907ae04c8097012a191481d90bf12ca40dc51d8601194a167c51982c3182e1594097910b03d6289a60bc601194a) (ReplayFast.packedGroup 6 0x286c4e98d5b04aa34da51fc00b148602a45198dc9146e28ec2a889911436356c5138df91efd07960058a43015228cc51781e51b921f3c3518a3714ae28ec4ee855111ca329468f8593147e292e2298d2d0cf928fe0058a43015228cc0f28a2f14761f3c52b86a313ba23946528dc9146e347c7bf810700e21b6432d82170cb2154426780b90166025c04c906904aa12bc2d18a1b1ab634da0f2ca5303ca1e444b68b7b0016290c0548a330d1a1a7c3538a1f14a6025404b8099148e293c3938dc7147e292c611866d208e289a525cdf5148d079652980a91466002c5218a3b133a111421c8a3703ca1544481878d042e248c63d499d947618040058a430cb233ac60b8a4f1a7a292a0f2ca53146e28ec05a80b303ca1e342d4896501de32944ce81569b3b0f2c7694d538726348606b833893bb01c436c80a91466002c521865913ba111451b4c7b8016290c32e8fbd067527760058a4300e2176436c8ddf1aa9274e0108217135102a60548a2e8657035c2bb40a980e601d4054832b19d6305c3e7871c865702a43e980a9149e0cac5259125131b1b74038432b8132025c1958a47149e1c9c04a879d1b8e28fa4a5c9131a690cae03a84790656002c52180a9012e01cc04c868b0cb6252c010879f1a420a2c3ce872109a21b5a4a5c00b14861a2c4ee89028657002c521894b087e28dc0548419012e025404c87d30f9e293c52b853d00e2176436e8a4b0f3a28fc2a98f1f1a6902a61958a4f0fa20cac5278a5313a602a404b8095131a026452b80710f12259c6068c7b14961b9c3748d530f8a1f0c30285fd147e1e845158d5993ee3c126a9c0710e421cbc8848a4698f7294c0058a430656293c63d8a470f1225bc4898967181a01c44e980a9012e02544c680991aa61f0c39c879d147e172c3d68621054e06b47124d53812e025404c90ee9a6b17f42e5861e86570cac5294d2597b63552691c0db0659252e4a5800b1486196436c8ceb182e293c5258d231aa6294a691c07300ea002c521894b0cb233ac69149dd813200940f784730d05252e0058a4314762774529869d0d4a1a2c5278a1f1296291a691cc171a6a1c724a5c45f0a7a274c054898d0c021c9c77f890b1296230c42586250ec61d6c245848305c60b94275804f16da400c0d587c893bb28ec23c800b1486025c04a80990f0e34943478689149e348c52581e50b4a16ac4ee8c011b3a40ea6a9ce7f1a95305e0058a430db21c1460b4d25948e28ec0058a430f1225b44b28b7b0c02367a67fc3c9189133ae0058a430db21c2c60b4cdd935243ac010906a865732b41954c1780e2295a195c32b0a7a025c04a8099182e295c36e86f10de6292c3ce8a3f0bfa42cc48789d3015226346f786250f862db40d68fce982f1e5c04b80950132292c6758d3c975b008c0bb432b929e14f4038875b14ae1e5c3928a4a80e301c451b85d91c2e28bc6928bad065628ca5d6ca3b00e228dc2ec800b148600f450d87a90c022e7e4be8bad13010cae0388a371476176429e832b121e15b2195c53d0656133c50f8a3b00e228dc2a885d913a602a44c688e9195615c421380d706720e4c3d9897f130237144898cb10eb635bc31382e5057a3f1c301818716dd0cae1958a2f00e228dc2ec87a91302244c4be88e9173e026404b8095207601c451b85d9182e289c1b28a1b21ee168c5198a3b1aaa180479b88f4982f25f46558c17103a28ac51d8c99933a31a260bc7d3149e39cc6e14b9f8132025c04a903b14a636cc5178071146e17646cb87b314560e4c6724a238016290c05b80b30d1e0f02195c32b00e228dc3d8c5d91c010cae0388a370bb237ec1958a2b0132025c04a903b195601c451b85d9147635542a8800b13a626343d08ed50f5223d436589771302305c42789131ca215b2195ca2314a6026404b8095207601c451b85d907321ec44be88e910fe0cac2a88a3a86570c0c1cc832b01be2e7c0fb8f7b0bb2002c52189d3015226342b784190cba1a8c3528a33143e109c20e8fee944701c451b89ef8bb23612463c39913dd12ce0728365065501c60058a430966294c6e48a33118e026404b8095099e40ec3528da91446291c0388a3b08be161c21f86012222240c66e81070b32326447940718966294c46380710016290c080c6a51a9d01c646384b314a6133c0388101019e33760108097118e12cc529800b14861a9451180b7016609f412b8c5d1475326660687a91762337451544cf8016290c35280b701663262259c097012a0264267903b0966286c3f08967181a205c51f8bb11be1339e3028c808967002c52184b3118e339c1098903144603c46f381f70132025c04a84cf207602d4059815702421e34513896712ca31445b190f1145d339e04c8097012a133c81d84b31446291c463800b148602dc0598ce701e2240c13f82770d421a9c1208a4f1466289c29e83670e4e4192673ca23148e231c0058a43016e02d4059815f04fe167c3508a3b14661e24527845f12ce25b429e8c0d194635642414b8981fa0cea267c00b1486231c10e878912ce303467f44b38016290c21f8787118e2e242c085870966087407e865d0d4e16aa259c00b148610fc5c4858701ae160451d80231446291c4638097012a01c404c903b0202167c519847508be3bec3c484b312ce25b46068c5111fa2dec67386a1149e))) (q (q (ReplayFast.packedGroup 6 0x3f8e1e78cd11fc620047bc502d9836259c6068cd10f8e30ec306880116ae441c7bc50298c62430a812c24f04821ae21d6c3af075a0202808c68d0131333e3e28c3b199d157e2e38b268017002c2af4ff580163fd2801c00b20713fc60059024802b002c00a4b6980162da2507c00b141d1c4e005871293cf002c4f349cd801627324e2c00b138926f600589bc803b002c00e401b8016006a00fc00b003d26b600589ac8e33002c38c470380161c0a1dfc00b077d2e5e0058b96934b002c4d240598016016202dc00b00b52e0e0058b828103002c0404fef854e43227e7c55121852d9e1188b669f7b08145cc82a706513eae349874308de1a027c5c00b00e6006c00f801d00961a027bdc00b0bd6179c0404f5d833641c2769c0fd1da53d5631590c6977b002c00f8bbc9e77149c2958d3e9e73002c4d6871c9e63002c10e90630cba13fc7fa4f1f973a2d8c683878106a13bbe00590289da7002c838833b002a0ac4753c1a3078d3a9615a82b3067d35ae3c4896f1226259c60686010aa217646958e9d0c4235ac7c487c7035a0b244c64e8580161a5c25584a70b460162741c00b003e3d72523c00b06ba1a0c523867e9ce71b746d18e590eb514c622e85310915398616d82529ca3008c010844f00fe089a716c00b003a006c00f89149c2f243c3008d2b0bb23a547e287390c3e37bc3d687a916ae42dc1538b6c9c2b002c2228ff10cb21974501850105660202268c523082a1342703c023024d315e0df8c569c0b1a2433f4dfd8d1a19fa6fdc72f154928fe3568a3e9beb0db45494df1846208d41034de78c56430a28dc51b207937465aa8dcf8efe38126e4c11f0135370e40e8a949b5724a45534da9988a18826d0c24304f5367e128867e9b13117c63ec72f18f9358e45887c70f8616cc1648513199d34e612883589a6f18ac7524d33952a0c245494d1f8bf6187a675c55119cb41dc3d44cb9959e080c53d4c9980f617da63dcad50dd62b3a62bc0d302ed308e005801b141d305e3148646971f2a9c5c78aa2982713e42fb4b958a3613bc2a54b7d848a0d6252bc00b003a007c00d895e94a711dc527c4ad095e13dc2274a4783862e0a521c05704fd28fe02b827c94770b6c039c00b00e528de72d87a894670c245ca40138aa2004a517c313144528ae1b98b7c8e9b1af4753474b8dca34e22f9c74b014a1d322f8c5f100fa17ca513c3a11c59288e12c881c943f18a46b14265805e09921f6c02f07d9286e021906c93bb0c4c40e49c180823cc24cec371212526360568daa92c726fc79c491b8c5641ea48bc70d2021240e2048eee901718c469945618c561582334c7451cc11856021902c899f100c82b408b8536022a0f2c2d31f5502de0f88916816b12b428e84b08167002c00e801b003e246a054c00b003a006c00f8962813332e404b403981a600e204bc00b0036007c00e89b0812b2a3c1248b3880eb002c62b4073803a2702038cb0f1f662c72005ca2f00e2294c8928a2f00e2294c04c8097012a01cc81d80750166286c1b28a270016290c0548a331476372451b86a30bb2277447288e9194a25f46cb8c99145502ce0058a43015228cc038803d14a501d603a8a2f00e2294c03987d3149e1f3c40e8a5703ca28aa03ac07114a628bc51d80750fa6288c5278c8b148d01d60058a43015228cc0388a531b9228dc5178a3b0aa202dc35180b304fe07dc04c8097012a01cc81d8a2706021f3c01e8a57143617645ef4071815228cc0058a43099e287c3538071146e01d433440718016290c0548a33099e287c3538a2f0132025c04a8073207602dc059807114ae1f4452780b506ce09f451382491b8502d651784cf143e01c452b8099012e025405a85c7212d02d60388a570fa2293c04c8097012a02d45138a23148e1c9c6e39096816b002c52180a914661a9c05b80b30f1a259c4b28b63016a07dc13f40b598a2026404b809500e640ec18080a9146602dc05a898d065a0ca450d80d7072620c46d083fc80e3002c52180a914661a9c04c8097012a01cc81d80b7016a02cc03885d90db21e244b3896517b630346288b630c2a202c51383011206286c13f827d03ee08a419680d7182620c2481c099012e0254039903b0016290c0728d730aee07dc20c86609017026404b809500e640ec6cb8a2b1b26202a30ac5d90132025c04a807320761e244b38c0d1b2e28ac6c98ce4899f133c30a890314ad26366288bdb0132025c04a80732076381c6b9490380e21b643348a370bb2026404b809500e640ec1b8800b1486196c32c81f7083201b4515890312ce2f6c2b78553224d240e04c8097012a01cc794903a8cd302a4519800b18de290a30ac2590f3628ac03987870cd1133e03982590f0e02a4519800b14861a7c5278669145618540f2c98d1b9d02e6222858680e728bc0058a430172085c0f28072817302e40548a330016290c4818439133a07960058a43015228cc3468a470d3e362452740b98172294c0f284cf143e0dd450d836b144e02d4059812121ad01d651d8ceb182e37f2039c00b148601cc03a83370cb60ef46758c170e39133e0548a330016290c05b80b3043a1a9c13f40b98016290c0548a330d4628ec51787cf14ae27744728ca50c02002c52180a91466372451b8a3b0aa2133c35180b90166025c51f85931efe114c08384af0b46) (ReplayFast.packedGroup 6 0x2d2457545c18d62471c8c98ccd029246440e085c12392128425189eb0a5a17040e083e921de17cc33b835d01a6064c8e649eb803e006c4f5844ea1df0fa434986ad0f7a43bc3b5852ca32333348c851b38d2646ca8c7c0d1231d473e1848551217542a65868b471636154485451cd81a6049c8c7815e8d630b6416e919307921e6434386b10f8e46048ddd15f090a24a48b74cfb96662d0467d8b44a373281c3d546b18d621e640a486a90d5611443e9807f078e088c19b86b3903a2b12358d19305b20b7434382cf083246ec35886b3094646e40fb8276a39724a45a151bba3260b6416e868701420f248dd8c49199a170c8d991c9889a114401189eaa38f127c27b8450a37746ec1f1919305b20b7434391c588320f248c183ef1c420cdc8c091c383ee434a8ddc3dd0f321f621e3c07d00fe0f1a8c9c493082211320a4c7a10291083e10a82b68293052479d801d05aa01d4107865503e939b657f8b4116762c747368b449e77071c0e091bb0b85083e3ce80a1041e05240108e1d2326128467f8f3aa3830f743ed4f3b9e76170a8c9c1491c3a028401280212326112a8dfca07237e2cca107c7a1041d46fe5a086db168946f662190578f122baa107c14920ae195410791bb8f3a38728bac7c70f8a1214393916ea0af052482b8493004a10642278ccd099a01f4107802102ee170c3ce9174a3730f248bf51758bf2007416e83c91d7a46e43548fbf22e946e600e8ebd03ee45fa8dbcb2d1cf62caa82bc025089a112432a84f1041f083c266c1c70382170a107c01d00ea0b540fa41498f4213340a484a10946124c22284410f3a028c05283e907ce0f241074f3ba31e160a107c0a5014600842c1918f1e76160c8d78799041e415c35491b5a36243de40e8acf15a224a456a5057a3661aca107c02104820d7487b820f20ae049a8d9c6ad235146be8d280ff042a020279dcd3f1e7614942e1518f832a05da0a4c0a30f4202941f384cd231e195422391a502910a3e34e91ae82931e7405180a507d20a3c1f391ad029246be3529025903a2b2c5688c8b15a9053e5518a9d19162a9a0a4d025235e0d7402d8149029e160a8d8c81d15b146be35c902521ef07d487b8276a35b0f248d5c6a123532074568847d15a50a3e05280a300421e7412781f51e760a3c03d81770b86469e29185251a7d463e05187a1004a00841e4844b00fa13c40bb918ea32b2ccc8ca8b44a3370c0c647519599fa2d02266c7a1014a028c01283c90832465432a919b0982133422486a70d3e469c1f351a18c6219b2867c55116362ad48678a9ca33f2c2c2a88b18a33746543d080a501460fa48cf919b0d3a33fc8d0519d961239ec583519b8f42465405180a507d20f9c32a83c90832466c3ce919d0d4e110c8d3d1a50f3245468a8881d234546968348336a3472b2c2a88ac8a33b0094224902523394686051802500421e742e185f302ee01f42248493093e14b28cfc655014a00943ce868d049e11248cec1f500fe0a3a8cdc7a1232a009434f8449014600848c951998f122cfa8cbc5d9160946563d080a3199a0084012844f232701f40bb91918792463e62485c2a31b2cb45898b2b15ea117c405518b8c961d3455282031515462676b878aa30f1b844ce5185968211f459d5183967e11f459c5181a2fa1f128bfce210f8a45f48699007a00e2cfa8becb2d0e5e2caa8bdc789167145e659f8e7b167145b68b68b44a2ef3efc63eca07166e2cf45978b1922ca31f28bacb37167a1cbc3e45173a2de24a48b8c601162545be3008b14a2db2c746458b3aa2d72c646eccb37167a45943978dd8a2d32cdc8b3ce7b1679459659b845f15f538867108b2d0c622caa8b1c3d70fb545865a08e7b167542a68548b42a2a345448afcb45163a45766988b40a2a330c48a850a9967e42a4586515b8c5626728accb7712da1e244d08b3ea2af18ac8695155968a34f45a0515396262c6467e8b16a2a32c0458c90a9162d453e2ec8db4a29b13dc224514b8dea0a9c5b74037806e24628a4c1bf01a604b28a3c6db0c564152862d0c52235451610e833e836b073431081b502851cc611787310cd9450e3758d42a2830be434a827c9aa323cc4448d50a27f1cfc3a08c22a27b10d425584ef082d1de604090690ef136861088da0a2771a8479851398622213a89bc219067d061e0c3898ca26b1a3c33f513392fa3442898cccd095544be3468e14942f29d450b8b4491430e645d888a1071544b62e38cd8a2570e6473b5129848a0d7a893c5c50b0144961768276a247048c1af51118d1e1a0a885c3df06c144260278ea0a20f092434a9103948e392a87bc2f3051d43c61ef807507ba43be611835ca1db1d243a38c22a1d71d0c3a28c22a1c3215440250d7803e006c00e8972a1a312fc29684f7082d0bfe13e827b055e0bfa4d4c9a9020601ec1114c4d981a205a0a0c375009e1e446268140a18f0dd40278baaa17f19fc1288098a14f0abc17e50a38a3a11ca84bc33b0672275c8139068a127087c7fa865ea0f70b3417e45338e6a14ca78ac72f1e2941b62a890e10f111de607c83388b7317442dc476f8ef21dbc15b506987760ee4040505b8aa6171c6b4505781f6020281ec6af0b3a1e5281cca6106da2aba81bc2130cb940b610883369e1f19fc78786829fc7259c6068c1b205a3f8c804c72b2011)) (q (ReplayFast.packedGroup 6 0xf8c8d2907485ef13f417b81a10bed0bde2f987d707ba0f7c17b43e7a3e21e244b387c5181a2e3c6cb91ec85ef16fc19d852d1c5a277481d42258f3a089216ac399152d089602685bd009a128c2f4857f09fa17141e4841905ee089435486af0d2e3f4c3bd87da844b0bdc16a804d09fa128c2f48f7b0afe17141e48419089600941f387db0ed60a4c34c89d707e20fbc11243e78d561a443de87d307ce0f8c0e1835c9fa720745698acf15b21b848e242f785aa013427e8fd3094615fc1e482f7086e45648ba91df0d3620743bd83e707c6028c0e181c10e9e34fc06a89b0a2b3128c17b804d09fa17a42bf86ad0fb235168ad877ba0d20ce217bc04d09fa3f4c25184190bd20b547bd857f0b8a0f2444f844b004a1f1c14982f70a9e1dec61f8695230645fc8b7878903ee259c15b8c0d072611f43d68b40987f275c8ad42f785260f243e387d905ee12148ac860122a50bde1e482f7187e460429680970d2a1a1c1ef82528edf1b846a242d5809a13f47e984a30bd615e42f48f7b0afe17141e4841901420b7416c82d5059e1dbc0118025086e1a1c8c091c10fa61daa8e0c3e303b61f6c355805d02be44828c0c3c90fb245fc0fb91ee8edf013425184fd1fa63dec2f485c50832112c3b786a90d5e1a5c8e083e3059e0b541e483ef056e460410a89db0139460687b91848edf0b5416c82dd23f60f8c8e583c9238e1a4c8c1918107de470c3b751fb87ba1f628fcc0a507d1472e3438e20a38f46cc65791bf239546ce5988b4716aa2d0a251c7990945464e58290fb16612f964928b7717ca25b43c48b0d1aaa2c6a251c3c91892128a3b5d15f237e4712251c419009a13f46669193238e330c22884a1094617148d9876b0d521a5c8fc915e8ed717148e7802507921dac8df91c50d361f14390852d0d0e007c12983df0fad1dae34986ad0ed614b400f81bd038638841e49183238a47ec1ef91811d8605743708ec515a62c2458b83091f9d47ee1e487c515ce1b848be51b3809a13f422891930832171416e82d90d0e38848d986a90d5e47e467d891d173a2bb41ee9150a3f346fc1e491c59c4247128d9c04d083217148d991cf961e2c7487d8b46a367013416e919305b21a1c71084190b8a0f248d991bf238b1ea44be8dff0c8e46028d9c04d09fa0b748c982d90d0e11441e48149238a46ca8e5cc4f181a1ea467d404d8f3a01328d6ceef067931565988b4723962ce2450cab906da29aa026c7a10f32315402686551142111c8e791aca3ef1a2c14751cf8d160054147512b95ae2cfc5a38b4322562aa28d6c04d18aa22848d68655088e00541e491f7230647c43c4896718861f146068b8f239e2cd43938b3ca3ef1954223801507921a3c8fac81d15a6268456a51ad879231248d64015802a0cda8f7c3ef056d46b602686892359473e23e8ad106060e6444e8bb0a3571b0c1c4515196822b0c59d8ded152142ee3d685d9161239dc5855075a17641d454e50bb9c46277456991a3155a2b4453d90bb15a941d65538a9515262a9454d8a77239e2a8a736c5511e29301e568907514f5228662a804d0caa22843458c07051d33fe2a7852c91430f246248c5519fe013432a83c923d622848d591f50b8605848a886a7230647bc7365151879210648a851f5879210648f986a722a146ae8d588a18d121a3434791f30b8605848d888a10f8a1e244b3889b1f72466c569872515a947ce2788413089147c659d8bd7168947be8f7878911432b5c59f8b4315520c0c36e88a0a3df259c3e2889b171e466c8f6cad10e4e2b528d6c04d0caa33fc62a91ad23d74694278833b231e170a8f4cad723cf27745544979956a25e454151e5a0d20cf28f1cb4518b62cea8f0c0f301a9315667f8c54a3b73eb44c951d195a61b7456a4f3ba3462b2c6ad8a5e99ff028c70e84cc98ab0f241f380a505ba0b648ec868702912ede8d88bb713ba2b245698ac715a2423456a4bb7954e2a8c54c8aa5211a2a6a2e0cbb713450526573847d15c901363d087990b823cec0a491d123b6013467f8c54a0af32e454a4c55879245d41ee8f3b0792315434b889f0b86477482b80730cf219dc29684f70a9d31568ef91e10b86477425086bb04922fec61180d3013e104462a51e19c3a104c44f809f0d36276c40e51df95a62b2c6988ad4a3bb47742e14dfb9bf62a8a6c4cb31167e2d1c57e8b1b16721b846c451dda31e160a026c3e9009a3cec1f480a50c2d476e8e885c102920f2462487d31e760f2420c91db230647742c184a10f1245fc44f896703ee170c44d81610f8a1f1c19d916f0e5e2b4c5a0919b154947768c785c31c3a104c44f809f01ee46ca8edcf3b08321a4c34a889f0b86463c4eb881d15a62b3c56b8a951972455a8ecc4932321475e56a88c7154d475657391d38e5e2b928e8cf3b07ce33fc0264f3b81463cea026c5c1014a028470e85c3009a38742e1918f0b061e4c3ea5191882211ca82bc5a106ba034c0934ba592da415a026c5c10142463c2c182cf05b2464425083c908321e4c1f7833922b61a548c1878912da328c3e387c522fe07dc13b804d22de1cbc57c8ba5162d456e40e8ad3159e2b6456b8a7b152a1b848ad51918b8202848c791910b0547365a0872f167546463c987d8a1df127c27b85488b831e842e04225844a0ada134c69904d127ae00d80268d63) (ReplayFast.packedGroup 6 0x1e2422f86010e5e48726ddcae723a647d2224c5bd0faa1a2434f879d002a10648f9844900fa39b42fc8fc122de170c3c48c5712ce25b45ed8b7b1b764912736d24722f61e2459f8afd161a39b458d524792ce2f6c3e192450e5e2cec58a8325160d49165a08b17064a2c22921c5f900c936ee39786311b7619b2920cad117622a8a91fce77157d48f636e875ca47717e4755523995aa2774553523795a6277455252358bf2170a4aac0d3008d232e4658954a41b45bc9065233979a301a918c81d15a62b44917ca0f159548b656c85d9159148a60e29228a457180455a5229837e170a907d20f0f85489e1cc8b5d15252d9e184836b16cd4896023804906bd488e3008aca9f0f3e1c5745221871206c40b5521f8ec60a843ad4287871a0e2c160828685ab0b545624bb5976a266a90eceff12c9486e22f8d06a4332c1c5808cd515dd16f63cc85bc840f4384103521786122b0275ec30911fd26c604b8ebd13613cee79d8aaca42b033c0234eab8f8e3aac1e58ad31a7a2b52909c36706e62972908cacf16ba2ae2907d20d0e4e2afc74f8ad4a41b2b4474f8aba806f006c52b80b3003a00da3a8c0a10ea1482e0ba809aa4131bac5d84cfba37e33ea2dec5bd0fa9481e10c8336a40b2ae44948abea4073efc8b44cfba152471c3c48967189e33ec3239196a403149470e51df903a477a2dec79d0b79083e07f80f720d20204107809a9783207456b8acf14f6415c54a8ad106e22f028ffc39907192d9e1e58b66a3eb34ac56f4bc18f162dfc5e051d9a31e0cf28cccb1d1676335457f4d339c4634ca507c6011cf5092e125835a936b0f2c55945bd8f3216f24bcc967189e34da2dec9790bf2005420c89b509421a4c35691ff0b7a17e420c8a0f22b6422c1ad8359024201248ce8ccb01ae45e43c48cb312ce15446278b13163a1d3458b4a0f8b7a17e420c8a0f0882160c8ad91f522672bac3c48967189e1f0c5738ae30e5e1d3459d4a0f8bf210648ad8a0f16622cfc5a38b0d233244ca507ce210f8645f486981f719b9092e507824b008d26d620c844b09b226d434a91d8a3ff460c3c491ef92ce313c8fe8d370f8d47662fc917f9b1238843c4896712da310c6278ca31fd61f1c3e1917d21a6191c01782a5239a1d345048ad3162e2cd47e28def1e0926d620c85f90d6e26d4722cebb0f12259c3e38c4f1a6e351656c83cb158534de8fc83cb1a6d26d622689b50afa456c19d835903de275a4dac5bd0b06456c84580f7141639144da488b82be276c445815a92f31f644bc84fd198615fc8bf8d449c2f456c61f821523c925e63ec80150832385c8f791d909421a4c3568e212306456c8458ec50f12259c4b68965189e2dec5b18c0722a247e418483cb1d3e3c4447f858d12f147668f78e170832227c22585c300fa315c8ec869523061e244b3896d189e2dec8fe91f9231a1d345698987162d47f656c8b3b16822b0c8fdc72f16b947468fc8c91072647447248acea3a347e488b91d0a3b3227c02e91d90afa456c2d589db0326055a69bcd37159d47e68fc8ab8a3b31adc44f841923ba028c8ec915b211628ce5198ad71636261c5604a338f123b144b38965189e2d8c8fe91fb15b228cc56151fd959e28cc55c51fba3f228cc69bcd3715a547e655e8ec31d4547be70b91ef09421ab4220858322b647d61ad91af01ee011a70bc419089e1134666807d0d261ab42e18c5706b6460c3c4896712da310c6278bdb181a2dec8a88e17005e26ec8ab89c29c2f47d43a68a4114022ae45958b051c2e2c4a8faca4914122af458b8b091c2e2cd28f8c74d15d947be44f844b0b8601f462b835aa3db38843238ec323861d343d391d19c922b4a8c1cad715820f2c8c151cb84062aaa8cccdff18861d348cc51c596622c14589919721f5470e5718e0915cd00563d08014a383470439387251669470659b872f167946ce34e86a90895464e57386dd15d1454e5f29153160a2c2c67e8b08a2a72f948a9919321f62cfc67e8b42a3532cc459f862b236546168df8be522a6191c8c9518195720d9c550517f8d421ab422551598c022c5a6c6cb3f15fa2ce45a18b1b168e368c6c68e98a0eb43ec56f4fd3957a1b7455f40158f3a00523ebcd2b15951dae56b8d97155101361b58b66802b01342de8014893f2bc458b8b15211a2c621f3ce5923a21ea2112cb0f0aa22c7200ac2250caa013420c8015087210fc3cc83e70ed61a2c3528bb70b8a0f2419b833b0726035c24f87ad2309127e4be88e90aee127c584476b8f32195427e85c5079210645c7876b230636cc1f187d71cb3365c716caa71b462a923b5c5c508321a3c3b54b8f85ee17da1f3c015009a1e64112843f0caa13f41e486a10d120f9a3ebcb0f21f62c7224fc47d160d0f9e2fb91a905ef06840d1833c802b089402684fd0b8a0bdc2f487d707ce111432a80150d4a1a2c40e8ad315b22b4456a8ac7093e368a00ac0150fb50f9e2f4857f088a19542e283c9171e0f9a3dec0a323f10f9e19d83e70f792e3e347857f0caa0f2419d91f48faf013417b857f044a19541e486a10d120cec8d447bd967e2d1c57e8b39168644ac24fce591c61124e565811114bd0efe834914485ef089432a804d09fa171420c8cc50502124c24f868d0d4e1a7c17b87dd077e0cdc3b5d1e9094720741f1cac92346370217bc4fd05ee)))) (q (q (ReplayFast.packedGroup 6 0x17e467c8d29174a1a649014ba59a6600945d28d370d2e384e12a83589a6f10648af91bf08a2477c03f8223066e0e4c3d5897d1bfe23a49228d3d1d462cba699c0250d4a1a2c12a8359174934a62088413004a008c20c843f086e2f0467c86b504d20d6c3c98ead2116477a67cc52b0e9d323e2ec8ab2987f2d0457f8b0f1c262cca5e0c69918f92e96208802504d2480a519c1770f3a1f4c348924282ef05dc44fc7990fa905de8fc889f0f321e743d08015083205dc34f8435086e1a4c3568bc1174a25e20bbc4130f3200943ce87a10b86008c0c98411083234a461f869500ba05dc051922921de456c4bc835b1466425c67c815c82ef05dc03d82231892456a61fc4190f32170c0b081930d6e3914914835b1b1242a43c491ef187e259c8b78c4f181a226c69b91d108fa34cc5698c8f1549391620c898b19222bac3c48967189e2b8c8f88ae69a53104c3cc80250f3a1e842e180230caa10fc34486a109463124050922904aa0d849258fc89893262c8ec44a38832207456b922d094530fe57590a906b61e244b3896d189e303444d8b7b23da463244fc7990faa1e743d085f923f210648e9889f0d2644cc20c879d23a61a4c3568bc1086e10d45d2ce2117ca07dc8d2489fa3f21e843ce91d3002a227c3ec497995c62bb45d28ae6913f10643ce85f9004a3124228807f1c8a1a54111915b0f8e227c75d8d4512f21e2244fc89f004a30fc1ad833701ae041c1c98e6d0f122d1c59f8b0d16361b846944e6d92ce25946278bdb181a3294922911700e139163ce85f91cd931263ce8023083210ec62486950bf2456c83490711c8a282c1ad4c498f3a10642fc8c491b1245fc854878924a6259c60687ad09da1eaa8e9c5f90caa10f434486a100ca46948e94ba58dc22e945bb8ea2a4df1b6c709c62b0e4a384a936ca9b04062a02935c7d115cd49a659f8d3d1685499e39d89411af949961b58a7ca4c72a9c58c8b0b24622afc5b88a70a4c32c4c92fcc8b165d496659a9259162d49763e980a8a4b72a243978a8aa4a738843c4896712da25bc6278ca316f6244c7f5918d0f86191c869874d05921bdc3d3802f14122c5c9298af89c932cfc5a38e49166149666458b3ca397472c5484cfb99f6227a91dc725168948c68c98b0aa45f22d436751f98f42083a8f5c3ab20e14716571917b8dc22b9a854cb4716762c745a0917b15fd3ede2ec8b0899f742a467d87890c56259c5ed92449c931d345a98d0a97cb227c32590d317ca2c342ec8b46913f4714599444d9fca2dba17ec0d71965083e3cc82810892005420c844d041e1a5c3488699113e112c03f84fd1c921e4c2c1879d0fb647ac7db80f1237e207475582fd15b13ede7db923aa3d70d6c1ac824f2429392634b889f089613f403f86910d3210643c98e489a97352c5964e498b061e748df80f721161f6c756835b1c9245ce56c8b4515863d5c5a04e499d560bf62fc84850b8647740c9816101420bf41fe83930f5625f44bb8dff113247e469b87c51c921c945694eada452049a107c4490502005410786ab1d5a45ca8d9c79d246145de9178ad2a2e71f4c3594a13814a284a756d1b30d561f4c756510d86124432756c07f078e1e7419b911506b2330e8fa8ae71d5e1cbc8b7420f85021064107879d18fb45b463e917322ed083e14084490d5e46d43ed844d08821124357828120d2276c107857f1ef60cfc10a84a1813a027c04d8036841f1f6c226844120d2128400a8583211603fc0408337055a0abc1fe820f03b127964948ace889b0a04224844d0d521abc34b91b508920a0422686970d5e1aa42278cc3002a106426c807f0fb647ac3ce91bf23fa470492c91b90f5248b40c8839b16ba3ab43e2899f144a27943028f04a4b325f46ff892d23f22d7460351eb999a0d6c1ac9229222a47ac2fc92578f3a480a92ad11524b10a063cc8280a3ef2b6459d8b451e922b0a662d1c11c8d0a0622491f70502111c32a91a5198944361b4910c998b112434e87da8503112432a82810f3a331435186a50d161a745db519d9cf62b92662c07d0d4647cc66286a50d161a7432a9259066e0cec8ce879300ba495c08180d1247748ec2e1519d99ba38ac8f592550bf245b48ce8551093d49661e38336a4af0fe4613922902b9495671591eb0bf23efc8b552518b7a2c1a8f2c25d1639464e2ec8b448b7b176459d44498f32112427e85bd0caa4944346868f198a15fc92a85bd24a21a24224868d198a15fc34784fd0b8a19548c991e5103a2b1c56a92231aed464e34485c515da1e244b38c0d0f3a464a928c44909fa16f432a84190faa1a7c3508cc50afe494492acad7103a479457552518b8a3dec14a878912ce25b44b78c0d1946244c7f5925123ca20744d189e9158e2b645688acb0f5a34ac61886010e72494e7ec8e24a4a31e244b38c0d15da493c6c9833ca49f0b543d6524d8246308a8c9d1930f5141d683a8adc88931e6422452339c8e2b127c3cf870f8511262de879d0faa1a2435084492499462640e9233231149368c1924b8f1225b45bd8c07241a2d9c397924996ba491e91587c2a43b04447884b6795a62a2c5b38abc9f932b5c59f8a8f16722c345608b1b061237b431885511f91474e40e8ad31cf62b42224c5bd0faa1a24350869f0f3a195422484471b76469440e8ad715a62b1c5688acb22f7) (q (ReplayFast.packedGroup 6 0x22d44ae86e123163d547048d0b0d9e49b482b83830ace3d1a4aec72f13762a1c8cb878912da1f0c5bd86070e62257423e4e6d8f42462263ec2031ea9312630a864b0dc621b44688401057e12ec5c0495d8f521eb470486e71482289c55044e58f3a13944ae9074976f1cbc4be892d1467411c8d0495d8f42139456b87990f3a352c350869f176e479c5758cc314663b247bd90a90b0e02044de80fd042e41ac81f895c94671e743cc84e50f422b5c350869f176e2ce459f8b4714a228444e58b0d0bb21cbc31887c30f8a18141e48a331256303445a8d890f592ede63e8b4689cb1e6427287d496cf2cdc6768b3c89cb1a7c35084e50f321e843ce8d4b176e2d9c6618789189247347368ec91ef602044de85872152085c07e906b242a40fe2628eac9cdb1e743d08d4b0d421a7c3a98789189239144b6886512ce303481f8a45140a26fc5448af7166a2c1c39a87331cd940fe3ce87a10ea61e246248e4512da21944b38c0d0e5e1cdc39c8a491412270c5458af9161239b62ec8d0f13ee3a4c3d686d901260e6c32f8879207e07dc1748ec09a6f43c41ad4d2986ea29ba661c07f212531263ce87a10f322d9c3e2896d16f60f2469b8a3386b208a43ce8ced14662c5a5dbc7a10f3a34a2272c4e50f421e643ce8ae9158a2bb45728ae70dba18c43c491c112ce330c45a86cf06fe3262272c4e50f321e843ce8d4b0d421a7c5b38e6d0cbe1c3c38c8bb7189139b610f82170f421e746248f7b176e161c040906b18ae4854262923500c931263ce91d518913916568872f15a531263ce8c4914fa2b944f68a2d134e2b9c56e8adb0c621e244b3896d16f61cc4477880b0f8a019422c86151f5e437c3f14c498f422b125b3cb6723f913963cc87a10f3a139435086a71c8a39b487786d918922a5c5d88aeca1df1a846a5865f04de0d641e48c9889cb1e643d0879d09ca1a7c69450a981ee161a84bceb1158924de65689368bc7178c2f08ce8a0eb3f0490150738b3e2d3a4e6c21d139a197a832c121008d194e32987071fe93f26319866a9d773f4c1b58a8d0dba2a2a731c50b0a2a253c496880a9b6f117c6db8e629cdb2b645638ad115aa2b4c3c48bc71c61391672287892382259c60691fd244e2d7491f8abc9cb32a641b38ab09c932a6c1b38ab29c8b470456c8ac715aa2b4c54a8aad0dba0d9c29e906489cb46c48c48341103a48dc91c86dd2382268c5148ad114f62a5431883710f1641943e1896712da1f146068b7b036e39dc6d1873109ca289a5dbc0ff176d385e1cc8303071136d631a90729b1b0dc41ba8a5a823b08bc08e4d8987360e741bf86d11e0934de8b787c29a6723448244c7da3062d9e5b38788980f29ec1b58aac96cf259c4b68c43181a2dec6038d3716ce2cd455d8309079631f444e87aa98fb2cd44b28abb16ba281452283091a6e0dac5b190e90a66259c44d8c0d0796412c4df839d1a6633a42ee8c7c96cf2d9c6f6872f1562327455a4d4b8ca20a0269bca89151647ec53c4d33948a28144df8b3515761b9c18490e916ba14cc6744d298f1220744b68cdf96f62b1c5688ad30e5e32745654cc392ce30343d58aec993347043e24c7d92ce25b46068b7b0f5245425f2caff08be2c725dec7c722de11f48ac4bb79ef6161a5c7c01b177927661eb835e92f30e7c4ec45f39fde1eb2251c39f0f5911262c0858701fa16aa209c80110ea0ba2116c305045a20521f1c07f19310bde5dc896282ef2ce44058b3e802b005427e828102ee1a2c34b86910d3217cc225857f004a1e743d089d723bd083e573862b15c505de3cc8281002a13f42e284190f3a1e8410783e305ee15fc7bd81770d2a385c4bc43e38d1210fc347865509fa17145c791e9236248e46da923685ef1064228869322a505de8e387810efe46a40bb848522e2451c6e98b4085031e64224801509fa0a0417b84130f3a331217bc449050200542e284190f3a38848c28449002a13f414084510d5a1e7471087a1083217dc8ad8be503ee0bda140c79907c6005427e844908261e8414084390caa1e742fb82f7176d0f8e3cc87a1050210e432a8449002a13f42e284190f3a128c6c691cf07c641d43c491a512ce303472c44a388921e8432a80150d4213f45c784a2989346f44be4bc18a7a2bba519d1a10ce2117c57c4449802a17a420c844914661e743d0820f086e31f2224c449174b1e743e98dba889300542f485c5083228cc3ce87a1089210dc6c490a90f12259c4b68c0d16f61ea48c686f50dc245648bf4a33887e47e22f9c68b0d2e1142209c69d0d521142134cd4b15e909565548b4715ae0e647244177a37e455466f9268802b00548fc8023004a104c20881770f3a1e6451985c30f4209545e08c4904d21abc34b85f3236a330c67c80a1174909a68e480a3014248a43a782690d3233169018cc3a37645c2134c2690d69312620980230caa10e434586a5087a2edc2f98c49234a0284914835b22da2e94662848522de2b4c563908d15912f0612a8413004a1e842088419087e10dc5e08cc299f3463c4c5833899871ad466180a3014248a43a7826986b609a2661c79323b9095634886ab082600943d080230fa633e4050922904aa0d846614cf98d221aac2e1918f13160ce48d94a338f4228cc8fc879d02ee00545098cf8987f46fc61f8b44976f1a2c3528bb699f3) (ReplayFast.packedGroup 6 0x46a67a88a96a317087419d51898562065c040518795662a4c66c8a5c8be713a42f94f9d8c6618d43f18a1b1f3a164a754c6311d5106f60de81c302b9461659b8b2b24a2379275ed19f1d7a2afa8c1c2f307f945fe63d87a8a2f32b645878b1d15861544184884ea2c32c3c58e8cdb1555456e00e801f123145562c389d7067608547bd51519f6e2d028a3d1c3232e3edc6888adca2672dec6e2872922360ae43ae41778f3205da1f6c62917320fb43235125952a0dcc52f50f98c52350a48fcc0d0f560c6c48f4ea59d4a3dea3e4d0f90f9105de0bb87d4863f0c7c32550f9879208a4083834b06be2b0a11fc23f224906660cc819b067143be5858929161d437e58c89291639431606080eaa183167c8454f518606213a63bc551156521b66278c511ea223fa15fc86d11a20afc67844e5863e32ca0bbc79902ed0e8e3008af0845b02c4056862682ef05dc3ce91790f3a05dc27291b702ee1e748b084e5045a1ab40bb879d0f42388463b8a45140a26fc57b8b3515a21b843c48967189e303468a90c11a162ec41ce83a298ef13940bb879d0f423884640878912ce25b46278c0d07062dec63b80410f861f1c3978e4514920a5a860c6f71a860a8c3d54dcd816202ac51c845f091535660fe82869a670c7c2b94297a02a356212ac13315b905de272822d0d5a16b414b8a1114a22ce45988afd168e18a43ce8b3f0dc21cbc6e68aa90f422b5c12a8bb10852107c4be897f125a24e40bb86cd0f8a145469984baa08f1d2c5a990429b9b2ce43978b470f422b5c4e0892b19da1f145ae822907920d64560429789ca08b435682590b5a1e74710829714822804595917d15ea2cb4599878912ce25b445a8b7b19da202c23e82c50a2a185422c81b7102221b4468885b19e207a411c83cb06860afc3748299110d0a5e3ce84e51c4208b435682590b5a373450a8a5516762d0457f91cd0f12259c4b68c4f116a2dec676880b08fa0b1428a861508b206dc408886d11a2216c67881e904720f2c15f86e5052e19226e6c79d09ca37343c443b38766481a6e6ce2112ce30343d090c1208e1b849208967189e1b846af8c0d1a1622d43978dcd08fa1b3c1bf8a28a08f259c6068ad3202a411a860c967181a313c88b8967181a2b4c80a896d16f6259c6068a491412270c59a8ad307063f94302860713ee2dba823c96d16f6259c6068a491412270c59a8aa507063f943028607208d42868218ce8a13717644b542b784320ada116c22d0f3a3f048bc495d93822572849c1ad0c4535260378b6d11be3522839c73708c619aa6a4cb570a7e35224bac9750dee41ca83ac6f50e9a41ce5a98d0ea08f3a745b74e8380363a0a81fc5470a053e7e6ba8ef89e871894736c8d90a7d305e3e88a2c85773e7c3e282bb058a09825c2c53f0c4d1ade0c48626845f08bc39c911a8be713b43234383981a313c37a909b182d010602180410cdd08b63ce822c85030e8487c422d89ca1adc3a9822d07062cb45458b850be60a049358e6d16810a065458ae70f160dd41408a6e9cdb2cd43e187391902270c5048a4908f2259c4b78c43189e303448989751bde39b4789c5dd218139b60378b6d11be2d5c29f8da7835a18922f9cb2d1c4249ac2f94cf7855a33da2f9c78916122d044e18a0914920c4c4b3896f1886313c60689130e9a343c2ec8def208a17ca5c2c38322b11d3621686f50c8d0e0e11684e507062a245958b85195e369c4df8a05148a0c4c6278c0d1eaa1d347048d0b040213a40c883a38fda22943e187c70e663c141d14b85965616b43c48967170a369e7a18b3a970b26fc5028a45189e303445a8f550e9a382468582a309d206440378ce911ae162c5c286070a65162e28890cc870708b427286b70e5e0e0c2c587c31b4e28744cb8a910f1237364b3896d189e30345bd8f550e9a3824685880b1fca11f415184e9032240ba2c5c72f1c4211e46e687d10f8628b43c4858b12cd373673d8dcd189229526e6ccaf1c4211e43c4858b989e31dc4b68b7b19da162c4054c49995e27066278c0d222d162e23e872f036e145445a8231045e01040498811115a22fc1ea840b138223fa205c5150b16102c23249c186220e144e0840917010e0e2728382850341c4839906909fe0a021c1c72f051345c43e1422d845a49ac1168f43045a1f442728f1312da2dec676847d0e5e1f0c405886512ce22d46278ed91c4216b45718a9714fa1d2c16285151f2a28bc4ce8203189108b6272822d142a295459d8b3316822a448e68aab06e21e2c3e190c512da08bc1188b7b0512202a116c4e51c421adc23c822d0aca0e0c52489c3165a2a94545899d06e21bdc37a878b12ce25946278c0d194a462c58b86011d3a01bc36588b9085d278e46f90a0870738846e68e6d0682159471084790b5a1cbc1c18caf189e303445a918b1eaa31dc7048d0b170a13a41518191099e22cc45c88cf00de021c86643838e5e29045008a8715420dc43c587c312da2dec4058731051311f428a81b7145e22aa116ce210706292450489c3165a2cd45528a8b16120dc44ce82030f161bdc37a896712da25946278c0d18a221945bd918b13c60cd421283710bb23a747c88809100a21cc3f3828904590e0e71083831b9b2a24551918716550e0e73683410f420e0c4aec92b19da159e6e6847c87071cbc7108c4f181a))) (q (q (ReplayFast.packedGroup 6 0x1b3449991b8a6032d14553839915a94bfe0e68534a5fb133c5c882b489c713a4271861ea5f72d043158b32a5f311b420b52f78b8a112297ac80117d5359e3198d66a5e70bd410c827e9aaf14bc6ab52f1966a382459552ef80ba055a681cd030f114bb617a827f05661df290dcb35162e2be490d8a8aa5d72ccc555899d152138762918e1d0cb24a1c95546518ca20052974cb5b003d4b9e0ea83fca2f745ec57152e5967e2cc43708b46a5c7091c34052e1882a19f217fc24905fd4b7e6c88ec6a5bb03c42c24ea58b42422c07e8ea50b422d3c00a8794a0c325f46068cab1aa23b1a71bc53d1b7241843ad47498e9238da96dc4730a49440e1249102a5b3148c20a8524935326a44eb52d78db219648df52d5962e454465352d38332076a968c4710cf9331e663801ca59f31046b749fd8dd627f2966cab518ee164a295c5270a5619f2168cb19233e164a166c2d1059a19fa16bc2d305ae19fa95cd2b9161529fe1018a7ea5972bec3928af8a59319ec3be52c78a4a01d45c1867ea58b01240258682a58711bc7424b5b88e22d6a960cd2b162d4afe5788afb1a622be295ecb09162e23d45a052bb8d0619f416d874ea5731c9458452b7960a2c4c8b88ef48a4b1a0c51d867c8a471494291867c8a5319fc2948682a27f44fc38186d6a5534aa453a52b58c621b3a959c4c50a054ac60888a60a55f009479352ad959e2b4456a892915b14aae953865909ea020263bcc771569437e86f8b1489670c0425952a994da29c44948a6aa54f19741598658a40b481455d52a5972a105a6d5caa3155636ac55051bba3762c1a951c9c3141229245b752a1937628045208b6ea53f140438e529d86ca35ca177c2ef2537091413e41958f42065294cc6e115494a5e3d687ab22a21b848cb5295895e12b427b854aa5270d7403a835aa5231e943ed528f89fe1142946c04700920d72210c4210f594a2e7eb8cd88f6343bc5958b371676494437587b11a9945ee8bd8aec98670f846194ca78aa2329a877d0ef160d4a263868e56a50f01f403d871ca50b01ec10f89a4a5071a9479850039dde400c19c821f01f20202940c65f002a196a7e4c4611f9149fe34e81fea4fb176c93dc1cf0c4149e62d18c3c806b00d44874e8b8d523a2a86fd0df162548169028ac291c717645ed8c0d11c60c9293bc6a71e6149d613f827b059a095a6c9cbdb181a364c47f52739b0235ba938c7d315a949ae62d8b1892b3006c00f801d12b10fb67e583eca4d313ec2a54d678ab611846b3526185e6086c5214f9d81ce176c2b84ee18aa63b8248fc02f123d3de63bf8f9c90071cd440145b999a23de21dac5530b710b2e1da82caa08b3be48224ee1805a3b820bfcc2502fd352677c8d489c4b3be47124f078e663c1a727cd5f1c9d104e0578412806f007c01b4f1f84623c7a119c63504651cc631887309a3f171c68f48c78606231a8ffc30323fd3ce62a9912c96fb140479c43dd87ba2df22c5c4dd0b1543362938472856b1374866400b856a002a83bc3030bb241dc6cb42338e5208cc3365259817a0a1a734c4531cd13a1e3e78aae9d03087c32d41958f320652701c6591d02105a5d2c21d066e2e4e1fb827e92bb494c10e827f04f60bb412b449f850633c20cacba522da053c4ae8ba51d0e06548f28acb0f2a2e4c01e879d093d2e4e58a8b190e4e27e451c89b30c7a16b42d3879d08f22c5c36e86311b4625fc4c0893912261b3436791751f122e4c14190491f5e380a92bcb5d1595364e6c991f89d0f2c1c7438b0a9a2715746895253842e3fc26d4c6011b51462627e8658832b06543e99188a4971e7485d52438b4624ba920d1c11a5548fe0fb833e832b0654572523581de0ce24abc7f912ad489e10b8b8ca3fb1764927518588a614bc2534dcf86ca29824aed1fd174a2cec583918512fa32ac4ae44819b9e12024aec95d241947f65d2926121be46263009256a1df43bc58243c782060ce419d83c72311473e1588080832b1e748e7410381a2065408151fb8f3a2b4a8fcc78316f32de419c51f18fa62b728efc83702ad053e3cc814ea3a3207456851c78f9e1aca8b0cfd70add42363e78ae8829f053c8e88b370f3a2cd46988b1492bb2c548ba8c631f650a3e1b1836f14b9053e0bb814f12ba0a3a465c8cb0915053e0bb895d23a2053c35791b4993b00543ce8716829f47448ef895d23a227943ce91bf24c249640a78bb112fa24b44948b1915f6470464e4fa785b2095a74cc727168937663938b2e8ea3028c3a84cc3a2c229d24aec1771bb225746a5879312ba37646a58cc31ef51e4e3c9858093d700744f54dd9a3a245b43ce817712ba1a8c8e88dd92382496436e91c70fae3a648468b009d3318c474c892b181a22d473b8fa70d9d376658c919f090a376261fc79d187d47be90a89d692bb47444ae91df968a3ddc62d515b8036456a682c1f71a0925768e889e50f3a25724f2c9e515a925768f6895d23bd47b659791e7965a34c4589495d9252257459e51df92523f6e2428fdaa3bb1f4c57251d18f3a4742445c0fd0b42222a8ecc1ef00913f567ea8a82a3a7261c541424ba1e2092a8e8c1770fa62b940bb87d3239f2b9c39791f4a39334445a98ea2a38f0e8c3e149b5936a2b228dec72f162d46ee3978b08a36f0d8c55451b382220da41a84ceb8bb233aa7becf7d1635) (ReplayFast.packedGroup 6 0x75c49740d3829a034c02b929b262603e40a3811f077a25c419b9215043209c404083fd086a43c42358b86823f4c4408f814d0d5e05dc35686a7020e4c32989d311023e053435781770d5a1a9c069810700ae24bc65d81cb1cd54c46069930ea537034c94d930f81fa161486084fd0ef54a6e08f814d0d5e05dc35686a701a6041c02b929b184e072c0a38cbb1cd739ac5808b0d160641b65b083169cd739ac5938b1b0abe17ec6cd83169cd71e244b38965181a329498d931d1cd62c743758a369cd71e244b7891312ca32944b38bdb20da0c5c2298b291cb60c947358626a61b43bc62a90df1daa1e246ae8f7ea537053435786ad03aa070c3ea83bd07fa09c419b522994a64c542b850eb862e364468f4a538aa61544588497184220efe1de8336829b047c0698057077e028c09181d512ba25c40a6802514a505361df80d303aa24bc90a8057023e03e40a684ad082a028c840812324ea086404084f92452070c1998c9112e225740838c3d262e11de3cd83fb9daa0fd63cb8eaa877f047c0698057077e24bc98883f5184611ac98780210242095c1fd827c87eb034c988811f00ae0bb4521827d0422091423b43bf823e034c02b80ef01f2051c9869215029a12b42358c23025a0bb494d414da42a10d4834808105e64c4a08fc0d300ae1a6c98f811f184611bc98884af01de1484633812c823f1a6c02b8da101a6047c0e181d5013624bc23680f9095e12b427b906923060202069c05707ea1a6c6d080d30146053498c906881a7015c1fa869b263e052c2cf85a3184611bc0699069077e43ac19f43bf8d364c7c611846f077e0f0409680231976113c25585450fa9034e1fa869b00ae034c666531f848e0bb413e5319823e4c1c04d414d82960fd434d80571b42053419f80751846047c0e1809b07fa11b4875c26b0d053336237849d8a8212aa069c14b07ea0efc34d80571b42167c2d1843509fe13f4023930901a632ec19c8ccd0d360e4c98c87d521d6127298cc10705f20bb498c8c230a56170a1dfc3bf088636f298cd319263e4c863c48b46a63f396c67d897d19564c6c98e8dd3164e0c5c58d531d964a0c5c58c531b963e0c5c5894e698b8e17ec734531992ce25946068ca519f62c7418b8b2899f7396c3d643f58296462c2cf85a3020e0fd467d833f07260ef48778c550f12259c4b28c0d194a40c40384cfb820e168c0a5859f07ea087465d931687eb053402b82f90d5a28fc52181ef262641a4108821d0b3e052c2d1810719f6011c98c843507ea4c5a98cc14b19750fd602b86ad0a8e0fd42554cfb843a167c0a585a3020e015c0908cbb262e1ab42a383f519f54c5e86f90ef18aa1e244b28ca51f6533ee108821d0956106427f8cbb19f60be43be827d05b6095a67dd0df21de315467d90fb0f3a4c5672d85c716514c4e03a827d07fa0d5c12b4075814a0284176827d00ea0ff2988c057125e12bc25681d709ee490e834913701010fd602b83f504fa290c0f784771c5604841228c2308d64c3a23bc257014a028423b43f588a6041c1fd924305f232ec7988c5521be41b4877907107ea25c2987c047261b04b4108824104f511de23b802302594c2e0e183e8a613047c0ea8830a60f11b489e4d2386e60c1c69152f18d1a1962734c96712ca25bc5ed8ca512263554747861f083239a27aec0ff0b423d740af44578ab2115a463cad7118e2aa28c9c2290d01458631b88fea2a71a3c7984fc99f922c324f5c01f13d544ce0b58286a1ab1a3c8315095929a1d9275ec6e70dd220124adc01f003600744ad4ebb94fa0dd45304e2d8de243521bcc3790699351e00f92da86ab08a41aa4c358e1e1df25e7c6890cf91ece4688cf08d771aec33e475b979e1e222f1c16b03c60e322dcccd10bc616e22ffc1f304a5141e52181ef04ad118e2838d470aa21d6c2318b37157e17fc8c98a4d167a28344e3863106121ecc9838ce522c21b6475e8eba88c71d6c231878911c6259a3adc75b16751ece59e8abf154e0d9c71644638bb21d4c2a891bf0f12454c4b3896d12ca313c5ed8c0d194a353484a92f10f66118c55e8b2d031a180c8998c35085a0a8c951530786121e347e7896712ca18dc31c8c0d16c632943d687a913ee180c1cd86e725013f3655a836715393e4655f8367154d38b62ec85510f1a35a44b3896512de00b46068ca51226425471687a91cf208b455f83011f22039c37386e91f9e201431b8fcca503201467487e707d6044c815517982d60e3275ec419043a1982283c507161d17fe7108ebd195d0ab6156828c88c7118c2ff514f83ee4a0289ac249226939e6021803f1cf227e21f5c8010fbe044c1f545ff8bfe3bd2898c043007e41b44fc50cb885632ca7e4cafd08562cc26a3cac915b22b4c8a78ad48eb72d0431891788e47269410d80808c07180c865450796122c1c51a89af16161e2436e872312ce25b460688b51b8a2dec6d190bb1d521d743ad8fc90bba177c14f85071a8d3dae5ca91308a4b1a2c2924509807e383a0d4c5d90aa2259c4b2896f18862f6c65289131bde353477a8f7f1ed6187c310850903513af675e8ad4835306a4098898ca35346a456251798f1245e44b252e38d364b8a168cafb1e6e0b425e0cbc116154c16157877ca6071c644bd521380ae0bba81bc6a7206d37d69098df514b524ce34692a68d9b)) (q (ReplayFast.packedGroup 6 0x423431e83fb0042009424c907101fa0cec8ec8e350fb512660128021168a172c2fd8b0b0932035c19d91d90943321c1ac44999a9a30c447283c9194a12621fdc63d211a2d142e583fb068204bc2ac85fb138e28344eb80d701fa03bc585928d1a9a0ffc47288b10b6616d46a688eb16ee23946528ca71efe3fb428781af022e20a44688fb50e9a12f224ed07101fa1efc5b484410b1112661ad8359020e3ecc585843581fa10d223bc69922050fee1fd8c0d189e445c233d08d168910d666589d687f723cc1fac5590bf61f1c1e48d9506b506f60de92d284e334142b9425795962ab454a880f14bd054e29184d2829b1fbc46085511efe164c707800f08cd051e13e827b05e6089a082cc6716a20f7c5c140ed88da10e425540d381021c4c72b407580ae4c7c01b82f92282290c03981d500ea01ec158821b230606f40e1859f02ae041472880d30cf6125497640d389561db475b407580ae00dc17c91411486090c03a8081044e034c8ec846d087212ac3b892f081a703b4984407580fa01fc2a3822708861c6496484aa806f034c01b80ef10620fe491a80378a0e01d4040803700ae1a6c6d0931f028e1a6c21a809f0299051e2838075010200dc02b869b1b424c7c6668147029b026c4b98d2d1f15051e28380750102015c01b869b260d01d601b869b1cd500de28381470b46034c02b80370fa201d465d8177077a054c0a682ed21560ff41ec83fa829b03bc4b8815302ee0ef40a6825708ee184c1388c9304ee05ec1f881c884e305dc76a827107fa0f6c1fa447782a60ef419b827110260ff20a6c33704de0d7203ac0370fa20ef428380d300ae01d417982ed010232ec077897110f6053419b826b22160fce3cc847680eb00dc65d850714860864040821100ae09f401b83bd028e03bc0a991d900ea0fcc0a6423f961e2c7459485c717cd053621a801f08d6127201bc03701ae0ce401b80d701a60fe44184037a4ee034c02b80370396055c07781470b3e168c11f8453029a43bc62a90df0aa21e243d8896712da25945ed8b7b194a15c491885d90c362ccc74c80710f9231aa0a6c50705f21ab451f814d148600948ec423f806e051c2cf85a3093208a411f846385f228fa11fd0ef18aa437c2a8878912ce25945ed8ca50ae2186c77a4037828e167c2d1803708a608fc8c5846305f228fc114849989322c6c58a84a11625126624c8b0d168e3f042ec8ca6893312645828b0709431e245e68c6c893315443c4896712da25945ed8b7b194a15c495b8c6d24a1118e8778c5521be1e242a8896712ca2f6c65285711dea17647bb423f828e00dc248849908a6168c02b80ef02a6157c5a6823f04220ccc025846b003e0fcc608827c87e709ac2508256847f168c2cf805704f6290c11482f918aa437c3c487b112da25945bd8ca518da4ada01bd277028e00dc07785070b3e168c02b823f08c609f452181ef029a1f5201bc507095200dc05281470b3e168c0698057231620c411f846307e6064a283c0d301f2075c41844a9a4ee034c02b81d502ae02840a3859f0b4608fc2318a4303260ccc250c3df25cd118e11f82e105f243bc62a90df0f1215443d8896712da32cc5ed8dc5083215c425592310bb214bc74c87628327015c283827c806f051c2cf85a301a6015c01b80ef0036462c92182ed2156064c11fc1770941064e13e8a3b0326151c3be84ff0955064e25085ad0f42315486f879d08c500de02b823f028e168c0c984a902ee05342af8073195200da2afc0d300ae055c17680750666290a254c1470b3e168c250414d80ae4bcc0a680808327015c11f81470b3e168c0a9918b2486064c250c55f0f12259c9528bdb24523ba20c9c6170b3e168c02b8177029a3dac2508435032613e4255414d80ae0be42a38a3f095610d4024414781a6015c0ad81471b16035c07e81cb029a16442548a4f170e06540bb8c12949f12a42c880d31b16075402b815b01fa1a6c8a9931f003e293a5c3cb8718274204256929509ee4bcc04044a981a6015c0ad80ef0952362c0ea8591047e05340e580fd01ae051c025846d082a304c7678b878d5e2e1a767c0d31b16015c0ad80ef028e03f40a684a90b22075411f804b08da1054609801f21560bb422980d7210249d413e895d043228ec169808109f6151c36b8ed521be43bc3d88e7b25a9304e0ca81770326304c84045919d9e12a402b80d302b603bc07e8d8b028e16440ca817720fa0bcc0408541098212c427e8192a0fb3b3c069805702b603f40ca817701de051c13e8a4303de012410c846b227a0202767c14700ae1a6c23784af0a820204735c21905e6290a2c8cc3d029a034c6c581cb00ae056c07780fd01ae2e1c7358f310b2139ae02b82f90a8a09f452184af03de11ac0244b878d4e1ab42c8ce6b0abe1e244b38965254a2f6c652922916022c0c2c88e8e8abf2c345938b1b0abe48a42fd907c89530534069805702b603f406b8b871d9e149c28f86a70d5a1a6c35781770952106494d52a592ce25bc5ed89132452188472d8b0ea53731548778cb30aa62ca45908b1f12522c925c3c0d31b16075430b423f842208fc00e414d829a1e643e880d31b16015c0ad80ef12e221ec0ea846b003e42ac23b414d80ae034c0ad80ef028e25c443d83bd029a24be9038080829b10d425684a90d5a4a920a3c0f9023f) (ReplayFast.packedGroup 6 0x27aa441ce95003a007c00d8be70f1225bc489896d16f6259c60680a70076374c70487a90f5a27ac4ad82a716fe02cc7f28e250bfa220a5f3c78912ce30345ed8c4f0036007400f896b213610ac3d68dc10aee0e4c06b8f4f03ee0c9c19f903a96ff006c00f801d0096308c03990d7186234ac1e487210d021a4c34a89591d062dfc1b0896096ff34ac61882c90c021e244b7891312da328c4328967181a310c3d2801b003a007c45780a700763a7c74a836b122a02a45bf90430dee080481d88870f5247ac14f8ec118652dfe7968def1afa402c77e88009477006c00e801f115e029c01d896b21361f1c74a83d10f12259c4b78c43181a244c6f78d0f0f5a3e248a54a138fa227aa505cdf31956408c1618b5893b71e5435587da9353114c763498b86b20d6c12780ce927f3b843e148138f9e2b8237ccb0308562ca42548dd0899b2c9424cc7d315c1122678683b59cc21a0a074c78f16fe3d5205fcc0d17b6154c7cb87a90ade0a9c0c684eb19d21fb40378825117224fc1da80bf01d20c74244849911fd02fe00780bf213a10c21dacbdb0aa615bc27588fd0856107437c848901d202fc05e88ff0d8a0ed2244cbdb0ade13ac7e583fb0fbd11ce00780bd076a400428884bc882b4174842418788ae29aa024c04902a718043e98ade829717f459440498fa62b7c3e687d315da1f4c024814b02a604bc20a897d130223a465589131f1234ac61882c915ba3f643108d4d1cf2061a20ac6910fa604ac024814b02a626448e18f5908a62b6c5718add1dea10ac1e3cd2511e5054e3e9812b00921f340a5815315da0c4c51689ed134e29845718aaf15ba0f1c310927d188a25f43d487ad208a1bd47f743c7921a30343d68c3107260f2419b8e4b06b20d6c0f780ce82a70d040a9414b8fa611543e987cd223e052c56f815386263abc1e388128297054c3e98adf06261f4c09580490f9a447c4dc814b082a3b5451689ed134e2bb45308ae314fa2b6c570804f08e63cb42ac862109a613344318df31956122418b8107021604dc1ae826518e91336480897d0b6616d4822897288e7243c65587c707920d6c083831715c110565708adf1daa0f1e2ac8aed14c22abc51d8d5a82973b8c88f869102561f4c0a583c70e421d0c3a28415004a007c4ed89d70af61e842669232882b26e44ed92c51e1e093c5f343c793b626e41e3867f0cfa47648668473066e028c19d87a1131615ec2e143c7804a19f433f841108e20f1c30b89db22aa15ec3d08cf90b850f1e4ed80a104a613342bd9154829726e4348814b05f74b842918de082971f4c17d404982561a443e985c51826052c88f83c713b626a450584cd05f619fc33e824f082a0122266cead099a0d6a505c7cd0fa62b842e58aec9353304c095814b078e276c348911f024e4a4c1ae8743049e4b4402443c79826054e34891028297304c3e686910256054c88187951352052c1e349a993220cec2c889d6878f31748f2415398261f3425487a10d2204ac3e9910314161a442e28c130f9a12a43d087d3078e440c09585c30f3a148c509835d049e26a4011815300fe4952509c12b0d22033c663824f03860d62067c9d7019e26a2505ca131c660d641ad824f23de008c5054ca98f9a2e8262acc8f1585304e3e98aaf0fa61f3460988eb91d62bb2619ca750b961e845344c138fa62b7c4c38ac4982330c456f4be78f4248ca5e6c0251e1d28ee6558a3a970f2b7c84b8c3094a7182477a4a4397ce294c5804a3f9d862b0a4ffcb1f16521b84591467b93fe2c420e9cf690ae605d657f842b166504ae095869124a504ae348812b00462e1c0ba8795220619ec7868e051a5e104423882510b4e017432c8d4703a61c6233dc12b0ece290a0bac12b0cf610440ba8ee28cf71a445e78a3f0cf505d6348812b179a2e1c2d380230fa636f432c87190ece03e47028253014204b40ba4be794a639925e6c43908da36f433d4b8782561a449428917087e020432c8b8381fe2d362c3800b0671293e57685d115b919ee8438bce82eb264496992ee82571a4496292830fa604ac0508175149e0494129867f05f71c848fa41758256028405187cd0d224b1494192850e32020432c844309e211cc7ac868304a630cc0ba87a282571a449629283250a1f4c0cb867b02561c6404086590886464471d80a505f519ee33f85290e8a006a0cbcbcf0e861492095c691258a19ec079807d0f9a4a0c34892850fa60ce477781971d4e03545a6803d013204ac16c8d38969b11cc86680a50a46170c17d87a30dfa38ea527c16d23c1290e39e86910cb248043a2874320c64a142088439087a007c341805d0102094c3ca81991486048c52741d38246074c527c0f902ad290e33a84390b4d05d6092817506b6035426680f309fa020251fc76720c528ee4be89011d3e269c51685cb0ab216d42d989738f521eb427081831fdd25c62fe8ab691d7172c409c7a115c1203e3da865a8f932b1c6b78ad48f63168496e476d8dda444a31bc21f01011646012855f83de3c3a287c4531e19141e22c845d16b1134e2e6927a8953396c59485c7161d126684786370df10fee63883050df209ce31c88fe84df171c2fd8b371aca49e457d41bd8bf642345a285cb07f649e457d81bd1616359423b8b36837b41c407e85a117121e54137827306b238d40de815e87f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d419c833720e203dc108809b25f224bc2c086990b55026e04d809c925f41c404f84ff1b7a140427a86d925f2105c2c08453125e1c5c881879f0f3a3b544b58acb13633a7c55a496b92d615642c98cab12fa1f1c40b8d4492d72adc4c38acc925f01242d5409f9d9241a4497409d813e027400d4961964e2b0456b8b1b0c123a7a4afc3390ef6002c27f858689df1cf403f87010efa13bc3cf86d703ca40624aec2490d2a40624adcb0d0ba22c9a3a2c7450e86006a4acce3d0ab218246148317049630cc5ab494588de3ada48acacb06122ad2107c5810b06110407f80808293083c5748915158a1e7c3cd87a115ce2bb457086dd102e0524670491582921e34758820f15d228b44f689a713422b9c3cb879d15da3f8c570488392ce23f485e458d8bfa3a541bcc24b1c49083e56f8149155e083c57087a1158a0de45dd8b631d3e16347884379955e083c57087a1158a0c2484b879d15ce220c0a4847d11fe2b943158ae30d121e344b28b631c8e1c841bc420f8ab2220c47e8149155e28b44f689a70c1224541be879f15ce30a471e899500ca092c39087331022249c47f8f35041e18e45e787e708a6044c871492786160c343f384b91d7d24563048eae910705245f6487b83de094a0a4caaf02922bb43cd8799158a3b5474f4149969240e443d90710726052457085cb223105265a48aaf0292499243dcaaf24ca2d2456e888315da21ec0a4c79d0f42425c3c48ae712ce270457189a102923cc434a8ae890f72b744418aed15c224542a98a4f15b61e246e089670856303443d4883955e49945a487970f361e645738ac515c2220c1848553131d24565708aaf122a2bb43cd8ac5123317f474f491596922abc932927715c62b846248ae70f3e425c5fe49098aa63392457cf7b2181220e318862b15ca454c571487b9f2e2b8c1c98b4a8dff2ff484b86c58f3e19c62fe806480ef07f400680770652063478044018fc63ebc20085728ccf22c44bb43538b961dfc60688fd0f521b142d9434f8d4a440a125c7c305921f1a08ec53d0b961fc2086c5530c12376a059c995156902a66b780a7990a2dca025c6eb102d011657a86db15f100ee2f0801f8dce1ea200ec32d0652063415390da80370114390801b003e007401d80b3009626c2039c4e30add00ee054803b008b01143e1403b803a007c00d803b12be1c9c50940458c02435a01dc0451d061bfc5c7801f003a006c3c4896516c600ec48a8667009b0dac1188d9c8077092c01d8e7b021900ee1a7801d003e006c026896b0dfe2e3c0228e830f1225945b1896d16f6029c01d87c111de01cc1b58231023a35c43c0863306a21f9c05d85d91ad101ce00f801d0036308c03989d912c10d3e37f8b8f0f1225b45bd801d003e006c457803b069e1f1461d824b0e7224547498810869f0114741801f003a006c457803b0792489470c823107a20f4c1a78810849711f4086c79f12b5013637f8b8f008a3a0c3c4896516c625b45bd801f003a006c45780a70076092c1b58231069e01343c0830106120c341858d712076245439c91eb128a19c43f3881107a604341a946718496013437f8b8f008a3a0c118878912da2dec3c0866f08c2435a026c04d04950d3e64087370a2a19c2026c0451d061bfc5c7878912da2dec6f6895b003e006c00e804d07964262125c01f003600741258960823b1e0c3bf8d710f820132063c96516c608c41b5896d16f619b43c08351069a06cc319867111de32944328db70222044c50d87df1ec6047204bc5590c123afc2c9840909790116054801f003a006c0228915124e007c00e801b018e011448a8bd512320eac44186ff171e21ec52b8b7f1c321f1c51d83c91d92076464887d4808b1bfc5c7801b003e007443d8a570f1225945bf8e19110625141b68e9516c6259c60688af008a029c01d807306122d741e587211d2e0d3c5fe88011212025c5f5817717de27aa441c6ff171e006c00f801d018e21ec52b8b7f1c32011401b895917ce24545ae83cb19f21c844418bfd12b6456c4848097139a352c4ae4be7818e00dc4ac801b003e007443d8a570dfe2e3c5ea91eb17ce246267ccb5d0e421cbc04b80b2818f1bfc5c7801f003a006c81d80c706ce199e5bf8960818f40ec37f8b8f003e007400d878d12ce25946068b6319f224245bf8e190602031c29c801f003a006c45780a700761e643d0879d14ae24544ad880316b9031e81d86ff171e1e344b28b7f1c320c0400d801d003e33e44848b630f4243a406383cb12290d3e00f801d0036011403987370e5602cc8a089ea818f1bfc5c7878d12ca2d8c1a6834f12ce007c00e801b115e00ec3e28c3118761c847798097018e02cc33388fe99f31bfc5c7878d12ca2d8c00f801d003600ec2fe8bfd0f860f2416492251c320c048748e9f122a33e486e85fd12de244c4b38c0d0b963a74692cf891a0b26343104cf98dfe2e3c3c68965194a115c86b4bdf8b8e154c5ef4ccd8c12316a37fc01d0036007c92e802721ae180437f87c299971a447ac4c758d1a1a02619c11306923dba609c55b22c12dfe00f801b049602a2441c78912da2dec00e801f00362f9c5bf8c131b8a259c6068c4f115e029c01d8e95110617742ef8b5701262db44a386f70f560a8c14f8b9919623d5439d4b7f8e5a3f945bf4c138e6e42cc5bfc0b316fe) (q (ReplayFast.packedGroup 6 0x6f4445436395d21f3c830815d8b4230145978f8b13722bec02e8b45062648e45468795090a2c643318a4d141a271c1b1882f02ba243c48683eb1bfe3034047809118fa439c8218e9d1c2234aa0aecc05165e121458c8663025e3cb4310907d039605721f5c203121e24346ff8cab181a405c32590e720863a743d68c3104961dfc3178ce907d6289a417cb450b8a172c5928c9d0b0105760ae81070f424c721b1c5a1180a2cbc7c58a8d040626e402e8b4513ba0c4c91c8485163204bc5268a0d138e40cc486907f039606b4417815f06020d8c06b832d0f3e21fc4be8bcca0673e2c54685a1180a2cbc1899239189e40ca83fc419224e1882836c08f20d941f65268a0d138e23cc6558c4f181a243c6f78c7d208634ac1258ce920162504836c0910e75418657487cf168a2c64585832505a22cbc215899115f50b463e79231161612145a28b19007a1a2c47188f3121a0b4282ec6010bb20c945ed88e9121a25f43e3824b1e5a1eb47ec8a269a0b18044728bdb11d22ee44868def1c7a092c6824d3b8602080c69d504f8f422b52819cc7d0f3e2cf2807c3bb07f93ffe0e392c69edf1e74135426f84de2c626f5c7951b431e840a74d9584d61ad26a8c0fd20fd33162ce8d94911b089c39791dd04d50fde3e98ae684d71e6466282279ec61e6434c8f8b1082167402d8227009236848df87170fb64c7c17a826b04fe07dc10c8f7b07ee0e4c1d583330b0e10648b991ed201e193a1fbcdeb0432026c19c83f19ef603fc2be808116b61534959426b87ee1b54135833685eb0f041f88e4a844f3d8c7c588410b3a016c34c82f5028e092434c8f63108216747c5805b05ea051c12182290fa609647ff827f03ee089c14a8799237e457c827888d167a29c4597848516322afc1b28f551caa313c6a8488d911a1c948198288911b167452489c314de2c5c55e8f6f0c02044469590610c8a1cb43d48e9d111a17744a850338e4a3d545bb8c4f12fe253469e90330f513ffe7b188410d3216747c5805b05ea051c11487990fa60b847ff915ea06f2d147bb8d3c9fff413c81b8f6f9ede0d945378fff1a6229c2827cfb91a562a7281bc799237e16743c38f6f06023fdc446834d0c8a0f2c3d08492911b22244468c0d1b8a4afc74a8cb1179b28345268b3d090a200c3e14147979a051a17acf631f1621042ce805b0f3240dc17a503b8e8a1a0217ac69905ea1f6a81bcf631f1608a41248a970f322bb46e791f5155e1e1c1808ff713da28b45738a6115be18048308e3d1005373e6e78aae85eb09f413d8bcd05ea089a7c5c5a110813d8e7b187d30f323e2c3d08ae315da451c4bb8ae70c562b7456f855123513d8e0ca86991ec53e2e0ca869900923d8e3d091031ec53dbe55f8abd0e4a491a7b1ceab090a180455a8b171eae2b2a780d2e901353bce5788b13162e49bc58c4ee393422b9a770c52b0c2d3b3e5308a9706de29f2642cc8515b93ab67568b089d872c94758c5fd22d1373e6e78a969d5b29bc5918f3915492ebe5368b21225a2a8a234c8c50a7a2ebc2344ea795da47f456e4143906a050a6ebc45f1bae3352741cb210aa62c1a740ca850aa62a0246acb151cf62c5a06ac0d5013504962299192808f0494023460da5de169a142c511050a21cc46a80930c1a162a3f9c7f3129d39e634f92889cb7396c40e8a7a992b15642fd85cb0cca365c4be8977195622c418b8c950b69396e76b8ed91506396c5428c69020e41b2735c3f70ef9399654586e1150d20be3008d2b1862092c0d683d5115a20bc424809303a2145c6f78cab202539863cd8a9091db1e244768c8c9cb720743d08a7a85570ff472d807b05560e443d08e2b18d204840bc4e5ba0f60d6272bcec91476195422443b5876a19f2728c62125fe187a447c11106d2356c4478f109c67114c7194e4788324b5a0cec0f9033938d601292269c671c847864e1981e6026a38ac7151d01384e247914c9c130f244c589b48a4318dc19b40ed81da11b42a585211e19378635180d28a4f149c0e2801a9bb7167470a4db79daa35ba6cac7950d521f6a3a0c5290d063c3c8c892ae8e7f1cfc3a0801a9aa730a458c44238fc6108c5b64d4789fa1612697c5a101fa056a693c90f121a23a460681d31aa63e5a67ccafb15fe2bd44948af699c32c9437cc6f9163d321666c8a6081532cdc57b80a9165531ce57d8b73165d30ce56f8a97155e2dc453043ed989e2f6c1f640f581ea026a611c30125392fbe30392f497cf2c0c5e08d349727494c10e8b7f22412e3e639909e96ff41ac05081c31c2507660cc81d881bb154c7b4856f084e038c06e904e96971ce41e687c49693172c4c1c983102d295e3ce84d10dad293e22290369477196c32c821f088e0202509c72514dd27ae2fe8b1e93b33b543e1496b9abe26ea4b0cb45164a2c2c7b485d11a4d257e1ed801a8dab19fc294874e813b027c27f84f50a0242a404e83bd066e084404d92f90f9e11220fac7251685027604f84ff0a0242a46de809d048608440fa892f0daa1c5a497c69505f209e204ec09d07560e4c04f84ff1b7a13d404d92f9082e257c23880fd0666016c4ac8961125e1a54848492f8db21c5c3ce892e92c31a645c94959a1e2392a497c9610f12259c4b28c0d194a1eac4e78a55142a2d145998ac316522c746a290b912b1027604f84ff0a02) (ReplayFast.packedGroup 6 0x26e40ed805b0346012419c833b056217d42df86991c960f0417a89c88b7f0ac4111844720d22b120edc9b91f16168407e907100ba056c7ae8d8702460fe40ed41a3834616845a741a38df6012456a8341145227a42df8acb034617d42c3809b20661edc1ad8e07034a18046158c31049622aa3dbc3570f6e0f7c56247b78df6012456a929308e2105c2658d3115a5068e37d89b9158e012456a853d159621b42bd833906760e4c0d182b11ef626b45668ad90bf6187c4868c0d0f5e1b7463d8ad30d1638422dfc6fb0b0a16fc04d85f5849e3c622dfc6fb0b021e543db8a03206619e420b85bf09e617d2819c35906ba070c7034f1986b20d740e1812690db21b478c50259b462b62436cac510da172c5668acb1a561c948fd4257959634ac37d87210cfa19fc229822904ad3fd60f7822085a3171c6b7890f121a23a460688fd05a11bee5688ac50fa61bec56a4f1fa4d231ba78cce8115a93c062e58d9b8bf6366c00c4da38f9e2b1249ec5fb0ba22e7c025486d8f9e2b62239c1fd10da31c21fdc53d1a3a1d9428582bd10010b464d185530b8e15c43d6818d0ade1ea42758a29054e202449e8ce9119e20e44f485b50b6602f420182d102d211cc0d38da30c4224341fd8fee88e7154c2da85b308e605a404884bc9d87093c023444d87061132740c7d3158939fe0d681d09ceb181c0d686209caf181c87241058d1e041472540bf97b602fc7b4486d8efe1e0c43644239f6a192432381fd084538464f38a3a9c1f02748314dd78b3e38520b6c04702da035208ec6dd0e4a047223dc47b0add36d63148dd69b2b14f45a242d1805a0b42366c6bd0d9935c62b2922882f71e046da4013984a004a07bc7cd20a1026e07b809a82e305c404d416d82da026a0b9c173013503c6078809a81df03bc04d40d181a2026a011c02302f505e60118178804300840bd4d53804205e2093c021024d04a601081289a972a142e88a809a8f29d4548814115fd34be73f8d1c9a0f2b844ca8ade96d72a745888b6b14cd32d62fd8b1c993b1e7c9074c95964a308e5908c8b1621302654f89dd159903ce37e80f30f3e40925e6c79f23612e4e3cf8acc96d703945c7497182ba29c23fdc5d10ff51c263048ade81e71e7c4f380f31d921c1437e87da81e71c143ce870913ce1c1c37e86d92506194c7fa87db20d21de419c80d701e62e4c8fb84a90f5225f449688e9241e3ba44b885711ed21dfc7408e83164a1c9c6b8493b968a2c7459d8ccd1651223e18b8ade91172b645618b1d1522223c53a48839aa62c92417c5d919b11ec6474887f0aee3c6461146fb99162b2a35dc1071b151ad665a89ae8b77494c233ce1906710a562a88bb884eb006c3a38098804f1ec45538cbb01ae009c585827512ce2f6c35a8df6804f2d0c3c4846712ce23f45a187b1154e0ef40138cbb01fe1e5c59e833703ee1e0c3c085fd17fa371c90182950b761b046a18b2f0e2636fc72b4295870e1aea013c7b1154e0ef419b81f719761e945a187830f0228344e385c50f362b54188830f105e17b44d685e920e2481c07b91af052a087c5928a71151a009c597837507fe1e343f38d4321a624ec2fe84eb11061bea417cb0b0f622a9c65d85c501ae2d0c4738df68f630c0c35d408d8b76023425e46bb8f362b5235ac5c708cf1e6459241a9849606a208ac36b12da25940638b7b16c6329478f8d07022a1dfc3c08db51f8e3a5c40841bd95f605745a1812f149a28344e38467166e45940de446788ce2afa328c0fd1975119e300815d16861e244b28ca51912041c3e1859908ce1c8422986ba88cf05745a1878912ca329430087c30b324c7439084530cfa39d43e38d3f0ca20f241ad8121824604847804363986e392a13ac789168509be04e90d4846f2bec8b2815d16862cdc0978a4d141a271c0dec78912ca32942428cd5058616643bf855d19021e244b68b7b0cde45d412582370366383a0aed08d02ba09bc0ca8b25037a2bec59b827511e6006458c427597b605741378195164a2c2c5a285d10aa604bc5268a0d138e02fc2b8412d81fa01747ae812d1116111c83891cf067504b669785a11b0e06ec3d8812c84df168413a826f169e2a9a137c3130b421e540ae8ae9090a09bc3528363247109d62d0879504ea19545c48aa702ba06f458c8d4b164a1564352860913ba2b543cf916a84eb2ba4137c5a1037a05743e78d4f0d6a09bc07d81d70b06057c2f581a304ea2c941fe85fd190d09be0de815d0d6a168413780fd2486351c845426f954e119c5a281bd02ba20bc13789e58f3a2c92137c15d166e2464137482f9b2a3b0a233c15d025e2c645a292410f3a1e7c5928c9515a906f60ae8ae9037a2c940ca89891d4a40f43e787a1236906f657485a3037a2afc2d6815d166e31fc3e78b450bfa3b0c74f826f8f3e27920dec03d165e09bc55381bd16310fae604906a84df00f40ae826f06262ba43e78b451632182487b83638f3e45a2137c03d165e057481e826f16150b462da85b30302100c5b5415d85a20fac846815c85a312141688bdb121a23944748b19025e2834585919f08ce32947d98def0bb230c41258bb90c4206cc4c642d186c62c641f58b0b105e2cbc8468b450fb60b44192482f86c60fac585899115f62c642158d55211a48c21f5caa713222c642d08f8b1d4a301402e8b25165e))) (q (ReplayFast.packedGroup 6 0x1ba473d8ced08fa202c30382c5205e1fbc4fb88c11156102c1a388fe91b328fc6738c0d08f224c43078a070ea61b8437b8a4911b206b422685df03121eb246ccfe519ce368c303844d1002177c46c8b849b4737bc79e86249b131ba473d847d205e202a630c5d51d3528fe1448da88827156486142898f4a281c1448d8925c90a2614487a5082631844ff44138f4a0a2451f87890bfa172c4b78c43122637bc7c4841298c31e8462e8cd70f4a261c51f44138c1e3a5420949998aa610ac4cc4c5d95a61b8456748478792318418b42898f4a281c62e8289005204846d192e5108e335a307c6f50dce2cb2209c24b12a90a2666b8da30f4a281c3a281a50e42317433182890dc21bdc5048a490f8a26543e183c913fe183c3d08ad3079a204442d8e4b079a0f243d292e50f1225b443281a50682281c3a98e650242104c71481bf009e3c8a4a2c74312893d7639089949e3f1c8475b4c5d98ba303a720c173072131767208c5d19ad39068e28f5d08a61e9478f8121140e1f4c972810719ae18047204f5d940e1a4c33e87211a56335a78fc6d9140e3af61248fab0d26392c5fd81c300361d1416782ef25c6125c3be4e8180b645026e8c6e10dea282452489c3052e2b4a6d4cb2b0dc22cd26d1ca071b131f4c8e240bf8ba202fa6c3c6c10b652fc640e81a284e70c2c1394bc3842224ba5a7c7450ef9211e300878d12de310c4898ef91bde3cb44238f89169d211e300878d09da25bc4898ef912ca1f0c652896d1946177c5a7873318a6116c4e18b2d0b321bdc3f69023108e04d473f4b4f8f1a25943e1824b0f8e25bc4898ca512da21946218a070ea61e944aa8e93035a0f4c0d98625147e1664721847f169e2cb44dd8ae316562b3c3748ebd16da01e442d8877200a39925a7c6e10dee270c93349558d6a2cb437b92a28d6b1ba437092a0824346fc36c895522f62f0c7328b4f25ca0dac51f86b51c561d145f8835b1a720d6466b81070036093c83284710cfa1e244b28ca5062e27fc00a812097e32f0c1e48c3119ad1ad65e18cd7169e4b947108bf106261e244b3896d12ca2f6c45a8b7b194a361c63d86b52262154414a8d1b1b461e9c85a90fb1aa613ac5968a41165645f47f78d8908f9368e60692969b0f2f0c5a792e512aa2fc45c4907103ee0e4c07e8e210f12259c4b68c0d16f61eb42e290c10b0e463420c90d29aa71b8437b8a49089a2cd268dc61121fd335e58b86e116252d3e5a7917a97e32f0c732917b237e2fc44f44c7b96121b845824c0f95f21b8457a4bc3a2f646fc5488bc315562fc61b8882697872a448bd91bf178628fc1b5882697872d048bd8955237e1b643e992e517860f247d44bc3963a3ddc3c48965194a283c3e18b3b0e420d6c083831700e2166459480fd08a619f400a915492ab25548e28955037e39941ba92e5169f1f4c8df49e9a5322a824aad1bf152229d41ba8aed104f1f4c97241bf94de1b84535417987560b2c1eb8c6906b205e41c882d303e60ab4649417982f206fc6a9417992aa06fc0bc409792ca32944b388fd0ab2025c7f6800f104d112e27e844a9393320439b8bf090db291c1ac47fd88561dfc8698cd7040608140fe8f3f0ffa33a427684e70aee123407280508fe3303414047c98f12303c14046fb86ce0c0487444ff8e6e2f0a168c69505f2146c3be41b583661f1a0d1c1a31b462b6443681b51d0231ec3d48981122625f437d82d11322297c5648da9159506d66d18ad905a206d401e8a5f0df61a5c0d18ac910da28a44f48acb2346238c30088f3121a30c412590f31f1222aa168cac71d022b5429e886d1b462b6427f8e8115aa2b1c0d18ac90bfa0b4227fcacd0f3a2b4c36e87250fe1124e3e48ad2836b2b140da81a315921bec34b8ac70d162b3c2158e8115aa21b43e78dd115b106d60da849315962b1474081a3159221b43e78ad91f6623cc60688e322fd095e471890c836b40940da8acf1d022b540d18ac910da1bec4c88ac71a362b2a0dace8115aa068c564886d0df62644563853d1596238c486856c83472b143e784ff03461bec0da868b13922b2c12b8d2d226927263e98ad50df606d434584ff14be068c4368a7b00b2292c56389c9009e14f456587410ada093c4878f271be610642464a4b8d16167422284ad096211bc78f49c9836a13fc37d868b0346095a3e4c79d159906d693884ff03461bec0da86991372016c0a3824904ad06d627f8a5f03462a5453d836f0ea61bec4dc81b489ff21b437d85a1223e26e46028ad5158e2b143e78ad9244649cc8bf41a38df6068c27f87b79f1616fe4c8812c89ff1bec4dc8ac700922b5429e8a5f03462ab443684ff14f61a64565856d0c02243c6558a4b1d8d13fe52f81a3155a0da412c86fb13722b1c0248ad50a7a21b456287cf036a1a2c92983b51596114c2b6860125bd06d6563804f15aa14f443686fb0cc628a44f48ad918f645fc3f8897d130230343968835122606d43e484698ada1f0423441a390da1bec02489b915aa068c20c81db0b7e15f44208c0514f62b3c27f83370f722b645aa862b15a61e743db44ff8df6068c2df857d137201244208a7b0f2a076c20c8ad510da13fc15989c889ff068c2df857d0df626e4024884114f61e5407f81db08322b54436808109fe272600a87b7959a297c563853d0bfa4b3c7b345bf8df6) (q (ReplayFast.packedGroup 6 0x9c496b881682f309ac3d2846923823e0c24287c7079204944dc92cb121e3cb44be815d00b62cf43998735149a271c506834106b60bd42fa80391a7205e47c291ef052e381c0d288aa82f33b248e084690e423c3470e8ff11476149c10f929f0b8605e2092c26b12e22cf452689c7141a3ee4092890f12fa200c72b8e930b960f9e56a87a1164904961358469238228344e38a4d12e22cf47c18b19090a3ee40928abf0e4237fc65583e708a616647478107164a31a491c913511190f9e1358b3d238211a439086811e1a09247c28c7d15190496390861506ca04446b68cab0c8a04942cc426b88d209ac1f38d4f25710f9e3928469162e1e542b2826b0e4a0de45a084690b464b2c8a8853d090215b412b8f8484d71c941bc8b41140e3ee4135890f121a23a46f98c0d07ce1d5c3d48bb1104e3aca3abc72506f22d048e087210db20a243aa89551e1a36fc20c845309064b2a1f3cb4122a23ab43d083e684d71c941bc8b41142609ac95c915111022c5a135ca071f72284c39283791682270c504872d04d62a2c02c836f0eae46fc7c2820313e610540d183a1073e2c5c30089ff1ca11d5e7dc872515160dbc1bc8b411492270c504872b0e5a47043908f0d1496114c6e592cb1e4208a4027848b118a233460687f91d3a316413389e10eae181c3d485dd254509ae5038fb914261c941bc8b411492270c504872b0e5a4704234872113722c5c9658f210c0215b44f08eb318b209ac881897d1e1a2af465589a8940f284c7c1872506f22d048e084690e42282c7908a0715162e4469a8b2304d636f4786821d0822383c5c64b918e4a284c7c191c108d2282c02d8a0715160bd455e890f19562c5c30084571d562c8c5ea826a941711a43ca872506f22d042ce8b1725724544440890f121a23a460692451c8e343a440c6010ada18843aa8c451101281e509872506f22d0452489c314121cac39692cb009e281c6518df3129e0b94488915913c10b9617286f31961281e3928f21259611a48e087211176122a3c9c4531d1d11a600a83798f9e3e0a138cb250e4a2c8a0b1cc4f17b609c432540cd8b8e31ca00ac0150e4a2c6400a872506f2033482740d998fa3d5455381f71925033600a872512e2281c57d91c10d322a340278a4d138e283439987350d163e1491d862b06fa48e424284691eaa34540fd8201222e25f46188e931d5632247828a0b020e157406c831102c60332234c92516ee244c4bf8c311e5a0a5a00ac37923821a2c7c28b410d32281c57c8717002a46fc3318f2108d217143c98fb6929725fc4c08dc5122632c417289e088d32cf43968a8b149228243d48981181a244c4a58a131ade395c234494b967a12045848ea50f4248da1bcd1c10d1646fc503837916822c8c7598f210f52252c4c04a3f8b961ea42fe927286f30de491d49218bf6212c7b84379a3821a2c34c8a071f0a18ac39287350e6625c457d8a8d164a29344e38a0d1f0a46fc2e588170bfa0de449089811bfe08044898d151cae134c5b74a078d2e47024f4c62b0c9231f40fb83371f7124868df8b3d168a24847aa49d19d322cea259c399096527162158ea292ab1a2c32c4379921e25f43d687a9054e395c2fe8d6f141a271c1bc491b972212f20bcc1790f4508de392891a837b2c640de8363046d06f61a081bc92630f2461448d98676087c4e283388e2703ac00692588bdf1a6c63345218a420f0e4d683c30bdd1486290871301fe0f144e885868a43236406b80fd14c214842c0865f0cb207dc10e8a7d1d222bac0a4814115b61a7c3ee414182822fcc863452191b203fc2238b690a4123662c3844716d20ce22f7c9ad043e0cf44d6821f0bde1c4c2bf865e8947172c2514853903a209e3d081a28cdb2c944b88f39154d17965a285e5168114962ea8804851f0a3c52d8369152509363a0866d014a028412692db0a4a1044793466d9e2e1d02313c2291b9503762e880dc8c2b25f474a88028c1f172c2ac8b490d92339228cc7d3155d11762ef8ce2858f03bc832815a857f19bc163866a837f4714020ca070f4a209c49880410a32189c0df8a3f11b2303c3c4896d16f6259c6068bdb0512183c8be8fe50c0e25542ef8e9d13ee1eb44f48c5d031a47ac6f18c7a808324c431381bf0512388451f88d9181e1e244b68b7b0082259c606860f0cda19ac22e82bf1fca181c3e286e10dee25546e88a491d3a27dc30a88ab13d2214c6f891eb196e31ea498ca3f11b2303c3c4896d16f60a2471084ff147e23646078789188637bc15f82891c4225b45bd804112ce24c46a98a3f11b2303c3e381b31c86335a313c2891c4228fc46c8c0f0f1225b45bd804112de244c4b38c0d188624c46d186e11b52189c6f787c71aa6374472b89ff8f423aca313ca3f11b21e94607878912da2dec6d18fe512de244c3708da914920a2471080411896259c60687871262281c36c85fd0c0e27fc6a981770bbe073c4fb87ad0c4e06342978e290e421df417c8e6502423302714c0410cd61f1423f88ab06da05126d4ca3f0512388427f4da391b2303c15fcb2d0dd229043c4896d16f6259c45a8c0d147e0a2471089310c1e13fc8be8ced101639ec23e8dc7058a1164817861513ee0afa5c2c0f102b523663c48479147e0a2471089310c1e259c4b6896f188630345bd89130082339c46c8b2d1482) (ReplayFast.packedGroup 6 0x2d6650889cb16b131067a38b38981f1a848484c018b6206e40f191fe96df14f47504a59854a43845044a458a563ffa4f2c313051e29e41b28a5887ef27946068bb10db2291434e8f2b13ca291460683990f5a17145258c510606383419780d707ee0c4c2c185a10fa63b3c6e78adf069e18048ce43f793ca0e646068bc509321e741fb4a45981a0e645e289e5148a12624f2cc0d07322dbc31e920923722f144f24b91811e05aa5b7cb6f17212fce0928b5c97230e646068bc517222c9459b84850f3a459a5c8c399181a2f1473b8b91178f3ec45904b91992a1e745c6cc8b162d2dbe6068399178a2dbc58f879d23712dbe1cc837d181a2ec436c8c5106261a2c32d81f71c1a2dbc4b8923922060d9455f4b6f94960e646288c0d17621b64345865b03ee3834181832f005a26243d685df178a13b42b2882d113639dc62c8beb0fda21ac412871306de0d945b78fd322062a2a5b7c68b12aa10fc7878b6f0f3a2ada5b7c2491fd1292e5258a0b181a0e643e9924a949730343d2831306fa3a9a505cc0d073233ea416ca2d1416294460687d3149a0e645e28e77105a28f2505cc0d0732282c5e28a3c9417282c522cc0d1762284e3ce81be9417282c51a8c51181a0e641818a45147a2ec43d686d90b8a277452585870832284c04380850106018c056805f016201841b38373144a28b450c8cf5146228e4082860112c618946208dcc9497035c8a7832e948b172c81a4a13888a1e2c4b68ca31fd5282e6068f40941319047fc4a07880a3e6a195c419065523662bf857911b10c7618e8df693f708ac1a849eb8b3e27ea4ecc789136b2f1c3b2471d8cb24a9c38e498b878630024bac62f061e213a4b0c24904f11fee69c924d06b5168e0c4818d028912263738d88878b168c1e243798fb608be07683790d2e06543e790ef095212243fd86bd1276258450689c7149a2a345978971164a2cdc4ba85530c5241d46c9890d1256395c269822f19ce2dba4b0c96118b62caa4b0c19512521bac7418b21137e291450287a9130625dc45885758b6a1bac3d4897d11d21f0c3e3824b0e5606c45ab88d10aea137421284bc8aeb2d542ba80bd1f691fee07683790d2e06543e79203091327ac3fd85fd029624a459043eb8142429a1bcc0ed09121e542d18379032a262c1f5835912c20d6a4c5ced519390de624480ed06f1220e878898a86f31e542d187cf11061c8433e867f08a6124424a880d06f2275c3ce80d71daa12a43cf87c7034638241e58ca71569220e44e87c28913049407687cf0912264402c89d90f42068c3a385f916ba48ac2fa898b13ae033c87883ef02060d742378337222a3dac1f185c28e8f04943e144fb8792262a244c1950e8d119e6668b3a81db28243518a0b1106494c0768467007a04940ca87a1180a068c27d848908a6124496b92c1206e281c47a8a8114ca26d48868ab2940f2d7455a44fb8d463fc410f8a0725e20de427d871c9417214c504c46713b304944ec47fb8bfa2c923a3ced52405149e4b88b0b164a2afc3fd8b1888cf220c4ff80f38d46494c29380f30cb6196410f84668a4f1a8c9298c050e8e122423684910a4e4bc23a3c6a31fe2087c6028a0725e20de424a92690e8e3c32503c6a324a6119e221843920d2119c04049ff8f3e2fc2441c0ed0fb51c5622184b081db1e6c07643c59aaa106430f91851de903b68e387990d46203c35187151bc201f401e8059042e0f1407687cf11062dfc703906a91071e6c3cb8882878b1a8c38a82171bc20f142334883a12e3b8c44149e988a612b24d4c0fd20e216142208eee92c3203406743eb87be0fac703896087d70fac1ae4961824e47ba44ec79d1da9223613587408eaf03f446c46818f3e068a293c70713ce41a423344b39b2624aa234cdd916550fc60928dc6821f043c0858b58878f15bc20c895486f33a14961846d21e234e41ac835b1d86006a16cc3c71de90b362ce912e84d719740f78f2682f3154c7a3412584d603641bc8b4481b3036495c826b12e204947dc80e5167a05e455f8301059a1e841388553171e3da435f8fd6859b25c41b2830101ca1e940d1930123ae12cc1e5887f113905e606c92b904d625c40928fb901ca1e9459e91c10e4205e491c9301226a46fc446896082f33e0c06c92b904d625c40928fb901ca1e846348271020e3da458c88e5194a0c5a092cf830e42470423481791b9608a41358125157e03644b8815d24a63cc4546825306d2028416682d903b20ff41c983ab2176068c4be8309079635b41a6417984d625c40928abf1632044406c92b90f4a46fc0bc87a104e20c5c729909e82f33f6c0d1412588d24704390867d04d6036458c81250f4a46fc95c845311e904963d287db23821c842348d9f24a61e5406c826b02ba04940bc833907de0d6c02380990b4d05e690a835b079230c458c4125a3821c84786826b02ba11b42d340d98f4a09ac0ae91c108d21c847c18b19090a04940bc8cab0a4e2afc2fa8ec901b23c347f88a3b043e114c32b929f0b32161c083809b08e234da06cc26b02ba04948e084691f0605e46558527157e17d44dc805b05ea2a346ff87950f4a2cf438b91bf1f0a275c4f4809b01b20ee41f887a28a4f09ac4b88b19090a4704234872111763b1a0bcc4691f0604943ca826b090a1e944be81791d560eac19c87a10afa)))) (q (q (ReplayFast.packedGroup 6 0x114c51c8e8f02d506167ac867d030a2932079c0af016201245268487121e24446f98dc50eca1b643758a4101e6255420c8fea890f3be41c6c60114710e2e878835885df26d43c5429b86e21e2c14d896d045237140c2867e853702bc05583711fb90a1e51687d314a108b63cf8a2884271bf40f181fe8413288412c879f13ba28a20f1c73d0f3a1b5c27884d11eb1063e3c58bbf1f4503ae3cb806100c6020c042808700be03ac95080af14aa063c52886910d2e293451886eb19622534606804b02d5063e52a878912de244c11685cb02d5061639089de82d71e7451e4161877a28b2075c0eb0d1229343458a51015e02ac0b08a2106e21e3c4b68dc510ca099c114895313bd0586345868d14621a240b5868b14a20dd40b08a1882d7293452880af015602c43c7896d1b8a21946518fa3091a07dc20c88690cbd0586075868b14a20dac5168a250ca638ac0b58677049e09440b0801b06760ce410f83ab20d20a2c26186d682d71a1c876835c82c319dc127825101de006c26586d70f3e079405b807f234903ae33c84530d1a28c4344868b14a21e740758a3d06d628941ac8931147103ae5268a51015e02ac058878f12da37144328ca30eca3e8c24386d90a6d032e76f82e681832c947478b18812b2ca47478b1c811f18a48a1408b800e0dc45f64089a1061882004ccaf000f30341cc87ad0bbe30345d883990f5a13b404582a5005e20b444d83030fda2014404883f10aa21cc4ee825914b223fc0038095001200340604009811630345d882a507321eb4276882d005e2024439880510aa1fb441f889b060608246858287019605ac04781b118e5001e0038089001208245e28d0b2265030674985e2812b022c6068bb1054a0e643d684ed005e20b46008524811731441818399065e00b47068185105a226c6068bb10f5a13b40c7808b0c7a030407587ed184220fc412809506e623fc3638389071a06c405e871302d502564168185181a0e643d68bb109da3144181832f005a022c31e818f01d6308406083f71136025456088ff0796058204ac30307ee03044168185181a0e643d68bb109da3144197802d011618f40c780eb1842310433186d903c63834575821314e603941b78b0d151e02546df8e80842704bc1a08c0d07321eb45d884ed18a20c0c197802d031e20b40758b6d112a084c70641618d8e385a075c399181a1eb42ec8c5106060e64197889b181a2ec414d838d017a412c0d887ad031e38340b0837301d6207c41c8bc502d50586628830307320cbc44d8c0d17620a6c1c680bd20961eb40c78e0d07ee2c341e5816101d6208444a8213945e0dea0b0c1e3181a2ec436c808b07ee1ba459f897b0606226c8258aeb07962b041e68c5107320cbc14d838d017a05840d880c101ae3834416812f06de016c5478c0f0d422574109865905de2ce421f88ff0c6a18cc5ac80d50a0a011c00d40c1811631441818399065e30343d6818f176238341fb882d113615a4060838b0dd20a6c825838d036216c40b5883d104603ac1b98fdf167d0e2e0608569031e171427680d7005a1fb441280eb025e0dcc58685870b0611142d5408b98a20c0c1cc832f181a1eb40c78bb109da078c0168e0d07ee20b444d81bf011615a406085d501d60dcc1b2836f14222cc45608a8f2086257459c87eb0716339c78247eb8b623f7a2eacc0d07321eb45d884ed105a226c181881f104a20e43f6829b20960e341e785b102d5022e628830307320cbc60687ad031e2ec4276802d1c1a0fdc41688ff01160dcc06d8a111662423c850408b860623fc6068bb1037e1af46288399065e1eb40c784ed03c600b4706818507ee20b444d83130baa2cc45008c2106e2460414d904b1cb625741c68b2b017a18d431987e90fd620fc412887301161c4e7cb80ea8bab30341cc87ad031e2ec4276802d105a226c181904318e21fb4404883f104a21cc38982870ba22e420f1c1850732314470683f716860dcc5388367157e0c0c1978c0d0f4a1eb42e280d72462160c2cf81bc830b0fdc416889b18a230341cc830317621eb473b8c5909da078c2b281850b5a17544358e0d065e00b43f68809104a21cc38983731da121ae0c2889b181a0e6473b8c590f5a2ec4276882d0baa00bc404887318ba16c442b830311fe28bc50441858626288c4358c7b181a2ec437583990f5a316473b889b030921ae1be83130f4a30341fb8753164e1e7489541e3981a20b41fb81e313962c342dc886b10720a044ad83990f5a2ec444d8c51060628bc6448c45065d078e4ad8c0d17621bac62c83991cee1eb444d8c7b145e0616644818523fe31740f18d0910dd32260178c0d17621bac1cc87ad09da316473b882d11360c0c3f6880914b220fc42b887311fe082462e80cb03c648825c8cc0d05020e643d68bb111360c0c2b480df11fe05ac0d88b9098f730341cc87ad176213b462c8e77105a226c62883031c1a0cbc1b9802d031e1fb4404883f104a21cc3898c458ad2037c47f8b9101170f341e7808b22f12e4670b919b1722022a4adcc0d07320fdc3d68bb109da316473b882d1136314418185ad1f2e17544ad89af13ea1fb44048805104a21cc5178c011c1a0cbc1b98712980330341cc87ad0baa2ec4276882d11360c0c6008c4498e73ff470b4c5d87320c0c1c591ff05823ff2622ca5911fd) (q (ReplayFast.packedGroup 6 0x2a343c4896712da2f6c5bd834b180e0554544836102ee2a147b48e6086c310e432c92ab13ce2a2c61c8d7e82ab10e4346846d1992129c0aa84aa869739e4546843914f22d747ab872715162a2438392f085df0a1c01b83bd15220e4c540829b8f12259c6069030850f167c987417f981623ca0a1c21f11b2197a01fc03f142227e45b0814282d738ac021c745217d00fe01f8ca5028627e201fc17f140a00fc4f889b913ea27e402189ed12161f4c3e78a0d142a176447a8d2b0eaa15b201fc9f90c02010c4fc803f0b3223dc651816b08f23d32131c79d0249097e5e986a1043a0eec4d2417f82fe27e2116c05f0b96205c3d685b30b6a0a9c2708183184105fe01f804302fe28443008e3e82ff180462d816b941a1f4c4f641438c0200fc0218598816316d41c087c6815f017c6528f7f02260a543e3824b06923f42055c05f0b26329c47985cf189e2f6c628817e810f49240d140858dd628fa041d22b2599018e2fd89fc80c312a458e814b161e05d416c40558bc23baa015c05f0056166c02a405f82d6294451c8083010a0184043805f00c602ac4b18a2d0fa6322c52640ab815e28740b58a51147202ac5108049149a180461883c91c9634f45128a49079608b2055c0af143a02ac5128363147102b61e48e4a815728e40578a1d02d6294405580ad01623e2c50c848702220d940a1890e816328e451a80b1147a1e844c38a28816328e40578a1d02d6294434c80b10c12347c3e1890f0e4232ac104c8bb1d1d063e1248e4b0d36291a0c2c21d077d05ae1c68f9e815f28e40578a51015a02c43008d750c4905862fe9202815f28e41048a4d01060214030808700be018c0578c8b12c503ae2a98d26815f01840438063010a017c04180eb254602bc058816103ee05ac950862b030a293436d8649189e42520c2c185182e29520c2c06100c6020c042808700be05ac950818514a205840fb80eb0ede4a8a0c2c0eb00c2018c0418085010e017c0b592a102c207dc0c28061010e018c042805f01064a8c05780b11f4621844318c4f129e3d5452a87cd149a049436d875e830b01840438063010a017c04180eb254605ac950862b02c207dc05780b1030a1a4452681250db61fcc3af418580c2018c0418085010e017c0b592a102c207dc07592a3030a21844338c4f12263be47aa8a550f3217f451e418582c207dc05780ab04c608a4030806301060214043805f02d64a840b081f701d64a8c12c80ab01621a0c33f852908a61c840c2848b146226e44c88a1906de0da45108a25110628b20c2c0af016223146f98c4f129e3d543b18a550f9a29320b5c16103ee03ac05780ab016205ac518818f14a21a2c12f8a4d024a061413182290d06114c46589de84bf063c14342098fa628b20c7c16103ee01840438063010a017c04180eb254602bc055818f149a1c944ef894f10c63e8c13189a106d608a41e49040831f05840fb818f0d1205841b8836b06ea28845128a2d1432087c10b8e2b0ef21d14664870d0cfa39ac32c8339082203ba0b5c16b02c2082475b8d2d147108260fb8a4d0d1a02bc05586830cfa08a43908263030b255c4ef416b82c207dc12c846f02d606140768a510f1225b44328208830b06141668a50841302bc0558fa304c60dac1148a25071628b20b5ca3908da1a340b0825902d6294409582cd1a5a19fc13581ef0cae384c982822082d705ac0c2ca39225e167c50c86011df20dd46d2416b946a058473c846d02d6288410f82170102386419c83bb145905ae51c855108a605840fb80af01560dc4794896d12ca2194652825f0b2e08a40838e050e421f141e4834b06c228920b0c061010e018c042805f010603ac9518161144205ac528818514aa0a6c1048a4085370dc41018c7d18ca3e8a104c061010e018c042805f010603ac951816b14a205845108371030a295414d8a4d0d123d8432e816b14a2058451083711752106436c816b14a205845108371030a295465182ef1462111451a878b12ce20b45148d850ba20822177c0ab0162123214dc0af01621b74177418582c228840b58a5106e201840438063010a017c04180eb254602bc05580b10536130c52681850d1a28c43c5896d1b8a219465182670452122c7f584530832197c36c89530ebd0a6e14d8a4d09870dc4030808700c6021402f80831ea64a84101818e830b021c042808300c6017c03092a11f2a31946dc416b82d629543e68a4d01d605845108061010e018c042805f01064a8c0c2894f1bfe36e4520868b101d05ae0758161144201840438063010a017c04192a302d628b43e980eb00c2021c031808500be020c95180af016229340928761129a30344168b5f145208263d08a3c82d7021c042808300c6017c36c86b50d16196a0b0c33b02c22944075816b030a012452641858ea604944ef416b82d6286406b80ab015a253c41a8145027a0da40838337144a28b41f7835a82d703ac0b08a5100c2021c031808500be020c95180af0162264407e8049146228d452681250ec6253c6ff856114821a2c7f8416180c2018c0418085010e017c0b592a101d6058452a92a319de03ca0b5c16114aa01840438063010a017c04180eb25463fc405780b10d12293436e89d882c3058419b40f39d961e22075c79714aa09640758209145a03cc528878912da25946e28ca5030a) (ReplayFast.packedGroup 6 0x19d678787670ce91c4605280a125b5061e58f81871571198619985868c6f161c22390688b5f17b43888441207d137e46884f0886703f48c54343888e1982080c1011312016c5d2407b80f630d415789a4853318dc8d2425b89ba10ca002c0050e4e398c3e140059a7a24dc4908bd7036e134442d84a711ae13c43938ea9256a00144be897f125a310c6e28ced0f161d741a181e904b608e2002c7ab0f52064414c84df0b5e101c00284ba924318c439389a11dbe0b04490923c83eb04940fa49578e4244d48e046618e1a19824a9c2111925254659f8aa506ce2af24a5c1bf0f5107d60fa8b3e927f1ea44fb89318dd21b9c1c74927997e34f2490d22f1299247e76b8a8f236e2b02480c217192505ee3c0896516c60dac063817b1d2e1342116cae11ab632ac57289a7045a202246cc5cb15ca08b454b48cb8ab2044418b89a719562022457c7d3127508b618085591cf60d940978457113e3fdc4ca88f30c521c9c60688fd04590d8648783609157092c268489f8ab230a447f88e107a623cc486845706c1220e3e98c9490df2624076486b8a6e134241fc33304fd15862b0883e90d305dc5954809920225f42da85b31d3e2022057c525071d00fe01f80ae815700fc055405f80be2d62433c05f1841218e02f8ef08ffb00fc02f87fc817f00fc02f80be821f00fc02f810e8913017c2444861807e017c4a54855807e017c4904615807e017c30a43fb807e017c1fd442380be00fc211483d807e017c455444d80be00fc2264835807e3412416c05f20b9045601f805f02290a1601f805f0509100601f8400904b017c01f89268edb017c3b643ed807e017c1f6407780be01da2c6c03f0b19208601f8e50903f00fc02f8bee8a0f00fc02f850681bb00fc02f80dc818f00fc02f80c6902300fc02f893e829b00fc02f814c901f00fc02f90789013017c4b9401d80be0072103c05f040d201e01f805f250116e602f85b88a13017c2844805807e344a401c05f12a10a5e02f803f052d200602f90c88fdf017c48f47ed80be00fc7bc47eb807e35223f4c05f007e333a3f3c03f211d14ce01f805f0a651f8e02f803f1fc51f7e02f8fee8edf00fc02f8d628ec300fc6b5475f807e017c75f41b9807e06e2389c05f144d1c1e02f803f1e651b1e01f8e2484cb00fc02f826482f700fc0bd46b580be35f2343c05f17d519e602f8a1a8cef00fc02f89e08ca700fc7d74633807e3cfa2fdc05f007e3c1a2f1c03f1f69175601f805f1f2516c601f805f2091166e02f803f1e09162601f805f201515d601f898c8a6b00fc29a4569807e41122b0c03f0fd114ee01f87e28a6f00fc3f34525807e1f7a278c03f00be2d5a268c03f00be2042261c05f007e2002253c03f00be1fba243c03f00be201a049c03f00be024a218c05f101101be02f806e8823017c402440780be2db21c7c05f19d10e3602f803f10050e2e7438ac28713146455f43698e3228ea1a4cd1b1b223f62144c45f194d08fe1448d8482ff3d545998b0f25f605d43254155a42e2b5a08cd0532429044e0778338812f025c08988af077241c2089c05f007e025c0bf8155006e04bc23c823f0f1a259c4b2896f17b62d8c489879d023247948a88e3d069242946098113161e34c43008d2b0bbe17743998533131a3d0a089c05f007e2d8c8528e3d194a3f3c14a8551184a18e431887ef1022230408987e68693479465282878f06180461883490b2904663c6896f1226259c6068c43050e0464184836907260eac3d68ad88227044c7fd43698f1a259c5ed91f90233017c01f878d12ca2d8c85290e912de244c4b38f89100220445ab88b310560da44d98a83163a27bc1c485571f5e04644fd438997b615bc84e8a0709d610c21b4c05f007e1e344b28b63214a43a44b789131f122004459896717b63f3c2b68551184a35543008407216e02bc218428796022c3c71e860106c108fe3cc809782fe055404b8287025e1f4401f8a431daa12a43c6896712ca25bc62188fd12261f1c12583d306c22ca458e8b0f20022ee482d823f030226321b0c03f049637bc69242ef837e221a04bc17f02aa0bbc6f4879b0f1a3b5401f805f12de244c74f87c70f86092c56a8acd15962b241e9872b0e4a1fbc29d88d7012d0bbe3c380fd19761f52061c389071e060c061417f82fe0bbc2e290c118a90bbe0bf8ac302aa338c1c9817f02aa41c462a8ab30672035c63b8d6882ff0ef40aa8799156e32ec83880d720b62aca0aac15506d605fc2cf8ab305de2ad49158361156e1e240d48799158505fe0aa836b02fe41c41b08ab70f12259c1b487d106d62f6c5598c550672035c63b857086d31e1c44f436182aa0dac8388ab30b8e154c3c4896717b615c41b08ac301ae32ea1b0cd211ed105fe0aa836b072641a41de83b915860bbc07e8441115e05fc9158589156e072c2e2901b17890bbe0aa836b077a2b0c1c98c55223105fe0aa836b077a2b0c1dc839313d622bc55a8107156e05fc18b417780be00fc2e885530dd6260c3d48977116234f42ba4155806e0bbc0aa8a8702ee2a4419b81f70fa21e5c54681eb151505de0aa828702ed0d2e18b8345185105de01b8a87150204bc3c4896702ee17646068a130f5105de02f803f1502265c5428d4b1ba602fa0aac03705de0a1c5408787066e0ce410b821f01ae03e407787791cf2))) (q (q (ReplayFast.packedGroup 6 0x15e42ff8d4f020229d4555845706ca044447d899511221c8431386448af3243c6558e8f1c6626521fac68b0c1a051c58e87d307ea3d7463343f5968a1a2c3ca82cd15fe2c740a38559185636541a08a9107ea04bc2d08b0f095217fc487891111d232ac6e28571062e346c78480bb0a110fd61668aff15221a2c3ca8d95163a29d42d3804f0d9a15e438e8419091a230c65283f48e3b1a2c4aa858713ce03fc44645798d1615e42bd895500160ce444646cda2ba2d12306c7d3168a2c743ce915c8bff12a40a58d6e8747052c3e142cd97420b342ff8ac3163a03b401e8a7502222bb403888f317b630c46a28bd50f4212a466142cd859a0e8a2ffc3a315da15f63e98105137203b227ec7d322d90e8e57682d30b3a065445742d38fa63974437422785a617fa0d0c70d2311054e040906903420ce2068c7a50bf2115444e83a302a6089c76a81950f421a2c70e857d0fca494c3ca928301da169c27e89550cba1c7494385010b86315c0688c5716b62eb469b80a110f61b5227ec1950d161e542d387a10c1a0f8c27e87788c1b169c92985c31fe2087c3bc807d087a315c068c0d102260fe4306457d87463b543d081a3032a22740a9848522b23d5c91584771daa12ee3d0847593ba068a113c153044d0e8e22a87d30746227422a87a50bf23b5411389890f4212ec3ca925302023a947648a3b0d9a026c2bd857d254e4aac70185c30072463c05180a11a6e11d412986d48d9b0ce419d800b0cae161a25dc68b1b41089e44e822687473b543f2889d22b2115442987d3090a1b743d081a317623d5c9158477176e45ba113d1711daa209c242892922de3b5411391590c56049437587a5103a0e8c41789c105c225342858ff3249226842d883c911a20d641ad824f23de12ec1bc8bc10aa23bca1d1c485125245bc76a822722b218ac09286eb0f4a207460d8bf3105e270491589a105c225341e481b70a163fcc1ac835b094e093c46b89d723de035c25d837917822f8c1d144bb87fe121428584551daa16b475289b91c0e0e8c0dd86df07fa12ec1c986cc905f12148ac81250eba27044a6482b81be039c057451b8a361b5a063c0c70f1d204e0d9883c823f03ec08f427b86e209ea0cec057033a354237cc2e9086221e2351c82b09a113362378545095d09ee1018be8848b015c12b801b048a09ec0408441096213e42c042ff8246362a12bc05704ae020405a843704f609048328b8484f709ec157827c84af11042a084b08443051c3c48b26828f13340a3822118121e7c12b422184422c7c4098b2912522c840098b031372095c3cf8af3028e088458f8813165224a459086eb00262c0c54289b703462c4476a8d2b18361cac24c8a6910c20bfa24cc1db02590bfe3438e9309850b3e39584f084af2c8c6988b108027204c12b8ab704422c7c2b28147150a2ca42548b1114863b5424c8b25059e1bac54f88f51a761f0c5b88517106a004a167cb290aca12a40a38221163e2c941bc86f884af0d045888ed504ae2bcc4098221163e10ac2b289b7165212a46b2882d19c22c840248a9e84af088458f82571642204c4f88b2884af26442b28257020e051c570822f8fa631a41178bf084af29a45888ed50aca290c1108b1f136e3ecc4798cab17b630344878eed24fa204c59484a91a1e20bc2b487df0f59051e57087cf028e12a412b4147828e29a46a786ab164a3e2c6114147825e051c54f903d00b61a8c44180490d32392c17a83c1059e0bfa351c6a31107220c57046a3956e051c54f8b11009234ac092879f0d3b261c0d14147844204bc189869d164211dc55b869916222b844dc8ed500b6051c69582290e4222ec72a469d962212646458b2484af1264351869d1606095c4c08913164a36dc3c38af31c3630f234ec69d09991be62408af28d3b1a7453486f924f22bca37cc8130aca088437c469d8d461a7454f8b1104422c7c76a89f51642012459289f98dd62e7c3d449f584422c7c4f8c92909991a7634e86a390262ca234ec69d19b62c4234ec8e912fa126412bc221163e3794592422195c21f3c3e98b29164a088458184a90d3a1a8c5ea8a9f04ae00f45348b111daa336c3e18bdb1103243444046a38d3a2b843e7822109521f4c5928b2901da2bcc29e879f16460494739469d8d3a2b8411087d31daa095c11786a317a6087483487c31c3e049212bcae11daa2c443e7822109522c0c3e98b2516522bcc64a8d6f0d16095a34ec1a315c21f3c11084a916062ca454f8d97141625f44bb88f311d22c4476a8a4319b63ecc4c3824b1772346c7e5850884432b843e982210d163252110cae10fa62c9458882211a622c8c1f0cec91c210ac607f833884432b843e98c9516223b5459282b107c208840d143e18f86261c3909135156d0ac657087d316222c9460482219a62065e3cf8b2282571a74166812b1ec2261410987a30abe04ac7b0898504420ac4157819707c239020cbc69d1c76065a4f6c525126127ae36d8e3693c3134442d82388abf157c32d42138d12084a4e6c9cd088e027a4efc8fd11e505960b28f7309a526d644284f0934b06ec1fe491b8bf2170c76a425b8806137448d825a931b22fc26849838796068a4b9c06f1171258e04d8b7f1c0d256e2ef8620926f16843ab44bd89be12f224ec59d09391efe07e89ad0f7e44da490c09b0b05) (ReplayFast.packedGroup 6 0x4ec0fb8bf8806b45d43e183c90e4e0d6c57b8b15020e00d46b740cda5061e9486f8565032a290c0a380d1000217648ba8d2b07920d6c0838fb3027e11a2054c5d90f4a33e40548d6524bd000600080130f4203343e98b86819b034400080130f3a1e8475540018bfa154c00085d9019a05a42b7841902ee49fc16c4177993a480a0b4c001019a17f42a985d90f861c84786845302d21b641e341698bfa092c3e187c70aa6176440b8b4911ea25dc28988b10b6a06c4278883b156a3a7c2b8814b817a06040b440cd8bfa154c2ec88e511d222c44be87a90f5a0a9c2da81830b6613843e387c3049602c40d886c10a26068c3cf92a2800300042ec814b034e051c2a985fd02ee03344cf8ab115722aec1168a1f11ca23a46f78c810dea1bdc45884070f8e092c2da81b109e103362fe85d91d3e068c06688e912fa0442066c5fd0f8617643e985fd01521c9c0664177834e051c0a580010fa605da116cab116e62ae20bbc22d0cc617f42a985d90e8e1f0c12586bd02ee0a940668abf11ca3a543b742a58bb21eb43d482a70e56012c7168ab915423a5474e92a082ef17f42ec897d130223a448980cd1ade26ac0bb8af4845b17f42ec831300921d1c3e382a5045a26044898d6f15621e7c4c1422d809608b2152c5fd0aa6176406689c7157e23a4404422d8bb21e943d687a9054e2bd44dd8ab901d616320d3c14b0f42068c0d380010bb21f4c0b18ab109022afa0d3cab90f42068c0b1c0d11d3d052e000814b00261e845c3414b8bb2154c2fe8ae315b62dcc4728bdb11d222c4486897d0b6a18843d487ad034e0a9c12589a70d8d04463cf894a8003052c00081110fa600042b281950dfe051a088c565032a051c2fe87a50f0e03b41bc8dab0222057462d89bf10d104463d29205060217f42a985d9255227940728cd925163fdc5ef8b8f08422f6c32082a5074224340888b2e8003052c3d2856501a200043a3837913fd00063e986970002034456f8eaf11c61e8447981470f8623c452940018d2e198c0a584790f4a159406880011d5e0de43d08adf15c62ba40a38a4300961bac4be8b49152e23d45c7904d005a037c48140018cc617643c3804915be2b8c75785510f42051c09f8a53062e114c0008f59037e252c5a48a97171e25f406f904d1205052e0a58163045a0f163d08147074717f43e9879f0e8d058e93c816285b31f4c032422d8346052c7a0897d11d21594525890d11e60c4c35785d901a23a7c63b9187078a2ad20a5c14b0aca49e411681950f42068c06882d90fa6012454b42d993623ad42ec8e9f157e27e455c422da4f2052c0a385fd045a1f4c3e180d90f3e17f40d18eb51d3e2afc55c893d156908b60a385fd24f217645308aaf11962b7a0a5c03d02961f4c0b187d30aca17643c38a61155e2a5c0248195148603441168ade82c70c4c2ec80d11865052e3d287db007a1abc06882d90296058c5ea920e829715940ca814b0a4d0b662b287a502fe498c0a5816282ff2f4c6de844320d1058e52d8a9d1526238c4798fc2829717640a58a5d156a238c4408d2a829717640a580e501ce299c4718d2b1d2a092c486872b0aea18820a5c5d90296299c2a888351a99052e18085d916e20d943d889b30842243c6f7839f0223092c41040958f3a051a030c39d0b35005657687d3002a0254030811101571e8424c837917e1025658e8015044a2d140308b0f02222ccc0a3814b01561abc2548ccd167604fc6d68094827f23cc5ed8d550ae2109440840ab8296478c00a806106f22aac587813f14ea039454881111666051c58e822502960dbc05584530d2e34041d1413f968a051c58e846713220182086d00d0fcd029e12584f080c3029c030813f02220054587817515fe2ccc58e814b0952359416c8b3b08a6332a053c11116662bfc00a813f014e051a030c16315fe005458781111666018454892fb027e051c2a98aab0952382a030c06108ee044497d813f028e2bfc00a8b0f167647340868b1c82c7018408892fb16820054587813f028e154c0ba8b3302fe2cec8e6816309fb24ac2b3911a82ff04fc0a38aff002a04445998049014d04fe00a81110932214c00a81950092044461f4061958601843d0813f034501867bb8015044a2c740888b3315fe13f45618b0f028e12a40308d6508a62cec05380490d222aac8e58f59060205fa27ecaff002a044459984fd028e2bb43e980a7814e2d1227ec015022212663ce8f6282ff2ccc5a092fb1f3205fa053cb0f0952029c2ff42f58a660e3a166c50d098639b200acaed0fa62c748b6801509322a443ed903d00b60bd427e879f0f42049416644fd8d3a2b0a17ac69905e912663ed8f770f0e1f0c0fa879d22da1e1c58e8f770f8607d45a2872b0e5a1c8412c801514ea044459989cf028e184c24c8ac313722bfc6ca84fd012a0c5c22981071a7e31a45f889d71a6e026c287c4cb21a233fa27ec8f71956371448788550dde3a3224ccb1d028e156412c80151eee0d043cf888a87eb10bc32542cd932a051a00ac111002a353c7c586ab1ede24ea00acaed1a9e1f4c27e8697163a12645f887a10f3e051c00a899482232bb427e87d3163a0b3457f811115220fd4561868b0c1a051c5a285790bfe353c53a845711ee265465187210a1e285a088c3f515861a2c3068147163a0b3457f87d3168a)) (q (ReplayFast.packedGroup 6 0xa340a38b2715e61e244b3800716223b546188ce71c86092c40942dd8c920c843d542d7959a001c4b38220851b2c8403c80091599093658187a50952051c5938b11195a051c593897d0f5a0c8c4738d4c83c30784185834c83870634400419b8c522c7c3538e148253001c5f640d3828e1e34593400b8d1a31bc00586fd0e0a0e2a05cc28d0721002e094868d18de1114499800b16fa02e452780d300fa4a1c07a879902de4be2069c68d1c2a1114499800b0b3a034c3ea400b8d1a31bc0948719001611143858917149e24cc14686690336070c126846d01ea02e42f587a2849b04a434684450cba31bc5e791110ed225a20e1c7a102de4be407a817101aa070c1c8419b8e8a40420b7c52309a9002e0cf800b017104a63468e150b3e1674222865d03ee31bc36c8479078e1c2c38c86fd06ae0b5c10b81f103de04a47d5824d0f420b74663861302de0e440cd81c887c31e8476a424d903a488c12642d7878e1a342228f2718de2e0c38c428d85ae0a321e3c68d18de1ed4346838b9c2a16743ea424d95ae2a5456c8ad31596297c4d1824c85bb0f943468dfd05ba31bc36987670e9d0e26929809b16990d5e346886d088a24cc346865d18de09241278ff51c2a167c02c8b4d01fe026c9838080869f0d5c52342e58e7a1df2171c96f1226069c7c4883c857f310c0d38360851f0be4277809e84cf18ac209412da43e101a04ac62918da0afc4f040678712019c043cab519162aea033c38b071248ac55a806700022acc04a8ab90dd6021c4dc8ab0810f06940438a79025a29744cf8d2b147e1cac396814710c2130c3d08687155902560008ab307122abc55a868b1a622af41f08087156a02541c44067955e0d3c4dc8066812b2fc43cf83c680cf14645578ab1012a019c0438a79025a0a3c5498abf04ce2ae44f981a3156a1e7c1fb42678a322afc5588095155e14f40968a5d0d16019c0438a79051e2a4c027899f24561d04114826b083210fc24692db118a23346518505181a1fe44888c5904ce0b8c33b4095955e019c28c8abf156a48ac29e812d14ba021c53c804f133e02543459253076a114c2458ca31be630ac488894f04960b9433b40958a322afc55a8ab90dd60fdc51f809487ef2afc1e3cd311579021e1c4838b0ea62ad40438ab90dd60f1c5588a3f07ed0f1e000903d1565021e0008ab3078e1a640438ddb1561021e1e38753156a48ac0438d6f0af20fde1fb8146810f172c0a382630f42021a1fbc2631a550f1e55d8aaf0fa62afc6458ab4869f2acc0008066825b0d3c2d083c7155e1f3c3e9812d0d4a2104902412d825a2a4c1fb879f08e90fde1e383f70d162ae40968a93155e26445588a790fa62afc55e812513d50fde0968a9313ba068c3cf834f155e1f4c2d087cf240a26245588abf15862af46f5811d028d04b61e3834f126e0fdc2df812d0d52127490243f7869e24dc55c80fd078e16843558841157e2aec314908b0b0a17143df841916aa2b0a1e3cd4f069f2acc000838a8663243c4be8def0c3e1ea43d6856909ce1f7a16cc447131500e601c8390854b08f442d841084eb024c43c42578b963612126c7e106e6259c4b788871a5630341988913073e1cd43998725003e1faa117c2572426006a116c4b70b9e16ca0d3c96f122639d20c3c77307f9007e2ee801e8307000456e87a5198a03aa0bbd043071d03ae5728adb01a22b7c22f80eb03460fdc47985991bf23aba075c0eb0f42051a075c00115ba03ac56f80d10b42298456d8ae506261e1c00c8f0111b230c47e288f3039a0fdc0b4c24b107903ae07589dd034605a4362814682d312ec075c7a513b503660008adc81571a2c12640a98396056201ac1871625000601a87d30001004e3cf8dfa800300d400085650152004c0ca87a10092068c40e834f093102a64d380350ea617642a985fd01520df405588b10f8e1f0c1258e930b6616d42898167070e13c442786c9081e1dbc31a853a8157176447289770f5a493c1c98b78815317f42a980010682176404c88e512ee1eb41c980a916f22a5a054c5d912ee1ea42b287ad054e242c47285fd0aa6269c01a8f39190a3a747458adb084e18840d68862813322c43e387c3049616cc2da81b10a2620f201ec5751b0500d600080d1006a02640548565032a290c2ec92030f863eec0558565032a25f44c088e9122619b46b7872715ee00f45d740a98aca0654521814706821e946d590df01521d1c23c824b015625f44bb88e919562ee43368f391a3633340a640ab9e821a0204cc099000200d406c87a522c62fc204cc001006a036404c868b0d2e2fc43d08147015604944ca8ef28157000401a80d913fd02663d287db00021e942b2803501b20d64127825101d603b44c880ab045e051c04c804708da19f4390899516322dac3758b128133026413a8721037e26545b540eb8002159401a80d101b20d6412787950b4e20740d18c690ff641942388cf281b31e9412487db06b21a64124852921e100d6000803508ee15943d28379006a000406881690f8e1f0c1e4872101b20d6c1ac87fb049e1e7483281470c26132c238852d1e1a14bc0758d3482d31f1c2fa85a707923014066c0cf06b500d600080d10f4a15942ec8195028e03341bc9175006a0f2457d89c7166e05744b88a8d163245941ac8d9b0512337402787070452) (ReplayFast.packedGroup 6 0x51c5938b11062626dc04780d312ce25b44b28c0d16c632941c5819b04b22f54566830913ee0d5c609843110ae0834105863904e60a0c52181ed046a09bc590420b93ee0d5c1c78309100a0f920cdc147164e023c069896516c60d04542819b15e6025c33d820b0f06290c1a8800b04622c82105c341028e2c9c0cd8af3012e29a40698965194a103c588419b950a034c4b28ca512ce023c588819b04160f64143814701a625946528b271622023c1c58b6312ce30344db8c1307ca2b341fb8a69081f3b546ad43f78756023c3d28147164e47ac19c8b030952035c6b043e58c0627dc1ab880687b3051c593808f0716034c4b38c0d162226dc3c18a430ab61574402853b07b247ac56689f706ae0e3a1ecc0d312de312c4b28b6312da328c0478341162229a433d8b75009e40ac811901f09e1082e5b18341061608ac31c881506a223fc14183d883372a14069896516c6259c047834116220c4c0fb83e5041608ac0f3835111fe066c1ecc67b148647ac566420b828e2c9c04783f70c7a26dc1ec820b100a21421fbc6e90546221a1f2c30919262b321ecc1f7028e2c9c047838b01a625946528b6312ce26dc6098f4716420f1c36c86dd1ec22c921e3c6031b0a221c2ef82a3100d0e2e2ee86e71b090d5e374839b110d0d362e2894a808f011c69b41df83be2c7a195cc0d05ff405422642e797260c241e5808f028e2c9c4db8e9f197a1e34303860512ca2d8c852881f0fd10ae63c6896718a230348218203071e348c3f39142854b0c0485242a18e6218c44e48ded08fa39ec0db883c81a7023c069422f87b2257a110c6f5080d077e12f8a84828b051c593808f0f1a310c3d289b709520cc2050c08f028e2c9c76480a114d20884838875705320e4c2cf844725ee338a050ca8501422bcc0a281f703be41a419c80d7045d077e0a38b27011e2a140508af3009e05140fb8bab05ce1e344b688651d820ae40978341136e13640ef82a119c61714223858701ae0502150c2e106260e4c14f81bb1002101c2828e9309e1077e26c807f057207dc0a38b27011e1e344b38c4f136e2c7c11181df0542221c5cc829f05490a8615086eb0df10b9e3c6896f1896168c22e4145809e051c593808f0f1a25bc625896d1946259c60689b7066e324c19d91a507262b3406b84d90f561eb40a286d90c3a186c7b384190f8e1f0c77e82970cbe2c7a050c147164e023c3c68967181a028419b833b234a0e4c22087ab0f5a1b642e282e70136197c36c8b1f037e1bac263903f16490b9e5888147164e023c3c68967181a324c56689f7234a13644b2812f1e32077c36c808f028e2c9c4db8229049e2c8432f8b1f0dee38bc314838f0822118440291390a6d02860a38b27011e1e344b38c0d01420ce41c990690f5a110468b40a1814207bc1ac82bd879203a66188b1081430ccc0978ec9013603a414c821f1cf20a3487881bb214e41ec0508e0706bd0a362358c2e81d310dc0fb8147164e04bc0478b1f044603a41578b23037611ac73341bba1e20ff40ec81bb1a6d08be0a38141164d067660e8920823f306c26185b8811f047c0a38b27011e2a141ba819d04422c0c3c48ed503522c42110c147164e2c7c5708a69136e47ac8388acd20d2136476a878912ce25bc6218c0d122637bc80a8e93049616220cec147164e023c5428ae106ea29a408f819d072641a414d8b03044203f42238967181a234a0cec11f028e2c9c0478a8506ea29a43d2833920e2035c5818d7112460882047c11f0f4a023c58184a9033a2c7c10e822112ce2f6c60687ad0f520e4c36c91450656197a0cec147011e2c9c3c48967181a1e942548ae10f521bac59286f50dee051c0478b03164e1e244b38c0d1a222c8c4b7891312da2dec5ed8c4f0f4a12a408f89b70f5a0e4c0ce863f08562bcc01b8a6906da2adc4ae8b211fca27240d382cd0d6e11320cec56f0aee035c91f8f4e811f051c08f8b27011e2adc1b68ae114d247ac566819b930e2c42047c19b15e6047c12c8147164e26dc0ce8b250f12259c4b68c0d1b8a08bc534808f15c22b3404f89f719a213642188879051a2c7c798868f139a2c847188b22851b14f43758ff319620af4173422f823e10cc8388685163d067608f8147164e44ec58f878912ce2704591828d1725066e08f8147164e0674534836d15c22adc93b809f163e01fc0cd8b250d5a0be42a3822f03ee084417f8b210c52350c14686d9159a1df41d583d71c720c867388c9085ff027475e428d823e051c59389b70f12259c4b68c0d13822dec4fb901516463a4c4ae8b21049b18a44e4844c845f051c593811f033a29a4570836d156e027c0cd8b250a8e0be4356844124ee2c7c19d833704f20e4c120809b0f1203cc4b38b23181a1c0426387ad0b8a140a0cdc147164e047c570809f09b249dc58f84790aca26dc0cd8acd0f121bac6e989670bbe313c6068cd10f5610441c988b7066e07dc727419d806e167c0ce90c08337047c0478a690b3e26a2047c11f028e2c9c1b68ae1156e2f5464983d71c962c7c0fb808f1641047e0a38b27153e0dc41b38373150a29a41268147156e2b8454f8b27051a11e42cf811f05fe08bc59282450d361a9c5908b1f03361bac3c48d032286259c10287ee848b167c08f82ff048908be2cf86ad045d0bfe0ea82fe851b051c55b8ae1164e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c640f781f3234a0cdc03f83ef06b6049c4ca8751024a04ac10740ed8b3a00d44dc814f0f29019600a8601006a068c2ac85cb1a561c9c39589bf16561bac0258977116230c42da85b102ce0e1c2f18ce4808300643e782e7008211dc0208065002a006417387d315f600d40d189dd153203ac57a86eb01da23cc61892bf07921e741ad8d0d011d03b662689c1011e1e7457c40eb80323b243e9868b057a0a647f88a3b04a2111c8538b4d09ea0e241998efb08e206ea032c0350346076c40e404195ee00643e98c8b15f5006656f82e700ca00640ca80eb0081006623b801880cb006423b806501da04763cc808e81db03ac1954019806a068c00c881c81d700d40d18019103a03ac23b87cd069e0052075c7cd002a006408e40658032005481e80ea808b011457d401983060064076801501a20192076c01901d9010676a8f86803300643cb8040869f03441a7401980321e5c66240198f2e0054068818306262b943ce808f0b96269c56f8adb003232ac198434f806a3aba195c5fd1f0d060e0c1879701da060a173c06705af00d434e41db83b61eda15ec68b20663c3a156c9d712c641aa138c79d17fa023a129c79d011d00d61e280348473185469541f18b9609ba01ac03515be1e7c3d082bd011d05be0f882ac81b323cc00c4099800202aa020c0d9002900d604c8041006a05bc13886d90472002c3458955087e157c3a0871104a508e63cf8271037e08e2138c26f04e21f4c04c806702de09c43e680151b8e17f43cf8a9715ce0c043078ade84e30b5c137c7a1011d05be3cf816e830701243ed40358f3e00d40b7c79b002a03440248746806b0f143d0816f00823e2c137879f0132019c00a808f037e205c4be8035152d05be04780411f160264033826f002a115434c879f04e2245c0b782e70452373c54b830115ce2b7c2e5818311120d4c44f42e7801619d470242718fb609be3cf80ed8f9a1e640928d06806b0c04655808f006a2b7c2ac845711c218ac537404184de010456e40ab8f9e0052020c7d30132019c099804101562a6c18087a114862a043cf8b091616417c0768b0481571e6c024837880832c043cf8b09008201246988b0a8083026403387a1148604cc540879f16122a6c18080ab160a18ac82f8d3b16160104654426b8b8e2b720c1c35125622b7a095c50109e61b5a08ec183152d02663d08239023a02643e9879f024a023c068899511a9047604c86c5011d03ae0758a9681331e9404782710132002c34591030f3e047494880490e82093c135843f02561b64387871901ea05c406a85cb020e0d3c05c83930f5e25f4655888e823b09c4005879f0fa604944ca8b19162e04745784099811e0e8c04c42d78f3e0fc204cc08f050e205c4bb834106fa11542e58adf0ab2026215ec60900c90a1e3cf81be84e31e7c3d08271002a00047748f1b000247c2138c7cf15ba09be00082398f36005211ac1a315ad02be25c84b7015d08365fb87c284170d74406906a83db101c46d4147847207a40088cf0828b4474601408f811e2b82069c77f0c8632ca053c4e3085d02860fe853681230c1c29b408f811e3b54125408f828e05145948b27011e034c590878d12ce30340508a9f03da3a744db8b23003e25e403788df086221e4208885b014e101c0038acd12de244c4b28ca512da2194174820b0122181c74a81ad0f8e2adc31281b300f214fc5428f2308fe1664588420b834a181427841ed81422a7c0a28b29028e2c9c047878d12ce001c5c941df8c0e41b43e141d984060aea053ced5028a2ca40508a9f028e2c9c04780d316421e344b38c0d18b23a740038acd12de244c4b68865136e1f0c12580a71d2a06b40d38ab71e8a189464684a900f210443ac8af3150a1ffc42d800b1e462c7c15c8052814f051c0a28b29164e023c3c6824b01422a7c4b38c0d18b23a744b78913136e029c29a84070bba187a053d0b3014d06964b38c0d071a1f0a0cbc53510c618920a2ced50f2e2c8c69e8ba681a7034c594879b01a62ca40508a9f159a0c0c0a38b27028a1e5c591872f0c62263c3ad8e7b16963a4c673898d081505160508acd01a62ca43cb8b23028e2c9c3c4896d16f6259c45a8631103a13fc3978ced101611f45a58e9304b216c45ae89e103d211643d940d381422a7c16b80d319ce25b45bd837d028a181c0cb879f164611f4676819b858a20f20cbc1450c0e034c67380a1153e259c6068e9d136e03a4278879f1646007c4bc8406828b39ec0cb411f84960b8a074c3d118bd02860748b2101422adc0cd8b230f3e2b3474a8ce71e922c940748b2103da2ca40a38b27011e02843c6896516c625b45bd8967181a2adc4db89f7009a0cac0ef40e983362c8c33181ed165202841738ab6814307b459480e9023e028415e8e4a823f07b40a28b25028e2c9c594808f0f1642cc4b38c0d03362c8c4db8b030952069c08f8b92828b03a40f68b2903362c8c189895d01423b540a240e9868207b45948313136e2c840698967188630345888ed501d23f140a28c5b0662092c1e480a1164a177412f8b1f052e2b3441e83ab07ee06940ec8c9083db066c7c740bb817614ea0cdc147164e066c58f878912ce313c60681ed222e2ca20cdc19b156e2c4435e83131daa07b45948d2b028a09c489d80a08337066c59481ed962234c45d3419b8c7a) (q (ReplayFast.packedGroup 6 0x14ec11984a68a470c4c1b98467000e29d228cc24f10d90bae30881b51c8504fe184813e80ef182403b40cb81960baa001c305000506a630081a8822b117c08a42ab87ae0aaa0e9c55303a5001636e80048a1f16b43d140238b5a008a010c5ad004113fe2d685f089ab16b426a44d78b5a135a27dc5ad0c25023e905808e8993132404744f38bce023a271c5eb011d13862f4808e898b131404744c18982023a09fc783104902662ee809880ef156409f4003800601da152c36705490096012855e818f0dac06344239abe108a26dc7a5252d0a5e7898296851f1ab41474061873601820b5c69302d513366a3815c89971b848e444c7a5d60572058c0b1041d12ee3508722845b154c11644b7805a20aa087cc15021d01d634d8074895300c44074207805e081a24ec7890469126687887fa89171a4c26644818d4e498223bc5c716e511d6810820e88d33f340924467a24a08d222ece59029d11668c080c4889739240804449980e08d2221cc9b041d10ce5e5820e8293052400a44139cb609421fbc7450051048e76c8389152e0dcc53083f715ca104c574878912ca329422a8adf049234c45738433020e048c8768bd10b3110ce1248dd4884f1e246bb88ed12ce25bc2ef85dd181a244c62c824b035a1622209c3891db22a5c1fb8ae504920dcc53080290e8a1154643912287ef11541fb8aed1cf604e2207c1ab10790fde22a8a970f12259c1b987a5000e2b1447582be87e3170c047412d8a7a074442188450ffe0144298848d0aea138c394812c87df1e2422f8965194a3bfc80987370e721a8a1f2c97b088a167c501871887b3034473d81a285e31df41788162878b2b0c64787a88003000480343a3800225421c4c0010d610e1e000891e86f3000449341558002055202fc00100bd0d8e0008906804f000401343538002231a1a8c0011f910d3e00092e4865700047be42e78002112216bc0010ed50b4e00091e8857b000486742ad80023f02131c001197d096e00085a484a30004547420f8002272a0f9c0010fb9076e00085a88347000459f419580022b020c1c0011685059e00087d482c700043ec415d80022d1a0a7c00115f9049e00085aa824b000458d410180022c32076c001155103ae0008a7281b3000435c40d180022ce2062c001166103061258508816300c44d790fb136502ae2e58aaa81331bd46268b49121a136c30f40859dba15640628fed0f0a23e42da406781362484225858480cb199c3d6406388563702024c00120722baa020c001264100d62538948803300045a38b1d1eee2d842c9401595d60006093801900021f3c00a804900ce023c03281db02c6010423c847701d600d458c8085162500d6033808f00321f3c00a85cb006a03640d1855900c623cc60688fd01622f12031c065000201240ed804108f2026439085f50032018c23b80eb13ae026c0338613011e058c747831708a6041c2878d36813303643e140678f3a018e0b180d90e8d012602480ab011d0126024806701322cac58a8163166e01042e580628133019c58a855900320194000804102c62cdc29e80d90aca18f449b809901da29b45448015009e172c857890f121a37cc47e8c4d1ece408c2d986dd04b502ae0338b1502c62cdc6988fb080cf0104080845f00321f3c00a80d10cc6019c055804f02c600d40d18c8b138e1c1c4bb88c30a6203049018e930496130c3ce86b5011e0e6c5e240c18082040422f80190f9e0054068816319563c0c13180c0820300643e7801501a2058c93540ab81b2058c62d897080cf019c0b18a8d01b2316a033c0670cc600640328001013202ac0328019000202640b185591ede023a055c16301da437a033c66300ce03b40b1800100ca006454190df01331a940804067806a068c61883c90796019c1ac822901da005406880411b6a198c0b1801900ca0004645925f24062734546400180321f4c00c87cf002a00045808d2b024a1e7402084790132057400a80ab00022c143758a371b022f9a055c09902ba03b400a8001008211e45e08b0119162c1c0a7808f0f3a34c458440998032026400c87d3003202ac020847917822c2c53289af00ca00d40d18167011e2f9c51f890f121a1bac37986f11be6303458289f708224a0c45b91091501059e0ca8065008211e401a81a301a2169c74f87c71082301427d806682c71f4c00c412b8fe63472032c0190f9e00540328035034604ac03384771039053e2bc8d348257034401a8e9f0345019600c87d300ca1e7490180d980321f3c068801480cb00643e78019002a1f4c04785cb0bfa010401a81a300ca036429e8c8b1f4a2a7206cc041006a068c5538b19000e0362032c08f0b96010401a81a315462c5459b8007121a42ba024c0ed0029010600c804100920264577404980820124032812780ce00d40d180190f9e058c00a4065803215f43e987cf032a0054047800116022c1c6668b0a80930104093804900321f4c032404980321a5c3e7812b0092440c1bc412b80321f3c00a8001160200d40d183631039049e03380ed002a010400082d7160101963e78015000243ba020c04100ca26e42ce80190fa603b400c82d321bd03b63e7801880cb2bc4020c01905ce01043e9859d18fe26e43e780ed011e049c032815c824f03b404780190b3a31fc01a81a3207a26e440e87d3055a) (ReplayFast.packedGroup 6 0x112c1c38df5024614bc5ca80a9014607542a5854d09f2015c0ab85f9038a362c24a84a5195a243c68f82532576480a0abc44b1bea055c083914921d60fc20abc44b02ae0bb406b8837121e0fc44748ee681532e54297844b1f2237d41f1815b0a3e107412d845d0a9e1e2427c896f1226347c1f888370c0202a4476441d82b6147c225852f172a3e441f183871bea015c6ba82ed8896347c300856d0c4a17140e591df07e1056e225852f172a3e441f183871bea048c2a5854d0036185c03f84f900ae0bb420e910f094a1e240ad896f106e244c68f83f0883b0e1c2a6854b0d4e33221f1c10707c60d9c9158f7f1956243c68f861f023a31521f1c1070fca3dfc6988cab0746243c68f825287b715644ca824b1a363e347e3898c872325b46e28967116a313c2b284790e4a1f1469e81b722e218ac36d8647046e2e2c28584cf058226d21b8c31306e2104a1bccaa3154a283c54e43558d4e375a1a7c53711b90c361e884c286170d9407540c1883236c2057ce79250a1de2032c1a300ca149c0c1837902b901961a78065034602bc08080c1061a1b6406286890cb2106415681250aa2355418588e4861b17642e3811d02b90c2e42786bf0f85098e3cd82348463092436a416f855a1f1a060c17304de005411a834f018a02bc0608173034603443188001020205bc0ae85270bb2097c07682d720ee25fc2ab85550f861f1449c86070c0a05f61e684a700be235c24f4173883a068a060c0c1046a09440d180d1015e04040328173068205540be41af8fa205720bec6311cf623fc3038605125611f4398883c82e7030411a8251034603443188001015e0404032819517fe05562a9826e818300040aa81a3018205be06882631cf5030605781010346057437380d1041e339c5db85d90f5a018423e40af869e031436c80150182057429380af01ea0004695812481eb08d4005868901c603d417c81251c76261c5a8819482ab2d740ca40f59ec208d407a8217103903d634480e3122e08d440e809b0ef502be060815d0a4e00541a780c500ca1b6408b80258d12038c48b83ad0016068c1078125004a065403d8bd5015e0be425d8e2701da38ec0b880f5047202e406a8d6d07920f6c0838355207501ee00589170d12038c01286890cb23d84005807b232216441da407b814a1d0c43d867e804b0eb47b0868907ae1c44012816f072205cc0b8874525b602045e7851d00f5045e0d1841d04dd044e11891b281c710fc32c40dd9b8e0472060c1a30ad20052057c68f1191019600a834f018a019405780dd046a038c0ae81010bb20c0c0768309062204bc3c187811b2623cc4868e931f121e0c09282ad01821652071c235060603b4187830906220404097820f077a32ec1df80d7042e044c1ff853b10520494156811d0f06171c6a688e5194a22c47bf85b5035e045a06ec79b01ba065418080ed069e031403283ab17aa1b644808113200610f432c8251015e04043c187810346057429385d909660f8a06ec26f0f3602bc08085c700ca0ab40928341025e1e0c3c081a3041e057436e80bf11e624340428f7f04963e2468d8508815f01943c1834f018a068c10786d901ba055407191eb01da0c141838125055a1e6c0ae85270dd2172c057415581ba0d3c062806504de038e11a830301da41c407e863681bb019406e84e109e609bc11a8ed3060603b206ec34f018a037411a830301da0f0c28740dd8b8a01943c1834f018a068c10786d923d603b41828307024a0ab43cd815d0a4e1ba4057c97b0b1a053c49880af0a4a16cc4ef82c280cb038c0aa826f03460d3c06280e3032a055418080ed17aa094406e879b02ba149c0ae85cb0dce1ba418080ed061a0c2c1848783041e1b642fe8331125a0f8c51d817d015e1f7c03285b287c71a242b340dd869e038c0ca8301061605540758783018a068c10786d902021e6c0ae85270dd2176413785fd066223a406e856f029e106475c41698bfa0cc20a1c5470e29038e0d1857902ba1ba41a080eb0f06083c07185c5028603b41818305060e08d413785fd0b1a02bc2d988fd121a395c7c481690f8d050e071857902ba149c1a780c503461b6464f825107c6050c7648a3b02a61a24279841d9cfa03421f1c5c502ba03ac3c187810346083c27f810107c609bc0a982351cf206846c98311061e053c344890d125603440008e570cd61cc428340e38af2057429380eb0f060d3c06281a3041e1674076857d07260eac1dc9069077608d473c8311061e053c2d081010bb21eb44be88e90ae215bc071841d13d916862238661137916760d1815d0dd203ac3c1820f06060c14183823504de172c2fe858d015e16cc47e88f9121a26043e18e57071916360ae878318c225dc3e188b11b0d15f61a780c5066e085c19c857902ba149c0d1820f0db215f4287823506220c3c2c6817d1c3224c41ff85248b1b0cdc19c8313041e0a642c681010bb247e447482ad0661163610b809b147613143bb90268afb0ce463482cb242a0a6421e90531cf20b9a2bcc1a30ad3098c3e88d3d0305159e6f680d08abf30ec278453f89e223443158b8119e2102440545358a661f12294c1071f6604921a7c63d01ef14a407b834e8a63068c50780d08a5b167c62345298346060c36d80c48a4f068c36e818288cb2c740ae811b161d08ce23288bd1182))) (q (q (ReplayFast.packedGroup 6 0xe1c71380f101f61c84028836707120be43be87d10a5e2aac3c4896712de303448987ad0b8a161c2238a9d0fca39bc096412b891601d207dc05106ce2d7454a80fb0f362aaa07dc05106ce1e245ae8a9512ce30343d287ad015609ba050c05106ce028455580fb053e01441b380a115562d743cd8a9481f701441b380a104662aaa050c29b0895020e3e18d570c3d0036041838700a20d9c1c4819702561f44555899b02ae116417c81f508ba1b6409782590f12259c15e8c4f181a1ea43d58f131a1e17142ef844b0142106420f80fb0e060e8c7aa82a3040e2004208800d04e6261c40d40fb81f6161a050c6470c9e18bc151820681070e241c3819702560be402880a10e021c0c0eb808304e102861c4819702561f44050815d02ae03b410784590db204bc02883a31d4624945bb8dff122625fc30a90431e263a743e2828587a20f4c2c440a187120e1c0cb81570256014407682f903ea053c22c84290fa205741078125055a0284487890d1956303471e90431d3a30c41258407068a13c422d859881430ab40928389070e065c0ab812b00a203b418082f903ea053c22c841f08521f440ae820f0db20a140e581d712b61c0c1d183630472411c4708dff082215740508648850b0e240cb812b055a0a146438186850b0ab40928389070e065c0ab812b00a203b417c81f5029e116421487d102ba083c36c812f07260fe43d587c7010625f44c0834507a20f4c3808dff1956244c2cc83a31e6e1d2c2ef858883eb015c356910f056609fa0cbc0511bea0c2c076412b82ce1e5c0cb82dd029e060c0ab805108b243d4176877f01da1b641d181f51eae3474095894f129a07f41028dff116a191c3678237050a34f2176c167032e0b740a781830db20bb44a68d1d0f2e07d2176c19702ae0144076830111fe1e5c1b142dd832e060c076815708b21b64028838707120b7417683a303ea1c6c1b182fd1b32015c36c83650202167c270852d0b02020420c82f305663a8c13f8277123a1a6c1148b9d18d603421b2c55102490bf618088ff109e213482a894d123a24e43ae8d3d16ba19243a586cf046e3b7c0fe828485db01440ab81970f2e0b760928717130e05ba0f8cc4f181a0b720cbc12f02ae116436c805106ce3e444cd81f115562a743f287891ba61f1c4b3896512de177c2ee834507a20f4c6278c0d194a244c0cb85950f560a8c7a541f19f221e5c1d1805106ce07c2170c051130e11a216dc5530f12171c669429f8f2e3ee2131c53d1a5e1e244ec872d1ba6259c2ef85dd181a200c14f87aa83271c640eb83af030d055e0ab81930e0a059a0c9c157032601440fa81670f8a0f2c131419382ae064a0f8cd31153905be3cf823482af1c6438680a9870e0e2417c8051015237d41b3838903ae014454e812d9862261c1e48a95075a0ff2054c0ed06ca03ac0eb816f01070f241e583fd075a08d2028c05103e22afa028c051134209c41d140518152055c041845d032a2a4c1b9899f070e09643c4853d12da25bc6e28ca3122609d46bb8c8d031606ac0e8812d108a2aec3ff868f1a7a01441d1848d0e0a377a0abc19515862a4c0ab878912ce001c5568d3d0f3e0e8a0abc1950f122b0c5498967181a316400381b7070e09640ab8edf01960f54454887482af1f045618a9312ce001c556896d1b8a1d4c3ae879f1fa502a60ca81f11f22055c041845d08b22a4c1b9899f070e09641c4878912ce25b46068dc505b602a456187c70dd63c4c8218e9d0c0e0fec1c742db87920b6a054c19503e202a216dc78912de244c4b68dc50a7a09d46bb8c8d0396062c0d583fd05c227643b186ef0dda1cb40cb42758c0e18143e08763243e3b7c13a80ca83e30e240ca8a9306e61e243e88ac303e20af62fe85cb057d07c60ca83890f12259c54987d11586001c1378aac82af055c55f81f104671f441c441578726065422c83890f12259c606815707622ab40ca808308ba2a4c3c4896f12260dcc9158c8d109642cc7498c1b0ae907c65618393032a2a4c3c48967181a001c3d681f11559055e7268ac2810f1c9c3c4875b131e316c4b685550aa2155c28a860716f608ca041c1951bea48ac2348389010607540e581571f220e1c02b878912de244c69886210c4a0e8c2978c5b15761a6c98f801b08de1e5c257859f18a9020e0ca81571f22020c04340a99f221e5c4d083a2810706546fa8387245611a43c48965194a02a422980830b32167c35d40a9832a37d41c3869b02ae015c054859f184e028c94a40a9832a37d41c381570f12259465284690d36015c2258c7701523ecc255810708320bf4418419f84a60e8a0c9cf9102ce1c142348d310745055e0ca8df5070e015c549838905f21ab4231827f03de055c0c987190cae075c0cf81871f4e1dc486c8074833f06546fa838702ae0f94549838903261c2c36c83c512fa32ac38c81d71586112c0cf83af10622ab408382bd08d248ac2ca419387ca12040c986ad08c6015c17c827f03de1df43e8852f0a8a151c5618c5500ea02047d381d707fa0ebc556922b1f49055e1c48387032a37d40c986ad00ae0be4549845902ae443a0c9c4630d5a0be416d81930e8601d20abc15700ae0be4356827f03ee4bb42a280751576065456190f90f1206fc4b3879f000e2ab20adc6ad05f202942a28b4f0325055e3a98eda8153) (ReplayFast.packedGroup 6 0x479c3cb80ad00420efc0fb834b07e6008405683bf03ee1e5c06e879b068e32ec06b83bd03d61e244e18a6f162e2a2c4b3896512de18040a08c4f12261f1c95f90b304963a4c1e485b1098634e41ac835b05ba429c12780cf23de06ec26481ae869707ac5c68b3481bb1e5c01083f3015a32ec1df8211033203721a3c1eb15a506667258bfb12b209241e48c83242902b63cb91e70f2e0fcc1a08347103a096405691c11c421e246e3896712da22d45bd8c1b1d2642cc90184d1094e18048b7885b11ae2c5c0a38c6a815b02b43e38c3103310d1e3cb83470f3648dc54a90570c561b6c1b88d40868f1e5c01083f3068e47043cd87d6868f01e456992231a7900be393802f0f850cf61b98a6e864b29941b98a9a862f02b43e340dda3820372185c3f3015a074a17ed1711d3d01166278af9008a1dfc86542dd994a134c2ac83170eda25d4085810f0d960b72179c78b12ce22d45458d3d0e4a08dc5fa86db216617f469792fc807f154474a803e85db488c79d42e18aba14ea16ec5e30c8d0b666c68412859f182418b8c630f950ad62a9887c84f32c1c8148b0882972f6c0a58fcb0ac1034e25b80d3065908b62e3822c84d71e24116c5fd0aa6259c4b2896f034e2f6c47e876f122601cc2b785b30496407420184bc84031cf470240c18c521e344b38ce708e6263c32984f080431e5c010801480e7175c0394021823a07cc100870b00422b742e387890aa6259c5ed856f018219c20a5c55317b6052a018c62b0dca00c2100c20104f1052e47e857102964002100c11d1d9a07cc3a9802112ce25bc5ed88fd1226092c56e8ae715c609ac11684770c3e069c1664131849632945ed85511a363ecc77a88ff1dda13c441e8311061e02ec2848401059a04c4312403184021922017c6070c0a1f140438347058a0c0c41e402d806200b4017908913350ace23a899a842b30944d9420d916a313c67e82b5046d07766cc8aa4839342943f4419b961218ac58240c9836e066a046c67909e20324468808c82932cf48cf8aa715aa18ac181898e8273313c5ed88ff1a662e6a05dcca50aa20b0c7bf90cb12ea02ea048c551007d00d601a873a808b192465b804480672c245858033160101261828090805307f4869400f801e10243af40218f2e1e6c010811d1b8e1c843848eaf0ce207cc01486b280431ee43cb802080472f243274021a0e204e40108049004607244d64023827200840f9811d0b06161c24886711d6e1c846e3402182720054011802109c226b42bf857b240e01640f9878d12ca32946dd8adf0d2627a47474049809207ca010c79b029204e40f9811d1b7603fc3498945220601640ee81af01360084127891b0419077626b930709a9072619e8215067a08644eb41398f2e047400a802302921e6c0f985210f2241c44b78c4b1226476c5718adb15ce29845628dc70c5617f45fe87210e66475479784d30b3600a43728a7d0402350a024c70b12f5008e3cd8049002a04e475d82dd0bda0acc16c807d03ba30441e482e106be44a4120809b059e01f426284bf004613ec0e4801a85c3041c08e845505c22b7a16cc5ed053f049c14f819c85670acc093858282730b742f680fd002a2e240fb82d90b0e1064571915702710b865b08edc85bb00545b4907106720cdc07f808104323aea167c5af03e50ace19c858708822da214fc2411e310a6e262809a809301245c383b720e109e63c4801484ef06dc87e427191de017a0e9cbfd023906be21b92f8833312144d08b16832f0b6c0ae41578ba238040e940f584ee09e4356805a815340b404d40698ba22422028c1990e31009621d82f90d2a1df42a384f905cd003603482ad035e0e1c1c48157001a065c138806901520ab40ab800d00a20e2414d83a307b2019409280ed06021f440ae8ceb02020a7c062802501e90a7e0928301041e08e4470855d055a053c65582c31bfe0a7c2cc845b0c9207f429b8e9511550a7e1a28c30853706bc129427180ea034473d823384a6068a054c157070e08cc13886a1015109c603482ad1af102a611983870712055c17c800d0efa196c664821b01520202119c1af00d2094c1b14207906a0c920d7c38902ae01a40d7805100d2065c0978125040e32ac1a54207824a18242e58e9506c1067e7898b531a29056e17c86951eb213bc78582e482af01a40b3879b046a060c02887971eae0e8a096c26f046904ae3cf806481f71cb416740f3a1ea3a5416787c280d301441b382e1152a01a45558197025e028e3c482bd04dd02860d4878880eb01d4051815a80d30284028836704663e44034829f16b901a63d28069114a43d474a90b3090d01a61d28069074d0286028836713360e2407d812d08b2028455182711f750286096845901f602841c3805106ce065c12c8389025611740798f9102ae3ee2079c12d08b201441b383870712003407d82070f1225bc489872105f21df43e8852f155634d4079819e8257015c2cf8a9d130e2a54095879f1f71081e096845901f601441b3899b070e0e241038695154609c639b87d115561e244b3896d181a2dec3d587ad1d2a1bdc2ef844c840f04b422c80fb00a20d9c1c382591f223ee47dd869b08ba055e3cb899b15561bac131412d81f60e1c0288367025a1a843478fba825b03ec0288367025a3ee43cb8166825b065c050800d01c6)) (q (ReplayFast.packedGroup 6 0x37da087c02106822cec314878912ce25b44b28f77044a2c745bd8ca5052a1f1c77b8fe500a7346c41e403f83961e22014c03f160a11e43a98add00422c3c54d878d12ce303474e8f13135e410c20388770822216c3ff838f000e2b244b7891312da2dec4328c51189e04cc540926d05763d7c174805304c2348c3f3864b005200445038301047a339c22686070fd500fe01081d3007e2ccc8cb80c19eca1e345678967181a044201fc1d3007e01c63a9878d12ce2f6c6068c5100e2410c0608bb500aa034e0d5878c81831e344b387810f0606ba038c0210f1a25bc489896d16f6259c6288c4f139e2cec31484731fca077406088ff1f7a181c0d681a70c663d142ed838e807f074c3c6896717b6303462881e7007e410c03880558efe18bc02a4071804230347e788ff23ca154c129894a807f079c3c6896718a22ed433181d308f200843c68965194a259c7bb8225163a01c4232824b18e223fc01f82951a361034087814c80ab18b402a80d283cf074c3a981dd80421e344b38bdb042a0c043c1878112de244c4b281af1eee2c740ecc7c7052a04c20e9c78d0397008455581a9153906f617c81f4812b0084092855101a218a40ae820f1f8a06bc479892b1a363f9426180950656213c4be891d20860a043a6838e812b1544314820f06020c14183867900be165c04a84250a12080c5f08c1e835f313c5ed8c0d08e623fc8218281060e12a418f8572834304cc1b841778ab61574014417587423dd4671402980de0e3c45c8525085e00a209cc175027218a43c487c912ce25b46278bdb194632840d08c710aa21ff45784139962a26fc57b855108561e243e480632196259c2f080df181a04e43f3817682eb00841128aff02ea2cec314813912ce01020d5c96708e606863c48967181a410c62787c90e9a0e3c319898f060e12a427290d28337008497d8ad91ea22eea0ccc02118a22f6c6278b3315fe05d423980211522472c4518f5b17363e8480b905909da0a9c25b418b854a076453c41858e7a094c3c98eb6830709bc56c416180422c3c0df8b050336267454090ad04aa2b220afc79f159d052e1378ace82930084576411d85f21a541e0411b8342054a06ecb17157a180401f40d98c0a1ccc3e140bd8bfa1e343e1873304962ff44b388fd0b8e154c82d82e3200216cc0d38273017a12e443540ad957a3a7c56940878c0236b408d402785fa2ae2010c0210fa2009a035c22d0f11015e19e8aa4804f009c3cb81a3023a009c6cc8182808b075c07c815e805f14f41808d2f13b23a5c68c8802804f00840178027008a32ec06b8797010e0472022c651004100ce7c4861f0c420b340358574804f047401380dd00662c2c2fe8045167a015c05681e880af171c2a985fd154e271c0068abf0f1a3a7c1808967034e09cc79a814a808b00cc06e8b0b0b8e1af41354033808a009c3cb81990f2e03740178027001a04bc2fe80d900ae1a9c3c680331cd234f458b40dd829203740f440d98f861cb439592cb11da36bc3e381ab031615d2017c11d005e29c4013802101b206145468375077e085c65d80d720b62c2c3cb83c301363f9c0d78eb081b304740178a71154e1f844b78c4b12ce2f6c1b983f30682009c2fe8f3917fa1f0c1258b0b0f2e2cf40b089570e66002c546881d15f6441441e402f823a008406c802f1976035c3cb80879b8e0b6c95c402f823a00bc022c7970f36366491b402f8f2e03641f98341004e008412c895701ba011423c81050f3600bc4cd8a9b154a2a8c54a87890c62316c4b680870c0e18145bd830f2342306c4f0402f805e0c0c0e581bd06e61f845158c9912ce0e541cb837f079e0f3462888b51ae6170485985d50b36079c04386d1166906f64c98a6f037a29b20e5c30314ca0c945848b070fc2326413c8c5b12da0f3c1e686010c0a2dec24391a11fc22782017cad313462b24568849d0c6225b45bd802f2341011601383f30f2e096406c802100b601143c4896d1b8a1e6c64c8fbf04ea14f47908bc113562a645638af7060606f631880868333255c6e340d987e6009c0108199077a061465d83bf07863b2410b87b514760a6404d819d035e41ac06c828d1c0e0fac0dd41af8016049a0ccc11d02931e5c0138149001605820a4c0dd0bfa1e5c1f9834103a634f485981dd04962be44ee883d035a23b206ec5fd0f2e0fcc01380ad92ae1f0a022c68f263e08c2013c021008a2cbc06e8027015a0ef43cb9071167a18ac8cf898e815b008402283f301ba009c59789c706821e9455380ad151a48e440e837104060ec4155878b090a2c640e5896712ca25bc6288ca51226092c3e38f4518a620f400e8d1b0efe350a056c021008a0fcc06e8b2f068209643cb80ad00f205240de869b048902ee14a80bb0b6103760228b2f004229c40138199151a0dd43cb8b3d01ba379a0ccc3f3004206bc1df8cbb008a0d0412c82110f2e0664056c0ad0f1106be02281af03d31e6c91c41af808a29c455387e107e60d0412c8797061602b206ecb190ab20472056cb3d12da2dec4b388b5165e470459b8b6702c232649018ce7058a06dc29f81e913c101163cb91e7004202b41de83f301ba41c40978797077e07dc65d80d70682011423c879b03d61e245848ad3162e25943008295194a316c1258e93029901163c481eb12ce011458440dd8f2e) (ReplayFast.packedGroup 6 0x3d7c15d81df009e1622011c78d12ce30343d587a90322410c4b28ca516c63144627838f08221804161804900461924086832c804734ac61882c903fa20141e38d1b0e2500763c68967181a1eac3d4819120863144627802d003a2a0c10190e712e6393a00ec78d12ce30343d587a90322410c4b7891312ca32945b18c4f003a008c32381fd06361dfc3168f13186234ac68d880705921c4a00ec19109d2104430088b70d96029a008c0210f1a2594652896718a2207400180750cc6472c58e8f770f86092c3e38011098e1dfc3158d1b177200d2008c021139e094c5a086e30e6600743c1830100a5000e0088ae30042000c0088b2f0d2a2ccc17c85fd021e1e32008c78d0042058c008807512ce30348218c6112de244c4b28b63000e000c09c89c715aa01e42e585fd1e262afc12584070df63e24278413985f21a5408fcdc717fa1f04087c96f1226259c60688170b961b6404140ab994a156430489951772346c125803480231e34010896516c62d140019107158601d4152896711fa0c0433185fd1d3e2c745fe85fd194a156474780111772003e00783da8023099c058400380ea000c008802104ae2cca045cca50ab204e413b8c288023008459981bf150e022c0af40038006095c010800300ea2a448e584c70f16008c3bf878125f6259c13d88fd120a043c0108a9101560042087c02109d2137465a85b2815700841ca879f15b10046010818d139e10c44538a2f0751000e03a8663001215943c5801112ce25b44b2896f189e3034628886516c6244c01680ab0dee1bd4630818b080e000c53c86fb09e2172c7c440038dee1e2c4b38c0d18c21bd4218887905d2104445b885d080e1b844b28b6312da21946288c4f0406000c13087bb0df608ac3d384f10372182c3b740ab80421e2c4b38c4f18a200b44b28b630cc6472c56183010df6207400e85fd0dc613ac2768f1d0edd00461a080750cc61e2c4b38c4f181a314401680ab18c21b8437b86f5000e10c445689470bfa2ff40ef8c2c8007080c15d82e904c208f400880030c5e3b041fa40ab8f160d04055881d0bfa030608f8bfc815700848e5878b12ce313c628802d11fa13b440e8ad9003a17f46e38bfd0f060c1c12580ab0f3e2d02055c5fd01b21b043af40758042198c00485651556266c550810f1526030412c80ab1b1e1bac3c58967181a1eac0c890f512da371462782630bba3a540cc80750546221472740ab8182043c055825900422a4c550899b1556198c3c58967181a06143d487ab032217740cc9015031d02ae5538a9700422aac0c48d85004202aa0ccc78b12ca2d8c4b38c4f080e200442c83090796367485281e10475062601080c105f21a540878a931542266c55586d9037e1bd4172852f015617f43c58ce312de244c74f862303121f7a0c7c26f152906160108029155505861e590e9039105362fe8dee821f0084087875302cd04e605885331329043e5539107018300843c58967181a2aac6e180c101a7205c13740c180420a1c55540b1994a156461489951a362f741648034812b09bc169407589e203ec2868ff280e3039405f4009804200240b3403f8042059a014c253037d0026004801500520024068803f001a0d0408080ed018a0084314815d0bb20ab409285511f8a41dc3e3824b069220f2014c03f001a0024080802906a201d2014c021007e0034004815d0202176407680c5031e00a44ee894b046a25f46348cab0a5100fe00480150012040401f835101da01d40ca802102ba176409280710aa2081a03ac021029e0574076820f068220b4092403f80120404076803f012a031201fc0ed007e09440c7819500c603ac038c02102ba17641568b710249018e0c781bd00e900fe0628203004211e40ae85d9018a083c3a9802900ca0d8c4a5897d130237fc474887f12261934212842d0bb200fc196856b19c900fe3c1804919b23e7442288dd1cfe0222014c253024a01dc0c24009804200a454d8b0f0f12259c0038ac900120684091400980522a6c582800915de1d4c0b086bd15ba00845878a9b0f12259c60690431d3a26bc7898407128621dc2088007159225bc489896d10ca31446278133150249b47af82bb202e013c2c4804903be069c19487a71af500a6058802902460034004803f06e204e402ac11d00b609241fb83df224500fe0108aab13362a642ec842b0f12018c265896712da25bc0d3877f154a2f6c60689d516f6244c83a85770f5a1bdc7c4818d1002113440e895d154500a601080291666465c0608aa0805300240148055007e01c202ac055029100fe0048029007e01563c6896717b63144606904300aa313c01680d280ab1e0402a403f804200243c6896512ce00a40cc803f158602460108e95139e3ddc0488b1c807f00844ae8079044a066a014c0211556266c54c85d90f1a27bc215806312ce25b44b2896f034e06fc37b86f519c61dfc3c185570aaa2f6c5bd8b63122632dc2bb8f89031a11342038265154613c453b90a512ba2a4a004c0210052048c01f8a9b161e0dc40998009159100fe01f80b1954200845898761166500fe014800d007e0dc40c7810f005200fc091800d06e20dcc0c7814d0bb202c40d587890f92259c4b681a707da2dec37b824c8357176417c86ad14da2c548b781bd0aa242744868082829b176418c83150fee)))) (q (q (ReplayFast.packedGroup 6 0xe2c4b38607181a072c0f3c979071d078635082f902ae1e220e9c2f900061a840e981df83ba1e320b8c3d70d42064c71380e320ca03c406a865902e2111c25d41dd823e09ba0e9c34105f21a843c5896712da001c5bd8ad119ce03245698157823e094a064c47d1cf60324676412b82ae24ba002d0431e263a742034003807e000c09282ad01da031407d820f0012001408b82350f3e068c1b180d312fa25dc6ff8f5518fa092c3e181fd04a21ccc8838195060238f442784f10ab60b82069c0fb0256034a08bce9f103a441c0ca40058aca034400280138f3e045a002c0ed01f608d400286e10e5e004a0e5c533126a130a0e4ce95071a1f0c3e286050619055e0ca82291b3900860108156832f00840cb41bd8042143a0dbc0210a4506be01082f08357008495641a180422f92090c0210241066e010923a833300844e8418f804213320c6c0210449062e0108c548313008497d418580424af20c1c02122a1060601091cc808300840204177804246620b3c0212459058e0108d4482bf00842de415d804249120a5c0212361051e010906e827300844e7411180422d02087c02102c504360108ac281f700840ae40f380422aaa06dc02114e9032e0108b0e812700845a2407580422cea037c02115fd018e0108b1c80a700842fb404b80421c7a024c021166500ae0108a908047008456c40138c520c0c003839916ba2f644958415139233b47f28e9303fa2782002c0210c5203b40ae820f046a0c0c0038399125627247f28e9309a2024c278882310e6001400987ab06a610544be89771ffa238444c91ff03024312009c39906061bdc0088e9d0bbe25dc2108c79113206046ac40058042057407682350732083c00280110f560d4c20a897d01b608146ff842280231bdc110400587320c0c2ef80e10841000e0088aa10006004c0108b2b165e2ccc3c58005165a259c003815e802700840088b330ea6000c5958aa113761e2c4b3896f181a244c74e8013102e128c73e886709ce34d2009c02100222ccc3c5802b1541004601081670022008c009878b12ce001c3148c4f181a003c0018ca112da2dec1c189c91fca3a741268607035a3a543e381b31cf61f1c4b789130ea60b8c31285cb03da390c438402f8c5227241c18c4f181a003c3f28a9d1bde0934016c06f035a0bac4f140138046000c3c58967189e32846068011002627dc2ef81111529004e314878b12ce313c606800f12da2dec12686071d261f0c0098a9480470044004856500061d4c55189bf22de2c543c6896712ca310c6068def1e26410c125801d0f061e344b38c51188637bc60690431e260e3c40281fd06521dfc2188947049625bc4898c4f02ee008c7aa81df0f4e1b1a00ecca51a360bda008c02100062aac0088b3a8033008459d89c909a2216c25388d71682473473e814719d90046010878b12da2dec4b28fe5194a259c58e8a0f168200442ac8252802318a447f8c71060e00844e78b1d0032346c33c400f8dee1eac1518648800701d40078011005a002403a80030022007412c86eb1b1e1e2c4b3896d12ca313c60680071b8a32944b58c590f560e840178f1304c610c42038ac715b621e403c80cb15621d9430c80f2805f1bac3d583a118b209642b284790d363c4c2188411080e0e3c43c88b70196393c3b2875d03fa186439080fb0f8e03cc63381b3156a20142ca402d8f1600ae4b3800702950076007807513ba052c0158075000600443c58967181a316462789dd001215943758f131abe1eac1d08411080e22dc016801d04c634bc15c80fb0c0e109a016c78b12ce313c6068f130012159423c8e4f0f3e32e2015c02100ea000c008878b12ce303462c896d1b8a313c0078753001215948df894b12d63a742ee841100de22dc46b802b165a0e44134402b8f1642cc4b38c0d1d3a31644b7891312da219462782f3041a080c15d8e4f254614f43038da68023000c007878b12ce313c45a825300422ccc3a98b41232a179411b8d3d13420b04288858b036e137a007c00300ea003c3c58967181a318462c804b0f1625bc4898967002226ec20385cb0bfa371c62680fb0eaa424a007c02100061d4c03a89cf16661e2c6e390090bfa259c4b2872124761cb462888fd16c632945a0802b04b2003c57f8d7711da17342e481ad09861db418b802f1585003e010866308f217bc5618b1d130e003a015c0211799003e5fe85fd0ab2003c74740118de2174c6c240038022000c024826f05aa094c1774011800601d4008802b00422cbc8838ab9166626ec3318b1322e234ac3c6802912ce25944b78c43110e30345b18ca51c7a244c11c8def073e1ea461882a5006a1774142851720cd00ae008800300ea012401691070f1a0acc4b3896512de30340038b63194a244c82180290f560e84789838f0056043455a8023156100ae3c68967181a001c01487ab0742441c159838f12de244c6258965194a2d8c12c847900c600ac029810d9d2a0a942c484c30c0a1f0c28b906704de2b2a029d22b14ba1f1c125901f0e250126010800300222d14010910715863ddc74f8182805b1e344b3800707cd00460018011103a052a00eca7f1c9d004600180750cc600242b2878d12ce25b44b78c4f181a314443289130022410c01487a90f56064400e802d1e260e3c2188023128221e4541820318fa) (q (ReplayFast.packedGroup 6 0x1af43c4896512ce1d4c00380e915a22c5457b80b104dd03a63c4834103a603965659223158e030617583ee81671ab41224017873a005a04ac6fd0e7e1df203cc0cb1b8e1cbc0354071800e243433281ad006501b6060878880d330344fb8e930499017e059899524ad01565ed80711ed100763c58d8519c625b41ce8b7b1696122200cc6a11c4d004e4b3896d000e337a001c10f012a006402a81010aa617f407d85cb01da004c001806d003a068c03280691a1e371c5a48305060e25dc39987350972017c45887c703624002036c01900aa040404a80ed002601b403c819506021e7c034c5530bfa03ec0d180651b8e01a43648b4880db03ec2e580ed046a001c444806c80ab006404a80030026043c2fe80fb0b9603b402a881d003a068c0328dc7189a1ccc39a890d0f8e04943078fd9060220f202ac00b0bfa03b407d8055032a24641808235024a1e7c0d180650c1e371a04ac019002a00640728013012a03ec08085d904a60194687897d1ada09bc036c2f901da03ec0018689046a01b40fb89610255039600c80150032004c04a8003001601540ca82ad1d3e04b200cc019021d037e4988819071d006600c80df0bfa000c00986890f1a259465287c30e42082403140df8032000c00980df0d12021e065808700c5037e00c801301ca207406f40e58006002c02a810d00c6261c06fc26f0045006600986630ea60064064c0350f1900661378018818f2c240d48b168033031c00c881d02ae1e32063c0190006004c3c68967181a0074063826f102e1b6403d40358b9625bc4898c4b188617f415e87c30496069c7c48fad006a069419840c78006004c00c801d103a1e344b7891312ca32944b6886512ce303400586890ea629ec6e189a3158e3a74569801f12f2101c43b922315961d040d287c7049608a40d681b3053a0aa4312401d842626147b640198026000c3c682f90d12047c129826f0f1a259c6068019152a27dc082801c8033259c62885c1020a006200ec78d12ce30341598019152a2a4c5528e9316ba0d5c00f82f48033259c0038aad02f62b4a009c01d0026207400c80ed020203ec2ec825101a205bc0d180650002343c3e2897d12fe23a449689391f964ad46738e7b0582181c41e827106023e0200cc013103a1e344b68b7b0032052c03a81e90055006600e8013103a00643c6896717b6310c001863d0ea617644f78c1901be031c1f08330818f259c60685d90f5a0a9c0d48bdb183218f43a98e9d018e2c544b38bdb181a17643d6831d1d3a0a9c4b789131f12069c31e80c9039205e407440c992ce303474e85d90f5a0a9c4b789131f1206a45ed8c1912da2dec1a080c90ade3f541508b16819325b45bd863d09d6032443340df8f1a259c60685d90f5a27bc153896f12263e240d38bdb183225b45bd8865103a29ec8e88a9505423a7443384eb223a15bc2bb877f01ca0c9c19a857480332c1c5648a810f1625b45bd82a11cbd004e00e80190202004c07d85d901a203b400186a1046a0b5c181839900da25f44bf842103ee24e406f8e9319ce325c0d180010c6239f423e8f8102f9031e3a986bd10ce13ac0aa856e8033043c00c80030d421e3406382f903b907264b38c0d1a1e17643d682a712de244c7c481a717b6306445a87f1063a077c07486310e5e11f47a3817b039220f42aa88cf058233c2074cc190bb2219c55e84eb223a03a42bb80e50ae9055e564802303522b2a00cc01d02ae00644cd8a9b01e62a8c54a8aa50f1a17644f7896718860cc41ab86e7181a18144fb81298b3611f200cc25903d604a403a8111030218c43c6896712da22d45bd8e9316962d7400c41eb82ce008c4d18ad115a61e340d3896d02f606945bd86050191055e17c80030d4200740f580f302ae1e320f5c6bd0ea607b409481eb019507b635e8753159207ae3c6822d04a5007600e800301da07ac40e8013046907ae087817581a205d40f3c12503c31e7c50781a283933a7400f81e682f7259c6068e9d039105d617c86a101a203ec11a8007121a04945078d2b03461c8437e877d0a5e34d4129401d8f1a05d440e8003022a0074063c79f034100760ba881d018e000c3c681150ea61e7c5de83790f1a25944b68b7b003a339c08981e10542110c74a921b02f62c5a00ec967181a3a744b7891312ca32944b68865137e45bc57b8b15166a2a241258f2d12f206941c78407003a06b40d9880510ee18942cc81f908fe3d7a0f0c1130542270c57c8b1708be0bac300870707dd044e5458a0f1505031e0018175103a1e3408a84450d3e07fc0f5811315260acc5518a9d14ee37ec06341138006111434f81ff02ea20743c6811512ca2d8c4b68b7b12ce30340f5847504de371c15e925b03be07841808113237907ae1a081d2822b488c4d18ad1159629ec3e187c70496320472286fd12f62b1c1758115107907a6673879f022237b406441e1957a0a8453c41df9d3a2cd455d81c992f2007c0e4838e83a709bc060c5fd0b9603020bac175021d068603a863b1cf604420bac0030d420be40ba80f3153a34ac3c6811f04a637ea0bac2f900061a840ba80750c761e344b68ca31cf61f0c08887210dfa07fc3be897b083214bc03781a10905072e27184f3010105d600181d302ea1a8417c81de82eb04a40f08e2313462b445568ad31c8a1e243e18ce702ea) (ReplayFast.packedGroup 6 0x14640059103066e251411182af037501e621a8002805b44ec001402780062b3c4e08ad2801f0044567800f10010076087801d005a009c0cc8dc6804f007403a802d0ea6009c03c404d9d3e0432013c01d005a17f40138063015e15643c88d5d02ed00b601f8027003a008c001807504be00ac020896d12ca2dec5b1804d021a01d412981811466044200ec03f004e00b4059801c816b08544d740b38f1a259c4b28c4317b632945fe8dc707961f0405a80b30006097c01e82b52432306401740b5933e00ba059c0030f1a371c5fe87c112de312c4b388fd1d920a6426c8447015e0b9c2e28ce307260e0483885b723b6144c03040af80063b2498140a786d2000a051c7c516ba166c1ab8abc812b140c14d8586803b009c016808304a61e2c4b38bdb012a08540d485d9018e007458a40a18006494c02287190532196421e82c6807b1a7c04681db00b2050c001808d00b21a7c83482990b7610e425880b5007a196204acb01237634aa046c0030d3e02ba041c0031d921c6414c844709e625ec173407187360e3c433806b80c214d2034c78b12de312c62182bd1f5a00ba01ec775037500b6013878b02ae000c568922318b62b5412f8114804f009c02480750f1625944b388fd0c5225b45bd89c9000b018c011800500ea2d2c65280490c5204e431d81a1141e094c2ac8e8f131e25d4230808c804f00b401e8027159d015e3c68b65243900f6016803d241a1e344b38c0d202a25b45bd843300d100b6016805700222c4c30489bb0b961e34621833080af00b45898d2b04a645f2016c02d00ae01ac0018b15137e1e2c4b389650fc62704055406b80061e2c4b389c1178d015e016878b12ce313c6508629181a003c4b68b7b00d100b61a081ab15a22b2c3a986290f16259c4b6896f1886313c606838316f6244c0078fe520e62b2c4d19223186237bc016883c80ab00447cb81c31ed1004e6068012807b2b444d18aad159e18a43c5896712da310c6278c0d16f6003c4e48e95089a177c4a5814d04a500be00885cb02d100660178c4f1942303412981bf1c42252c00c87ab16562cb41ce839b13921774094402f95a229ec15084928033000c6068c4f13822cd400780688027405403440118626000a006c1ad0835002655a81a91565001630883cf0f8d000e01f8003001200440018005001a441c20980ed06de03ac0098689003208d424c8c690a321d0c8328471179d00660088003000a003488389dd01d9004e0088003000a0034883841301da03ec06282ad0406045c11a879f03463d545a980d28023000c002800d220e0dc4079841306ea20740518a948013048c00a40058006004c0768125055a0064075836f04a200540ba8004800f3134137400581da000c068820f01f6003400480c50022117c6958c810e7200bc6068007000a08d4278826f039a3c02017c8f31256166463687c7020e2eca008c0c50aca083c07d802f0c520c0c00383991ace24343e38c810b620a5c442897d014e37fc43f88e10aba14ec0fe864d065e03840084019821e015400982ad024a03b4001800d00ae053c00c881d02de14c200cc0d10a6204bc07d801902021764144879f18623f1419180e7046a0f3c1e6803c80af015400980d101da015c40e81e70469015e23c812f055a03ec3a983550202176473d81a30f3e08d403887390f8501560978013055a049406880ed041e03ec0628055029e117c6738d2b0e72015c07d8003001a0d041bd8259103a08d41378f01081e30a202bc893112a130c002897d195606d42cc4055824a00540048003001a02cc40e802f83c208d2009c0030ea6048c009899b15461f9454e802f1542015416c8a5b05f21a8402b805b153209f422f878905d6390c11487c712da25940858b7b194a19bc12587ec80af000c0098aa300aa1d4c0178aa105b21a8454e806b088a07fc02b406b953a03cc050832480ab2a743f28003001a0d04097805501822a6202ac753005e2a841f28a9d01e6028454d402f81e6266c3c4896712da25bc6218b7b122600ba009c003001a0d041b980e90026299c536860100aa030453140558006015402bca0f00ad015623c860100060dcc06d87530dfa25ec19285d904961e7c0388466802703a4001837106e6048c0068753012a0154035837106e60d040098133010618ec031807500de04440c68f14810704ac657406b8006003402a83730f3e0d0408f80e900060034091837306e2025407140558006003409180e900d606840018371001a048c23180e900d608a423c8373012a1a8417c875301e20f5c099819304de015448680828257015413740f180060dcc3a980f1160e45bc568815f049601c2078c00306e61d4c078892b19ce45dc5a58e9309a222fc0958601141e3edc038412b962e2c0431886731cf6102c83b40f1800e45da035c37106e6025407880cb0d7a1d4c035825281e30dcc1b880950f3e038a02acbdb042a0152071c0e30f11020e2fe85cb0105038e4b3800702ad02561a0817107ca0064009c11f00261e2200cc3e502e21a8417c86fd03fe038c32d8019088e4194078821b097642ac145816d0e7e146c04a40e980060dc41b98123001a002407480b301b629b453587890c52259c0f88287036d03a63c4896d16f6259c1b98341023e03a48c681bf1c4207c208fc63b00c601d4060806e81d3))) (q (q (ReplayFast.packedGroup 6 0x11a00fc00301fa0cec10f81cb000600ec19c83bb014d004e0078ec50f1248344b68b7b12ce313c224801f19420dac0098ab88113000c00c825904be022400fc01f0f110226007809114be0db4556401f800600449068ce712de244c4b3889b181a313c007812f012e328400f89f716963a4c2618575112605141bb858906120f2c825401f801e488c56580e5158e1f1c1a28e428033003c00c801f00e31e24014cc43057a00bc1ba8996803f000c00c825f011100660148753001e006431e80830f12259c606815704a6031c00f804706ea044c544404792ce2f6c05a8c0d13ee3a4c02386010c0a09740384047857e1f0c2ec91ba803300a43c4896712da2dec00c40298006097c01480a9015e1e241298967181a06fc0238d0f19ce2c1a057c1570f1102a6001809f09e60a7c001809f09e60be435684410b0e16040548333107e03d424d82410136131420b40a98006027c27984410b0e02a426283dd082e11ac69b90f1134a006a014c01104b20d04007812f06ee224c44a88970f1221244b3896f189e30344898ca10052055c74989f703a2314c0a284c3080e2d2c80a8b2a8053000c838839300521eaa038c7a900e21eb2048c78912ce25b45bd8c0d13ee3a4c057836d1576267c0488ab8815f3a4c60689f714da264c535809199ce0bfa044c78912ce313c6508c43005d021e1298046809b1e0c188830f1bee3bb42b7813b084a0d3c0444047837e27dc4a587ab0bb23edc2ee839b1d2626bc026401d80c618243c88965194a211c3e3400f807e0074023800f02921a240358086808f003c0a4800f0046011c04880cb00de1e444b280a3809204e4031863b017630c2048c00f008e007406580490f1a259c4b2896f1226028c048810c814701243a98139068202cc0c480630c760762023c00f003a011c02c80798c761f1a02cc0030792058c725835906b6093c083807913ae035c0c7404d871e166c29a40478006003c00e804d0db202740238bfd0086058a023c003001e01243c5896516c6259c62785650ea6008c00e86631d26010c086809702c60c2406089871e22036c61d8de7214a3a8c0848405090e158a021c0030d2605ac05785f500b241a40218945260e011a026c00f0046007405185fd009a02cc0de40a38146043431d8e9e8147000c349816b016e02bc2fa805913ae41a4983809a801f003c0874057a2a6000a01dc0030b0e160c32a8b96801f00fc00e800f0ea60322007c78b014600ec6c2800f00ae00744b28b6312ce30340b380c3031636745ae82290e423812061c0030f560e4c074805104ba30dc0c3403b8f1625945b1896711362f6c051801d00ae003c02d86890db2196420c803b01da338c1ce80e9016a0574004924912620f2c78883090d8620e406140e980061a24056811b01d103b636c85c51f6e1e9c074818b07962d7418491aa81d3000c344865923e638d405080e90672040c1f8852b0c2e071469b40e980061a2432c9069199210f47358743008e1d12050c0e300ba1a2412d80a080771e2c4b38c0d13462b24569816700761ba4008878b12ce2f6c67181c30aed038e00186891e61028e00e800f00d7000c48b90690d1202b4158808080b71a24056821303ca080201ac09f0005003e01f800f006a06fc6c2878b12ce30343d5819115ce313c4b58ac507362b8c789806a801f00d43c58967181a313c007801d00b608fc0df878b12ce30343d5839b073a313c4b59197030618ac2f9806b81b23a4c035838e80b71d4c02d8057006a06fc3c78967189e3034443800f0726038c01a81bf01463612073d0710005038e001907101c5016e0018035037e1e2c4b38c0d0f560e4c838805a81470e6c01a81bf0f16259c627896b12ca2d8c0c8801d0cc6039c0518ab924223a5439987350bba4a82051c39b0f16259c62781910c5617cc74980d9071e14cc05140e781822af2071c003066e0ce40fb80d701c63d5457a8a87028229aa071caf914de0504545400f837e25ac4a587ab03222b4c567862b0be6003a02dc05700b6007434a82f9023a450413f822903ee1e344b38965189e2d8c01a80e31b3a2af47aa8ab881c72b4c7aa8ace81c32b1c5648999159d00d601a803e81632bbc0588b008193198c064403584a61d4c3c5801d0cc600d2060c30902c102de0018959013e1304220854109e6140a02bc057007d02b6942800280af043c001801d0d2602b407180970f1a259c4b2896f181a2d8c6528c4b23b6030406980e102fe02dc00480570612097458b92490a7214cc49f40b78d261cf41098f6d0dfa07fc11380b718ea123c0d740e18f1a038402bc0570011038e06781050079033e001816b03b61a4c28c910300b2122c0678d3681671a4c28c8f59128a010c2368046815b000c00e8693001602cc04b878d12ca25bc5b18ca51896476c06080d301c2015c001801d001602cc04b878d12de312c8ed869312ca2d8c65280c101c2034c489896d10ca259c606875308f2198c55c922b202a492478989f704961fac203873318a6145c42c8877015a1664174828f026a3c8c53c40e18f1a25945b18967181a2c4c55a8915202a3a4c78989f707964294203855e81a729744c38a668183297c9118aad15961f0c6ad8ec70e42114c8c9858e8167000c0058693015e0e4c83488870a8e1b640df873d1cd502be001816b0d26) (ReplayFast.packedGroup 6 0x11c015804f003e024c3c8896d12de37146518c4b21ea00340098111033634f436f8f25098622cc5b7401f800a011c010800b001e1a2448b879f015a020401e807b0052195c0938584803b000c0078017000e015c00f8005003a09ba00bc00900ba000e003800f006a000c01280571d8a005c75d4025800600d4003802503e6001c007802d1d750096007804d000a008402380251d8a012c829921500f9000e01f8035000e003c002837d00063b1475d834100da020a00bc0050042003c0258025009a04646344003802e1a8400183430e3200f4028403580d20022003c0070026044400780db006a032c09c800506fa01044b789130012065c2fe80bd0b8e42c201ac0070292001c01a8093009200143cf80711dca044201ac0070292002402f800700260624088800f006a00ac00f803b021a001c024800f01b604e46e3878b0bfa2ff406c896712ca25bc62788fd1226134c018873507a613442fd813f03f606e4427405f8012001c02ec0130302371a01dc00f000a00e6010806707ae31a467b8038800f004c0df80050f12001c4b34035800a0084007869500ea00d402e82f900be00ec11783210171000e64f800280fb082c001401180220cc203cc011101101d64a9800280e3324c0014067866e000a031c09b000501865c4800280bf0274001405d8766000a01bc0370005016e4e0800280b347ac001405393ae000a028d1ad000501364e9800280970b2c001404797aa000a01ec0ff000500a619f8002804b0ce400140218756000a00cc3b90005005e10e8002801f043c001800f000a47ac06583ab0672035c0cb800880271e7c002400f800600148f5878912ce310c5ed8009005e2e8c4d7400984de001601f810f002e004c0078ec5007a001422480190f1200f4004836b23a50066035800f0f12259c0148c0d04a604843d5839301cd005e00280e3001e008c009804d008e005c093801b003217646d9894b0f521b640ad401b8006038c033801b0e42371c01a84f30339006e001809d004a027a00bc013000a038c026804705f2014412d8059002e1c843a287c507924b9c1c98db309b5005e00280e3009a0144009825b00b2008c010801b251e13d40258021000a038c02680510026096c02c801b09ea4a3c029800300420014071804d00a2004c12d80470036140427a8695025e008c077805d2292005c02d405d80061fd40ac405b9dc20fc200dc02105f2001434a877d09ee13e401d804d05a2008c009805104b6016403f829100fa038c00d804b83aa012c029c003008e06fc20b8453030a36cc4a58c49232d012e00180ef1b92056200dc6950036091c16f903b0792428c5d6891b0f8d0086001800501c6004c026804700a2096c02c81bf00461a54834805b028e012c921805304324bcc06b892f02a2091c0c383e905f60f240e381c107e200846148b0080b7000c83482f90efa152405287bd052632440eb82b70101016600182f90d2a056c38180f903ae403c0ac8749261501460018013000a013401182f90d2a0274028877d0e421d1402c800300b610ec173805f09e5016e00180fd1b92035402f808e80b3000c8348ddd25cd014600180fd00a2490c2a481d70f7a403a028c00309f213dc173404d80060014071801308f2025c02281db009a1cf4028404d801e004c01380190bb222843a981bf129625f44bb898111d232ac48980b505da0374069862b06da01346758ab480a31a54028805908da3d6202cc00305f21a54277906900463adc80c849704da1df419f8e190e05014600182f90d2a13bc071914125e60794028846d14ae113c3b884b080a312b4257877103c50116001802305f21a5404e809f0006151c220877d0e42371c2798094807b00ac1b5810c80771d0c2a1877c804f04341b680da8047000c1218bc28027004c0874017800a198c3a980e10f12259c4b28bdb181a02d400b80bf16022bbc58280b10116405406f4013800a441c0098023007a016c0de800301421a2405680e90e321c3402883bb02a616ec19c818702060f7c52292d907e1008e0098005220e003c01380230196007c3c4816b12ca028c037402780260014883800f004e17d43c4896702ae00a4606803b1876021a01dc00307920332013c013000a05ac3c4896718862f6c60680b5005e009c3e38003220e05ac02e825b008a12643a18e2b0076469c880891b04a60d3201dc003008a38ac24c89d7000617e4077918f08e2132486880531235009e24c83c906b20d6c127906508e2303428284c9082e114412984d9004e018426d4013800600147648013122e0a62009c005220e003c009801f0c7605ac02c87c68027441c0098003220e3b2424c8e2b01fa41c45c489d7072633dc3c4824f234e259c1ae8c0d227e04843d5401f80560dd406d401380061e244b3801f005227041298d29151500160878003002601d4007803b01b60dd4015825f0f122594673896711fa001201dc0130076011e0b1807880770d04009803b025e047a01dc753011a000c03a80490c52025c1a081390076032c020896712ca25bc4898ce700c618ec0988c308077000c01b809720e22e2431d83b9222a128200fca8706ea29aa00ccab306da2992009c00f011201c43a980190112004c31e800f1d8a1e244b38c0d12de244c09784491d2627dc9068b4b19ce15d40a2801f04a6)) (q (ReplayFast.packedGroup 5 0x15b4039847b0599002e001800500120ab40068125001e0654080800b0ba2154c06287531852005c03b8c4d04ee0f447e1890d0065003e0018005000e003406286f50dee1b840ca80090202002c2e885530002198c3a985fd00f223a4092800f01560df44bb8054801b000c00a8005000600340048101001617443d4897d002600640a74013800623a400981a31bfe00340628009138a040200cc0050006002408085d10f5225f46558001024a3a3c16784531e3d004e00280030012040400585d1000202cc1a884b4801b00140018009000203dc0598351018a1b84080800b0ba2198c3a981251aaa02ac472400b800600540028003001200340018005000e002408085d90016065400980eb024a0ab47e18cab0021004e0018007000a00043498009020217640ca812f006e04941568551002220d46558d4d0b26035c229800f004200a434181ef0769003e0018195130e08d2005c00500060024005800d86a2031408084cb0465002e00480cf000100260018015000201ac0018005000e00340ca800901d6049400f826f00150036005810f0002002488380388017043c0018235001600340ca400b80060014003800b04a208d400480eb018a00043318753024a17d415680530086035c031814f07fe013c00786bd04a6172c2ac80ab005e02640b289771216217c65590150c423b742038137021621dc1328f5e801f000c0028007018a013c0d1836300b6067c41988c5204630c41e4829706b625f40838dff027a00c40e7859a8017000c00480150002008c0228127003500260018015000600240ca8059001a08d2004c0030002039c0309107003244541ac8c3702490006001800b02e6000c0058009000203440078003000a001c08085d10d3e07fc20c8013096900060008dc70015000600180010006002437e897b00160344007c003000a001c09286090ab2053c00e8cd4801709bc00180150006002c04180088017034411a8253034601940008003000e001431881010bb2343c3e2897f12721b3c6738283070a16c43298ce4801300242fe800f0f3e002a00fc457003b32ac01740178006001400380c508ee004e474802e8017000c00480d10006002c11a400f80060f62005c003000a001c2fe85cb018a18a40928559005e3f1465588e11d12021418784610a7616c4618400984de0024005400d930e0492005c003046a06541e580d104a611f40d140098006001406880c504a6068c000805b09f9001e001820e800b03ec001c003000e00740078027019604e4002837d0f3e044405e8008800f000c0a48003001e0074013810d000e005c005806f0aca036c09c863d000a) (ReplayFast.packedGroup 1 0x3f0006001c002800902021764000800b0d121d4c09282ad0aa2238c00888f3121a23a41258d1b1dea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458864 : (runProg 6 (evenMask 217) (s2458864,get4 s2458864 0) p2458864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h48 h52 h58 h59 h61 h63 h92 h107 h112 h122 h125 h128 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458864 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z858,Z3965,Z858,Z858⟩,(R u1 Z1644 1),(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3568,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1009,Z4037,Z1009,Z1009⟩,Z1812,(R Z2643 u113 113)⟩,⟨⟨Z468,Z3737,Z468,Z468⟩,⟨(R u57 Z1220 57),(R Z4113 u107 107),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1951 70),Z2782⟩,⟨⟨(R u6 Z638 6),Z3878,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,(R (R Z2164 u105 105) u122 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3983,Z892,Z892⟩,Z1698,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z311 71),Z3596,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),Z4056,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1839,Z2686⟩,⟨⟨Z503,Z3778,Z503,Z503⟩,⟨Z1280,Z4134,Z1280,Z1280⟩,(R u71 Z1994 71),Z2806⟩,⟨⟨(R u70 Z677 70),Z3910,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,Z2265,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3469,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z4001,Z926,Z926⟩,Z1730,Z2548⟩,⟨⟨(R u1 Z377 1),Z3651,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1124 7),Z4074,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1880,Z2703⟩,⟨⟨(R Z551 u44 44),Z3818,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1322,Z4160,Z1322,Z1322⟩,Z2038,Z2836⟩,⟨⟨(R u71 Z726 71),Z3928,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1523,(R u125 Z2318 125),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3509,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z973 u52 52),(R Z4019 u32 32),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1760,(R Z2593 u122 122)⟩,⟨⟨Z433,Z3701,Z433,Z433⟩,⟨Z1163,(R Z4093 u32 32),Z1163,Z1163⟩,(R u6 Z1915 6),Z2758⟩,⟨⟨Z580,Z3840,Z580,Z580⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2083 57),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z795 1),Z3947,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1572,Z2346,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3378,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z868,Z3969,Z868,Z868⟩,(R u1 Z1653 1),(R u63 Z2394 63)⟩,⟨⟨(R u7 Z292 7),Z3574,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1028 u5 5),Z4042,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1823 u44 44) u52 52),Z2674⟩,⟨⟨Z477,Z3756,Z477,Z477⟩,⟨(R u57 Z1229 57),Z4118,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1965 7),Z2786⟩,⟨⟨(R u6 Z647 6),Z3896,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),(R Z2169 u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z35,Z3424,Z35,Z35⟩,⟨Z898,Z3987,Z898,Z898⟩,Z1705,(R u57 Z2490 57)⟩,⟨⟨Z315,Z3606,Z315,Z315⟩,⟨Z1084,Z4060,Z1084,Z1084⟩,Z1847,Z2690⟩,⟨⟨(R Z524 u107 107),Z3784,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R Z1291 u58 58),Z4138,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2003 71),Z2813⟩,⟨⟨(R u7 Z691 7),(R Z3914 u32 32),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1505 u32 32),(R (R Z2272 u107 107) u112 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3473,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z933,Z4005,Z933,Z933⟩,Z1741,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z385 1),Z3656,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1130 7),Z4079,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1889,Z2712⟩,⟨⟨Z555,Z3825,Z555,Z555⟩,Z1334,(R Z2059 u112 112),Z2845⟩,⟨⟨Z735,Z3932,Z735,Z735⟩,Z1534,(R u48 Z2331 48),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3515,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u52 52),Z4023,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1772,Z2613⟩,⟨⟨Z442,Z3710,Z442,Z442⟩,⟨(R Z1187 u32 32),(R Z4098 u32 32),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1923 6),Z2762⟩,⟨⟨(R Z601 u5 5),Z3860,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1383,Z2124,Z2888⟩,⟨⟨(R u1 Z804 1),Z3951,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1586 u127 127),Z2361,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3973,Z873,Z873⟩,(R u65 Z1670 65),(R u63 Z2401 63)⟩,⟨⟨(R u7 Z296 7),Z3579,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1055 u69 69),Z4046,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1827,Z2678⟩,⟨⟨Z484,Z3761,Z484,Z484⟩,⟨(R u57 Z1235 57),(R Z4123 u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1973 7),Z2793⟩,⟨⟨(R u6 Z653 6),Z3902,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1475 u89 89),Z2188,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3432,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z3991,Z907,Z907⟩,Z1716,(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3620,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4065,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1851,Z2694⟩,⟨⟨Z528,Z3791,Z528,Z528⟩,⟨(R Z1295 u58 58),Z4150,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u48 Z2016 48),Z2819⟩,⟨⟨(R u7 Z700 7),Z3918,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1511,Z2283,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z162,Z3488,Z162,Z162⟩,⟨Z942,Z4009,Z942,Z942⟩,Z1745,Z2579⟩,⟨⟨(R u65 Z399 65),Z3663,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),Z4084,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1900 u69 69),(R Z2726 u61 61)⟩,⟨⟨Z564,Z3829,Z564,Z564⟩,(R Z1346 u59 59),(R u57 Z2067 57),(R Z2857 u127 127)⟩,⟨⟨(R Z760 u32 32),Z3936,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u63 Z1552 63),Z2335,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3522,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z4028,Z990,Z990⟩,Z1784,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z451,Z3716,Z451,Z451⟩,⟨Z1198,(R Z4103 u107 107),Z1198,Z1198⟩,(R u70 Z1938 70),Z2767⟩,⟨⟨Z612,Z3864,Z612,Z612⟩,Z1390,(R (R Z2140 u44 44) u58 58),(R u128 Z2899 128)⟩,⟨⟨(R u65 Z824 65),Z3955,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u128 Z1622 128),(R Z2376 u112 112),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3401,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3979,Z882,Z882⟩,Z1693,(R u48 Z2437 48)⟩,⟨⟨(R u71 Z303 71),Z3589,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z4051,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1833,Z2682⟩,⟨⟨Z496,Z3769,Z496,Z496⟩,⟨Z1272,(R Z4128 u107 107),Z1272,Z1272⟩,(R u7 Z1978 7),Z2801⟩,⟨⟨(R u70 Z670 70),Z3906,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,(R (R Z2195 u44 44) u59 59),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3441,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,(R Z3995 u107 107),Z919,Z919⟩,Z1722,(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3641,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z4070,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1869,Z2698⟩,⟨⟨Z538,Z3806,Z538,Z538⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z4155,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,Z2023,(R u63 Z2824 63)⟩,⟨⟨(R u71 Z714 71),Z3922,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1518,(R Z2301 u61 61),(R u128 (R u125 Z3188 125) 128)⟩⟩,⟨⟨⟨Z188,Z3500,Z188,Z188⟩,⟨Z951,Z4015,Z951,Z951⟩,Z1749,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z422,Z3689,Z422,Z422⟩,⟨(R u71 Z1153 71),Z4088,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,Z2753⟩,⟨⟨(R Z576 u92 92),Z3833,(R Z576 u92 92),(R Z576 u92 92)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R u57 Z2076 57),Z2869⟩,⟨⟨(R Z787 u112 112),Z3943,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1562,(R u48 Z2341 48),(R u128 (R (R Z3313 u112 112) u127 127) 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3550,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z999 u92 92),Z4033,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1799,Z2630⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,⟨Z1207,Z4108,Z1207,Z1207⟩,(R u70 Z1946 70),Z2776⟩,⟨⟨(R Z628 u69 69),Z3874,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1398 u32 32),Z2154,(R u128 Z2903 128)⟩,⟨⟨Z847,(R Z3959 u107 107),Z847,Z847⟩,(R u128 Z1629 128),Z2382,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z860,Z3966,Z860,Z860⟩,(R u1 Z1647 1),(R u48 Z2389 48)⟩,⟨⟨(R u7 Z285 7),Z3569,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1022,(R Z4038 u107 107),Z1022,Z1022⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z469,Z3739,Z469,Z469⟩,⟨(R u57 Z1223 57),Z4114,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1952,Z2783⟩,⟨⟨(R u6 Z641 6),Z3879,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1433,(R (R Z2166 u105 105) u122 122),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3984,Z894,Z894⟩,Z1699,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3598,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4057,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1841,Z2687⟩,⟨⟨Z506,Z3780,Z506,Z506⟩,⟨Z1281,Z4135,Z1281,Z1281⟩,(R u71 Z1997 71),Z2807⟩,⟨⟨(R u70 Z679 70),Z3911,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1502 u32 32),Z2269,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3470,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z4002,Z928,Z928⟩,Z1731,Z2551⟩,⟨⟨(R u1 Z379 1),Z3652,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1126 7),Z4075,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1881,Z2704⟩,⟨⟨(R Z552 u44 44),Z3820,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1327,Z4162,Z1327,Z1327⟩,Z2040,Z2838⟩,⟨⟨(R u71 Z729 71),Z3929,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1525,(R Z2324 u105 105),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3510,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z974 u52 52),Z4020,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1763,Z2594⟩,⟨⟨Z434,Z3703,Z434,Z434⟩,⟨Z1170,(R Z4095 u32 32),Z1170,Z1170⟩,(R u6 Z1918 6),Z2759⟩,⟨⟨Z586,Z3854,Z586,Z586⟩,Z1377,Z2086,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3948,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1582 u127 127),Z2348,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z870,Z3970,Z870,Z870⟩,(R u1 Z1655 1),(R u63 Z2396 63)⟩,⟨⟨(R u7 Z293 7),Z3575,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1051 u69 69),Z4043,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1824 u44 44) u52 52),Z2675⟩,⟨⟨Z478,Z3758,Z478,Z478⟩,⟨(R u57 Z1231 57),Z4119,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1967 7),Z2790⟩,⟨⟨(R u6 Z648 6),Z3897,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u61 61),Z2181,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3425,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z900,Z3988,Z900,Z900⟩,Z1707,(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3610,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z4061,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1848,Z2691⟩,⟨⟨(R Z525 u107 107),Z3786,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R Z1292 u58 58),Z4147,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2004 71),(R u63 Z2814 63)⟩,⟨⟨(R u7 Z694 7),Z3915,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1508,(R (R Z2274 u107 107) u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3477,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z4006,Z935,Z935⟩,Z1742,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z386 1),Z3658,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1139 71),(R Z4080 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1890,Z2713⟩,⟨⟨Z557,Z3826,Z557,Z557⟩,Z1339,(R Z2061 u112 112),(R Z2853 u127 127)⟩,⟨⟨Z739,Z3933,Z739,Z739⟩,(R u63 Z1547 63),(R u48 Z2332 48),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3517,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z4025,Z978,Z978⟩,Z1773,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z443,Z3712,Z443,Z443⟩,⟨(R Z1189 u32 32),(R Z4099 u32 32),(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1924 6),Z2764⟩,⟨⟨(R Z602 u5 5),Z3861,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1384,Z2126,(R u128 Z2890 128)⟩,⟨⟨(R u1 Z811 1),Z3952,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1615,Z2362,Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3386,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3974,Z875,Z875⟩,(R u65 Z1673 65),(R (R (R Z2429 u107 107) u112 112) u127 127)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3581,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1056 u69 69),Z4048,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1828,Z2679⟩,⟨⟨Z490,Z3762,Z490,Z490⟩,⟨Z1269,(R Z4125 u107 107),Z1269,Z1269⟩,(R u7 Z1974 7),Z2796⟩,⟨⟨(R u70 Z661 70),Z3903,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,(R (R Z2191 u44 44) u59 59),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3433,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z3992,Z911,Z911⟩,Z1718,(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3632,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4066,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,Z2695⟩,⟨⟨Z529,Z3801,Z529,Z529⟩,⟨Z1312,Z4151,Z1312,Z1312⟩,Z2017,(R u63 Z2820 63)⟩,⟨⟨(R u7 Z703 7),(R Z3919 u107 107),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,(R Z2297 u61 61),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z163,Z3489,Z163,Z163⟩,⟨Z945,Z4010,Z945,Z945⟩,Z1746,Z2580⟩,⟨⟨(R u65 Z405 65),Z3665,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4085,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1901 u69 69),(R u125 Z2728 125)⟩,⟨⟨Z566,Z3830,Z566,Z566⟩,(R Z1347 u59 59),(R u57 Z2070 57),Z2859⟩,⟨⟨Z766,Z3940,Z766,Z766⟩,(R u63 Z1553 63),Z2337,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3524,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z993,Z4029,Z993,Z993⟩,(R Z1794 u107 107),(R Z2620 u59 59)⟩,⟨⟨Z453,Z3718,Z453,Z453⟩,⟨Z1200,Z4104,Z1200,Z1200⟩,(R u70 Z1940 70),Z2768⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,Z1391,(R (R Z2141 u44 44) u58 58),(R u128 Z2900 128)⟩,⟨⟨(R u65 Z830 65),Z3956,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u128 Z1623 128),(R Z2378 u112 112),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3405,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3980,Z884,Z884⟩,Z1694,(R u48 Z2439 48)⟩,⟨⟨(R u71 Z308 71),Z3591,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),Z4052,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1834,Z2683⟩,⟨⟨Z498,Z3773,Z498,Z498⟩,⟨Z1274,(R Z4129 u107 107),Z1274,Z1274⟩,(R u71 Z1988 71),Z2802⟩,⟨⟨(R u70 Z673 70),Z3907,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,(R Z2196 u59 59),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨Z88,Z3443,Z88,Z88⟩,⟨Z921,(R Z3996 u107 107),Z921,Z921⟩,Z1724,Z2511⟩,⟨⟨(R u1 Z370 1),Z3642,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z4071,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1874 u5 5),Z2699⟩,⟨⟨Z539,Z3813,Z539,Z539⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z4156,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,(R u48 Z2025 48),Z2829⟩,⟨⟨(R u71 Z717 71),Z3925,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1519,(R Z2302 u61 61),(R u125 Z3192 125)⟩⟩,⟨⟨⟨Z189,Z3501,Z189,Z189⟩,⟨Z956,Z4016,Z956,Z956⟩,Z1751,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z424,Z3690,Z424,Z424⟩,⟨(R u71 Z1155 71),(R Z4090 u32 32),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1909 6),Z2754⟩,⟨⟨(R Z577 u92 92),Z3835,(R Z577 u92 92),(R Z577 u92 92)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R u57 Z2078 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z789 u112 112),Z3944,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1563,(R u48 Z2342 48),(R u128 (R (R Z3314 u112 112) u127 127) 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3563,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1001 u92 92),Z4034,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1800,Z2639⟩,⟨⟨Z460,Z3724,Z460,Z460⟩,⟨Z1210,Z4109,Z1210,Z1210⟩,(R u70 Z1947 70),Z2777⟩,⟨⟨(R Z631 u69 69),Z3875,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1400 u32 32),Z2156,Z2904⟩,⟨⟨Z849,(R Z3960 u107 107),Z849,Z849⟩,(R u128 Z1633 128),(R u48 Z2383 48),Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z863,Z3967,Z863,Z863⟩,(R u1 Z1649 1),(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨(R u7 Z286 7),Z3570,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1025 u5 5),Z4039,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1821 u44 44),(R Z2645 u123 123)⟩,⟨⟨Z472,Z3742,Z472,Z472⟩,⟨(R u57 Z1225 57),Z4116,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1958,Z2784⟩,⟨⟨(R u6 Z642 6),Z3881,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1439,(R (R Z2167 u105 105) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z3985,Z895,Z895⟩,Z1701,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z313 71),Z3602,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4058,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1842,Z2688⟩,⟨⟨Z512,Z3782,Z512,Z512⟩,⟨Z1283,Z4136,Z1283,Z1283⟩,(R u71 Z2000 71),(R u63 Z2808 63)⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,(R Z1503 u32 32),(R (R Z2270 u107 107) u112 112),Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3471,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z4003,Z929,Z929⟩,Z1733,Z2560⟩,⟨⟨(R u1 Z382 1),Z3653,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1127 7),(R Z4077 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1883,Z2706⟩,⟨⟨(R Z553 u44 44),Z3823,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1328,Z4163,Z1328,Z1328⟩,Z2043,Z2839⟩,⟨⟨(R u71 Z730 71),Z3930,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1526,Z2329,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3512,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z975 u52 52),Z4021,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1768,Z2606⟩,⟨⟨Z437,Z3707,Z437,Z437⟩,⟨Z1176,(R Z4096 u32 32),Z1176,Z1176⟩,(R u6 Z1920 6),Z2760⟩,⟨⟨Z590,Z3858,Z590,Z590⟩,Z1378,Z2117,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z800 1),Z3949,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1583 u127 127),Z2354,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z871,Z3971,Z871,Z871⟩,(R u1 Z1656 1),(R u63 Z2398 63)⟩,⟨⟨(R u7 Z294 7),Z3577,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1053 u69 69),Z4044,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1825 u44 44) u52 52),Z2676⟩,⟨⟨Z480,Z3759,Z480,Z480⟩,⟨(R u57 Z1232 57),Z4120,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1968 7),Z2791⟩,⟨⟨(R u6 Z650 6),Z3900,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),Z2183,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3427,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,(R Z3989 u32 32),Z902,Z902⟩,Z1710,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3611,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z4063,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1849,Z2692⟩,⟨⟨(R Z526 u107 107),Z3787,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R Z1293 u58 58),Z4148,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2005,(R u63 Z2815 63)⟩,⟨⟨(R u7 Z695 7),Z3916,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1509,Z2276,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z141,Z3483,Z141,Z141⟩,⟨Z937,Z4007,Z937,Z937⟩,Z1743,(R Z2566 u58 58)⟩,⟨⟨Z391,Z3660,Z391,Z391⟩,⟨(R u71 Z1142 71),Z4081,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1892,(R Z2721 u61 61)⟩,⟨⟨Z560,Z3827,Z560,Z560⟩,(R Z1344 u59 59),(R Z2062 u112 112),(R Z2854 u127 127)⟩,⟨⟨(R u48 Z746 48),Z3934,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u63 Z1549 63),(R u48 Z2333 48),(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3519,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z980,Z4026,Z980,Z980⟩,Z1775,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z448,Z3713,Z448,Z448⟩,⟨Z1194,(R Z4100 u32 32),Z1194,Z1194⟩,(R u6 Z1925 6),Z2765⟩,⟨⟨Z607,Z3862,Z607,Z607⟩,Z1385,Z2135,(R u128 Z2893 128)⟩,⟨⟨Z814,(R Z3953 u32 32),Z814,Z814⟩,Z1616,Z2372,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3975,Z876,Z876⟩,(R u65 Z1679 65),(R (R (R Z2431 u107 107) u112 112) u127 127)⟩,⟨⟨(R u71 Z301 71),Z3582,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z4049,Z1057,Z1057⟩,Z1830,Z2680⟩,⟨⟨Z493,Z3763,Z493,Z493⟩,⟨Z1270,(R Z4126 u107 107),Z1270,Z1270⟩,(R u7 Z1976 7),Z2797⟩,⟨⟨(R u70 Z664 70),Z3904,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,(R (R Z2193 u44 44) u59 59),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3434,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z3993,Z913,Z913⟩,Z1720,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3633,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),(R Z4067 u107 107),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1858,Z2696⟩,⟨⟨Z532,Z3803,Z532,Z532⟩,⟨(R (R Z1316 u89 89) u92 92),Z4153,(R (R Z1316 u89 89) u92 92),(R (R Z1316 u89 89) u92 92)⟩,(R u48 Z2019 48),(R u63 Z2821 63)⟩,⟨⟨(R u7 Z704 7),(R Z3920 u107 107),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,(R Z2299 u61 61),(R u128 (R u125 Z3186 125) 128)⟩⟩,⟨⟨⟨Z164,Z3491,Z164,Z164⟩,⟨Z947,Z4011,Z947,Z947⟩,Z1747,Z2583⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3668,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1150 71),Z4086,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1902 u69 69),(R u125 Z2735 125)⟩,⟨⟨Z568,Z3831,Z568,Z568⟩,(R Z1348 u59 59),(R u57 Z2072 57),Z2862⟩,⟨⟨Z771,Z3941,Z771,Z771⟩,(R Z1555 u32 32),Z2339,(R u128 (R (R Z3311 u112 112) u127 127) 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3545,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z996,Z4030,Z996,Z996⟩,(R Z1797 u107 107),Z2626⟩,⟨⟨Z454,Z3719,Z454,Z454⟩,⟨Z1202,Z4106,Z1202,Z1202⟩,(R u70 Z1941 70),Z2770⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,Z1395,(R Z2142 u58 58),Z2901⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3957,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1627,(R Z2379 u112 112),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3410,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3981,Z886,Z886⟩,Z1695,(R u48 Z2450 48)⟩,⟨⟨(R u71 Z309 71),Z3593,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),(R Z4053 u107 107),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1836,Z2684⟩,⟨⟨Z500,Z3775,Z500,Z500⟩,⟨Z1275,(R Z4130 u107 107),Z1275,Z1275⟩,(R u71 Z1991 71),Z2803⟩,⟨⟨(R u70 Z674 70),Z3908,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,Z2263,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3445,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z3997,Z924,Z924⟩,Z1725,Z2541⟩,⟨⟨(R u1 Z373 1),Z3644,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),Z4072,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1875 u5 5),Z2700⟩,⟨⟨(R Z549 u44 44),Z3816,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4158,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u48 Z2028 48),Z2833⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1520,(R u125 Z2305 125),(R u125 Z3193 125)⟩⟩,⟨⟨⟨Z190,Z3505,Z190,Z190⟩,⟨Z965,Z4017,Z965,Z965⟩,Z1752,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z425,Z3691,Z425,Z425⟩,⟨(R u71 Z1156 71),(R Z4091 u32 32),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1912 6),Z2755⟩,⟨⟨(R Z578 u92 92),Z3837,(R Z578 u92 92),(R Z578 u92 92)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R u57 Z2080 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z791 u112 112),Z3945,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1565,(R u48 Z2343 48),(R u128 (R (R Z3315 u112 112) u127 127) 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3564,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1002 u92 92),(R Z4035 u32 32),(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1803,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z463,Z3733,Z463,Z463⟩,⟨Z1212,Z4110,Z1212,Z1212⟩,(R u70 Z1949 70),Z2780⟩,⟨⟨Z633,Z3876,Z633,Z633⟩,Z1428,Z2158,Z2908⟩,⟨⟨Z854,Z3961,Z854,Z854⟩,(R Z1634 u92 92),(R u63 (R u48 Z2385 48) 63),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z866,Z3968,Z866,Z866⟩,(R u1 Z1650 1),(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨(R u7 Z287 7),Z3572,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1027 u5 5),Z4041,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1822 u52 52),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z474,Z3749,Z474,Z474⟩,⟨(R u57 Z1226 57),Z4117,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1962 7),Z2785⟩,⟨⟨(R u6 Z644 6),Z3895,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1440,(R (R Z2168 u105 105) u122 122),Z3052⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3422,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3986,Z896,Z896⟩,Z1704,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3603,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4059,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1846,Z2689⟩,⟨⟨(R Z522 u107 107),Z3783,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1286,Z4137,Z1286,Z1286⟩,(R u71 Z2002 71),(R u63 Z2811 63)⟩,⟨⟨(R u7 Z688 7),(R Z3913 u32 32),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1504 u32 32),(R (R Z2271 u107 107) u112 112),Z3178⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z4004,Z931,Z931⟩,Z1736,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z383 1),Z3654,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1129 7),Z4078,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1884,Z2707⟩,⟨⟨Z554,Z3824,Z554,Z554⟩,⟨Z1333,Z4165,Z1333,Z1333⟩,Z2049,Z2844⟩,⟨⟨(R u71 Z732 71),Z3931,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1531,(R u48 Z2330 48),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3514,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z976 u52 52),(R Z4022 u107 107),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1769,Z2607⟩,⟨⟨Z440,Z3708,Z440,Z440⟩,⟨(R Z1184 u32 32),(R Z4097 u32 32),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1921 6),Z2761⟩,⟨⟨Z599,Z3859,Z599,Z599⟩,Z1379,Z2122,(R u128 Z2887 128)⟩,⟨⟨(R u1 Z802 1),Z3950,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1584 u127 127),Z2360,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3972,Z872,Z872⟩,(R u1 Z1659 1),(R u63 Z2399 63)⟩,⟨⟨(R u7 Z295 7),Z3578,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1054 u69 69),Z4045,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1826,Z2677⟩,⟨⟨Z481,Z3760,Z481,Z481⟩,⟨(R u57 Z1234 57),Z4121,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1971 7),Z2792⟩,⟨⟨(R u6 Z651 6),Z3901,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1454 u61 61),Z2185,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3428,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,(R Z3990 u32 32),Z905,Z905⟩,Z1715,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3613,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),(R Z4064 u32 32),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1850,Z2693⟩,⟨⟨Z527,Z3789,Z527,Z527⟩,⟨(R Z1294 u58 58),Z4149,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2011,(R u63 Z2817 63)⟩,⟨⟨(R u7 Z697 7),Z3917,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1510,Z2278,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z161,Z3486,Z161,Z161⟩,⟨Z939,Z4008,Z939,Z939⟩,Z1744,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u65 Z396 65),Z3661,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),Z4083,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1895,(R Z2722 u61 61)⟩,⟨⟨Z562,Z3828,Z562,Z562⟩,(R Z1345 u59 59),(R Z2063 u112 112),(R Z2856 u127 127)⟩,⟨⟨(R u48 Z752 48),Z3935,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u63 Z1550 63),Z2334,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3521,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z4027,Z981,Z981⟩,Z1778,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z450,Z3715,Z450,Z450⟩,⟨Z1196,Z4102,Z1196,Z1196⟩,(R u70 Z1935 70),Z2766⟩,⟨⟨Z609,Z3863,Z609,Z609⟩,Z1389,(R (R Z2138 u44 44) u58 58),(R u128 Z2896 128)⟩,⟨⟨(R u65 Z821 65),(R Z3954 u32 32),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u128 Z1617 128),Z2374,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3976,Z880,Z880⟩,(R (R Z1687 u105 105) u113 113),(R (R (R Z2433 u107 107) u112 112) u127 127)⟩,⟨⟨(R u71 Z302 71),Z3586,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),(R Z4050 u32 32),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1832,Z2681⟩,⟨⟨Z495,Z3767,Z495,Z495⟩,⟨Z1271,(R Z4127 u107 107),Z1271,Z1271⟩,(R u7 Z1977 7),Z2800⟩,⟨⟨(R u70 Z667 70),Z3905,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,(R (R Z2194 u44 44) u59 59),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3437,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z3994,Z916,Z916⟩,Z1721,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3635,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4068,Z1105,Z1105⟩,Z1860,Z2697⟩,⟨⟨Z533,Z3805,Z533,Z533⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z4154,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,(R u48 Z2022 48),(R u63 Z2823 63)⟩,⟨⟨(R u7 Z706 7),Z3921,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1514,(R Z2300 u61 61),(R u128 (R u125 Z3187 125) 128)⟩⟩,⟨⟨⟨Z187,Z3495,Z187,Z187⟩,⟨Z950,Z4012,Z950,Z950⟩,Z1748,Z2586⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,⟨(R u71 Z1152 71),Z4087,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1904 u69 69),(R Z2749 u113 113)⟩,⟨⟨(R Z574 u92 92),Z3832,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1365,(R u57 Z2074 57),Z2863⟩,⟨⟨Z777,Z3942,Z777,Z777⟩,Z1561,(R u48 Z2340 48),(R u128 (R Z3312 u127 127) 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3546,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z998 u92 92),Z4032,(R Z998 u92 92),(R Z998 u92 92)⟩,(R Z1798 u107 107),Z2627⟩,⟨⟨Z457,Z3721,Z457,Z457⟩,⟨Z1204,Z4107,Z1204,Z1204⟩,(R u70 Z1944 70),Z2771⟩,⟨⟨(R Z627 u69 69),Z3873,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1396 u32 32),(R (R Z2143 u44 44) u58 58),(R u128 Z2902 128)⟩,⟨⟨Z845,Z3958,Z845,Z845⟩,(R u128 Z1628 128),(R Z2381 u112 112),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3982,Z889,Z889⟩,Z1696,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z310 71),Z3595,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),Z4054,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1837,Z2685⟩,⟨⟨Z501,Z3776,Z501,Z501⟩,⟨Z1277,Z4133,Z1277,Z1277⟩,(R u71 Z1993 71),Z2804⟩,⟨⟨(R u70 Z676 70),Z3909,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,Z2264,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3446,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3998,Z925,Z925⟩,Z1727,Z2547⟩,⟨⟨(R u1 Z376 1),Z3645,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1122 7),Z4073,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1879,Z2701⟩,⟨⟨(R Z550 u44 44),Z3817,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1321 u92 92) u122 122),Z4159,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,Z2034,Z2835⟩,⟨⟨(R u71 Z723 71),Z3927,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1522,(R u125 Z2310 125),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3508,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z4018,Z972,Z972⟩,Z1754,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z431,Z3696,Z431,Z431⟩,⟨Z1158,(R (R Z4092 u32 32) u107 107),Z1158,Z1158⟩,(R u6 Z1914 6),Z2756⟩,⟨⟨(R Z579 u92 92),Z3839,(R Z579 u92 92),(R Z579 u92 92)⟩,(R (R Z1373 u92 92) u123 123),(R u57 Z2081 57),(R Z2882 u52 52)⟩,⟨⟨Z792,Z3946,Z792,Z792⟩,Z1566,(R u48 Z2345 48),Z3317⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3566,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1003 u92 92),Z4036,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1806,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z466,Z3735,Z466,Z466⟩,⟨Z1213,Z4111,Z1213,Z1213⟩,(R u70 Z1950 70),Z2781⟩,⟨⟨(R u6 Z635 6),Z3877,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,Z2161,(R u57 Z2926 57)⟩,⟨⟨Z856,Z3962,Z856,Z856⟩,Z1640,(R u48 Z2387 48),Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458864 ok2458864)
