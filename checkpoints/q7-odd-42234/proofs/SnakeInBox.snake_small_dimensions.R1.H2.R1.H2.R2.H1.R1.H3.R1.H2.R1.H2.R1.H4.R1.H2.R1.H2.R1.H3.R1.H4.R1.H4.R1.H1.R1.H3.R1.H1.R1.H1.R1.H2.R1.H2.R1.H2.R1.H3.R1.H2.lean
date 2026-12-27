import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2455912 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17114718439) (lf 286725) (lf 286725)) (node (lf 88253503491431971867082756) (lf 3457357) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504365) (lf 136354743648356) (lf 33539064504365) (lf 33539064504365)) (lf 52232909905995)) (node (node (lf 1302673) (lf 140754200477928) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 3506553) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12685090977) (lf 123710025195727)) (node (node (lf 12282175639) (lf 17249067233) (lf 12282175639) (lf 12282175639)) (node (lf 8781505959783715651750) (lf 12214255623) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027366537) (lf 13134568226422340206660)) (node (node (lf 12684861589) (lf 3424547) (lf 12684861589) (lf 12684861589)) (node (lf 9076653869361651925158) (lf 100066832859176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14966972619) (lf 61030076801099))) (node (node (node (lf 1597587) (lf 16040960177) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 3440987) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021037) (lf 1810525)) (node (node (lf 1319057) (lf 2072701) (lf 1319057) (lf 1319057)) (node (lf 129205167055019) (lf 3506559) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 1843297)) (node (node (lf 88520954929301) (lf 3227907) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 16643981319) (lf 3557187619) (lf 3557187619)) (lf 129206509478091) (lf 61029942616163)) (node (node (lf 14966595743) (lf 3162411) (lf 14966595743) (lf 14966595743)) (node (lf 11511308765289750265880) (lf 125356405981236) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1712333) (lf 129207851638955))) (node (node (node (lf 1122439) (lf 1071986469257216176) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 3506533) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672815) (lf 123709890978005)) (node (node (lf 12013723795) (lf 139104060407996) (lf 12013723795) (lf 12013723795)) (node (lf 90673421238059478307651620) (lf 12080685108) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042086981) (lf 1153045214564843680)) (node (node (lf 10404224882845128286226) (lf 3195149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 6863008549520194945170) (lf 14227767313) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7315529805) (lf 9076843046387410583718)) (node (node (lf 15100813471) (lf 3408183) (lf 15100813471) (lf 15100813471)) (node (lf 12416524441) (lf 116560715481146) (lf 12416524441) (lf 12416524441)) (lf 6241820741) (lf 13429788191944845393964))) (node (node (node (lf 1417361) (lf 16712130791) (lf 1417361) (lf 1417361)) (node (lf 89464347790445215167578120) (lf 3211631) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866543) (lf 9298167940976811344076)) (node (node (lf 99516339658901) (lf 1153061708850118878) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 15704563818) (lf 3154468903) (lf 3154468903)) (lf 1468216364241534982) (lf 15369789603)) (node (node (lf 1946378261) (lf 3277077) (lf 1946378261) (lf 1946378261)) (node (lf 846776247694688404) (lf 17046683665) (lf 846776247694688404) (lf 846776247694688404)) (lf 1695823) (lf 15638257833)) (node (node (lf 12013838499) (lf 3277119) (lf 12013838499) (lf 12013838499)) (node (lf 105016045559987) (lf 139652204838996) (lf 105016045559987) (lf 105016045559987)) (lf 14899789974) (lf 139104127590573)))) (node (node (node (node (lf 548871) (lf 17114718383) (lf 548871) (lf 548871)) (node (lf 125905424130211) (lf 3162451) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570860061) (lf 136354877866086) (lf 68723570860061) (lf 68723570860061)) (lf 104576584825608357357895706)) (node (node (lf 1433735) (lf 1153058410315186360) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 3375485) (lf 58827831861283) (lf 58827831861283)) (lf 17248526497) (lf 17114603743)) (node (node (lf 12282224791) (lf 17249050873) (lf 12282224791) (lf 12282224791)) (node (lf 11879702701) (lf 14227767303) (lf 11879702701) (lf 11879702701)) (lf 1044949476048404616) (lf 13134568226422339960868)) (node (node (lf 1302559) (lf 3195173) (lf 1302559) (lf 1302559)) (node (lf 9076653868811560468630) (lf 123156577386536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040845519) (lf 109412288176133265261609002))) (node (node (node (lf 73733) (lf 16040730801) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 3342687) (lf 30239724216359) (lf 30239724216359)) (lf 16980091061) (lf 53332555816989)) (node (node (lf 1543675923) (lf 68726792364093) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 1105925) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570650179) (lf 106390194929471084095471648)) (node (node (lf 88520954912905) (lf 3350935) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691405331) (lf 17046683655) (lf 3691405331) (lf 3691405331)) (lf 120410416439491) (lf 13208364209916567371814)) (node (node (lf 12819095703) (lf 3309867) (lf 12819095703) (lf 12819095703)) (node (lf 101717107974297) (lf 138550545711156) (lf 101717107974297) (lf 101717107974297)) (lf 5704933443) (lf 1071986469458493610))) (node (node (node (lf 1122313) (lf 1007715) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 3424615) (lf 127005875298467) (lf 127005875298467)) (lf 12819325111) (lf 121510733455565)) (node (node (lf 29138736029715) (lf 70927023595583) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 12483338298) (lf 15906218155) (lf 15906218155)) (lf 14295802051) (lf 7181475939)) (node (node (lf 120407194837147) (lf 3326221) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 15033171985) (lf 29140480991253) (lf 29140480991253)) (lf 100344827939109294114947140) (lf 66527500755045)) (node (node (lf 8264866511433774596240) (lf 3178809) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (lf 12544200348022960848916) (lf 15906726061))) (node (node (node (lf 1679533) (lf 2089207) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 3482023) (lf 97318121824421) (lf 97318121824421)) (lf 9371806279240076607646) (lf 9298154428528259072156)) (node (node (lf 6641530511650192507012) (lf 1148553160883421374) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 16912523388) (lf 7449468967) (lf 7449468967)) (lf 1695943) (lf 15772442819)) (node (node (lf 4093911069) (lf 3490073) (lf 4093911069) (lf 4093911069)) (node (lf 34638307680295) (lf 100065759117336) (lf 34638307680295) (lf 34638307680295)) (lf 5302214727) (lf 16712016101)) (node (node (lf 15235080355) (lf 3178821) (lf 15235080355) (lf 15235080355)) (node (lf 103916399648923) (lf 128657491050586) (lf 103916399648923) (lf 103916399648923)) (lf 135254830006422) (lf 61030076833871)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773485263) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 3375445) (lf 99517413531813) (lf 99517413531813)) (node (lf 11658900734477227884572) (lf 138554169589866) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 122610379350171)) (node (node (lf 1695919) (lf 8389615707) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 3473789) (lf 96218878664867) (lf 96218878664867)) (lf 855787295642878112) (lf 14967070927)) (node (node (lf 1677910037) (lf 17249018081) (lf 1677910037) (lf 1677910037)) (node (lf 1450159) (lf 15033171975) (lf 1450159) (lf 1450159)) (lf 1663051) (lf 128108474179749)) (node (node (lf 4228112411) (lf 3309863) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136309) (lf 136350717116456) (lf 66524279136309) (lf 66524279136309)) (lf 1513254010252525584) (lf 109412288176132714901618730))) (node (node (node (lf 1122437) (lf 17248919761) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 3490145) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971869) (lf 68725718605901)) (node (node (lf 5570224147) (lf 14020088513050138345532) (lf 5570224147) (lf 5570224147)) (node (lf 4094009387) (lf 1187845) (lf 4094009387) (lf 4094009387)) (lf 15235326147) (lf 141302345490641)) (node (node (lf 828746454143238280) (lf 3514795) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550840499) (lf 11274616849) (lf 12550840499) (lf 12550840499)) (lf 981897982156300482) (lf 128108608643271)) (node (node (lf 1318945) (lf 3244337) (lf 1318945) (lf 1318945)) (node (lf 16711622839) (lf 119858981978166) (lf 16711622839) (lf 16711622839)) (lf 12470404363979179180050) (lf 68726792478821))) (node (node (node (lf 237585) (lf 811059) (lf 237585) (lf 237585)) (node (lf 8486322021408760414342) (lf 3359083) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12819292335) (lf 139103053766813)) (node (node (lf 46732801187861) (lf 14093889002893577273406) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 14630821978) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 6913024067)) (node (node (lf 102815008776339) (lf 3260687) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363446580124630417428) (lf 15435874321) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480331) (lf 1621361843598295080)) (node (node (lf 6644080675) (lf 3391803) (lf 6644080675) (lf 6644080675)) (node (lf 34638576115755) (lf 139650460008506) (lf 34638576115755) (lf 34638576115755)) (lf 14765695124) (lf 139104127639757))) (node (node (node (lf 647185) (lf 2023607) (lf 647185) (lf 647185)) (node (lf 101716168335497) (lf 3473779) (lf 101716168335497) (lf 101716168335497)) (lf 17248542909) (lf 69825498701915)) (node (node (lf 30238247673875) (lf 70927023808609) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 1187847) (lf 12819243183) (lf 12819243183)) (lf 127007486173379) (lf 59930430972003)) (node (node (lf 85837127663781805736280084) (lf 3277083) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835849238) (lf 123155503644696) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449731143) (lf 1908905)) (node (node (lf 1351717) (lf 3162439) (lf 1351717) (lf 1351717)) (node (lf 105015911211163) (lf 125359358771296) (lf 105015911211163) (lf 105015911211163)) (lf 8120967193) (lf 69826438291535)))) (node (node (node (node (lf 1204359) (lf 9372022478413690945710) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 3490133) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091067) (lf 139654889193596) (lf 16980091067) (lf 16980091067)) (lf 122060556427418)) (node (node (lf 270353) (lf 8523833403) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 3383707) (lf 129204227498147) (lf 129204227498147)) (lf 1153025970560958624) (lf 140202699612319)) (node (node (lf 1677893641) (lf 3162371) (lf 1677893641) (lf 1677893641)) (node (lf 1450153) (lf 15435874311) (lf 1450153) (lf 1450153)) (lf 58829979607107) (lf 1044961022799544484)) (node (node (lf 6375858207) (lf 3424553) (lf 6375858207) (lf 6375858207)) (node (lf 31339638497305) (lf 102266661453876) (lf 31339638497305) (lf 31339638497305)) (lf 15101206735) (lf 130307900334251))) (node (node (node (lf 73735) (lf 17248886961) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 3375461) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148511) (lf 68725987057693)) (node (node (lf 10134659219) (lf 140754468831452) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 10201636888) (lf 7315267629) (lf 7315267629)) (lf 1017924579749298371) (lf 1153045214564942032)) (node (node (lf 50029859676187) (lf 3211529) (lf 50029859676187) (lf 50029859676187)) (node (lf 12282388643) (lf 12214255633) (lf 12282388643) (lf 12282388643)) (lf 5436448843) (lf 135805189808295)) (node (node (lf 10625473221738958618640) (lf 3424565) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12416622745) (lf 128655075131446) (lf 12416622745) (lf 12416622745)) (lf 5704933397) (lf 68726792478765))) (node (node (node (lf 630813) (lf 2023603) (lf 630813) (lf 630813)) (node (lf 31338833174565) (lf 3539307) (lf 31338833174565) (lf 31338833174565)) (lf 17114325151) (lf 139103322218701)) (node (node (lf 99516071190675) (lf 141304358887647) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 15301910628) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 106993846205060452603936802)) (node (node (lf 837756402579759250) (lf 3522835) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 16643981329) (lf 103915996881045) (lf 103915996881045)) (lf 14832738501) (lf 128108608659625)) (node (node (lf 6644129827) (lf 3178813) (lf 6644129827) (lf 6644129827)) (node (lf 94905178124558541550665754) (lf 126458065109076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16577716423) (lf 15906676909))) (node (node (node (lf 385055) (lf 8658034745) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 3408249) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819243169) (lf 69825364451407)) (node (node (lf 100615582834835) (lf 141304359002337) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452267) (lf 11274616839) (lf 16040452267) (lf 16040452267)) (lf 15637995717) (lf 59930430971973)) (node (node (lf 14832345243) (lf 3211553) (lf 14832345243) (lf 14832345243)) (node (lf 105015642742935) (lf 136349643374616) (lf 105015642742935) (lf 105015642742935)) (lf 14027448519) (lf 61030211084331)) (node (node (lf 29140078370853) (lf 3162443) (lf 29140078370853) (lf 29140078370853)) (node (lf 855787295844155546) (lf 138553498501216) (lf 855787295844155546) (lf 855787295844155546)) (lf 52233044189259) (lf 16040943847))))) (node (node (node (node (node (lf 548869) (lf 16040911055) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 3490127) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064504349) (lf 138553766936676) (lf 33539064504349) (lf 33539064504349)) (lf 52232909905947)) (node (node (lf 1433745) (lf 1153058410315186360) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 3539321) (lf 1400875) (lf 1400875)) (lf 17248526521) (lf 140202833862875)) (node (node (lf 100615985488019) (lf 2105599) (lf 100615985488019) (lf 100615985488019)) (node (lf 1450033) (lf 12214919222) (lf 1450033) (lf 1450033)) (lf 15637979273) (lf 13134568226422340206628)) (node (node (lf 14832345237) (lf 3457315) (lf 14832345237) (lf 14832345237)) (node (lf 9076653869361651925142) (lf 102265856147496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040714443) (lf 61030076801067))) (node (node (node (lf 1597603) (lf 17248936169) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 3490139) (lf 1368103) (lf 1368103)) (lf 139100906021021) (lf 53332555817045)) (node (node (lf 1450129) (lf 70926889492573) (lf 1450129) (lf 1450129)) (node (lf 129205167022243) (lf 3539327) (lf 129205167022243) (lf 129205167022243)) (lf 5570601027) (lf 6510338141)) (node (node (lf 84122774184073) (lf 3260675) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187603) (lf 16644104312) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 61029942616103)) (node (node (lf 10671579287) (lf 3195179) (lf 10671579287) (lf 10671579287)) (node (lf 11511308765289616048152) (lf 126455917625396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 15101206733) (lf 1071986469458690250))) (node (node (node (lf 1237127) (lf 1153052362329948336) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 3539301) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672799) (lf 123709890977997)) (node (node (lf 12013756563) (lf 1153060608667254972) (lf 12013756563) (lf 12013756563)) (node (lf 11879686315) (lf 12214255621) (lf 11879686315) (lf 11879686315)) (lf 11953868503918561476612) (lf 1153045214430625952)) (node (node (lf 10404368998033204142098) (lf 3244301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 14228267092) (lf 1482805) (lf 1482805)) (lf 6241755205) (lf 9076870068535266164902)) (node (node (lf 10805813401) (lf 3424567) (lf 10805813401) (lf 10805813401)) (node (lf 16711622825) (lf 119859250413626) (lf 16711622825) (lf 16711622825)) (lf 6241820693) (lf 15906726117))) (node (node (node (lf 1679505) (lf 2040055) (lf 1679505) (lf 1679505)) (node (lf 89464347826474012186542088) (lf 3285391) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866527) (lf 8265136760400524181660)) (node (node (lf 117108525703317) (lf 1153061708850118846) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 16643981317) (lf 4228243499) (lf 4228243499)) (lf 1468229558381068294) (lf 15772475619)) (node (node (lf 4093878299) (lf 3211543) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 17046839422) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436465227) (lf 16712016101)) (node (node (lf 15235063971) (lf 3309887) (lf 15235063971) (lf 15235063971)) (node (lf 105016045559979) (lf 123159932829786) (lf 105016045559979) (lf 105016045559979)) (lf 16510599318) (lf 9298226494919463764140)))) (node (node (node (node (lf 286739) (lf 140203773485287) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 3227987) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570810925) (lf 138553901154406) (lf 68723570810925) (lf 68723570810925)) (lf 104576584816600607743361050)) (node (node (lf 1695879) (lf 140754200363192) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 3391869) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12416589985) (lf 15101321375)) (node (node (lf 6715326495144419672198) (lf 17249050849) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702701) (lf 14228185172) (lf 11879702701) (lf 11879702701)) (lf 127556637982856) (lf 128108474425541)) (node (node (lf 4228128799) (lf 3227941) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 125355600674856) (lf 1515577) (lf 1515577)) (lf 8781650092566125297862) (lf 109411845445267746617638954))) (node (node (node (lf 172037) (lf 17248919785) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 3375457) (lf 56628003282983) (lf 56628003282983)) (lf 16980091053) (lf 51133398294605)) (node (node (lf 1812111379) (lf 14020102025499227553884) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 1089543) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644392003) (lf 123710025212113)) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 17046757502) (lf 3959840803) (lf 3959840803)) (lf 129206509461699) (lf 13208337187768711561254)) (node (node (lf 14966579351) (lf 3522861) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297269) (lf 139650057355316) (lf 136901614297269) (lf 136901614297269)) (lf 5704933395) (lf 1062978719843958954))) (node (node (node (lf 9739988966106397196292) (lf 1007699) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 3457383) (lf 127005875364007) (lf 127005875364007)) (lf 12819325103) (lf 139103053766869)) (node (node (lf 46732801122323) (lf 69826438225983) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 14227767301) (lf 11879686309) (lf 11879686309)) (lf 15369543875) (lf 6778806339)) (node (node (lf 102814874558611) (lf 3162383) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286629) (lf 15033573472) (lf 33538930286629) (lf 33538930286629)) (lf 14027432139) (lf 57731273498665)) (node (node (lf 1335331) (lf 3211577) (lf 1335331) (lf 1335331)) (node (lf 34638710399019) (lf 128655343566906) (lf 34638710399019) (lf 34638710399019)) (lf 121510330671253) (lf 139104127639781))) (node (node (node (lf 918828892453732484) (lf 17114783927) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 3359091) (lf 101716168335525) (lf 101716168335525)) (lf 12819341497) (lf 9298167940976408625308)) (node (node (lf 7822122132367603810436) (lf 2105473) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 17046683653) (lf 7449600047) (lf 7449600047)) (lf 15503843527) (lf 15772442787)) (node (node (lf 4093878293) (lf 3162395) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947558) (lf 102264782405656) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6375989323) (lf 15638241449)) (node (node (lf 12013887651) (lf 3195205) (lf 12013887651) (lf 12013887651)) (node (lf 103916399583387) (lf 136354072559706) (lf 103916399583387) (lf 103916399583387)) (lf 8120967253) (lf 61030076833839)))) (node (node (node (node (lf 1204357) (lf 140203773485231) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 3391829) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685107381) (lf 139653681234026) (lf 12685107381) (lf 12685107381)) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 8389615675) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 3506557) (lf 102816082665643) (lf 102816082665643)) (lf 1153025970829459632) (lf 17114587355)) (node (node (lf 2214797335) (lf 2105593) (lf 2214797335) (lf 2214797335)) (node (lf 11879686313) (lf 15033491552) (lf 11879686313) (lf 11879686313)) (lf 58829040083011) (lf 130307497435301)) (node (node (lf 6375596059) (lf 3326247) (lf 6375596059) (lf 6375596059)) (node (lf 31339772715033) (lf 138549740404776) (lf 31339772715033) (lf 31339772715033)) (lf 14027448525) (lf 131407546245323))) (node (node (node (lf 1220741) (lf 17248919729) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 3514795) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298010295745849426076) (lf 68725718605853)) (node (node (lf 3422773267) (lf 14020102025498287898684) (lf 3422773267) (lf 3422773267)) (node (lf 7315234859) (lf 1089553) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 123710025113761)) (node (node (lf 828750302635278472) (lf 3547567) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12148170915) (lf 11275477032) (lf 12148170915) (lf 12148170915)) (lf 1053955576194228418) (lf 131407143526599)) (node (node (lf 53328528793629) (lf 3309873) (lf 53328528793629) (lf 53328528793629)) (node (lf 101717107875993) (lf 123157516910646) (lf 101717107875993) (lf 101717107875993)) (lf 1744981) (lf 59930565189709))) (node (node (node (lf 368657) (lf 679987) (lf 368657) (lf 368657)) (node (lf 8486322024707362447494) (lf 3391851) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12819292319) (lf 123709890928845)) (node (node (lf 83417800140907063963435012) (lf 14093884496544365527102) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 15033171973) (lf 15906218149) (lf 15906218149)) (lf 14295867589) (lf 6913024035)) (node (node (lf 120407194820755) (lf 3293455) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464594523139899412) (lf 15436226662) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432133) (lf 15638257893)) (node (node (lf 2886000675) (lf 3440955) (lf 2886000675) (lf 2886000675)) (node (lf 34638576115739) (lf 119860995244116) (lf 34638576115739) (lf 34638576115739)) (lf 14295793812) (lf 139104127639725))) (node (node (node (lf 253959) (lf 2039929) (lf 253959) (lf 253959)) (node (lf 128104447402121) (lf 3539315) (lf 128104447402121) (lf 128104447402121)) (lf 12819308721) (lf 53332690034719)) (node (node (lf 30238650343447) (lf 70926889590881) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 1187975) (lf 16040468655) (lf 16040468655)) (lf 15503777987) (lf 57731139264549)) (node (node (lf 10805813403) (lf 3440925) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579116744491030) (lf 125354526933016) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449862223) (lf 16712016041)) (node (node (lf 29139809902627) (lf 3211591) (lf 29139809902627) (lf 29139809902627)) (node (lf 102816351084699) (lf 126458870415456) (lf 102816351084699) (lf 102816351084699)) (lf 189124053729304) (lf 69826438291503)))) (node (node (node (node (lf 1335431) (lf 16040960233) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 3178841) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665325) (lf 999920078253801626)) (node (node (lf 401425) (lf 8255266907) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 3408255) (lf 129205167038635) (lf 129205167038635)) (lf 1153024871049330848) (lf 17114587343)) (node (node (lf 3825410069) (lf 3187075) (lf 3825410069) (lf 3825410069)) (node (lf 1466419) (lf 15436144742) (lf 1466419) (lf 1466419)) (lf 12175256455500821782594) (lf 1062975421309026468)) (node (node (lf 10805829787) (lf 3457321) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119913) (lf 116560312827956) (lf 66524279119913) (lf 66524279119913)) (lf 1712335) (lf 130307900137643))) (node (node (node (lf 188423) (lf 15638077617) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 3391845) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 68725718556749)) (node (node (lf 10403094675) (lf 140754468831420) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 11274616837) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 1013431976714698912)) (node (node (lf 50031738724379) (lf 3227913) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388627) (lf 12215001142) (lf 12282388627) (lf 12282388627)) (lf 5167996997) (lf 9076870068535266394310)) (node (node (lf 10805829789) (lf 3473717) (lf 10805829789) (lf 10805829789)) (node (lf 16711622837) (lf 136351656640566) (lf 16711622837) (lf 16711622837)) (lf 51132995625029) (lf 68726792429645))) (node (node (node (lf 630829) (lf 1859763) (lf 630829) (lf 630829)) (node (lf 57728185999397) (lf 3178861) (lf 57728185999397) (lf 57728185999397)) (lf 105015911309487) (lf 139103322218653)) (node (node (lf 117108257235091) (lf 141304358887615) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 15435874309) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 15504023779)) (node (node (lf 981871590655615122) (lf 3178773) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571364) (lf 16644186232) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906480325) (lf 16712016103)) (node (node (lf 87650737709102135901454371) (lf 3277117) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 94905178124558541550600218) (lf 128657088397396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 14966907031) (lf 16980484301))) (node (node (node (lf 647199) (lf 8121032761) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 3424633) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17248542897) (lf 69825364451359)) (node (node (lf 10268893331) (lf 17249067261) (lf 10268893331) (lf 10268893331)) (node (lf 12819226791) (lf 11275395112) (lf 12819226791) (lf 12819226791)) (lf 14027382921) (lf 59930430971941)) (node (node (lf 10805813397) (lf 3277089) (lf 10805813397) (lf 10805813397)) (node (lf 135802505322663) (lf 138548666662936) (lf 135802505322663) (lf 135802505322663)) (lf 14966989007) (lf 59930565173323)) (node (node (lf 55528357437477) (lf 3195211) (lf 55528357437477) (lf 55528357437477)) (node (lf 846779546229620890) (lf 139653010145376) (lf 846779546229620890) (lf 846779546229620890)) (lf 52233044189211) (lf 17114718443))))) (node (node (node (node (node (lf 155655) (lf 16040911023) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 3178833) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860085) (lf 139653278580836) (lf 68723570860085) (lf 68723570860085)) (lf 104576584825608357357961290)) (node (node (lf 1695889) (lf 140754200477880) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 3187075) (lf 58827831877675) (lf 58827831877675)) (lf 12685025441) (lf 123710025195679)) (node (node (lf 10671546515) (lf 17249067233) (lf 10671546515) (lf 10671546515)) (node (lf 26941189365801) (lf 12482723847) (lf 26941189365801) (lf 26941189365801)) (lf 127557309087940) (lf 13134550210374361710628)) (node (node (lf 14832607389) (lf 3522851) (lf 14832607389) (lf 14832607389)) (node (lf 9076626847213796245654) (lf 116559507521576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14966972615) (lf 58830516477995))) (node (node (node (lf 873787397950718084) (lf 16040927409) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 3277149) (lf 30239321546787) (lf 30239321546787)) (lf 12685058221) (lf 53332555817037)) (node (node (lf 1712273) (lf 70926889492541) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 3178881) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 6510338129)) (node (node (lf 101715094462613) (lf 3293443) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959873587) (lf 16912449543) (lf 3959873587) (lf 3959873587)) (lf 129206375243971) (lf 61029808365607)) (node (node (lf 12819095707) (lf 3244331) (lf 12819095707) (lf 12819095707)) (node (lf 12416639157) (lf 128654940913716) (lf 12416639157) (lf 12416639157)) (lf 1843409) (lf 1071986469458690218))) (node (node (node (lf 1368199) (lf 1153052362061512880) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 3359079) (lf 100617059360931) (lf 100617059360931)) (lf 11732412989545260630046) (lf 139103322218715)) (node (node (lf 801725406134829203) (lf 2089087) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11611234469) (lf 12214902838) (lf 11611234469) (lf 11611234469)) (lf 11953940565910645915652) (lf 1859683)) (node (node (lf 10404369013426501156891) (lf 3260685) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33538661834789) (lf 14630469649) (lf 33538661834789) (lf 33538661834789)) (lf 7315497029) (lf 9076870067985174806694)) (node (node (lf 15100813469) (lf 3473719) (lf 15100813469) (lf 15100813469)) (node (lf 16711622809) (lf 123157785346106) (lf 16711622809) (lf 16711622809)) (lf 5704818709) (lf 16980484331))) (node (node (node (lf 1417373) (lf 16712130743) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 3309935) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833775) (lf 9298167940976811344028)) (node (node (lf 117110136316053) (lf 1153061708849987774) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 16644087928) (lf 7449468971) (lf 7449468971)) (lf 1630403) (lf 15504007363)) (node (node (lf 6241361947) (lf 3227927) (lf 6241361947) (lf 6241361947)) (node (lf 1499191) (lf 92369177608216) (lf 1499191) (lf 1499191)) (lf 6376005711) (lf 1908965)) (node (node (lf 11476983971) (lf 3350935) (lf 11476983971) (lf 11476983971)) (node (lf 105016045559963) (lf 125358956118106) (lf 105016045559963) (lf 105016045559963)) (lf 16510402710) (lf 1957999)))) (node (node (node (node (lf 548883) (lf 131407411994831) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 3277139) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570810909) (lf 139653412798566) (lf 68723570810909) (lf 68723570810909)) (lf 104576584825607806998102042)) (node (node (lf 1433759) (lf 8523849851) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 3416479) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 17248493745) (lf 140202833862863)) (node (node (lf 1253401) (lf 2105597) (lf 1253401) (lf 1253401)) (node (lf 11879702697) (lf 14630469639) (lf 11879702697) (lf 11879702697)) (lf 127557309087880) (lf 130307497681093)) (node (node (lf 6375612447) (lf 3211559) (lf 6375612447) (lf 6375612447)) (node (lf 31339772813353) (lf 126455112319016) (lf 31339772813353) (lf 31339772813353)) (lf 1712209) (lf 109412288176133265261412394))) (node (node (node (lf 303109) (lf 15906709713) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 3408225) (lf 56628540153895) (lf 56628540153895)) (lf 16980091037) (lf 68725718605909)) (node (node (lf 5570207763) (lf 14020102025499227553852) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 1106053) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 141302345490653)) (node (node (lf 720660063086346376) (lf 3449251) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959840787) (lf 10200743953) (lf 3959840787) (lf 3959840787)) (lf 129207314800843) (lf 13208364209916567142438)) (node (node (lf 14966841503) (lf 3178801) (lf 14966841503) (lf 14966841503)) (node (lf 12416639145) (lf 102266795671606) (lf 12416639145) (lf 12416639145)) (lf 6107586627) (lf 1071985919098699946))) (node (node (node (lf 11342651529) (lf 1007667) (lf 11342651529) (lf 11342651529)) (node (lf 6715398561535624495238) (lf 3539303) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12819325087) (lf 121510733455517)) (node (node (lf 29139004497941) (lf 14093889002893577404510) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 14228168788) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 6778806307)) (node (node (lf 120407060603027) (lf 3211535) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782372) (lf 15301640209) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13758980293) (lf 66527500754985)) (node (node (lf 2617548835) (lf 3277113) (lf 2617548835) (lf 2617548835)) (node (lf 34638710399003) (lf 136351925076026) (lf 34638710399003) (lf 34638710399003)) (lf 14765695172) (lf 130307900350669))) (node (node (node (lf 253969) (lf 2023655) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 3391859) (lf 92919941079177) (lf 92919941079177)) (lf 12819341489) (lf 1826911)) (node (node (lf 7822230220957683957892) (lf 70927023841401) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 17046741118) (lf 11879702699) (lf 11879702699)) (lf 1892551) (lf 8634112179769926238370)) (node (node (lf 6241361941) (lf 3195163) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835947542) (lf 116558433779736) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449731147) (lf 2040041)) (node (node (lf 15235113123) (lf 3227973) (lf 15235113123) (lf 15235113123)) (node (lf 105015911276715) (lf 138553095848026) (lf 105015911276715) (lf 105015911276715)) (lf 6510256153) (lf 69826438324303)))) (node (node (node (node (lf 1335429) (lf 140203773452495) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 3424597) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685107373) (lf 138555109113976) (lf 12685107373) (lf 12685107373)) (lf 122610245001371)) (node (node (lf 1187857) (lf 8523833451) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 3539325) (lf 129204361732267) (lf 129204361732267)) (lf 1153025970829459616) (lf 14967070879)) (node (node (lf 1677910025) (lf 17249018081) (lf 1677910025) (lf 1677910025)) (node (lf 11879686313) (lf 15301640199) (lf 11879686313) (lf 11879686313)) (lf 58829979623499) (lf 1062977070778040516)) (node (node (lf 4228112407) (lf 3375401) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136297) (lf 139649252048936) (lf 66524279136297) (lf 66524279136297)) (lf 123709085573325) (lf 131407546245291))) (node (node (node (lf 1351813) (lf 15906513073) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 3309923) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1564735) (lf 68725987057749)) (node (node (lf 5570256915) (lf 141304224653533) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 1187973) (lf 3288703013) (lf 3288703013)) (lf 15235342531) (lf 141302345490593)) (node (node (lf 828750302635262088) (lf 3383707) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12148170899) (lf 12080021521) (lf 12148170899) (lf 12148170899)) (lf 1053962173398212802) (lf 135805726941351)) (node (node (lf 53328528793625) (lf 3375413) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614297241) (lf 125356540198966) (lf 136901614297241) (lf 136901614297241)) (lf 6241820755) (lf 59930565189677))) (node (node (node (lf 630801) (lf 1666398938913718322) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 3441003) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 17114325175) (lf 139103322218709)) (node (node (lf 83418980732527781374738436) (lf 141304358953199) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 15033475168) (lf 15906349229) (lf 15906349229)) (lf 15369609413) (lf 7181459523)) (node (node (lf 120409073901723) (lf 3326223) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608667668) (lf 15704342545) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 3422871587) (lf 3506491) (lf 3422871587) (lf 3422871587)) (node (lf 34638576050203) (lf 123159530176596) (lf 34638576050203) (lf 34638576050203)) (lf 120960574849172) (lf 16980484325))) (node (node (node (lf 385031) (lf 8658034793) (lf 385031) (lf 385031)) (node (lf 97318121808009) (lf 3252619) (lf 97318121808009) (lf 97318121808009)) (lf 12819308705) (lf 69825498701903)) (node (node (lf 10256524826167014998022) (lf 1729453183732744288) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11745452199) (lf 10200743943) (lf 11745452199) (lf 11745452199)) (lf 15503843527) (lf 59930162520101)) (node (node (lf 10537361557) (lf 3522845) (lf 10537361557) (lf 10537361557)) (node (lf 101717107957911) (lf 126454038577176) (lf 101717107957911) (lf 101717107957911)) (lf 100949364644900102929465414) (lf 1925227)) (node (node (lf 55528088969251) (lf 3227975) (lf 55528088969251) (lf 55528088969251)) (node (lf 855787295844221098) (lf 128657893703776) (lf 855787295844221098) (lf 855787295844221098)) (lf 189124053827608) (lf 13503516619794991923246)))) (node (node (node (node (lf 1597575) (lf 17248936173) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 3359067) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103916399665309) (lf 120960977551514)) (node (node (lf 663569) (lf 8255266875) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 3441023) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 17114587295)) (node (node (lf 2214797321) (lf 3195139) (lf 2214797321) (lf 2214797321)) (node (lf 3691421747) (lf 15704342535) (lf 3691421747) (lf 3691421747)) (lf 12175328513094859710530) (lf 1062977070777794724)) (node (node (lf 10805829783) (lf 3506473) (lf 10805829783) (lf 10805829783)) (node (lf 66524279119897) (lf 119858847760436) (lf 66524279119897) (lf 66524279119897)) (lf 15101206735) (lf 131407411962059))) (node (node (node (lf 319495) (lf 1153052362330144976) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 3424613) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705583) (lf 68725718556701)) (node (node (lf 12013707411) (lf 140754468700348) (lf 12013707411) (lf 12013707411)) (node (lf 7315234853) (lf 11275378728) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 1153045214564941984)) (node (node (lf 50031738740763) (lf 3293449) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 12482723857) (lf 12550824099) (lf 12550824099)) (lf 6241755211) (lf 9076870068535266394278)) (node (node (lf 10805829785) (lf 3522869) (lf 10805829785) (lf 10805829785)) (node (lf 101716973658265) (lf 138550679928886) (lf 101716973658265) (lf 101716973658265)) (lf 51132995624981) (lf 68726792429613))) (node (node (node (lf 9887797121271134814212) (lf 16510632114) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 3309933) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105015911309471) (lf 139103053717709)) (node (node (lf 117108525670547) (lf 141304358756543) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 15436128358) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 15772459235)) (node (node (lf 981886983952629915) (lf 3195157) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571348) (lf 16912449553) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906611405) (lf 1908967)) (node (node (lf 11208532131) (lf 3162431) (lf 11208532131) (lf 11208532131)) (node (lf 94905178115550791936065562) (lf 136353669906516) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16577716375) (lf 16980484269))) (node (node (node (lf 647215) (lf 1693423836756508728) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 3449251) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 17248542881) (lf 12913153249393756454942)) (node (node (lf 100615985504407) (lf 17249067257) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 12080021511) (lf 16040452263) (lf 16040452263)) (lf 15637995657) (lf 57731139018789)) (node (node (lf 12684894365) (lf 3359011) (lf 12684894365) (lf 12684894365)) (node (lf 135801968320663) (lf 139648178307096) (lf 135801968320663) (lf 135801968320663)) (lf 16040730831) (lf 59930565173291)) (node (node (lf 55528894308389) (lf 3293515) (lf 55528894308389) (lf 55528894308389)) (node (lf 855786745484361882) (lf 126459138850916) (lf 855786745484361882) (lf 855786745484361882)) (lf 51133398278219) (lf 16040943823))))) (node (node (node (node (node (lf 286727) (lf 17114718415) (lf 286727) (lf 286727)) (node (lf 99517145063587) (lf 3211601) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860077) (lf 128658296356966) (lf 68723570860077) (lf 68723570860077)) (lf 104576584825608357357961242)) (node (node (lf 1302663) (lf 136905708339384) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 3219847) (lf 58827831894059) (lf 58827831894059)) (lf 17248526513) (lf 15101321423)) (node (node (lf 12282159251) (lf 17249050873) (lf 12282159251) (lf 12282159251)) (node (lf 1369121227842879504) (lf 12483354682) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 114362498449544) (lf 13134568224772871192612)) (node (node (lf 8117414157133615939732) (lf 3178789) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076653869361651826838) (lf 119858042454056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040714439) (lf 109412288176133265261609034))) (node (node (node (lf 1089541) (lf 17248936145) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 3318163) (lf 56627600613411) (lf 56627600613411)) (lf 12685058205) (lf 68725987057755)) (node (node (lf 1204243) (lf 70926889361469) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 3211649) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570617411) (lf 6510321745)) (node (node (lf 88520954929289) (lf 3326211) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691405347) (lf 16912539772) (lf 3691405347) (lf 3691405347)) (lf 129207314784459) (lf 13208364209916567371846)) (node (node (lf 14966579355) (lf 3260715) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974313) (lf 136351522422836) (lf 101717107974313) (lf 101717107974313)) (lf 6107603027) (lf 8781713157805590528170))) (node (node (node (lf 1630343) (lf 1153051262549885104) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 3408231) (lf 127005338427555) (lf 127005338427555)) (lf 11732696719070832476190) (lf 123709890977949)) (node (node (lf 1220629) (lf 70927023726655) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 12482723845) (lf 12684992683) (lf 12684992683)) (lf 13758931139) (lf 6913040483)) (node (node (lf 102815008792731) (lf 3293453) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834773) (lf 14630920282) (lf 33538661834773) (lf 33538661834773)) (lf 7315628109) (lf 1908841)) (node (node (lf 15100813465) (lf 3522871) (lf 15100813465) (lf 15100813465)) (node (lf 9150418326558640242840) (lf 125356808634426) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 51132995510293) (lf 15906726093))) (node (node (node (lf 1679517) (lf 17114783975) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678565896) (lf 3342703) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551833759) (lf 9298167940976811278492)) (node (node (lf 117110136348821) (lf 1153061708313116862) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 16912449541) (lf 4228243495) (lf 4228243495)) (lf 15503777987) (lf 15504007331)) (node (node (lf 2214830101) (lf 3277079) (lf 2214830101) (lf 2214830101)) (node (lf 34638441930791) (lf 98966247473176) (lf 34638441930791) (lf 34638441930791)) (lf 7449747535) (lf 15638241449)) (node (node (lf 12013854883) (lf 3547567) (lf 12013854883) (lf 12013854883)) (node (lf 103916399648939) (lf 126458467762266) (lf 103916399648939) (lf 103916399648939)) (lf 135254830006422) (lf 69826438324327)))) (node (node (node (node (lf 548899) (lf 131407411994799) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 3342675) (lf 125906229436579) (lf 125906229436579)) (node (lf 11658617006051033448476) (lf 136355146301546) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 122610379350219)) (node (node (lf 1695903) (lf 8389615723) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 3441021) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 17248428193) (lf 140202833862815)) (node (node (lf 13745439023113) (lf 17249050849) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702697) (lf 14630838362) (lf 11879702697) (lf 11879702697)) (lf 127557309071496) (lf 125909316706469)) (node (node (lf 2080595991) (lf 3227943) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813337) (lf 128654135607336) (lf 31339772813337) (lf 31339772813337)) (lf 53331750412365) (lf 109412288167125515646877738))) (node (node (node (lf 565253) (lf 15906709681) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 3440993) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971885) (lf 51133398294557)) (node (node (lf 1812127763) (lf 14020102025499227422780) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 139269) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 123710025212065)) (node (node (lf 828750302635278484) (lf 3482023) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12282405043) (lf 10201735192) (lf 12282405043) (lf 12282405043)) (lf 129207314768067) (lf 13208364209366475784230)) (node (node (lf 8191210140627843104918) (lf 3211569) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416639129) (lf 116560447045686) (lf 12416639129) (lf 12416639129)) (lf 6107586579) (lf 1941613))) (node (node (node (lf 6198790635083801870468) (lf 811091) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 3228009) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17114325179) (lf 139103053766861)) (node (node (lf 46732801155093) (lf 14093889002893577404478) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 14630469637) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 7181492323)) (node (node (lf 120409073885339) (lf 3244303) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782356) (lf 15302008932) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738507) (lf 66527500738601)) (node (node (lf 2885984291) (lf 3359035) (lf 2885984291) (lf 2885984291)) (node (lf 33539064487963) (lf 138550948364346) (lf 33539064487963) (lf 33539064487963)) (lf 120960574849172) (lf 130307900350637))) (node (node (node (lf 385041) (lf 16577781943) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 3424627) (lf 128104447402149) (lf 128104447402149)) (lf 12819341473) (lf 53332690034767)) (node (node (lf 1237015) (lf 70927023841377) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 139271) (lf 11879702695) (lf 11879702695)) (lf 13893165251) (lf 1876069)) (node (node (lf 6241624093) (lf 3244315) (lf 6241624093) (lf 6241624093)) (node (lf 11437233557518980268054) (lf 119856968712216) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6375989319) (lf 16712016041)) (node (node (lf 8338730055520019054755) (lf 3342661) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911276699) (lf 139652607492186) (lf 105015911276699) (lf 105015911276699)) (lf 8120868889) (lf 69826438324271)))) (node (node (node (node (lf 1597573) (lf 140203773452463) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 3473749) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685107357) (lf 139654620758136) (lf 12685107357) (lf 12685107357)) (lf 122060556427466)) (node (node (lf 139273) (lf 8523833435) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 3359103) (lf 102815948431523) (lf 102815948431523)) (lf 1153025970829394080) (lf 140202699612367)) (node (node (lf 3825410071) (lf 2105569) (lf 3825410071) (lf 3825410071)) (node (lf 1450157) (lf 15301927012) (lf 1450157) (lf 1450157)) (lf 58829979639883) (lf 1062977070778040484)) (node (node (lf 6375596055) (lf 3408169) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136281) (lf 100067638165556) (lf 66524279136281) (lf 66524279136281)) (lf 14027448525) (lf 130307900334283))) (node (node (node (lf 1613957) (lf 17248886993) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 3342691) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 34638576148527) (lf 68725987057741)) (node (node (lf 82814444134824463330082835) (lf 139104127525053) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 10200743941) (lf 4094042157) (lf 4094042157)) (lf 15235375299) (lf 123709890896033)) (node (node (lf 1269787) (lf 3178761) (lf 1269787) (lf 1269787)) (node (lf 12550856883) (lf 12080783412) (lf 12550856883) (lf 12550856883)) (lf 1679437) (lf 131407143297191)) (node (node (lf 53328528777241) (lf 3391797) (lf 53328528777241) (lf 53328528777241)) (node (lf 12416622761) (lf 126456051843126) (lf 12416622761) (lf 12416622761)) (lf 5704933445) (lf 68726792478797))) (node (node (node (lf 368669) (lf 2023651) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 3457387) (lf 1384489) (lf 1384489)) (lf 17114325167) (lf 123709890928797)) (node (node (lf 86321931657363) (lf 141304358953151) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 15301640197) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15369674949) (lf 7181459491)) (node (node (lf 120409073868947) (lf 3391763) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447573) (lf 15704662122) (lf 103916265447573) (lf 103916265447573)) (lf 15906513101) (lf 15638257893)) (node (node (lf 6644097059) (lf 3522875) (lf 6644097059) (lf 6644097059)) (node (lf 94905178124558541550665770) (lf 125358553464916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 120960574849172) (lf 15906676941))) (node (node (node (lf 647175) (lf 70926621024313) (lf 647175) (lf 647175)) (node (lf 6789194545579406164104) (lf 3375481) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17248542905) (lf 69825498701855)) (node (node (lf 87421443301523) (lf 17249067261) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 10201653272) (lf 12819226795) (lf 12819226795)) (lf 14027382981) (lf 55531981545509)) (node (node (lf 12684861595) (lf 3178785) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091735) (lf 128653061865496) (lf 105015777091735) (lf 105015777091735)) (lf 14027448523) (lf 61030211084363)) (node (node (lf 55528894275619) (lf 3342663) (lf 55528894275619) (lf 55528894275619)) (node (lf 855787295844221082) (lf 136354475212896) (lf 855787295844221082) (lf 855787295844221082)) (lf 1794139) (lf 13503584176538449985582)))) (node (node (node (node (lf 1335443) (lf 16040960209) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 3391835) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021045) (lf 122060489179290)) (node (node (lf 1187977) (lf 8255135803) (lf 1187977) (lf 1187977)) (node (lf 129204361715875) (lf 3473791) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 9371954918371161129118)) (node (node (lf 84626873552489231146975240) (lf 3219847) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959857203) (lf 15704580202) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 1892455)) (node (node (lf 12819112095) (lf 3522857) (lf 12819112095) (lf 12819112095)) (node (lf 66524279021593) (lf 123157382692916) (lf 66524279021593) (lf 66524279021593)) (lf 15101206733) (lf 131407411765419))) (node (node (node (lf 581639) (lf 1153052362330144944) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 3457381) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 105180088500219139439820828)) (node (node (lf 10403111059) (lf 1153060608667254972) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 12080021509) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 9445746397716005126304)) (node (node (lf 50031738707987) (lf 3178765) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 12483436602) (lf 12550824083) (lf 12550824083)) (lf 7315497035) (lf 8781695141208057757862)) (node (node (lf 123705863954585) (lf 3359031) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614280857) (lf 139650191573046) (lf 136901614280857) (lf 136901614280857)) (lf 46734814781461) (lf 13429720636300764741676))) (node (node (node (lf 1286289) (lf 17114800375) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582308) (lf 3342701) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866551) (lf 139103053717661)) (node (node (lf 117110136283283) (lf 140203773386943) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 15704342533) (lf 7449485359) (lf 7449485359)) (lf 56630151012419) (lf 15369789635)) (node (node (lf 1286173) (lf 3227925) (lf 1286173) (lf 1286173)) (node (lf 828761849185206420) (lf 16912621692) (lf 828761849185206420) (lf 828761849185206420)) (lf 8707854109071898132676) (lf 15638257833)) (node (node (lf 11476967587) (lf 3211583) (lf 11476967587) (lf 11476967587)) (node (lf 94905178124557991190806554) (lf 138552693194836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16510599366) (lf 139104127590605))) (node (node (node (lf 9961593105864873607174) (lf 136905775456441) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 3473785) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12685090993) (lf 15101321435)) (node (node (lf 10671562903) (lf 17249067257) (lf 10671562903) (lf 10671562903)) (node (lf 16040583343) (lf 12080701492) (lf 16040583343) (lf 16040583343)) (lf 15638077637) (lf 59930162274341)) (node (node (lf 14832378013) (lf 3391779) (lf 14832378013) (lf 14832378013)) (node (lf 7010591510958326464662) (lf 98967321215016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13893198023) (lf 59930564976683)) (node (node (lf 55528894341157) (lf 3342667) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548349) (lf 128658162139236) (lf 1548349) (lf 1548349)) (lf 51133398278171) (lf 16040943791))))))
set_option maxRecDepth 524288 in
private def p2455912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c01248d58d921e423e9cc4d17ea223c44a8bf917f6235c3e98c3b11ae31345fa889b17c618646268bf5111e2fe461d88d5112a2fec1f288f711cd30ee6268bf511362f8c638814f1696235c4478bf915aa30ec210806b1922323e3ed88b898e331345fa888f17f222545fd8ad51696226c5f188d711aa2c4c638846111ee31a445c8423084201ac2a8861c91ab31345fa889517f623545898b4b11362f8c4048c7091ab235c6268bf5112a2fec4478bf911362f8c5a58b1311aa236c64985830c360f9445e48d591ae31345fa889517f6223c5fc889b17c62d2c56a8c8f1876108c0358c9511aa185c64bc551117132566268bf5112a2fec4478c8b17f1323e6268bf5111e2fe42108c3b91ae31345fa888f18762fe246bcc4d17ea22545fd888f17f2226c5f18b4b16262b54327865100d6108446b8859191e324c64a8c9111c93256638861105260fe2649c46308c2024a648cc4d17ea223c5fc889511ee2fea647c8d7067e2c4c56a833d004a21646268bf511362f8c4478bf9112a2fec34b85290c3e0fbc645c8f711c9235e6268bf5111e2fe444d8be30c9e2d2c56a865100d6108444a8bfb11ae0fd41648c5e91af31345fa888f17f2226c5f1864f16962b54328806b084222545fd8b1308c611840498c711916235c3ee88ba991b1b8442e4c8b911e2fe444a8bfb191323dc643c80711c1321651d8c83951a29e2640cb71019e2e7a63fc36b0e5231f64e28c7794d2292a62bc22f046230ae615801098a707c438d4c4d98ae2fec6268c530f3e1e8415082a316962c4c56a886918ee024c2bf852b0b0217a401280c110b931de43484630d3a23a262bcc7717f2314c62682a105460a6c5a58b1315aa225c62b8be30a5e14b42938025012601ac0ab833f0ca231e263dc0c706a131de6298c4d05420a8c14d8b4b16262b54446889117f62f8c297852d0a4e0094049806b18ee055c19f8463030a0fda63cc3f7035a186263bcc53189a0a841518b4b16262b54446889117f62f8c2978c71004a31d60ab861898e711341fb4c61925e28fa62ac22d06d5314e62682a105362d2c5898ad518aa314c5fd888d112e2fe45f1815502ae053c0498c470fa201ac3d1864f0b12185a629cc55189a0a8414d8b4b16262b546308bf911222f8c0aa8157029e31c46298c4700d6185c636c55d0f4531866308c6718aa31345a58ad502f20fc43e88c6c98ab315430f8be311222fe43e28c6118aa187c5f1889717f6224462f8bf898ab318462682a1053631545f1889711222fec5fc8c7318ea1f143d14c758f2a236445d4c7390b61e6445d88dd07ed31a61fb885911c531565a58b1315aa18746388bfb111a2fe462a865100d5318662682a116962c4c1f58c6117f631a45fc889117c6187c638c6990d2e024a634cc6117f631341f18b4b15aa31a46364c6f8dc62172636c8f70ff6238c42b87a298d724740084c63926a2842621c01103fe310a630cc4d07d60a6c5a58ad5111a225c5fc8be3084631aa62ac64f0c3931365a58ad5189a315442d83fb18c2318c5fd888d112e2fe45f18423084231ae30e8c658c9e01aa631cc61189a315442d83fb07fa2d2c5898ad508c6118462980930f5231a45fc889117c61a5c30f4c61989a315442d83fb07fa2d2c5898ad518ae2fec2318461012614842968c6098ab31345a58b1315aa31545fd8c6b18a61eb463183fb07f20cf419f8c650049318e5898b4b18aa2fec6358c530f5a1e946268ad518d2318c5fc889117c614b4049846118b20ff2635cc5517f631345a58b1315aa118c1fc83fd067a0cfc0128c630f5631a45fc889117c61a6430f4c6988461f42631cb4b15aa14bc2928c6197c622445fc8423084201aa62acc4d16962c4c56a888d112e2fe45f18c550a5e315c1fd8c59867a0cfc0124c57911a2fe42118c5898ab1eac3e886510c3931365a58b1315aa31540bb8c4d02aa055c6238c5d18a62fec4468c5917f21f4462b4c5d8f4a1eb416a855100d5313662a817716962b545f18c5d1122313262acb4b15aa31540ab814b17c6225c4488bfb17f21f4462fc8f7117531565a58b1315aa311c62f8155029e3154012833d07ea31843d287ad0fa214b45fc8093111a318a62fcc5f02b605e45f1889117f2319e3e288c098bf2f8c4488bf9112e2fec56a8b13188e2d2c0a387d118bd31565a58b1315aa05540a78c490a5e1f443d68bf9111a3152632cb4b162614bc2958be30126225c631c46117f531860d28b4b16262b5417f80931022160c5fd8c57111a225c5fc8be3029e1f4262ecbe311222fe462b8b4b15aa05dc210806b0a9e317262fc7fb0f4931765f1889117f2225c5fd8c5b91ee22e262ccb4b15aa223444b8bf917c61084293806a98af2d2c5898ad50f561ea437486eb004a055c0a88be3112e31565fd8c53902620440494c51929a313e02e891f128131363e88bf8989724640084c498dd214bc3d54c478dd21bac0124c458022310e02e8919150a24fa620c36b187f29dc61eca99137d30de61b894a987722543e98bfa987327e461bca8514091f4e47b88bc8fa31f4c3e8806a986b14b4619c6970c2d30c6198841307ed30be21d88ce985b13b42ef4c2b80fe2474543894c9853253403f4c27925a2a3a612c4b1095e1e8a611c3b30265308608085e4983f090c3a04c1d81be174a60dc0e50ba5) (q (ReplayFast.packedGroup 6 0x19fc33446ed803e00843764e5d8e56396e1168b329cb312d4258850891af2bcc55a86e511ad395e19786db10b93956422884710021f545a98749169d394e0fe835499bf07f466f4e518e56393e25d84dd0a0d0eae43283aa9c9b029405187fb0f8a210a725c7e50e4d39261d88b3a9c8f32143814e4584921d02721c6451179390629986169c7f14cc30f4ce390d2338a71ec0a3013e1d1c3a78281166538ee3f387269c730c941b64c27984e28f271bc4350876125c20c8b3e9c6b1f9c3944e33874a126a718c7e50e5138be48588c29c5b223c715c7b1115938a6116872a9c4f16a42d58c449c4b0ccc19a80249c470ffc1ad4c6b814a028c3d787b1108e24345af491d950e247248fc91f097e31aa628cc5100fd388605280a300c601844008cbf0fc6210270fc31d06d938763c887890a7e146a709c0a301420e447094e1b819a0d3a65fc0a5014623dc65f493f927e017270cc66d11a5312e22784969237246c6254e17886a38561ff84969c272cec22a84989c23033c1a74e0f80fe1fd44a98a2714c9383614282890c0e181409d813f0a3214546224e0b99da1c0a4fcca8513f13826257854d09b534564868e0719de1f6c68a4e07917a22ec32f8d649c0b1b1c3648c090ff2303a701c88d115e2a2449a8a97185d35a62d18d68818303040854cef885a33ba700c5570aa61c526ffc805048e1cf26fec3ad070137de6fb8dfb8cb21f7c45c4df79a3237da6fcc1c50cb61af26fbc8b91176196c6774df5992e14c26f9c8e111ca11646264db189ea36c26f8c55d00d6196c3f14def90da13cc6f6873b0bd220144018109012537b601184f30e761d04402824c9bd7156426d4de9900a21126f3c0a1014a1b045a54de580c2018c05287e3108d377e6ed87df0fc2377a6f1c6db0e3137866ed87dd0fb6377e632806b1bbb10b445e4ddb917222ec2158c649bb319c45f54dd7833a06a424b4c658ca23192528c5830aee2112300c8b1151224d45288a6b0f0e180442a4dd5900e374e2cd88449ba311544724dcf878237360e381329b9710a41ae4dc989d61cea6e3c6870d7137164028c9a9337266c4978a7f10f9370e0e38cf69b8313440124933937a24cc43e4d4182fe15746a04dbf8632124a6dec4cb0e3136ee17e827e9b73169435c4db7847209f26dac1dd06b536ce34384e90bcd36c6401873a9b5f135c2eb4dad95be1ec456b4dab85a201aa1dfc3bf110936a64318da7871622126d2cda11155368e1c588869b43339c5444d0d9a1a23326cfca991471318e63188cc9b3b329c51c4d9b95b635b456b49e180fe11144a88a6313c13666111872c9b2f08543b387169b2b1f746c9c42f1175159e36e885c8acb15942b34d91876e349a6c7c4ed0a1936361db8cf6926724cc5414d8b8662104c1ad4955876e0c64248492980fe24a44aa4d89880a0f626c3ccf106a9361642d87a49b07218c4424d818fe223326bfc31d06a135f620f88c09af71f5c0354d79885222f24cfc933133d35de3e188409aeb0ec46a94d4d90c635324ccca7d133135ce6738a389ae3218c69e4d6f9ac222ba6b6c02f005a337a6b5c4d70e2935a63eb88469acf1f5445d4d658fb635026b1c86b08aa34026b0cc271371357e36387269abb1b1c3954d25889234926adc2430e7935666a189969aaf13b439d4d55919a339c5154d5390e222126a8c2fb0125318e6318a969a9f1d8c4404d4d8eb622021d5c3ab1109159e2b388cc9a9727642084d49877622126a3ca8d136d351633f85e29a872a3451d4d418fba01aa4b4ca3312d134fe43185e29a7b1db44404d3b89da179a69cc7e70e5d34de3298d3589a61732496c92d14f525ae542896a9a6717c45714d3191a215cc4674d2f80fe050c4a6896d950e25b2696c33708320fda695c8cd05d61112694cce911a1349e18c84989a4b0cdc1c14d2389b201aa690c92f1335347e42a89b5153229aa68ec6910a5a187a68dc4cd0b9934663f0806a99fb21a467e48838786220a68bc80111c5345632e88b89a2722bc688ca791a1f2a345454cb790c632da686cce71369342e47e88809a13113c6184d079256291a682c8f10ce22342681c66d0bc5340619783a5070533fe2d286c099fb1a242f14cdd99ba266a67dc6950bd133e620f88ba99ef0c6424d4cf58a5e187a679c6410c3133c649989bc99df10ac0354a1994f22a344db8350926324c450c4a13951a284a676cc61137533ae1db821504f133a653b8ce795322a5a672cca714ed338e34985e899c3189c4574cdf8d8e1c1266eca6914fd2aa6554802706760ce4012498f94ea263a66dc3b1110533661eb89cf926a273a66bc02d00560d4266ac3b11109334e26e85e499a31d94667c4d70a1d33363e588ba999729f454e4cc98776331e4898882998b1a2c3604cc389da1d024faca7513e933063678854997f20044224cbd920a1a243604c83990626da65dc5a7159532e6214849a996f24444404cb5885222ea659c86d196313b42f249a794c6269a657c31f080a0d32656c8ed10f932ae18e838d045a0d443958ca9936a329e54c8a44994b1b1c3814ca3884a01aa64bc54f192d32864fc8a8513d1327e38c87170ab61f640354c4d8b0e313264ec2a30f59326e401809299331fe43d64c9591da233a648c6c90f621e1a638ca9914a1313617f80929877217c47e88e091af) (ReplayFast.packedGroup 6 0x2a7453e8a491cff1c9c26e85de9cdf02940518e6e86ef21fc5ad8ed3169e1d24778865516962d1c05280a307160ddc5b1889711e219c443e8a7b14fa2a744668e6f8fca1f9c42187c516ad0dde7378b3b125623941bb85e29cdf0e2c43f8b5b1da62d3c3a48ef10caa2d2c5a38e371cde2d8a71bc89711e219c443e8a7b14fa2a7471b88d09cdf3bc44958e6f11c921fe778892b1dee21fc5b1885f11ca22144408e6f91c2206c23588ba9c931dcc5998747147a29247278b37075639fc59d4ccb814a028c0418085116a39bc423487f9de23bdc32a8b4b1a9a3a2c5a38671112e231465488d3199621fa654c0a3014210d471b8e49093121fe51e8ef71de232e459b8ed3169e02940518b530d8e21fc45d884707fe106459f831f1952360a43fccb9166e028c0508083010a22dc3e2849b10320f0c45a8b3310fe3a72745c0a501461f944218e8b0f8a2d4c3f38b569c6f028c0508e369def241c7784ef59cda2332779c23d0e793bc6495805f00c6199c05280a1122e1b02637c86d18dd3bb6688887c9da73b4c02f80631dda19a2777c747199d3bb63b28cce9dd721b46164e639d1e398c59d4ee988e20d6a773c9110d813b9621a83809dc71da46674ed39da61d9445a4ee199d221f276fcc5905493b7643485de9db70cd442e4ed392560294050805f00c61f5476986dd1dae198c76cc7651ad53b5e48586c09dab1f5405280a3120e1d8c4234ed38faa0294051805f00c63b4c36d87530e2a211c48584d70cc53b4e3ea80a50146020c042881911ee3b3a768c86911c132e605180a1077632e2767c765108d3b361ff88ba9d971b243814e658716384c7328b36929f253c03f4ec98ea61c5272ac0a501461d1c72a4ec791f63742518ca3314613b1606385d29d8700840ab8e3e9d830fcc62c4ebf90d221721f9c52f18920fcc30f4ebd90d2178a75dc86911d13ae63d787169d5323fc05180a108aa0ec424c4e99965e03941dc81349cd7224c20288ae999f029404f8cce9cc31dc45994e5f96ae1fec421493590021fec5a986cf16ad24be3ae876516a61b1c5a7492b925e2d8c74c8b5f125623ac4768e7a9257398449a892b1b062d6a495ce611cd62cec4978e9916be2d8c72f866d0c423a3c49549359cc224bc74c8b5f16c619b4310838b1ae22d6c495c88d014a028c754874710fa29dc53c893512562a5c54588cd11563ade3f287af10853aa644680a501463aa275ac6c71c513ace0408af3024a02e40854e619cc2244c5ad4eb186620fda730c92f010a0204356869f0c22183c5a58e6b16763a645af8b631cbe19b43108e8f1cc211dc2418eb1195a17c459783c11d5e2cca758c88d0106018453b8a79126a24ac54b8a8b119a234445587e508761ebc59f83f707f2216c19e87a3054d3abe052809f0e8e1d3c28784d7169d39862f88e61165d3ab621a83ff09213a3e050809f07160e441cb8b37165e039409a4e6b925e2d8c74c8b5f0cda18847508b5b11da3a3c1c58e6b111a028c0508499093610d41ff88d11d5736844574e8f9d1e24bc74c8b5f1d422d6c5b188ed111a19b431080a5014632b43a38e6b1d53211c42287af0fca3a9e4558ea59b422332735cea116b61ab45a58e6b1d4717c45974e8f925e3a645af8ea116b62d8c476888d0cda188405280a3014202140408a7714f224d44958a971516233446888af11561f9421a83ff0f5e210c356869f092218441d28b37080a3a3c59f4ea190e20ec474fc76d110d3a7605280a311021d1c3ad88430ec62d4c3d78e4f169d3a6e6878a2c9d33397c04280810c96195434f4e619cbe0294050809f1cc13a5e19b83f49d2b10d44714e4b89ba392a749c0c71ca13a260728b2e9cc304cc09a85db0b96141a728c4bb0ba5393e0fe8ca4925f018c349805f0d12199c47b8e4d16ae21a405280a30142393c45a884311c61ebc45b87d5086a1154227849b16762cfc497875d16a5367e6cf89be925f0c945a786c907161dc45a78747014a027c599822d06d626fc4e28935125e28e45258e510e01393e349805f00c61a2433388f71c9a2d5c05280a301421f9446f88010932125c5a9838b07fe22dc20c84290d9e211c59f8b37063e1dc43b28a3f969e1d1c5a980a5013e2ccc0fe834d136a26ec49a892f148a28fc3938e4f0e0932a63a3838b0ede1d8c1d88b33169e2cec0fe822d069a32a43944e5f80c6017c72f86890d26198a72fce5f168639847448b4a9d2307f43824e8f866e0fda746c5eb16b522d605280a3108a22d44204e8b814a028c483875b10893a262f58b5b1d0f241c6b84e8590c62202741c7af0e013a0606783509cff1d1c3b48773169e2ccc3638e7d845a1ca2730c6ad1cc239ee6b88b5a9cf30c74683c22d10aa1ca46838a6c9cef0dac73aca9d1ce329f44e14e6d953a399e53e8a489cc32d0c72f8b630d5a19fc5a385a7112e399c59b8e6116760e4418e85ef165e39b4738875d0ee21d945a98b33169e1b1c0fe8e7390aa29ac49a89b514720d442e287049ce30294051809f010a020c2868847108a13b4737c7c5103139b6052809f0e8e143427685db16a6373c3a68b329cc33984735c0a1013e39a608083af0265398e050809f07160e747314e6796861ab472f80a3014210a424d83b91cc1399605180a1071632e2731cb2f020204ca730c5ef165d397e031805f0cd6))) (q (q (ReplayFast.packedGroup 6 0x10642494f359af6211a799c14b07ed3cc626a87149e5f0ff41fa817718b935ee3ec8d7a9e5b0e442248bae93e32a144f84f2b84860e02794c32508760f62793c24907113c9632588bd070f186430b82d502ee325c035437f870e21641bf4d5b90de356a722c6e710de3912791cc8306993c8632f865d00d53c7e32c865b00d53c763a4887d19ca1caa78dc35f06b606040754f1988a603f41c14f17806e1c6278ac8fd1ae13c4e53688549e2308b463fc6cf18fd3c3e10487169e1308b463f4d51808a3542781c80908c2238a77ec30f10122112703ce071dcf00cc01b85d29dbf0c7c18e8bac9d83155445c4c938126324c34e88e49d6707f47328e4e9d532c8c0494e918d8e1b246034e7b9ab2098a4a5ca8512953996676834c9cbb12bc2994d9d8e4e36743804e49806606046b24e25806600dc2ea4de7863e0d326bbc8fb1cc9342e42f8d0a9a93223c3d888aa988f1ebc51ec88d1155285655a8af31c49271e05280a30ff235da4e1ca7d142924be19b885c91af29f451e43ef8bda2cba1f4c92f16b60fa4483892f1cf50fa64978b5b10c60ddc495808115e602140318b5f0bc60fa44758de711de2d8c7688ea9110a1fec1e28f0f02150fa672e8b3b16be24bc5ad88631256018402f86210bc603bc7488d49166e235c1f48b3f086639ac5478a7d13860fbc5b189c7086a23fc47249c7863a0db41c588ff11090fbe59f8e6b151e29f44e18b3b063a028c05080830102231421d846906da0e2c24843e986ee24bc5ad892b10c6178c2ef80a301422ad45798c59096612b430f85d307d20fbc759849091af18841bb892f16b62d7c72e892b10c6178c7488d49014a028c0418061156a2bcc0428063138e03ec42e88d7188e2d4c5ab8ee3111e2d3c3f187b111562a3c53e8e4910321db44204e49925e2d6c431892b1206220476887e51c9130ee4898d4c938f2cec59b831d10c6178c07780830102018455a8af3010a018c597810b071e02fc61d8b63111a3b041b689c1138e2a344f38a8b154639ac45588af119e2cfc3d783ff0fca3b0c7818ede9d8302140318ec09877218c2f180bf10ba3c3c30f879d187535264978d4916b53b0621a843b1d822cfa6a4c86312263522760cec307fa21743d0861e9d2324ac4978b5b014a028402f80631dce19aa72ec92f1d422d6a71bc6c70e963a42497cf09125e21c41bb892b0bc6040459785f10bde2d2c3208b429b83020c0308ab515e63bf2497c93516c62d7c49580a50142017c0318621125e39746e08b531d8232b47778e369d83223447680a50146028453c8a7b151a29f45458a9d115622bc3d783ff10861f9464a8435092d39764978b3b12560294050805f00c63a3c71bc6c10cd524be4958eeb125d37064958eea925f2cec72e893516c62d7c44688ed06ee24ac02f8ab515e6018c3108b53125e10d421d8b3f122e2d2c3358eef10fa29e453f8a7b151a29a453e8a8b149628bc45588af0f5e0ffc6e08f11169e3c4c71b86c50d9e21747608b569e27020c0308ab515e61f943f38b570dba3b7a788c2bf07fe2cec21d8b3f0882110c21a88ed15e2025455886c70f7638dc3f888cb00fe25344a58a87150a2504502805d02d216443544e37814602842488b3b0e521c9c11684dd166617a41e08e369b831ebc1bb8b531676028c050809f0106018455a8af310ae21641fb83f50c26055c6e08b4f0d8e1ec45ab87a305461f9441182550e5208b45998955043e09ea6e0cb5316c6020c55a8af3010a3c4440c88230546370438a4f11814a028c42087a30ece2d5c5998e618d9e1f9c73e4e5d80be018c7478e5c925f39840778b3b16be017c031892f1cbb245c335492f96a624d45b1888d11da24ac05280a30c423bbc43e8a7914fe29ec5468a6914fa2a2c5258a9d115632543d787e51082178426e8771125e3972730cb53167624d45b18b5f111a23b405280a300be018c31089170cd63a3c777887d14f229ec53b8a8d14fa2a645458a9d137e22ac64a83710f5e1f941168e6110813c3606f835c9e133c241bb4f0b93ce271a76fc85d0f461e9429781eb1dbd24d61bb89351e1319143258b4b1cff17ac5a1493596be39fc5a588f3126939fe49580a501422404360493590d224ac02f8063169619ac7848f0b14fe29a45258f0d0fca200449a8e7f16a53c3e01080bf1c7d3c364958f069e133bbc7848b529ddf1d247778b4e9e1721a443e85f11d1e178c597810116753c2649588011e0f240c7684f05912a233a781c61f1e031e841fd4eff8f420ff277ec1ed188e0a9a77dc08100be030c0ac4ef9875a126a77bc32f10b93bc63f287a49da72ad45798e2510b93a761e084909cdf0db442688ce9c6f02045798ccb8216030451fc0bf07ed0dde49580a50142017c03183770cc63b5c33448b58b9604b21bbc92b1dd60dda43fc80110ce23821bbcef106ee22d43f2887f16b62d4c7698b4f0d8e1d2449580a50146027c51f88f71dba211c26e87af0e4e291c5468a3b0e0212ec2874a3f86ee3bc44868cca86ef21fc5ad8b531da62d3c3a48ef10caa2d2c5a38a3f06ee21c44348b3b16c63a3c71b4a4999d2233251fc90d1de10dde43f8b5b16a63b4c5a786c70e923bc432a8b4b168e24ac1bb8a4916c6239447087e5103622ec1ff842908aa2cdc59d8e13063a1dc451f4a49912e23c43388e6f119a) (ReplayFast.packedGroup 6 0x2f741e08f511e8e2f845858b4314962f643b08319151623b44788bdf17aa106464d849695172c2c5a1887d14f22a345458f6b092e3d1464dc5a51e7607046f48c9a9e8b3d3c5b64a4b9ee2331c247838b07862f741e08f511e8e2f845a18acd1ee6216418c87711496332e47688f117be2f5420c8f7b1175292e5a18acd10fa29e453f8a7b151a29a453e8a8b14a6292c54e8f6b07ea125c7b482830b4a3cec665884717ae1ebc7bd87950d8e2f7c5ed888d0f11332e5858b43159a07040e28df717be2234466866d19963d127b9cf71091e0e2c1e18bdd07823d4418c877116da3d1c7b98be09efb129c3934f6b96862b347b54f7396862b342f88bd50b4a211c7bd8bdf11da3dca7bdc4191aca3de60e284969ee71ebc43e8a7914fe29ec5468a6914fa2a2c5258a9d1ee60ffc20c8bdf1eef22344564f7396862b3424b8f73038a1c9c6bd8f758d8e2f5a7b9c4dd1ee629144664f73912e2f4c33f85de9ee3123c1e18bdd07822db43f283190ee23cec7a7491d923a00427b4cf69092d3d1e5858b4310d23d1a7aac7e516162d0c56687e717b61b743e187a50536210415085a10b3601ac04981471eaa0fda7a8c48f07862f741e08f509edf29fc5348a4b14f22a3453686c70e4e215425384e09b0b36141fa4f6d80ba130c4a189ed94ea27b24f5ca8713d53d9e20c88ba9ecb077c10f4f4d809a04aa79cc1e703ca0fd279bc04d026538ae44886271155324e62c84e70e7526fe5468a8b115926de16283f4891f331c5d78b0b1686123c5ec84ed0ec221b44db86db1cde3d6c3a08b9b17ba088c18e83911c56324c5f08f37137d38ae47589bf90fa29dc54c89bf06de03bc2f249b7891e2f64276886d136e179251dc4930932105c0d081c8936f26dc5a18b0b091e2f646638acd063213b43b0886d092612643d38413082e10540ce810b0392007c10f85df04f21a1c1208092936f0c644758bd7091e2f644368761198e2ebc5858b4312062f843d38b6d136e221c5ee8397147621f45ef8a79111a2a3454589171b760ffc2448e2b1e721fe45ed4dbb8ec213b42488f5f10da216c3a08db10bd209040d0809294772db44878f4e936f2d0c585848f17b21e9c5b68cc7175e2f844758761136e2f741cb8a3b10fa2f7c53c888d151a2a2c7a68f3909221fe41ff8e2b17b528ee20c8f4d092126de4368761110d1e9e436876109da013413f850d048217942ef80ff0af6024a247ccc7175e2c2c5a187a714761dac7378f5b17362f7418e8391091e324c5f08f3710fa29e45468a8b136e36ec6df4f5d845e1b4c3944dbb96862b341ff8419082e10541a68bdf00d607c444684d5115a1ebc38e4c9390d2238c4728f670d360134649830d1b75123e3b58e6f1736331c5d7831d1eb62f741c888eb10fa29e454689b7091e3d427a2cacd16163d745a183f50bc21374274872701261b3c1508bda891f01340988133018e123c1a881f1050128ee6638baf16162d0c5668a3b16da3d947a28bdd072e3d9c5f08f3710fa29e418c8771151a124c5458f6b87fe106420b841517be01ac44685a1115a1ebc4234f699e820fda7b3c86911c623942c4869d0d12324c18684930932105c0e44f659476244c7a88bdc9ec71f9c4664c378b2230dc03f4f6185460fd27aec8591eb93d7e1fb8f4109213d7662c84e50bc93d4e33688cc94772f5c3d38acd009a28ec7a94f4590c6222251dc04d0266331c5d7871f161623ac24784891e8a2f744818771121a2f8413f828117be088c0ee825503e20bd451d839117363d5e19883f494771b1c6568f1d14f21374546850b147612ec38247a7998e2ebc07787a70ed639bc5cd831d1eae2f847ad8bdd1eba0e4479b887d14f229dc5468a99136e26fc1b782230632124c13c83ff03e20d327aec76b1eb62f746638baf01de3d444758e6f17361dac0268f5b17ba0e4443e831d14f229dc5468a99136e26fc1b7822304fe09f424781f118f604d27adc863110d3d5e3b58b0b168621a448188e311ca1a74344869b19260c3417e8493093209fc20b812703913d5662c8f4989961c52737c2151b151e9e0778cc7175e2c2c5a18bd70d8e3d145ee8f4917c23cdc3d38f5516da0e5c43e8a79151a2a2c7ab8bdf111a0c643b88e6f092606741ff8417115a07243d78f598b4a211a7abc419092a28fc0ce810a9eab1e9c566804d1ea70c643b88493050209fc209841503ba087a3d3cf4517ba1e9c7a8cb6d122e3d3e2f88bd49cdf1dc418c8f37198e2ebc43e8a77153226fc53d8a7d153a29fc5348a4b14f22a344db8a8b1e7212443f283ff08261ca47378b9b04460da41a681f104f13d360ce8489199528fe19f8a3e948b19b42ef47a797ae3d245f08cc70d8e1c7c5858acd009a03ec18c8771050209fc0f8822303ba009412a84e505ea0bf4285850d0976382425888310e0a1e9c51c8bdb15321f9c52287289e9713942ef4f4990d22c2c5a189031e8f238c472869b1012324a7a2c8630ee53d0e2d281c51e693d060cd81730391331e4388cc69e7f01346e74cc7875a3cfc5ee87738ee6331a444c77311113cfe1d68337070208ec11f8d2516162d0c56681010212041c5b68093004a17c42778bd50d0e177a79ec52b09713cee48b85a510893ce65a18acd0932124448683ff082e10545ef88ad00d61ebc2d088409e6f23ac4768bdf0632)) (q (ReplayFast.packedGroup 6 0x29ec23a8c598d0e1b0253dcf2d16162d0c243844b089a024c2ce8319089e2f8421a8e431e663cd443e8a7b14fa2a74467888d17be106462c4f3596862b343a38749193635ec5eb4f2d890e11245d78f2d072e2e6c5b68413038e3632799cb43159a1f943f388431f262f6a721c4171b77071424d488391060f0c1e08f9d17b936c63e288ba999710646a0849a9107121c5858b43089611340498ccb1105355e0e1849a999728fc4444cc78b1215ec4224c9b907e15f44234c59919e225c7218bd2952f14b4371880d0f4528fe243891316162d0c225844d0126245c51dcbd511072f743b8859b0be213a45b687a7809a1432247c52d0b15121e18c848711d62d0c56687a7091e219c4308be119962f72247c7a7090e23ac247874716862b344418bdd1a2e332c5f047a7890e23ac247874716862b343d38859147e2a5c5ee8c59078228ec2d28f43108e125c20b8d7a947723ac5a18bd514763da262cc8eb16862b34249849908323d0c5ef88f317a92a5e24388eb091e1d1c64d4a3f97b2121c475848f0e8e2f5c3a48c9b17b91e9e5ec848711d6123c3a387a711062f7451f8be111da2f7c52bc4191acd28fe2478747090e23ac4418bdd16162d0c56688e31012201c47280930d1e2f5451f8a3b91e610645ef47a7890e23ac2478bd70e922f74280c3c31111121e18c848689f729a452b4487998e10645ef841516862b3420b806b090e14047aa848f0e8e31645ee84fb17c222347b585a11512211c54c855b0aba2a5c3d388cd090219b435e8f9f17a91e9e2808a3b10da1e9a51dccc7082a2d0c566841700d6140424787470b3e25323d3c48709321404663841716162d0c27687a7039228ec69dc19d0bd113ee280880109f5331e18c8501090e13ec24b8b0b168637146eb81a1151721b469d44878a022a2c241848712262f745858b43122e2f543d38f9c9517244c5ee891717aa3e7c5a18b0b0a0213ec6e28319092206f40ce8dba937b013409a4501891e1d1c5a18acd17b214044de8417082a01ac7a28bdd0e920c642d08f3517ad26f62808bd9091e1d1c5a18acd137a2f743a4831917ae124c24b83c116da3d0c7a74a3f89260f047b4885b09260f0424b8f411ed20fe419e82f915161e547c749bd878636fa280ccc7175e2f6427d8f55091e1d1c5a18acd12262f743a48903121a245c40e8bd717c22f7c5ea8501111a28fc1ff8413082e10545cd806b063a135438e81f1069a26f44f38a95154622bc35188cc947f2f64247891317ba1d245eb84fb103a1d1c5858b43159a28fc42b8a8a947f123c4898bdd12062f643a48bd709f620743a38b0b16862b34545885b0dc21b7436f83f5004a0be451f88190b12161c2f44a8b8e2a1c5c54584d5042601aa529c86d1b6113ee18c8a53082a2d0c566841700d613ec24787470aad324e4368d5698b30f0c430888894a70c6427d848f0e8e2c2c5a18acd09260f0c1e08bdd14a6324c7d04a53892e1d1c5ec87491e7620fc5eb8a5317a913ee18c84fa95171c5438b84cb0412316479980248a030e2c1c88a8a89f7244c5ee848f0e8e2d0c56684fb082e10540358f730a0126e653e89b89ee71684420855b129914063a38b43159a2f643a485a117ae35ec42044fb92262f74280891717aa123c3a38b0b16862b347cf8c9307ea0fdc2488f9709f605cc120823d10823e4c7c74f5f90da2172280c91317ba245c5ea8f9f198e123c5ec874917ae12445ea874716162d0c5668a53108216847b985010426216c03581c31ebd294e5a18acd1af6070c7ce4a4b951a294a280c49110823dcc109806b0386292c28087149ee70a04280871c9eab0c647aa87e5091e1d1c5a18acd1ee6105c20a855700d53e1e43388e29ee72b34585848f0e8e1f947aa849307862f741e08f7317c23e1c6498b431f433cec7b44c9390b621646494f878fca1d1c5ec87e70e9220fc5ed87c317ad3dce24b8747168631a479d8f409eab123c3a38b43159a0c644818be11eaa105c20a806b0fca2d0c56685a110823e4c2ad8bdb0fce2f644a6c4ed0a0925064468f8b0fda01fc4a68a8712823e1c3dc87b700b93d5648b8bd512262f744818be106321f94247874716162d0c5668f5517b61f9c5ec8f9f09f621047cb8f3904823e3c1fa885b10b23dca7cbc27f009a3d7c42d88590e7913ee18c859b092213ec42d83f71ebe066c0268093048209fa27dcf9704821cfc27d827e9f2f3dcc04988591f2d3d564898bdd122e2f5418c87e5091e1d1c5858b43159a3d545ec8fa11f263e7c3718491038605cc7af83f910b20a847b94fa18dc621046c285a10b360a6c150806b01263dcc0a3885907ed3d564818be112262f7418c848f0e8e1d247aa8bd69f3f0f047cec5f116d93e6e26584b89ee71cf439d8f3909d6139c7b94f9989aa1c724dfc9bf14f13e5e0cd83f69f2b069c1fb4d419176350445e4f938f8e1f24035494b929601fa7c8c5210f453e3e16482a69f1b21a434488e49f1718e47c4c40d115d3e1e45688ab081a102c31b805c9f0b0bac174836a9f07110c7c0c67711a13dfe066840d069d3dee0b6834e9ee7024c62c8f7307ed251e02e8a27128d3dce0a880249ee31ebc38d4f518c4e2f4a7a3c9131e8b1dbc64dc3c31115155e41f855710892a2e7378b9a94973d7c248827f067a3d0412a82f507f1123e247838b0786) (ReplayFast.packedGroup 6 0x12bc30e4fab97721ec45da4fa997f6189c5f74fa7810a020434f4fa5980a1d3c5ca4fa385f20bf40f74247848e1d127d0cbbb179a3c6460b4f9f980238b46074f9d85463e4c3d24f979f261e8a7b9c0910b023dae3d68ab505493da63ae873a9ecb224c4478bca9eb7011c02185e49eab2dac78c8b689e9f160429a4f459122223c5f44e358d9e38d27a1cbf50c4e2fa2799cf331e83304c3d88c049e6b069c0ac4f3398263c746024f2b9d223c9e3d887009e3b1b243804f17806a3c5a78cc43b11a13ad66028b95181a3ad45df4f138dd60ccc42e4ed7904620ac3d14eb3912622345e84e6f8dd22172726c4d30a0d37de372873a9bdf0ccc42e81e306b537b61ae83630666086a696c5d10b9a039c53d8b2b82b21872593cbf10be22dca591cbf10c4e2f92589cbb515fe2e5a54ccb0f15322c4c4554b1f806e13441a04b1b8ba6060c2e64afb9256192457d4b17820e0e0a589c8ad080a2e7c3138b9c961f22444498bc295ef007c19a8af686830d04021804506fd2c2e0338158960f011c0228744955b077c5564b038dba1e9438b81eb15592bfe0fe8cae95f7183c3268ab500d52bde06f8af386be0d74168821a95332a645e1889111552b8636e84d10a5e12e255ac7a305921eb2556c2c504312a665e2862717852a360fd8ca4950f1d2c7594a858dca37ba53ec90f1bed29d63728dec804b2b340124a6b958a29aa534cae914d1298e56a8a62949f2b945274a3795da28da51acae1146928ce5608a32944f2ae45134a2395ba288a50fcad9143d287655e8a1c941f2b245074a0d95a22832539c86f1cdd29c62248d2c81272ad404949e5956a2792020c031008129be01a8e4c809f00c40274029812e00e40144093955a024a00ec01d0125006e00d809280330064049402596160092535cb03004929a6593802494c72c4c0124a4f9646009251bcb2b004928d658f802494672bfc0124a2795ee0092511cb1b0049287e58b8024943b2bec0124a0f960e0092506cb0f004927965798024811302240124087810e0092023c04700490116022802480830104012408b81160092021c043004901764f2805c80232794008499393ca264a03fca2700fd2496513892493fb289c4fe493d944e24f24a2ca631289249e53189269247298c491497594ea25d2490ca751241282e53a8a4e931729d44c5496594ea25924afca7512bd24ee53a893a93f72a1c4fd49a3950e268a4c4ca8713112576543895c92ff2a144bf49dd950a27724d0ca85134126ae53e89aa92b329f44ac4a09951a3c4a4b9ca8d12e502de54680b694072a3450f49d1951a27424c2ca991309254e54c895293cf2a6450e42c193ce0b024abc9e712ad05c64f381709293279c4a449d793ce275a2baca330ae928065198a228a9329a42a441db94d2076a42aca7310a926ae5378854930b29ac42a498394e2215236cca370db1260651a86d88b6328342d8497f941216c24beca0f0b6125d650585b08aeb280c2ba454994021522160c9ab0581076e4c181da92e725fc0ed49599302076a4abc98503b5254e4be81da82e325d40b8495192e605c205bc957016d25264ac80b680ff254c03f494592a201fa02ec94900b9250e4a1805c924f251402e4011924e0042492c9250021248e4918010924324840084c9d8dd63272300c88f0c01383644e8e0c9b3b1b1c6ce4def803a37ba6f6c01d1bd9315e01e8c569a8302846a04df3808e37ca6f0c90d1bc1246601689189d8f1b1c78e4de58146379269cc6cf1a71345e4338d169cdf0ce4793450190de140272ec86f1e55395e1d78f189cab21bc72b4e4f8e96393a709c8f71ca937fe3738dfe9bf3243c6fc4c998716384a07ac03b01e90c1e04d8306985f1b8c64c41b9813206e206ac02b01a9138e44c8c2e840300b41004203805a080a11ac03d046908ce01e8232846f00f411b44e1807e1382262c03f09c5130e01784c2809700bc26240298052012a2c8c09d0b21034e01580d2992b223464a4c91911e32423b4c7691eb539361628f649c870edc7374cb9921232e24e3c753138d382647b8e4c9bd721ac7634ccb806e37aa060c043018103a601980e881d700cc07540ed806603b2027c041009d072605081c8989b011c626410b8086042a129c04504a50936022824c844300d41104251808a094212ac04504a9093e022824e89b700dc26d421f806a087a10dc0350435087601a821c843300d410c4c5981423d0253dc54d1cb928fe01b8e0892331b1c36886d30022080c48c8a85130d140619b8f2a890f2d0c5668487089e2f8428088eb063228fc5ef8419117a22ec6658d650786196c5ee88f117a928fe47588ed1e8a2f72280c4871e8e2f7428083c116da11d423b8b0b1686112c22680930be22f5451dc59d18b114062808a3b10da2f6251dc4871e8e2f745858b43089611340498a3f14f628ea6e9c52d0c2d371629687aa99831a4430b4501890e2c2c5a1844b089a024c51f8501063237143af8dd294db13d43a24883838e1b0a280c487089e2f845858b430896113404988830a020f0c23a8bdd11da23c45ef8bd50b3a1a1c76b4889951a29b4660450191060c6451f8487089e2f845a18acd11122f542808e4317ba23b45ef84191e5b359445d488991e222245ee488397b228fc2438b0b1686112c226809311062f542ce850117ba)))) (q (q (q (ReplayFast.packedGroup 6 0x181c30286c5027604fc09e85110ac630041608c0f20121f2c45d88b90f56061416382f90cc60a942ac81df0e350b062558a9b14062a8c70686d70a2a145c3bd891d123624fc614840103f20c14160456389561b24366891d002225e44ff81b90d5214e42b1851ca07f40fc338904ea07f40fc827d04f17a5415e80b8be4a0a316a42d5891aa09f218c826c5ed1fae2dba81fc863207e413482785ed0eab22044428d75078a2dcc5b4875520062dd2827cbd717b61d8c805504d90c60c7c4408885209a169c7fe85ed078a2dcc3aa8b74a09b2f5c3aa83b117b2400c5d7503f90c6369c0fe8863153a26e46f383ff209a40fc3a38880a09b218c3638a9d13720c7c1a88885209a033c1e28d4d16e941366a68bd8a07f2a7446b904d0e052d1e5c28b47200f17ac5c84fed820204ba5a3cb8510c622141e285ed16c919be7ea866f168e2fe456a8b4b17122fc45cf81fd063e3fb45fb839b0e9e21f453c8fdd17ea1b247494fed96962b5443188851d0a3fb47ee8bf49fdb1d1c1c5831f171207f45fd86c91d26270454d83b117663c6421d836d0cda03bc69f4b47968e2ea459b8ac11a293fae2d789209beb0ec45cb843b1f8208b46a68ba2968f37d43378fd51fda401c7f5903f168e07f41cd831f0e9e21f453c8d47069a29dc67388d1079a413c8288beca0ab14447f050538e0a30a42a28c4ea0a3351c1a880c7140617447498621109e181a827c1fd0736351c1a683ff0e9e351c1a880c71a86174c25d8709209b1ebc45d504b83fa1b1c74950498f82017452f503f98063fe65a78ad91fba2ffa7f5cfeb168f19c45688b4717da3f745f44feb9faa40fc7f58c151a9a302a7f5cfeb1a9a3fe281fd003207e3054822cd75177940fe6b88feaa00f3fb45c98b33157a3f745c74fed9bea19bc7ea8fed17162ccc5c390070e8e3a145c88749171a3bac659902503561b94373869f207e2872803c671200e2e444318885208a35345c650458716218c364831f0fce233454e8e711cce1c9c26e85e501de3ffc1d88b80a00f19c43649007171a40b6822902ca08f0a244b950458be22d9481dc101196540b67e28b8110fa33a478c50078ce21f9c4668a9d0be2399c496902d16c93fb66fa866f1faa3fb45f68c030ce2401c3a3874f1d0a3052803cae716ba2c947f88c1510c635344428c0b0762401a7f8c1fd0d920e6c43e8a7914ee350c6a38ce70e063fc46f34feda07635c47f6504396a22c646285041860e099a81dd03b0e8e1d3c3a68eaf17fa3bac659902503561b94373869f143e40fe7db80fb009d40ee1cd831f10fa29e481d86c903fa3a4a81dcee7169e34527f0c6210c1137d63378bab183237d46b88c169d27350c6a387051d260d426fac31f180a2e540fe8fa5073621f453c8d431a8e0d447f080c70d92333e72887048cdf3f5480b8ccf0cda19bc5fd8b1117f22b4c5a48ad516962e245f18bf7173e37d41cd86790cf62fd4775903b17e540f608085e28cdf333c33690170cde19c45688b87168e2e745f68beb073637d45f48eeb17ce1d343f386cf10fa29fc53b8c7719ce1c9c27184dd176219ce43885de8cdf333c33690171faa2bb460b8aeb16522d845b18b9518322fbc5d58df5073619bc3398c131dd6303481dc74d10fa40e653c903314fd40de36a90358b5a2822819cc77063e1b3c50485af0b5a40a439487eb129e248414481f303b540a611582271855333e6678aed16c640a460c502f8fce2926524887c999f405c7ea8ccf17522e4c60a839b205e302c3a6887d14ee339c46687e7182240c636e87c31db140be36d8753204940b6393887d09ba3f14610c871184140ae26b8cb309da174c091850a999f1d94667502989ae173432e8f2119de1f8445d4ccf9dce135c66785cd1e421f8438e82d11175409e36d90259dd632cc649858903561a7a811c7190e2a40861698218a03f1f5441e501d82020e0a80dc40103f20d3280cc26704ca073411b501790c6353a6fac7cb1bea3c8445c50158b5e16b409e8c2a9beb1f8436e88bb05a20b1c38d87a50f5613442c18df4a0271474808c9f9127d403e36d8baf10de1f5441f873d0e2e0c5c1248218a0131b743e587a3117222ec64b9008a01b3c6466d8b96a0171b743e588b911761c542ac9009830a198a803cbbd20073c6421d838d045a400a802ce711f81400e73a8fc0a0031d54430888091170f144454cdb90ca336a7ffc43b06d93ff636787e714122a6c4664ffb8fca20f27fccadd16a63f746034ff781c6175a7fac7531fe71b6c6b54ff191a223343f687b30f6a100c7f7c43f087a31427f6cb5b15ca34527f5cae516b63f746074fe99a9a2fca7f3c865076a22127f2c13f18893f8e4af89429fc32bb45b18fdd18253f7e53287f49fbb3f4c32f865d0fa233bc45d4fdb968e007400c801b14193f6618f8a089faf0f144424fc79f8e05027eac899113e2fba7e9c8b9117a10b43e8496592ca253a7e8c339049d3f3e78c8a0915353f360dc892712f53f2e3638a089f9325e40dc4fc792da30a27e2cfc5072a0e6c5cb4fc596fe0e445c04fc39132225c5e14fc1864a0daa7dfc2950f513ef62e984ad0bc93eee5fb862717d53ee634d869d00393ede2bd85850a193ed67ad84b50bc93ece1518f2e9f63039c213835c9eab3d545be4faf9f5e2e041cf8b689f5f0e5c1ca8b649f5b) (ReplayFast.packedGroup 6 0x30541cd8b5d164a2f7c810835120ce2ef41b68f85015230a44ae85f101a9419e3f2887120ce304436e885d06720cec534852f0f861e8a810cb93182a0e6c0f89021177a0db41b580ef045a2a2c605502190e24084833c7e720cd41ae5c98c1517be0e6c8158a7719ce138c5de8871207a41862f88b7aa043304436e885d06720cec53484d120e13fc63c4853f0f213dbe33a86770cda2e4c60a839b205629e46a3901b1a862b9c5ae8b25063e300c3a7893308063dbc82990669edf1d3c53b8ce716ba2c94467843d125227dc7b790669ca32f7c5c98c15073640ac53b8ce7119a3c643f28bbd1ca2300c7f887470e9a302c36d886f09ae1cf438c871503ba40827f8cbdf17260e6c8158a7719ce3c645de88d1087a10fc4668a791a8e406c5408a3114fe34844e885f716ba2c9418f907520c20d341a781f3018e41dc8358c110dba41bc6148d811fe2302a837c96d13460a341ee80ab028541ae5ef906b0c9a41bc2ea507791a210f421f88cd16ba2c940af816d02c2059c83583dd0d520a342b289a31851418678c8bbd11a210f421f83ff0806418283ac7e517262d7c57481f106a2031c83a8c110dba2ab43d687a50a4e1f3c389806b0c9a175283ac7e516ba2c943f387ed1816252c3a986db10de26b439e830720e7088c12f5061919a41846c087ed18163044836c6db1fe31f0c7f8506197be2b9c5ae8b251852313c830906d18221b7483790718f861c6a837c4d717bd41b63f28ae90fce41ac60580dd0db61d4c437873d0e3209242688044a0c314dc5ef85d10fca2d7c574864d00d641ac60886dd0f9e1e94161829505322ad45af86130a5a14bc534833b20c141ae5af8ae90fce302c6bd904b8db63fc63a987169ca330541cd902b14ee339c78c8bbd119a1f9453c8d471a862b9c5ae8b25063e07f43a783511fe2031c608904b181621bc371885d06720cec534852f0f461ebc7288708a05721f43a3874f0e9a17c46018c0b20562dea834c87d0e9a419e7758c0aa0bb41747a950658d921ecc3c4505383fa1b1c72787f320a5418600c8dd7018941763258e2520ba418c1cd9060a0c7417432588bd07fe22e483189330faa192c7128b4f1bc124ce0fe874f1266379a831c64b1c4a41865ad8de0a0bf07f43845059a0b22a7282ec64b1c4a416e5998de0a0b326e4819c34f2013031c2e84fd794262f827eac2e51a5d0e1e45e838711713d4e5668b431bc13c963e888ba968f160453d4a138c9622f445c82d51c4a3c94337818100d6325c30e80bb1e6919be32585d0858319bc1608b9b140b2e7c6b885eb174d0c165028590858319bc7ea831f060a2f545fd8bf917122f8c2d38fd717ee0e6c82c8bf1058226d46788ce7130a2a0c362887d0e8e1d342f78bf316e2324c82d87e51ea50b067ea8bd517122f8c82c8bf10736169c5a48ad316222fec18f8b47058219b433c867b20120d441a781f107fe33345fa85ef16e2416c43e8a7914fe284c81985c917e612ec805c7571bc540265f1867b0cf219b45ea8b8920b22fc41cd85a716922b4c588831f0196033c5b8905d153a416c43e8a791412417c5fa900920161f943ab88cf17e610f436886d31855417e33d8679206e318a82dcb890e8e1d345f9886d0db6416a82ecb89125a26ac43e86c50e8e1d345f9886d20b713b464987d5100a1d042f3871703ba04041264c638dae247482d8c2885833f545ea8be3171241645f88b470736169c5fd831f05820d441a781f107fe33345fa8ffd17e61b6c3a98de3192612ec3f28c630b910b067ea8bd517c62e2482c8bf1168e2fec06380cf16e20b044688f19086a2ecc43883af02020dfc1c1813106720cec81f804085832f5406580d107362f8c2d38b4915a62c4418f8a9d153624b44d58a0310fa181c3028747027a0b048058bf4968f2e2418f8b46a0b710f43f788ce968f18841cd85c3168d41661cd85a7063e1d3c43e8a7914121b1436386c917e62fd443684ed0eba41563fc873a9faf19bc1828bd517c6169c7ea8fd71fd3405c5f84fd797120c7c7eb89b5130a1b1c7f44fd783fa36a4431831f06a2033c7eb8b70968f0d3c1ff87d511850c16337830517c22d1c827c5eb182d2d1e5a38be09a9f405c6024b4790c617b47eb8b7c860b19bc7ea8b47060a353c338904d8bd62f4a80dc39b1f430c7c80d4d4f8bd6353a7aac3510b7f213c2df87049a9f2d1c1cd8bd317be158c53c8a771a86351c5018ce711a23c644668f551a9e2f5a45fc7a320aa22fa7aac7e520122f6c3f38bd90ea6403a6a7cb0916822b2c5668b43073607f43a78de71fe20ffc1e68bdb1fa622ec31087af0c0e213c381456390fa1d1c3a7874d17ae2f6443686db09da324c3ea88050e821c5438b84cb03ba0094126833b10b90c167ea830517be2fb460a867110c6158c78c8cd51779158e43186710c46169c5738b25063e2a7454d8aa11356280c51885ed0c0a181c09d813f027a158c6a78c02860b3f541828f550ce22f4c7d08bea9c4f07cc0fc8e269f43218c338904c9eab3f54468843507923d545ee8ae51f4217b44388b7902020ebc1c1837f06720cec022903f8bca178c27984ef0d3e02341274f559faa0f2481f8863110a17b46ba83c51ea940fe4318f1919aa2eba182caa114622a6c5018a9d063e0f2481f8bdd15c62c845ac8beb0b4e188c33889ab0bda)) (q (ReplayFast.packedGroup 6 0xf2436c81d716422c245808933075e21c40808b1507060ce419d8b1f0b991b665718acb158624cc1d7887102022b5c1c18aa9057313442e641d7953a274c7358637080a22b47c5843d087e17dc18f90a70d4623344a081d707ba0acc4a389a914ba0a343df81d91a3e2bfa0ebc8cd087a10ec21f831f080a42cc4dd89b51a42261485a81f90f7a0ae40eb8143001600343928d8113021b6449e8993046e423a392c07f129e260449d8725211d075e4b789711276263c4a28d81211e075c11b50b5989e251c493898d135e30a452e89711b02050c18387bf001607f4378823704bd42ce18f8fa1069e249c05589710285429e54e89d31cd618dc20288ad1f1610f421f831f0d4623344a090a707ba0acc4a3892713520a34858c00b001e16c2853c43d087610fc05a814312de25c449d898f12ea2514493800f1b0207e47d082b9046e26ec690908f805209726d3c2c11b4e2fec5ca8d4f9a9e41de1cd8399211e305a6a7c6351cd62a3c4dc85eb15fe353c60b4da785820f2475990771b4e2e2485690a721660c7c20290b111a22a7454d89b91a1e0d3c2e18e6aa1630c7c202819307b2274c4dc8fe995fe3fa2853d0ad171217dc85890b316922b4c18f84051d72429c4674eb9863e10143f787f305ca2fd45f983d70dc61d6c4e989d713722a546f38aff115a07c475c8bf0a16342b45c48b4915a62c442fb90b121670e6483e8b70a1630c7c20290af1a62429e54e8a9b1372343c4e88fd71f4239ac1ec863b214e25ac49f50af863e10144a2894b12e242bc73588ad0c7618f449f8cd99f420acc66c89b4a15f0c7c5478a891372273c85383d8a15b2e2418f840517ee0e6c4998bf1214a29e453b8d0f13a2339c45683d7119e1ebc3bc82830fca42243d28bf4a14b2fdc5c48b4b15aa32b43a3874d0bde2fcc5b88cb18db621b46588a532076324c07f80fb14ea201400d80429b4f17dc18f84050c6a39ac5478a891372273c67383d907ae233c46882e50cee19d480385ed214a2cc457c894510c625c46d390a6a14b2a3c2fb8405215a0e3485250ad85ca26e418f8de71f420d3c85381f30b7225c44d589a721571e0c14650a981a20d4a803c6750cee19b48038e8b8c6a39ac54789b90bee10142f585ed16422d645bc8c2912da429c1c68e8aa14f0c7c7eb834f0196050a83bc3c905823acc21d9077214e35d45d950a78876429c6ba8b80a14f429c1cc838b087641f46a98b68a14f18d47358a8f137210ec18f8405069e033c852d07d214735d45b45077a0ee401c5c45077887a10ec21f85f720ee2c445698b4917662fdc1cd90a1195a17bc841c74d10e22dc48418bf2a1430e6c18f840514f229dc6878d4713a239ac456901b1bce3f5c1a7854703e6032c2de893f128624844c2896b13421b540a1828d07b941de21d84350792284c1c5839b07322eec83b8b78942718d47358a8f137210ec21a831f080a0f241a780cf0bd62eec3e8cb79075e41da160c3c905821f4459b8ba9140a284c5cd509f8d922e9284ec5eb173d426e3ae8c92a13327ec614491fa12e2614382832b123d425e36686cb12391f4616087d11ca22fe2844c6db0dba2fcc514c7e717e919f64948a290cf939465a58ad51bc11f4672887d1211217b45bd50958b5216ac48e50938dba1c5a848c1e5054942262f5907d182942164e08a9b06da2344445c0ef1a051f4672882c11116226444e8c1316c62bb484287d11bb5222e4459088a11f41f45be508d86a21b2468f508b930a28e4381508996c62bb46f0508786720cec51b5083820232c283dc87120f609242f486911edd41ee12484f51edd41de572903d90e2040483b488b911617ac81e5079812e026c13350778706179419c833b09ca0d0281ecb5b15ca378216fc2df05d2097a801c2e518a125961b68f8512ca03d2745cbbb195321c481e48b787fe22f2445c88b20b60e3445b8d75167522de82d839920fe3782445c88b1d16378483e85ed1571222e82d888b0cda420c83b88cf09c610d4654907920f61ebc80189bb18c2393c45b8ac515ba1d6c66d48b7a0f60e1c45b8c65059e124c2f69086a0070c7c6f3835107fe033c45e908709260b3c8015087878a0ec45b4507b917622e42159003a006319283bca9d1372379c1ff88bd11760fa43289077153a26e46f383ff11761ebc45e83e911ae0c7c83d8350a107416c0fe9083119e138c65490799aea41e2841d05b03fa222c336831f153a2a6c4dc89d1210641d48428d6507d222f41ff8619026e32a41ec50858ca23772841c8bb11720ffc21583e9069e3194067907f957241f61e28d82a0f7420c83e50039aea2b12445d05b119a2a744dc831f11160ffc6f3834f03fa033c43187549117416c4668a9d13720c7c45e88bb07d2194483d8351019e41fc3a38cdb2106222c01a803715b22b146f1900315b9222e3a38ddf11162dca841c74b1bc242066a68adca0ff1ebc54e88d720ee41f62e28708a0f707f483b5079976a2b146ef50779aca41d63ea8ad8a0d716a436a89aaa0bb1bac14c87a4a0b72af482d4fd7863e100c068834e9ca30b041e48e5111322d8c7eb8c189ca30b046b8905d1ca23062810c1a1092d3dbe00e8019008939467288bdf172630547b786750cee19b41cd902b14f2351c53b8c3d13a20c7c83588cb2042100c833c34f02c20f62810cd471726) (ReplayFast.packedGroup 6 0xc7c1a780c71cd63ae631085d09b4f369c0048b95063e0b042028eb9151e26e41a78aff180a031c863c54917c13ae65f08b951552305c2028e6b1d7226ec6308be10c42173425d893d1a9a301471b8c0ca18b1b1c3a587049d73188466c4aa997c20c7c2028933180a43142028933180a2aa45f04cd9863e40ca512c0ab015a0f7450482e3098900266d385f707920b0475980091712289466c838d07360e64697d0c7176533665a48ad316220c7c2028fd517ee33645478a891372273c673834f07b2233c4688d3102c202ac75c81931a5d336618f84051cd622b42a38cd90c7e05940b683d9069e26e44e94a2588762ecc512839b0732431e5fb8fe716e1289621d8bb31faa35d45fb463f8c7e249c5124fd597aa0c7c202893317e23f54862ca8f137242ce1a79059818e15227eacbd5080a24cc5f88aa99cd6188449e40099b4e17dc16083c91d662aa40048fd5071642cc4688a9b1a1e39ac310905921870e2c5c28abd16663f141ce8b65195230dc34a869108a2007400c90b580362872859c38b163e41666c18b90963f3f141ce8b1f16c93f5655d8b31063e10144c98fd511a22a7454d89b91a1e27446f3834f1cd60f641eb82af039e02ac31b8943128e249c4c589a912e2080c0a18e2d00f20a327eac99315f22cc418f84050cee19d485a8a8f151226e44e78ce7069e0f641eb88cf01563f52801c31f14f229dc6a389d119ce379c1eb88cf057a400a004c3c91d6642cc004838b071a0e6c1cc905911a22a6c6878e6b0c42360c85f50c183de023412950bf97762de45ad8ae5195230dc34a869108a23aa2833c01b149d41666c1897597762c7c5bc4009a16617dc18f840513261a9482c8a8f151226e44e78ce719ae379c7d0834f15fe0f641eb88cf11a207cc05582e50cee050c4b7897112be269c06a828d0fce1e0c4d58975001242fc5a6900116a1416618f84051cd6188485a905911a1264e18f840520cd1a962fb831f080a1a945478a891372273c6738cd71bce3e841a783d907ae233c46881f301560b9433b814312de25c44af89a701aa0a343c189ab12ea002485f85f116b11a9618f84051cd622b4310863719b2264c85a88d1153a2a6c4dc89d119ae0d3c57f83d9124e031c055896101aa17c435250b58d4639aa859ccb121660e6485a50b3863e10146ba8baf2166419e7c58a8f151226e44e79066a1672d0456585f7063e101486088d1153a2a6c4dc8e711a1e27441b68e6b07b2063c31b90b2a1832c245a08acb0bee0c7c85e8d0f10c6421285fc6750cee0c7c20290bd151e2a244dc89cf19ce0d3c1ec83d7119e03247ea50bd8cea19dc18f84051cd622b431b8cd9189e251c6148a5d217a233c54e8a9b1372274485983d8a17b0c7c20287ef05ca0f5c3df89d313722bfa66cc31f19b13f8e7f180d499632d045658acd168617dc2028bdd073624cc5eb90bb195a17c43a3874d16da32c45ec50bb863e101453c8a771a1e351c4e88ce71cd63e2c1ec88d10c6e19dc8594aa988762aa45c090b7217335d45c850b788762e0421a8fc98be22af41e48b65075e40f2554cda707920b047598aa90716360c7e450b5a0fa2db2853cbd719b71d8c66d4fc985820f247598da715520e641cd838b087610d45ee8bbb16f22c7c7e48a8919ce233457dcafb17762b9461b508f862e211a57dc7e515ca32a443881010bca0dfc1c1885b06720cec57d8045181e13cc837c7e718113f265ee843b17762de457284351cd6188461b4d33919a36043f28c0910de1d74371883f0e7a1e94177831704920a9261bc87102020e0c2f2837f06720cec2e684ad00892c7e3368ca8955335c40eb4513887a10fc18f84050cea232c4a78c291242313c83785130f6e1b543c344c58efa0a320ebc43b03ae2a3c49684c516b22ce465685f10e9a2cb481d8b50898b101418f81d7151e26e41a780c71bce07c457f8a9314622a24673892d087a10ec21f85f70d4a32b42f8804b0e9a01640af863902ce13144bcc9790d52159461b4979925a32b43a385f10cda25e46548eeb16e9260626b871c92f32cec5628bb5176e1b6c64f46a7975e32a45b646a597ba163e600854989ae174a025ca8f125a10ec65685f10e9a012c262caf5160240ec58c404b880a2a3c4dc8de703e62bfc18f834f1f42335c5498a311512339c4e78a91087a10fc02586370d4642cc627893f119a0f7461489a10fda0a32025c5f1087a10fc0258c4f12f230a40dc86750aca1aa2025c5f1087a10fc18f840500962334262858f0fda1aa48378fc8898b2514614896120de035405680ab13561e0c1ee404b8be210f421f831f080a19d43528945125230a44b089ef20de03543db800d015a02ac02589ab07ba1e142a441d7887a10fc18f84051cd63e2c45686210c6e264c0eb89b9125a335c6f38fa1069e2bfc0f98c4f128e249c06389f312c21a8c35385750be2035400680ad135600142628c288aeb17445ee44c5995a1d34262898112821dec46685751541264e2028b59168224cc49e8b4c83af075c69981d7132617c4590499383ae2a742028e6b1f1610f421d843f0c6e188445685f10d462f745dd88cd127a21c43f28c011f3e1ef46278c291b02302437184ed1ed1075e7358621080a075c5bc8b6d12662dcc49ec4d70b991c966f38fa10db307cc62241d79cd6188421d8435080a))) (q (q (ReplayFast.packedGroup 6 0x17ac5c243b1886a0f241d8434190de04041c1837f14e60cec125834120f613cc67d47d1921a2f7a1dac5eb19522de21d8c5eb0fa10b064868c1480130f241608eb300122eac5bf83b1076a28945cf8b9d0ce233521dacb9f140a2e6c5bf83c9174e0ed454e8a9b125a343c54c87af1ea232b42f8838b1f8a3f264388b671bb232a408085e508a2114c2c28cda876b2e7c5ce867111a210d478c8b97174e0f242f88fc916cd0ec60048bab16fe0ed41d88a25953a39c45124fa9880e22b415983d69beb10fc21e8c28944b218c442838b1be90ec600482c107923acc5d583b5173e0ec43518cd4876328945478e710762335678c8cd49a7f1ef454643b18cda218c69f888501de0e2c1d88b9716070c947ff4a25966a2bf455f88af1156101c2048b031e3223448068b97087e10f45128c4f18521d6c6c08ba296072c0c2718cd590c633545cb43b580120b041e48eb3175628145cd8b9f174e0ed454e8a9b125a343c81e86211f523fce2f88b669f532e9c5bf83c91f5232b41c58ff31f893ea63a78fa8a07b2e9c5cf8b7f079222ac3d78f51195a17c41c58fc516ce3fce6ec8ca908a2114c3488cda9fd31d346a743b580122e9c16083c91d662eac5cf85f10769353e7758ba2876b2e9c1e48b67076a2a3c687892d1a9e3c644688b97086a3f261d78dd89f5324f45d04dd9958240f26a7cb7f0cda32a45cb8fc5064a10ec65690850e9a353a1dacb67140a2e6c5608b9f076a18843518f1911a22e5c21a8dd89a9f21b45d143b596ce2e9c59b8ac1115e0ffc6a78f1911a22e5c21a83af10e204041da833907053d463a3874f0e9a2e847f98ba29a9f2d9c5bf866d19522e5c7e2832508763bac5d18d2f8e9a08b46208cac960722bc455840708122c0a66dcb370032007400d8a3296072e7c43186750cee1ebc59a8afd157e1f9466d8c29189e1eec3db8ba1174a1d8c36e8b0310b9336e3f287f30fde2e8c5d286e30eb6324a512c7bb19b62e821dac101075e1254249837f037a0bbc83d824e80130b0400483b5172a41dc5ca84051f5239ac6978be1151e24b44dc8de715fe07c46028a25202e305a512c87d0e8e1d345128c0c9a5f353c5fd43b580120f241608eb3076a0e2c6978b89170e1d5421a843b17023d446a98b909ea32af41c5839d0f022d92697c3b500120b041c6839b07323d4469783c91d661d547e48bea9ea30ed41c58d831ea13f265d88fe716dd3d461da838b071a0e6c1cc8009086a0f245728bbb16f21e06438810106fe0e0c19c833b207e0d022fdc6351ea114e621e843f063e2f745f58fbb16422d642d386711cd62a3c5448a931356279c6738a310c0a181c466856d0f0212ac09d8929128a27fc4bd851d037214e435443b580120b041e48eb3076a2e245c38755086a10ec5c085fb2171369e2d380cb135618140e88da68bf73f245c443b580120c7c160840507923acc1da8be320ae3fa44da8cf1139e339c54a83d911a217ec7354fe9a0ae3fa4841cbe3063e10141e48eb317ee24cc5f890af210639ac86489b5139e42f2841ca8f151224b46738cad119e1d1c3a687e52112420a867ca7914ee274485ecce707b217ec46850af97ee0c7c5ea862d0b4e39ac5478a89125a26ac6738cad0d8a233c3a3874d0fca420e6498bf2a0af0f24759843b176635d4392cbe3080a0f245fb893317e2415c3928cf1152a2a0c54c8cad0f5e1d1c3a68ff317e51c962028bf712662fc45f190571bce07c43928a8f125a32b43a3874d17e6289626b8de28e4b10146f381f303e20c7c1a78fa117ee24cc5f88be3087a10fc5a48ad316220f2454c8e6b0f5e151c3198c4f128e30a44d48a5d0cf2420c5128725206e1efa841ca79153632b4466874721121c5a512c9d11449415e5fb843b17660c7c2028bd50c5a39ac54789b9125a0d3c65680cf21050ed600483c905823acc1da89930eaa2b3c5868b452176409c5f59057136a33c46738a95217a234282bc75515fe415a813c405126632b45f287470e9a409c5f343b59ae210ec1da831f080a012c3138e6b151e26e4496834f15fe031c2c790a7995a17c43a6854902cd428e1d78979820221c41c1416796e62ed481d8bfc809710f421d843f0b660c7c2028b0d168a2fac49990a3151e2a2454989b9125a339c5188de7069e32b40f8804b0e9a01640af863902ce25e2851c43b17622b4421a8e6b0c4217c45b78dd9875e30da1dac31f080a0ed43aa8acf161a2d145e986351cd62a244e78ce707ae233c4688d3105ca19dc85747558c4e19c47358da111a1144e31a8e6b1512339c2f58dd911a10ed621d90cd076a2f4c5d786271cd62a3c4dc8aff214d0ed621e843b087e0c7c20286351cd62a3c5448a931372279c6738a3119ae379c7eb8fa1069e2bfc0f980cb019e144c33885a7119a18144d5856d0f0212ac3aa83b521451d5628e89ff00ba2bbc00843b580aa14e435481b912ee252c5808b15076a1da2289c0cf019618d47358a89139e2a4427d843b161a2d145d8851310ca1d52866c405219a2f4c5ee86270ce224cc7358bd7151e2a244968ce7195a23343a3874d0fca2f6436d8c92a19b10f421f831f080a18d473585eb151e2a245f58ae316422d644dc89e719ce19c42d38de7069e233430289ab03e6032c6d3c56d095630aa004c009172a41dc6d350cb831e02bc0a150c9880a) (ReplayFast.packedGroup 6 0x3c9283bc68b0d0e3dba816cc611305346601c803d162a07f413147df8fbe3462815d07903fa2d32813cb6d2007071c1d784949ef73dec36e87cb006a00dc38d492b9256400a80cc033006e2b3432a85d692570284052892b0d85401e32a85d0a00b071c73443878c8a0e1a792cfd31e4a10ac78f5003814202943604fd59bf2004c56886451faa18640e081589fd3195445e42db84ce098c16d83069fab191433f86bc9f930c7c20190a89ef733347a8c42d14f922de32a893d1ff222dc4994e1b8db6386a6ecc1c1092d353e32a893c80af190449e40098012244c02b4a858c72284e20488ae86830ce483b40579ef6284c5d5800900ae37643368ba711322dfc1e48f51068229dc61e8ce7119e2a145cb8fc51f8208b46a74a858fca2a145d187e7174a21c42ef85e309ca13a408381091466336c122831108a20a7c1804f519fd22dfa6ecc05711320f244688a9d125a3d441a0cba716fe32b41c58fc5073e3f2202bcba7173e2dfc1e4843508762e5c02b866d0ce22e747ea8dd914fe31dc1a08ff2950b21c459b875d15093f564388b3716fe1d1c3a68ba3150b13b45428e450bd2041c519405788762e5c21a889916fe0f247a88dd914ee339c02b88cc9bb32e9c6ec8cac80af10ec5cb8435174e0f2402b8dd987160e7c6ec8b6680af10ec5cb843d087e10d45d38b3515fa2e7c43e8a7914fe343c69085f116ce0ebc02b87f1129624dc4d680291faa3ffe1328263056a0c1a7eacb67172e088c080837e80af2d9c21d8b97087a10fc59a8afd157e2e8c7ff894b129e24dc4d6898f00524064183805700b63f527ffc86f0eba1f9459b8ac10ac21fb45d286e30e7a3da4124824b09ce2c1c7b7833b1cad3f5621e843f113224a47f78a67080e1fd43dc88ac9ea32e9c5cf8b7f1faa20747a88d989fab2dfc5d3874d17461d3c5d086db0e8e324a7bdca131ef62ea26ccc5eb17350d063368b3715820f2421a843b11962e5c1d7887102020d042f4837f174613746cc4e9b845a3f02554c6d3044e1ca22b1c6e30f961d5c2b187a4942700240258aa914253a2e74d86a895532e545548913182d38460d88cb194621aa2554cbfb073617ac5544b1f8bd62f8257dc6d512412af62f88bfa9427012c7bd8c18940b02a407a44c585ba09920ecc1d90989264e6b08e6a8f030e6470847259ac20d3a352c5ed168114e6015802d06a5144e427870480970024489804a876332a45bd42c18afe14ca0ebd0890c2d012e44c82c100962e445fb81d707320e345dd851317ba0ec45f585390ea90ec65fb86351cd62a2467389cf080a226418f83b111a2233c1ec83d71a6219b433b82e51d150ec61d88bf68a27012c5c882c103ae0e345dd839916f20e2c5728bf711320f24289878117d5163e3e187148a27012c5c882c103ae0e341cc838b0a262a6c6878e6b0c4242fa289c04b17220b040eb838d073225d45dd8b790716226446888cd086a2bea0ebcbf71722101444c831f0b1e075c5ee85130c6a39ac54489cf19ce0f641eb88cf142623422c7cbf71722101418f86a51f7639ac54789b9069e2bfc063858e80970b04202889900962c445698b4917120e6c4998bf10e4a17dc4c98bd5214a42b421f843d21411c9644c87252105264e2d9839b1fa9012e025839b13262812509c2e5200d264e025839d07362d9455e8fc507160b0444c83c913262e1c3c0c755086a1e024c9c5b30736264c54d8d0f1cd61884861499387362c7c1ce8b65157a2ccc7e2838b1132234446684350fca21ec8168871020232a461b8b8d0706193430787e710b63e5c5c7404b8582101444c85eb00962a7454d89b9125a343c6578cad115a07c437d87470f5e264c5c289811715264e160804b1536343c73585eb1132264c0eb8cb10bf5264e160804b1536343c7358627153a24b4352902680970b040258af915762cc444c90b7119e2344698866d0cee264c2f88cad0d462d946548eeb1cd62e045c68a8f0e4640124c9c8991326101453c8d0f1cd622b431b900280970b042f588990096075c3aa8cb117a5075e44c90cd1426075a025c2c111323ffc33886a50096409c5678b4521751a962d9889903ae264c2d9889903ae1a927ffc5b3080a24cc44c831f1e3223440eb804b0c4e39ac54789b9125a0d3c06390a6858300241608ffe8fa31c6c55687aa8ac72ab438b42c18fa240ac00482c10ac617ac5ef4563953a24b4502839b0bd6158a86ac7530db61f5438b50af8c5242ba869cc0f0d923002669ccd30e4d40b644c902ca0571f4454e892d1ef62e4c60a839b2055337e2e6893d0976337c60047d18fa23dec5fc50d1867242f6375885ca173415c2e84c8d86723232857c13b0c0d40fe303853d0c191f4600482c1113240fc78c87d11ef62ef42f88b7b075e32a45bd88991e322ef457488d1086a0f243c08b7b11323c645de8b5f15d223343f288d1086a0f244388101186e0d041c1864d0c1e302c42d8f970fce3042844c1a70c3925ee0dc894512f541de1228380a0af05d405d80e8a07f002416085f10cda3dec5c98b7b073632a47758bbd181640f621d874d045a21f461f8fc0a01b3bac5f34cfb863e33ea3e8c0090fa23ffe4868bf89ef724340044e1b8eae324a67dc4031ef51f463e88008953317ac5d747d195321f4266ac5eb16b12a662f582c0944b0c7c2018e1a940b)) (q (ReplayFast.packedGroup 6 0x31846738a951506233445687e50f5e20f43a3875d195a337c6044c6387323f821bbc009122e10ec21a837718c63dea801cd0f1a8e43227fccbbb20062de27f4c38b073612540e38b789fc30c7c20290329ef7409c5d74c638eca169448b892b070e00c40278c63038e211c36183170cae194c03543778012245c495810d009e0ddc1c38acc86ef002448b892b021a013c0b3840511320ddc6788f51952a371e73588ad0c421ebc4884da98b3a1ae26bac59d1b8d335e437885c9223245c49585a50eca14343618847107a24442c381c106220c5c00d821886ef002448b892b021a013c1cc8167080a0c7c6578539069e07c40f980c906ed318e48b892b1af6195c2004377922e24ac21f8435113216943b283870a1a2d0458489110f5e1f0c6bd840106ee22b45ed8647038a18845478a8917a61b044d589e719ce19b436a8605119a15b46314911a096211c41e87170622161c36e881886ef2c245a08917125610d444c87af0f8635ec20088ad17b6191c0e28a8917a61b0467385ad0cda247446687ed1be9059e004816706ee244421d904486ef0ddc21d901919ae42da686c4bb0b99335e488903e87ab0d4467690c486ef24446a6892b0876226418f8d75158a2c045618b39176e378479290bb1772169c36787e71ffa26144d58679136a288452a8df51b523e847eb8c4f0c5614547f883d50c15059e21d843511320c7c004837702ce2b945ad8c151216335c1ff8cef0cb2168c3ed86b90d8619b424281c710862de43f28d0d0f01335e5dd890b20062de4067839916b62b946f08f2517d6303c2d38d67180207f48464167887610d41e481670bde335c5de8b7b122e37e60e383af09320b3421981850b4a1b0a66bc39b07fe17bc499843b19ae242c4958ad916e610ac6fc81c71e3e3cb62d186c299af242c49585ef0876335c32c8df999de00c40198ac51572377e0e383af0269335e3ea891f921622e245fc4850d85059e1cd843b086a059c49985ef201e242c6b385bf976a400c5b94167887610d40b385ef201d100648b88bf1af5059e44c843b087a10042df8166917f071445f45bf87360c7c37781fd0e9e21f453c8a7f14ee350c6a38d2119ae0d4468c80cb0b7e247c504898d135e1b3436390e082cf242c49581670cda359c56c8df91e592b462f78b7282cf0e6c21d8ad110fa17bc3a681671acf242c6b34ad192160f3421a889914f2280c45e86210c8a33445f287d515a133462d3860695a32b447fc437786ee2b945ad8c151a2a2f7253ec0b901d10dde004839b06ee19b46688bdf16862b346fc8d651bbe24cc53e8bd69d27168c35c4ddf97be0e6c1ff840308020f2c6ef8bd70e9e21f453c8a4b12162b345a18acb16122d0446588991bc23c945e98bdb0cf241947f74ddf92162b345a18acb16122d041cd843f086a22647bd8ddf17b62f4c46186791e3e0c5c24b86b7108e1d1c3a9887d20722f62668c66d073633444999063180641a41cd831f14f2351c8594cd1873610ec21a831f07fe3f847f48cd103fa1d3c43e8a7914fe351c690835120f2299c80780c9063e351c1a880c721062fb433c8df5212e3a4a668c3ff14ce2d7c6018cd1201d0dde1bb8ab3012a2d7468a8b4095d329e443e4377873610d444c800906ee24cc5748bdf16862b345eb87d51ea23fe648588c31e3e0c5c24b86b71086211c3f2874714912ba621d843500120f247fc906315d22ef448b90d716f6071c1d78499059a10cc32b8c36a1af0e6c4998c0316be33460868cd0a0c7242c80c903f925634527fcc43b086a3fe4533900f977a2dec48b90029ff304341cd893314ce2d7c6018cd1809e0e1a2b1c31710850e1e2d28cd086ef0e6c21d8435063e0ffc7f08fe9070e24b443e87470e9a1d3c1bb8b430ac62f6408685a5009e363a1bbcff90bee403c32a865706ee2ba46058c031af63fd2807d0db21bd3fe686c90db21c53fa61cd8ae71596335c485865519e2230c54187d510fa1d3c56b4fe1964a2c24533c90b1fd122fe24b88350d8522de0fe90d68ac72f7c5b68baf1216400a1c3c899153a23343f28a5514420f2c1e6840108060ffc1cd843d087610fc2b1887d0e8e1d343a783871ff222fc7f78929207e299c42788b6917f1fb42b68fe1117d3fe65ef8bd917ae242c80748bfa1be242c49e8ff8870f0e1c86c90628ac7226454e88cd14aa28841e583cd0802100c21e843f063e29e453b8d4721ba158c6fa8fef1252299c81f884f0b5e16b448e81f312a640a445bc7f50a2a1e3c2a386088ac7226454e88cd0fca28841e683ff0fe21fb42b686090c42158c06385d117be2f645ed890b0f8a1b8c45f456387360c7c1a881fd116e2f7c5ec8bdb0ac62f5a45bd0df0736242c45b50dd87fe0e1c86e838721b229e46a383ff07360c7c1a881fd20c7438c48588c320c61f545f250e397da015c60150dd818e43721c3cbdf16862b345e9890b0cfe0e1a870c237060e097a86fc93d1805437686c908317da436e48588bca1b319543208beca1af40241a84c8399060d3a866c1cf055e0a32861c1d1040542fe0658920a17724545d850b7922a2eba854c89913a62a7485450ad8da226aa48ac9151ae942a61eb8779119d429e2e1834ea14b071c7f650a19512279c302508993ae2a527f6c3af1fd9420e32085d09fa724547bd87cb07d222e2792cfd30cb6) (ReplayFast.packedGroup 6 0x32aa200c013002a005c0c78a69121241fa172cac9113210ec19282e5002a004c00b90fb146610044848da3141227041b6836b01de218c44283c3143a32cc1168a229b47005400980171212368c51a8fd315b21b1c8404da38d921b3c56c900115b90b9680c8909002e005400985a7141a19fc7ea418f9592024c56282e5031e2b046d190f515c9368e5628093031e2b041ba8033002e0054009803506be3b9c1dc8da31599063e576889908760c945598aab002e00540138013080a10044b68a4f11da063c1a789b51372339c61e89cf151e325478c8d3106da3e141ec8fa91cd622b40cb894b0a8e059449f418f880a226421d832515662aac65b8e6b1c062a3c5448e7119ce273c1b68d3107b202a4088818f12c932de00b8015002618842e18e2492db1db465b4401806600c41c5838f08022ae2172c09315da2b2444c8ac508760c945598aab002e00540098ad511de3c1c5198755080a43a47358e03151e2a244dc8e7119ce273c7c18d3107b20f5c1728c2912da439c5729109071e244c83f5109869e0db40b090ca9e0f0dd40198017002a004c01a90f506be293c1dc86b18be2289a049cf070d62024a235c35f08d60d82883c4a10a35024e4818093220b21a44714f0781263c1a873c017002a004c8735101924e276c207409381261164434869d2201440e6f18adca1eb0dd4019803521e9440648188e4a1ff113c87ec41907e943ee1ba8033006a43e62148360a1ef406456a50f587760d7a879c41307e93e0644c843f1f0143c6120830d0601438e11f845106fd0dd68718375122e2b52872c5a521c943be2208f85119d0dd600b801500260dd2876cab3002e005401380130fca1fe446788cd144611047b587491abd43ae15087a4a1d3005c00a80130c4218d4712ce2500490dd61ba8a4f21cf17ac65550e5806e00c428745c78b8e0d4286fc74f21bd438e00b801500260dd45278037006600c42e98acd0bde17ac55c8ad50b4a141c0e3812d21c3176c36050df873607f436487031472290c4c28cf10b720d42864c031006a437a723c74f03fa391c43e4f17835a069c1fc4c898d1a32226d1c5ef144d32ae773802481272024403809286eb244c1ba90c8920f1cec3a0880504990dd61ba83bb1581221e36586cd123522060fe83d486eb005c00a801306ea29a448388591a790dd63b683748d631a7434d845701250dd642c8da310b63c5c56c8ee7159a216401b8031002e0054009850b0a1e220444384dd09da288c1ba80cf078a2ae21bac6c711d63b9c56688590636005c00a8013078628740fe874b06a232ac4dc8a6b151e0cdc1ba8ac90bc639ac358863515a9437e18c8280a1bb130425f8c44a1b3261454450d78b021872864c85911093b2e0ff8eca8f9b1f3c3e6806aa17703941ae50b780ce01943f150b3885e10c40354dab917622e438b81851b55429e7858854a11b053c30e506982f20fea832c3f7058e0ff2170c2e103a60a2a831c2150e2d415636290459a1a1c0281fc85d017a0cf4023503991ae26e4816c703204f21441a6501388be0fd2807c53b09851f4e3e9889f17893fee81687009ff32d2c00d801914c512ae5018a090c0e182c255877b0cf214fc8094c4383ee310a7f4c6e320a93e7e20587bd11593dee366832114113dae01f8c4f1b4d3d461dc8d8a91ff23fc83e4df9920a3e326e3c1a30215369e2b781991851363e1b682e706dd34ce0648323069d348e2e885d3030a348a651cfb11945318e026850a9223216c7b545398e9e21f21c3c6210cda1ae21bbc01b003a010a0b3c0090792059c4508377122e101421d8435070e24444998539177524461c380090792059c4508377122e101421d8435176a14e629c8df91ef514e61c38167001234cc631438780120f240b388a106ee245c21d8435070e14e45dd8df916f114e61c3816706ee0e6c00483c91142245c49588990b4a1d944888a8f151224b46738cad0e9a14e40e386c30d8206143368433119a1f647fd4539809e363c5ba4401838e04d21c3c00902ce245c4958405063e043402783870f0233c454a8400870f002448b892b021a013c29c838717b916fe33c8d808a73059c00489171256043402783990b4a1d941c3850d08022a3c4968cad0e9a13b45ec4401880a22646e3800886ef0ddc0b38405087610d400484011a6616fc49985388b7f245c2df4d33880a10ec44c831f079217bc3c08ae316422d645dd8c01136a33c448b8ce7152a169473588ad1f3e188431d863d0f5e1ef435c8fef0cda34ca200c377087610d40048f51080214e648b8ff888030e6c0b38405087a10ec21f843511320c7c0048911151e2a244dc89e719ce14e4657834f214e16e44d586c503e2245c49587650b4a1c5c78b84011af605fc32384950d8219b44668fe9075e2c0459c8da717613fa657a8b2d1b4e2dba488c009122e24ac2d28405113239ac45686210f5e1b0c0e3804f12213d461bb8167080a226418f8009021a17bc3c08b5b19e2013c7a84f7b96f22dcc499c39b1265337e3fc873c86ef002448b8167080a10ec21a837718c616fc7f489331ff1318e00489171256059c202810d0732013c7bd85a518c6337c3108a8f1cd53dee5ee893317ad337e1cc89b9125a2bfc6008cad0e8e1d3428684ed17f9318e2d28399122e101444c86b90cda318c4dd89b519e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1c035512d94022a827a7c4b71e9d44ae370871a9fd715740c2806a9bff16b47f54d3b90da13b4659909b0e8637dc07d86e70089179e2d2875d167621b4276894d0bce44b48958dff09b628fc2ad912f226244743458d3b0d7544c640186870b1544be402874305de21026ffcb3b0eba13b42d2894d225644b44368cb31dd606ac343911d1bfe29ac05c85d0a25b179c59d875d09da16944a6912b0ab2332c32b8cb31dd601ac0d586ad0d0e44741858de88bcf2cec3ae84ed0b4a2534895850d10da1b6c70d8a530e82201488e868b0bce03fc082804f047a0102895c86d004612c46fb85df0e82201483b5127a24e196c78f8d652253108445d4fc78c1a18140c881651f8d449e45e88b908463592813c8d71372409c382512584821cf2891c405081611144ee893ea243116447248fb91f6205c88fc45711c5447659d801b00320074535511b921a446618c884694b3275c52c511786660cd479251158b4a245c3614709805e00b43845113956e2cb44a3511180ba297c3df510f8dea409a86bd0d70c314436597801b003a00645134ca3913e2822009c013194542ce00990b2a0ef004c83b437780260dda3efc0130fbd1f3600987cc9fbb004c7ee4dab802636aa691c0131a4540fe009903e986f004c61b4ddb8026376a7b7c0131edd41ee009907a9f3b004c7ce4fb380263eca044c01301113e5e0098f96810f004c04340438026010a045c0130115011600980449eb7004c7ad40478026011a583c013160d3ed60098fb49a83004c6a04f2180263c826bdc0131af53c7e0098f1e9e5f004c7974f9380263e4a78dc0131e3537c60098df09acb004c6b24d1580263452677c01319dd37860098de098cb004c6324c9f8026327a035c01300d531760098c5ca21706140bc83f89edb343c50488ab1f16128c31b86351ed944262a68530a20705dc0ac491f8caa247a792c0131e4943ee16282a4a1ef05fc0e44f2387220c74791887ca1eb00942f58a629e4b21647ad4c4390da1d12442c013110923e647c88b895ab130425f8c42806f32945468036957308ac16f8728910b243c792450183f600de0fa8c4480630eb42248500804f07dc1908350802f0eb41bf401582120e0a009c017002a004c01b8a4f110a17bc55c8027006217ac8028ad4806f00dc4424993932632ba876c6e3101e43aa405c80b11c543a647b88e2a1cf22b44248702a1cb207c35f50e1863e2a1a864c67b11a142060848388a0ff10340668354a0eb125441c8490a0e31f9c78250198b3a20f2805c6170b121e8a0c6c18b031a23427eac8e9104623926d1c3af1b0704046924cab82023512576c2fb049d2b960e3849095bb0c8c5044ad9911e22ba560c90315812b360cc89e0958b188451e4ac188aa238a559c3290b562822555c88f1111299e3168891115d28361ff83f692130a841fe46d98ade1c9a255c2a108c20ff21bac6210d79063e0fc86d881272344698867c80b703bc67e4027802a004c00b8cab004e2b9401bc0170026005401a8a270bda2b543b690e4806b0f144898d8280671c944564027831e0dd40198035004e2b042098360804f063c562809315da005c00a8013121228740138ad900b600dc534412d87fe188445740a98fda252a01bc037006a02a48058adc81530e440548cad14fe31dc01b8017002a004c01a822d1c6a28d436e9070815300dc01a87470e9a440a02dc017002a004c50e80270832243483a88ba804f0f2400b8015002612ac53484190152009c4ec81fd0e9e0e4418e887d14f229fc6a18d471a420d441a6816b0822016c15b82bf04ce391c82f86cb13d224dc01480cf0985009e1c8812d004e21247ea8e46825b004c00a801714d202a647588f115aa299c56685ef1572071c09640278026005400b8a6903fa1d3c1c8831d15662aac013887d14f229dc6a38a0319ce30f41a88ee71faa391c42786cd0d96246c05580cb0152009480c8d8f1b462b544a58a0d0ce22334800c56d0c193f560098015002e29a43d78949921a22ea255c1fd0e9e0e4418e83c91566009c44688ed195a29e453b8a831a86343c6a38ce7187a3e7c1a8834d081a32dc49f894312d627b477384ab019e03240a08949109e3f4e3828f078946130a773c44306da065c4684cb78f76417c2a188aa89570e440fe831d0e9e32b453c8d47069a10341a883c912d632dc2558e2581560502255c88d11da0e446568a791a1e3e7c013831d1a8e0d342068ab311561eec4a1895f14ee339c53f8c77002e005400987b1146a43b43d783ff06a230f41ba80370066389456a85eb004a035405680a9141212ac1b686c5141a10d43d183f70c26173a712cab9038e245c0964cb7872207f418e874f195a29e46a38cb706a1252618e8aab004e28247bd86cb123603c406489489b7f110c079836c921300dc0188015006a0c644848ad50ee2169413d8f3b0a120bf439b8254921317c455c87711211368e01b80330c961752564c671112e23443038435026e0fda200c411124e276a172c90d1b7d063e0c782e508022ae400b80150026293c53488850bd62b540e3890f025b00cc018812d006e00c42d290e10a0d24261e090c8910b005400980171955100600b80150026293c53484010be243da200c013002a005c2f78a4e85cb004c00a8017031e29a40498aed158a0b9456a84010bda) (ReplayFast.packedGroup 6 0x2d0c4348d0b117a398c42e85d114860ffc18d8a15018e33c466d8c99069d382645b8e0916c531ae6bb8b4b18d632e645b8cb89da704942978ed29ddf1fec481844f11c5342e82288b716c623dc1f488b90f5e2d4c36380a5013e342c2878b5b09763bbc380504587d222dc5b188f711721ebc5a986c70e8e41126f2c8b716c61bbc05280a3108a1fec6f24c4b967e0ffc6254ead803e077478d4e998046136a731c4c90b9938f618e836e916f35c45ad8d77169622dc7514d2d8fe63254173915c916f38f453b8c3d14f2351c0428083010234b466d8d7116b635dc5a580a1013e17ac1f48b431cd2398c59d831d1d320f0445b8b329d33028c050809f026604d407790551d5a0db271ec085010602046968cdb1ae22d6c6bb8b4b11e217c45978e3d0bd621f47318b429c7b34b46b88b5b0dde01843a3874f16660f048ab8e3c9a5b35c45ad8d2d168635dc5a580a1013e17c474c4d2d9ae22d6c6bb8d2ca2cf350c3805165804203a26b8c9131ae1458e75588cea2c318d451e515f9aee2d2c2f8903b165d455e8ab821ea2bb1b1c394515b8f621b24716870307fe07c41ad51598c4e35228abc0a3013e0a040ee827ea2a70a0413f914d83ba087a8a5c7c511714156063834f01ca2cda497c871125d3f4600f81589f4f18f44574ed58142027c02f8135026602e40764e8f87063f441bf4e898eba200479d4dd190d6374272dc3ad1cb937061078360983f1fcc64a492b8a5e185a376c759183d04960928b5f0dda2d2c485892a9a7b0d7c05c8f1a9a5b17ac5a54c6b8be22d6a376cd3d16b61bb473f470d921a35e2376c3e910ae22cc25885d118d61bac4f280b90bca1c345a78085010602041f485d1116612c463586eb13ca037c66d86c51a7a2d6c3718b530e9212ec37680db165e0e7443e8a791a861c140fe8b3300c2087c051809f09ba13e4763822304f531ae5ab8d2d0e1a2d3c69e8b5b1166029404f850d09da2d4c3a484dd09761b146e08a471a8631ac3804dc18e1a2d3c69e8b5b0e9204945af86c5014a028c71d872716c61f9447b88449a5b0fa42e888b31a7a2d6c37688570e8e13e42f285df01721dc45998d2d18c229fc43e839b073e3a2459b4d2d916612ec3868b4f024a2d7c1f486c50102021438087050f5e07f445c88c118b62cdc485869f083e34b2459c3e90b991c3636d86dd024a2d7c3b280a50146020c04287d51082211c47b8818824b0fa409244b582ae0fea092cd3d16b61bb442b80a50146028404f870d0d762d2c45985eb0be22d0c597893d1dd6177c2f185cd1952036c5a78b5309ba12d427c81251676279474781e31d8e0a0472d48b38e1a028405286bb169634f45ad85d11cfd1e763d887028e67216c42b83ad07051c363ce88b3014a028c04180850e662d3c36d87650e1a3b52399cd7716961e745ab8d3d16b6228403080630dde1ec43f1873320aa34f45ad88b316c6223433686ed147231846738a7f11a217ac6568435168617c41c58e8f165e30dc59d47339a7a2d6c05280a3013e1d1c3a488410a1a1ccc5a94d77922e24aa3cec0a1222a22cc37486eb13ca215c05280a316963e9c6bb85cd0ba202ec05c861d0bca1e5c3ce84f9108135de69e8e7f16b522ce69e8b5b114201840318d770f5e37045a9870d169e1f8c3a4915316963c044598a8f11ae415682a8e7e8e1b029404f87650e1a143a6e0c06100c61b8c36d87e29aef37048a98b4b1aee34f474650ff940e1642780c0830102021434986891fb6189c5a548b38dd21bac4f286ed10b6020c0408085115622cc448889307fe3f6c59f81571e0218726e0c6891696020404180850d263f6c3138891096212ec376885700c643fc3a3870b169e397c27c875d0ba2179405c89e50dd62d5c3d88dc11e5543fe05280a3108223644234d3d922634f276ac8191081397e25884da9c43055c30e4e0b9cda233a69ec8571a79382605280a30f5e1ec472f4dc198c22a444554c4b8146028462546ed91d6452c5af83e911721f14376476f871a2a1a376c6ed16b61dbc65ccf1516c51dbe3768b5b11d63534475914b16be1bb45ad88c51daa2d3c1f488b90f5e22f405280a3010602145a98819108a1dbc65c8b329aef17345a14cb987fe23ac0418081010a32e420c907d19b62cfc5978935863e0e6454346ed8dda45345b146eda2962d7c47586ed0faa24d445c46ed91d6452c5af83e911721ebc45e83ff1c12382c3768dc1169e2d4c5ab8e1310b61b14052809f010602040428d771af243fc66d8b3f113a0c7c5438b331c421c0425d87710a1d38863628a3914862614678834f018e16e42e88b429c17452c5af8e131c1223ac42d86c5014a028c041808100c2021436d86e71c4220045a783e9054e1d7c42188bd16661ebc1ff8d771af243fc66d8b3f03fa382c6f3514b91d6455c5ad88f32295455e4758d70a2ab12642278432a2a72404495474390ae1d0a8a8c0e50ba1453e382885106a1453647588f1229724ac5a551498892451c0ba8c30a28f0e941ae5145863220fa405c8671015450e4248e28a2832eb45e88e61179544fe1c28aed070544f615187aaa26b0d7c1ad8181226944ee198835b2273106c20e806aa26f0ccc370835f06b61c5c38c81810ab644d616a806aa2670cf419f8a6aa26323a442b87a4a25f0fec30a87aa858f21641fb83fd030a)) (q (ReplayFast.packedGroup 6 0xa928bbc05f0faa3cc46d5517580be135c49e87150e322c6c2ae82d300d545ce011852b054d45c602f852700d6191c0a4861899871d84661516f820e0e228b6c2091f453bee0d18efaa2d71af441886baa2bf06b48af51698c5a28f28afc1a50c31455e3a48ba2a2ab1a1c8a1c4e90bbd44f63f38ba49c771dc471d5123872e2e5a87dc1c70d813896305860503263892873c771108d438e18b849aa19f017c41f883d062e168c78f8cef118542be0828086a1232a6c271505588760c941b9504583821af2753c88d1d4d410e0048b98a06f017c35981c51f26210a814c23f1bf902ce0598140a02708f413e500f88763ff65048a9b11a53a964478ea51a913ed62c280a29f530b441fa4f7399ce279c46888cd0c0a0bac2b68e0e9e4f1b247934f6f97320c945cb4f2b8a9e14ca794d0d911553c665e381fd17052c4e5898b809e0301943354efb817e0562771c05f00320dda76ac5fb17aa18b45f14ed3947e187c30b81791d9715643354eaf81fe178a751c23f0701204634d881111c13a3602f801b003a00645344e7f8a1614342a984da9c8f06a46264e41809a0a0271dc04d04fd389e17e80629c2704242f1406380be018a704c05f0d3a3ee400d8019223a0114021838882cf0d0c0b3475591de1d52025c343009537963ba8f2a9b931ed47654b1790ae3ed23a1c33b162d1cfe02f817500d519963a1873e8cc3198403386649b8f1034891416784ae059a6d3c899219d1406016850095ab00b456a4d7791263ea26a8c02d1c4d1d5644987548097231402543b58bda0ed269fc8951ff932e601e902899570e6c723497b813225ea64ccadb20852a164498a8498d7227c8574a8d8e962a32625c89b206d2d8e2c48f7296bf1b3c71d4a7590da29d2040c89301012d6e3a58d3e8b7f225c2df4b57807e369a123c6e7048d2d4e44c8f18962f21c458b4b4f91323ca25a5c6eb22792d0e4388caa967f0eb48714b3b8942403a583c3372025076615981d895c30bd4848476983be43ea2bcc0bf1b8d0fbe28585790a1d079e02f801b0032007451141259b92029602f8019003a006c58340a380be3542031c01b1edd017e02f8b4f00c62d6c7718b431aee2d2c05183c507dd028e0318b5b00be1da45a7406395c2028c5af8d771696018c3d78e7f00be2d3c0928d6a81472b8405280a303ce24344234b37864a0dba599c3a508aa0e02578c43b1f812b8602f8765169d2ac600f820f1e35279619e885c937f0cbc438810107520e12459c87102020ebc74740e9803e03a20f3c05f169e1ebc3ea81e687d30cbc78d8d3d003e44fa0f3c06316bd0256010815880c7018c5a18d7716963a3404a8863024a2172050c8ef147902560318b431aee2d2c04a8e8c8067224c2028032813f033c1c7834e812b017c5a78763012a216466440959aee2d2c0318b4307de018c1e28ed480c7017c5a780631dc62d6a031cd771696018c75140858cea3602031c0630782017c5a7808500c6025410489e501b6028204ac0630782018c02f8b4f0146027c3b38280810b017c5a784d11165020620288ac80c72ccc0318c4b1d5e2d6a031cb331aee2d2c04a8ab118962d6c479806316a6079c59d822d072a21f453c8a7f14ee343c6908c77187a02041f491430e561cb445688ab10a2020c31b863906de0dac6278195010a21a45b143e99aee2d2c47981e716760e5443e8a7719ce29fc6908a791a1e08b45788095156221a45b1888d147a3e0c45686370c72020c6278085119a32542208da6810b2bc404a87f30fe230a2041c2bb056e097a040cc4b16b6018c5a98d77169623cc59981e716760e5443e8a77187a29fc63b8a791a1e08b40928083010202144df88ad11562174310862706363f6c1b5843507d22d5c3678e350e522d8c3f28f0111d10fa6092885d07d2017c5a7833f067a0ae44f249bf80be2d3c09280830102021444788911126450c42e8b571fb62cfc26e833f067a2b844f241e790e204940f3885d1aee2d2c47980830102021419b832f167e336c1cd8405137e21f2031cc4b00c6457c5ad41e780be2d3c447889316ae2cfc19b856680c7018c5b188010106018c5b18867024a017c5a7885d03ce271e3a9873c83cf079c12643e9967e3bec202861d1da62cda031cc4b16b62ccc59d83951aee2d2c479887d14f2343c4468a3d115a020404180851aee2d2c3138fdb07fe18845ad8b3316760e54479887d14ee339c4468f8314f2343c02f8b4f0ea6271c5ab806307d23a8a031c05f169e271c3a9888d010a018c466866d10da29d472043e99aee2d2c5ad88f300be2d3c57880a50146025455887e50fde25044208b3701ca0fa41dc871306c5312e02f8ee3169d017e65c805e8143028404f8134965f077c10d4a15926e00a413244df9242137c39348b78202358a1f4cd771696188431a8b4301ca1752030c2a30f49017e45b8b6312062d6c45b8b6300be1d1c7098de480bf2d6c6358b2f142a017c6bb8b4b0bd60fa48a88b4280bf22dc5b180850106020466d8c991aee2d2c5af88f318d62cbc02f83c11666312c574405f81460284030805f22aa126a625cd471a1e350c70488b716c607f457f8c4b21cd285650a8b5aa05b08ec1c04d0b803e03b265fcd431a8e40b250aca1516a622dc5b1875d197d285645b8b6307d235dc5a5812501060204042871f0bd6) (ReplayFast.packedGroup 6 0x17ac5fd524d8bd619fc5fd524b886e10e4614524984561fac394521d922e071c1dc921d09360c4467f92478d161a1c90f521d8772071c48b91dd084a168c79686c100be1a2c343921f0622126490e8842a43f006c90f4f2d922e3cb2922c4510931490e18c875f04fd490686b8a7b0c3947ae8f58360a47f435c30e8a7b0ba948f63fe87ff1dc548ee26385090a9612e291cc06b23ba478a809c207202548de2ac91dca3f70cb44c251f590b60d7a8cec21106c5420607f8ee29fcb1b6c3ac873c9f7304ec7f24d3b89da47ea46dc2fb0499205634e881490ff1d7469d48158d36018a092c6db02491cc619d83391e490dde36d875722e90296398869d0d360ddc46e88d9102a382442d80a4902b1a7434d8815049621fc42d833924421d1243fc24b071242042ed8246902b0cec00c824b22dd0dde398869b0d3a0ddc083833b003211948ce43778e621a6c34e880111c6119440a8377162e0292398c8db0e6221fa46dc01f2436236c23284672411236e90d833b11d21cdc8b747318e6223a48fa8a73244217a2398c46508ce236c40a92090e62022c3728fb906f21d12398c3770e6148d6202808121120f62919c339010d48c608083af06fd43a640490e8a45f0c3413b4fb9803a13bc7dc522189e6011a8fac10923e94206840838922de47d48ff922b008542062339080a43b487491046ed8db61bb2916c10908a60e2290ac4f508a6114490a522b89e61d12914c44907ed489e67788c2a44b32cc911c10723fd473e1788842a1b722e48e790daa44306b42c482ff243f006400e8a36a43b16240d682ff0035486e08385e8a433114c051832f074a11447718384a42f13d490ac01b2411484e40188051dc548464c58942a41f200475d520d8a5e45fa905c32f074e3972904c4f309ea0064023481584921b9c00d881514d946ae19783a720091cc68d580a50e6217a2903c4270391481619783a71d45480e035920189b217328ffc6e70dca010a78dcf1b01d6019410d51fd9a1e38aa8fdc7610cc947e68c485d0a3ef083c1af51f5902a205c77151f3842e44d438d4fb99f7217a28f8c4e90bc147be22f88e8a2e31a148b851ed8782071c0974d559aaa1aa28f5c335066628da8f4c7a90f4607b415240a98fde02a28f3c8f10095479678188e3100e3b8a8f1c0e106b94016121886f070909be43e85eb07162fc41378b8b072a2ed46d9c32f10e226fc080901d1cae36cc051426f871601346e781c701fe26f4070826f061a0c4c771806b09d21a1c2cc85070ab21aea137c04d1b9e03ec0e389bd01c2478c8028bb501de231413b822304de12442099055178d478e108820700d6287c2cf84e5098e141a137c04d1b9e03fc80280a305f613a42cc84690a1a09bc7a851e190fa17ac1c8839d17e22ed45a18b72a3bf20e441582d6a3bb109c212806aa3b7088c11689bf1769476630c8617029e149c03551d7913a226c5e1465d9c0e473c45d88b90cba42ca8eac2090e313bd63f38ef51c69474e32b8f92a3a3081c1ad51cf8fb642ca8e6c5a52397070436051c9853e006a8e3c6bb106e1af28e2c417082a01aa092c7570249108e211842100d5470e45e88b908461f7a8e0c51518a1449e4859126a37f11241c04e0f919e34c4707517987e245e28dec38b06be3f128ddc7fd0ffe00628dcd1b90dd21bac50e51b98f461eac17c87fd216933862fb8b0f19c130b642b8c2ca36f036c2e851b5a36a2e2c3a68bfca36b1d243a78b8c9fd7300c3a78b9280bf017c7f542c780be0b1a89ac05f226944ee02f913aa24f017c893513780be44da442c05f1109004e02f8012a167017c859507780be41da1bbc05f06ed1f7e02f87de8f9b017c3e64fdd80be3f726d5c05f1b55348e02f8d229bb7017c6ed507b80be41ea7cec05f1f393ece02f8fb29f2f017c7cb401b80be006a00cc05f0031007602f801c9f73017c7dc4f2180be3c826bdc05f1af53c7e02f8f1e9e5f017c7974f9380be3e4a724c05f1c91381e02f8e069be3017c6f84d6580be359268ac05f1a2937ce02f8df299df017c6774de180be3782632c05f18c9327e02f8c9e809f017c0274c4d80be3132035c05f00d5317602f8c5ca3670afc88051b18b5216ac62b4c418e9a08b4620887ca35f0d341a8870502d615144a151ad8e9207fc65282bf069946ae02f80630032007400d80470cc946a636387490e01469e02f864d0c9201aa3cec6c90f394696168821ea3470ecc80e506780be00748334ea980be1a5c34c8ea8a33f017c8cf869d0d3600628d0c86911c9467e02f869d0d36006c7dc8a4ea33b238c7138388a0c7017c10a90630e32156c89a519b976608b45f9519990ae45d289cc05f2271465e02f80132175465616a82d306c537b607083b91bd9464e31a8d48a1cb2074872519191de458285ac05f003a42d2723c05f10de0e143a08e470e79463e2c1861f19c6185c0bc8efaa31b178c7cac0b9021539ee0d68f949a9739ec86242b7871a08b43a586c703fa1c1451c8a43194e30f44cf8cf122ba1cac1b5836f1572097c1a683510ae2065415b816b1296352a8c5c85910b61d046fb82fd0499462602f86530cae01aa8c3ce6d22b94616324861ca307460460c889117dd4606446889717d920464348810a2ff1eac3d182f9054945f602f801b00320074507517b8f461ea4375917985ee))) (q (q (ReplayFast.packedGroup 6 0x22c3b690670cfe17ac7fc52b58f520fc430e517b85fe30940444b0b8eca2c2a6e9cdd300312c2e12980c31616457c940917b04a6457c95a92d708d14ad612980c322be45ec61a801d00324a260239288a50330cc30c517b84a6030c58582ff2572309442b808909f24a042e84b63976a0e5c5b94b0b947e4aac3b188dd0c2e2d8c2c48e5f00d245ea46eca3f161618723b1c2ff1f7e45ea061c8dd09ae23743b1825311ba1c4406192b525ce4b7433f8691003a006487ad0f5149d4b7663a92e30c2d4ad604882f705e229ec710861d01120f940a784cf25d115de00c85811c41030e2bb80c2a50302e42f25235982e4b6c43e4013865e0e94009835a818723743b180c299d330445de8c0b1cc22e4a385c31f2469030e97692e70e1611a40488a7b11ba1c4421a80c310b2185c30e92af08d633a2061d2ed0e162374129843501864a04674c66d1eca1d1c3b387530cfe4a4467480091dbe2e62940d2ed25ce1c2c234809114f60bfc46e8711256a4b7427f9280a5bb0d8c957861ca2832f248a08b828e1721c438552ada5221a0490f801d00324ab4746470ba5ce094c96e88dd04a6030e38580c2a5e33bec30d52ed91ba094c385886925d94bbe8ee8360a5db1a4c06152eb979a2e9c18f83d8a5d30b5c03552e7811e29ec955526780122f42061c85d0c32185c06192e291bb094c21a84bb0e8e457c46e924102ae0f9446092e30c2e112c22792870cda19fc348921f003a3a345318a35143e23bc93352e58fce234a971ca7b095e022a970c32f06bd4b7e78c8b98a5bb114496b513da27a2e8a96dcbbf07222eaa933c6c90f62499a96cc3a515e54b5e3488871003a00647ad52c390e2178c2ef8ee3020e13bc023526198221f9c60548dd91ba49040d28c33a55e174246ec8dd147e4b0c6195193843a0b5a619c8dd23261db46198a3f255610d422484bb0e8e49843368691243e00647469067223a23b46608771072a42d2956c8ed149d30ce51f92ab09f230cc944cee319c5464e22588dc99834a1c95692cb11a22a74496887d2511237646e8a3f2556464c6608b0aa32728fc30e4b0b803a006458584da9bb72f746008c0f182a464c5fb48dd91ba376c23888c0a5ab243442152d3a2062302968d2d1113222545e552d197a2227460948dd947e187446e8616a56711dc96852af81764a8a7b2cf65179e227460848dd811a140c17882ff09fe13e421a84bb0e8e210c47588dd0eba1dc43b692b324da35cc22892b1250211f423892d30bca2164957928500124aa45cc52d3817e15e49518134a5a311d436152cf97be4b362f58bf8a5973ccc60c52c597ae4b062f58bf0a55f49b421a84bb0e8e13fc940835b03e24b0495792bea56b0bc417f91dd08e2154c4214b2b84160b5a129cb2b04a6457c9624b2b84a6457c595801a99d34ad44688ce925794b265fd929b8be22df2595cb2b0dd64ae2595c08d1656007c94d924096571d9459552c7853a07ba595cb2b04a628fc30b81ad258b112c00d52c391820f9430e52c1980a304c60b86c9255d4afe5c58bfd17fe2ed48388e6d1cc14a1e935928696571d9459552bd80124a2c5e652bb9d6622645e752b985fe0bdc3d252b5972a305c5d5839b25694ade5e085eb17894ad65ca8c0d182e31045df4b2b8046136c51f92ab00ce2caa959ceb3250f4a1c60c52b1922e210a957c66d0e0a28e467388d1249b49345f04d739ae6305a956ca3918c2339c53f88d110fa305a955c1ad034a186a595c01f16554aa60258bcf17062f1c9418bcaa54f0ce494c80e7254b082c03552a382ea0562950c009179d4a4693a8c172522306294fcc1918223bd4605529b82b205d42e84d89863e3622129c2530122023c94d857f0b023b743398468a53b1b3c394519ba3362e2294dc253011e024461984690d224a5294cd1dd252f0e941ad529590e24a4e27c85dea52323cc5fd5263a4c62f5a2bbc8c108e222e2129c091067a435c1f885770dc21c443b3875303de21741bd82528aef1db42bb528fa4da4a363828de5174a07f45c745778d2215da945cfc510f94a266078c011e4e3052943c88d112a3042940c47708e6210a93ad27d24ea305293ec8ed11e22fe2932c3b9217515de93290d707ca49f40a783f10e8e185c28f857f0a5a160c2bb875d0ee24a0448b86b8a50b305c5ca8c13183230145d592838f6232aa940c06b11820cf41e484bb250135ce6078c01181230548388d731bc94a069368091011e007c21a91430bc2174442b88710216094c072831703de49c4939884303e223ac9408c0f180230243828d7320e14a069368fc510fa29e453b8d4319ce1c1493f8c94a0df41bc607527f97fe1f9c5fe527d8d2e30cc93dc57f1db949a648086b8a4cb1a449349264a4f3305c93bd24f17c149ce9398c18a4eb23bc5fb527397f6305c5ca8c051e822eac4798caaa4e3300c5928b5d18162e4c5de8ba9056f0c7415b526f912a3bd2936ce9117fe1b3c5fe526b911a223c60952698e221b8419e8091125e217430c886d07e207bc3b58252a4cf23446b98700a4cb28fc66052638c6a2fc2930ca3f0c2d497e18e8c40a4bb21b42f2525b8c82496648b8db8a4af053c43186190cfe1a5400c8ff920ce00642f580250ba2038c2f8910ca4ab01ac2938f96a4a7019c0348432a1f7245c87d52518e924574672887ca49f) (ReplayFast.packedGroup 6 0x23768db82a901861d1c81e87e50ffe46ec3fe8e27247a006c90f8e8d143a293c46e92bb11da4a043368a4907160e541bf911ca07b0aa43ae84ff09f246dc98884d3250217447b7852d239240f43d288572553179405c8f5aa07b17447b7852d23924aa414a82c3058a4ab400c921f03ce45f49588a1d149e002494c915114d63ebc81e5331887631028e4c6eb23921e92642cc8519594c9637582990f55054e0a481531e4f3c9c035531189b628fc033861d0f463bec42b85e4990b321486252a980d60a9406e8088a52b21c497a885d020e1bac0214f6f8c2e4aa430e4f27a0ba021a41ccedf1edd09161c1838100860914771466f88762eba154cf2726224c9433784db00d228fc30e80671e6a007c154875d0ee213e4061929504a2069c34881591172208c41c52bda49a305a94ad311252a19be920866f2553069c9575295a6224cca793d2950cfe3c9a8cbc1c72229421e73688d29e4f4a5433691b725a2030c25d87472522140c27c875d0ee249b4843932f2552134c9988d731e4e4af443e80e50716465c57b81310666010a998d2912596188499852a9897619b4997926d25224b4466584db147e4cc4033861d1ae63c9c79a8efb10fa02ec1c58130a10f49b43369335210e4ce494892a9179a0e9400452a9a4da4a449549336a6731a4434a887125ea1d0c77183411eb54cde968838b10fa29dc67388cd074a44f2843d2910976421c96592730d224bd431083a51f6229ec77d861ca66b332c999c4db147e18740338efb25e94cc660b927322a24932997d291265e4b2460b532fa5a235cc7938faf10f94cb677a8c08a6572fdc5bc85ed17b93c9e53c8a771a86339c9958f2711a14bee5e7843b17793c9e993843b1e4d4a568db875d0ee24a5448b930326594a5625d874725223b4c94a92fb0c424b2c6b987470976188496584d309f24a4c2f0885901de4cbc1c58faf232e3f12997c87d14f229fc53b8d4318ee30f48a08ce916064c9a965cc05182630649658c271a914cb627f86b8a6572f3c6058c11177a1f9c2714f279e4e2f1a993d32717694ca6192843b169e138c5818ee71aee34c42048f8500763142793cf2717954c9e5dc8fab1e394c9630b92fb147d35ce5e68bbb087635ca991c1fd17514c463258ccaa61b0c44421415980320562981c64119954bee30b9281011e29ea41cc8390601310e5ed8b0b8bd62fd21f0c3e507c1030e3b680c287cb0cc498840c3a61a2c2c97d912f18861c44061930318ca1084990801d095a12bc34883e4a6430bdc17882d6a6332f6c2f78b76a607310c3888b0b261a4bec89784ad095e030c2ac93210c8e01ac98183e58c3e0fc41f282d710764c62990cc4301861564585930d095e4bec89784d10cd6053c30f844b25ad4bee25884af0f564ae461283f10c3e06b497d531f90da177a621d30d0992310a98ecbb507222e8298dc29b0f55310e6f08c42a62717ac5c44c4396164c3425784ad09fe310c76993130c3d4c668ef82d722f6209498bc58b00394c4e22490fb2625310e585930d095e12b427f93170186156428184b1097606b462192b9184a1ff400e4c43835a1a44621801ca62f1184231801d0d2e201c2c5530d8ee24c32897c1ad225d4c566038b8f24be2ee2986d30d09ae030c986864b0c8246dc94891a70b962c2c2ac843509761d1c27c875d089611342248415062e4c541e49271262e0a6c6e29192a62f49b46b9928525164afc53c928f9a864a3a98ad1a7082a0cc41299265058a0fec30893138af21782988c33d04394c3e34991cf189a3b42129c33104a54c36061930b8eca332a1f6c1a91dc50f861f683e105ad4c265e68e6b174d4c1e1ca8c40a60b2e545d5878116f94c0e34086ad0d5645ec00e53018c8e01aa97fc183030a0d82979c08f25e54b861d392e096171d94585447788ea11dc3605299865e4a6297ec3a925c14bee2c4801c9b8b0a6400d86eb1b894be619792d8a5ef06a40d280870676031274dce71125a21f45e68b9118123a6c5dd4b0b89f22c2c8e7c8690d26177a585cb0b018613e48e781ad0c1e1a443b184691dc64bd643885e4a39f2c2c27c85df0ce6178442b81a91ecb4ae42344cc1a3ba0d72585c76d25ea030c58586410c9646dc948866d234e172c2ac8621086a12ec3a3875d19820e2c26487711eca477457b836306ba082c792517b85fe473a7b2cf6500122f2c5e38bcf0f6245ea97ac0c3161613e432691b725da19cc2f08a7b03524bce0488468a5db178477d861ea36f1a4c27c8edca25f023c0d28a7b0c3d2c2e0618a3f09fe332c0108b0b225e187c0d691b725ad495e18b92d4a36f0bfc17892d4a25f030c2ac85031cbe332c27c8a3f097644bc8db81ad24ae4b5e348801ca4af1db4621c2fb05fe19b421a87470cfe310c3359291030605fc6b98cc107161dc409a84511f5d46de0618a3f19960084585861ea2f749b44558a8f1512235c67392cb0e0249fc467512f80422c2c349861e961705e40d281588aef209416b40c38eca030a129d13906c1030e96b915f16164bb48bd80c304a6134c26485770086022c7ad8b1710b2495c035829b082a44ba8bdd2d722be2c2c061825308b64ae48bd885709f246dc2e88f950bc94bb658580c304a624ac974cc7525cf010c02385e0a5af2c2c0618253147e4aac710861722f64ad42c4801d004a)) (q (ReplayFast.packedGroup 6 0x3cd40b981d7220612ec642c66d0e8e49a483a875d0ee232141d283b9265d49a648b8681092e0c4400e51b9973607f45c246b1a3be0f941fa461583da12bc0eb861d0c2a053c35884c7238946de11f83008d63030c358833107ea131c8db806a8d631dc435847118c6a3a9a358c7110046087426386b0a36f0a4c96b513183fa2e42388c711099e1ac6348806b003a0a4c8ef461583da12bc30e81d7029e030c30a8331098e01ac89c83f505260b0c2bb801c8c2b07b4257861d03ae132c0a784ff098e1dc403591c50046087430a801d05264d2a30ac5890ac515de2bd858910850fae0eb900b266e00721f3d287253d07b63b683e703da0414061857707d610548ec43eb818604140f683e70aee23ac77f86151c4218740eb808907d61ea445c87fb255918562a691c48aef23ac7b088c30aee31d48ec8a4f14d20a6c4769131146d15de7b085771c42075c5278a69011223cc956868314c515de7b088eb0c2a0fdc1fc833f05421e7c0438c6925590f9e3b891b9018604140f685771dfe1d94358874707cd3bfe5a58615136d0f9e1ff83e710ae216c77f8e21149e28cc0228043143a287c1c481fd1e4629aa77fc85b0c2a3bfa1f3d1b70a9a108c1f387fb24d21e921f3d1b70c2a19b41f383fd24d30a6c20b806aa37307b408280c31ec21dc48dc4f61867a3d828dcc105018646e442b885b07ee055c7ad51b98eca13e42bb81ed020a1ac40618747118246e43fd87a30c2a240c63451b98cda46e430a8a3f07ee174442c92a8a37b071488a51b99c42075c3d191b9149e28cc51b8a690fca4db21f3c33f066e0f9c5278a3714d23f143d2888d24d146de30e83eb0f5526de19e89b68aef1dc43b281ed020a476414d80c3082a0fd46c283e50aed44c63fd913083db07b447588b9237a07b48db8ddb8cfe4a425a3c239060107b60f681050bbb106446041ed8ee246dc3b286b1020a46f45a381d70eba4b7419e80c30e8e140c27f85dd07ea3ce455681ed258d17765a3861d07d60ffc9369285250e053c0eb866d067a007c1e484bb082a088403584d301da376c42b81ef044621c42ee932d26d1376e336801f10ba07a499d869100360c4418087e5119a2a6c6878ddb119a2a74496928b14920e2c122533b87fe19b43408f2d090a120495882450fca49c49b488cd26d62a745d08c0117ae24b48f051bd820a4b7419e80c326de0a5c20a83f49f472024481930c8bbb19b4943833d237a4cec2ee86911f461224241813326e64d54524537397c24dc62f78b7ca58f1a44963536f8c2e18642a6814f00d54b763ae81050d62030c3a392dd0cda2d1c71081d7149e28cc0448a23146a4dbc3498a370fce225452488eb11724ab29b7c043008a0e2c1c8837f14d54db6446839b14914da66078bff174a2e3c5dc81fd1e454c8e476866d14914c2e9918b92a1eb292c3c449b785460ff2358c10501860cc487a86b10ab2172c8d39139136e094a358c76d0d614b8e198841324c949a63f28a48a05f136412946b1820a43d406191510ba2039c06f902f09a60cc489c806b07ea0a5c52786b114c540be87a81051afa030c3ae85d101be039c8a883310e8e13fc269877124d244e403583f51d620a6c149829702aa4a1c5278a3525ba289c5118a1d146e19b4956839f205d43d6985876d020a030c9718e2106624da487a861703ae1a4400d829d21e54dae6f28c271c593e8e00d92c71f460bbc42152c7a58e006a9b4c10501864b8c99d52698d0649a2971c3310a9a28fc89c871107ea3ac412981570e7e0a6c14b92e2a6cf092c1c041058eda041295fcbb508764afa9b2cb7f1cfa2e5a920cf6f248229ec04792aea6c7445c1ad52f1a5e2178a9b0d11710b94d7e88b92eea6bb03f4771535b9cc24d6673684e2a6af066433e535598861f9c9a9cbd926a317ac5f951bb80c63b8c1bf517d818e0d8205fc0bf008534be3ff91bb223a006c0f3917d243e3a3485a8a4f072a0c9421d8d2ea69f1acc24b41058eca0412805c52d20154d3614a934b86120b5a00bc043008a005a9a4c2cd08654ca65e2932917654d1e03580e723f14d160c88142a6870f741ec82e3051940f6449903ca5034a0403553418ff6239a99fc493092e0f0462c533d864a2eea641cc8310f94cee33f8616a67302e402153378f460be43d5533587220e745b45333978e138c5da533197922d4c5db5303878204c2940c813052a1e92919c33b24653efe61380809e4f08441ad4e9b975e24462f58bb291bb160c53d41059bc20412154ce9b1539041615480c309761d1c8db88dd0ab2332c2e591a7260613e43b8831725221d7464291dd1222041441184971bae06842f04105990a054c82e8087066a041406249118ab247743ae8ccb234e0c5c3b893030552030c4888823092e124c1dc90f69223156466591a70b964174488852d0c1e3c9c3d2885725253c9e8ee8295058a006490f81e722fa4bbc1b19299149e287418d838b266229aa488cfbf0f5224443b492ee91bb46dc15484bb0e8e23740eb8527147e1dc43ae8f27104a1e7c9888c8525021742988c1c122294a0607380df23ba01ac59580869e4f0aa446e81d70eba149c3b88a3f236e12ec3a381530c3217443428c8501ce037c7934c85990a48f69488008990b2f345e38b8325be2f3c5cc8bc917a20e6c64248dd8ee2237281ec40507b9) (ReplayFast.packedGroup 6 0x6642b78a4b045a08ac01e807f129e278c4fa8445277246bc50453b98ade4ece25384e0a75b2ce45ae832f074a456a8d7c32d07a232e425288d484df37843b28b8b0fce2254522926d0e8e17dc601826f235e0e541cf8bb516e60cbc9328c1b23b747742ad80c2a35f32b453f8c77251a4eb2137cbd7235e0e7c5b9826f23b638d298ac1c719fd09be5268c771e1629fc13751af97ae300c58a8b4d0fce22549368cad149229fc53b8c7719ce2d7c924931520e142fe0fe839b10fa29e46a18705097e29fc63b8d211572351c6558aa9276621348d691af217e0d429d9c39b10fa29fc63b8aa90e4e1ca453b8ce714f22924467856f03322d5c65c909515b929166f08a44a71f20ac941c0c30b99498e1708790948b1d943a39287148a2c945ae8c0b180630445c9926117520e6c43e8a4924a229fc53b822b045a31dc67393b316bd2916943876524da1d1c522926317fe301c5d28b8f271e4a0a9dac9ef09854ebe3208db8a71f07f41cd8cad14fe31dc6908ab914f2343c65587bb0f7a1ebc56f8b55251a1f949b68bf51f16251c4a189b312760c1c13385f100514a36524938f0e4d498e9369263275e0d942d9928724da17dc3f393b5276e350c6878a4b251a1e746b68d491c5a32442a182bb02de2cec4f489ef13f201740389106a76f1f9c5238a9b16be4e3c46653b58fce2d3458a8b8b17420e6c6568a4914fe29dc63b8ce716be49249d9d0710ade06640b389e0948b4a1c9368a4516aa2c745ff8c07174a2e3c5ed839b195607f465687af14fe348463b8ab90bd62fd49b4c5f726da1f949b4536d922e169433f856326021ae29b4ccad14ee339c53f8c7714921c9c64a93158ade06649cd5283971e2e941cd8cad14fe31dc53c8d4317fe49b465587bd180e2b7c58e8b5526d22ee498a840d1cfa110c829c7f120a529169368a4524c72e345d1928317f93b965238a79153638d443e907104460e2c7724a45a75e4a1c9368a449b8f19b4672c5a521f529163f3887119ca291c54d8b5f119a13745224ce590e21f9c1b28d431a1e292c672923d1b8e1e7471687b125be0ffc3c4833708924db26e3c7e715ae2e2c5d08bd717e2498c8f0839b14fe29dc5248c7719ce19dc9248dc720e133963f3867f0bbe4ddc26e8ba117ae2d7c67291e0a75f4a1c9458a791a864ebc5c68ba317fa4ec60fe879ca75f4a2c53f8c7714f23f1493687e7149219b49bb93ad971639f45da53779496343c6a493771921371e4558ad91a921edc5a68dc717414eae08393a989ca011a9d3cbdb0cfe2c2a9d2c3a517264b3c1cf8db316f54e8e90c8382a3e701a48f953a181be17529cfc4fb153d246648c8a08a73b19fc2f040f981f2010a9cdc5eb0cf9314e6a38d0f010232bc3d78c529de329e4687892d080a02043d78ef0a7332e6c1c88baea72f43ec5be537d81ce4df2778c9d3153a0f5c46782831de14e56202831f07ad4e4e1cd839f16cd131611584c49b9b2f345c88c0f18122eec1928e61045a10ec5268f0b06d60dcc1c5839301de37345bc53918c8245429c7c4dd271b19b4339538ba38a48a227fd1c50c3a1e6c297850307f612d421a833d09fd4e2620a82c907e94e1e5258786a4530cdc9145385a34e18629c1c809190f0c4418046978d2e321a9c0c80710854dfe2cb8842896b0cfc25a52b9a57206b499d4da59b4a233a9bed1a70ba94dee27284b8a6f34ce42e953778c42144430b537582ae31d483283f70c3e469c98081850a9e19aa9b6c28307e94dae98086bc8d771ae424486baa6ab0ee491c534b867e293a99dc01920cd4cbe98091d8a1d71ffc87553018c864c027d4cfa904314cb629687fd0f4518562258614a62f0e7c5bd521b881622ba72fc8712436397a976c94b135a0c1a947c0c324bf19042e6495383e60c8411389529e0314a400e4ed380d23c0272fc857095a17a2519ceb107f60bdc1534a238ac601aa358c7b918a113fe5198a6b1446293c50e839524bd12b636f86e1008507b66048b5f181d041600e81550c3d030e0828765147e07b42568e5f0ca2030c27c92ec818704143b28a3f03da156426d84ad1cbe187c0aa8c65084213fc27c80c30ee21ac445d4e3798122e446008e37174d1ac6411928f0d61397e0f681050eca12b47698647147e13e497681ed0ab204143b28e5f147e12b476984ff09f224bc2f0861f21f615e296ec6b7092d4b4e7308bbaa58f2e141168bae820b1324082528f85264c5a082c4ad03da156427c85df10b2469c0618105058e055c9738297238a0fd2938d1c505363d8410e8c85862e471416b4503a38a0fe2256c76d1bc207b42ac92dd0cfe19ac0c2817f03064b1c96984ad004218443368621018612ec3a386930d2a4a44943932d2596140c3ae8771190a18841e482c71d620fdc2f28337021649c409a838b251e303c6048c010fce3a92947d28b149229e4947927ea65b132c96952dd89924b4a96bc8711ded4b1e96984b103da183c99b92c6a5a707b406181050ab24b4c3b284daa5a7156430882c7234e4b4c832833f1eb54b4e19e829707f94b1e348869500394ab6340868500394a7e198885ca4d32ecc31a8baea2070fd417684928c2b0c4424b41ed8eda07b425786150c2d3cd618c83ad092118560f684af0042185479a861d03ae4b4a79ac693018607b430a84af09620fac265861d0042)))) (q (q (q (ReplayFast.packedGroup 6 0x1a9e3e380c3235d0d9e1b38b8526262e1433685a50bde43ec5b243678cda1d1c522836710fa0e541cf865d0bd61a9a1b3ca4513f60d9c1ca839f277e1a9e33686a6a77f19b42f5865d976632a45b84367a59e4e3c53c8d4316b61d1c53f8c77274e1b1c82d8d210cda0d9c5ea86750cee252c49b89ad060e17c40148b6d04ca32a49634367911a1d1c53f8c77274e1b1c82d8a77187a339c33685f70bd6197469883670cfa2ecc56e8189173e4ef63398245874a0cbc43884e909ca48643a18244a77721c433985e309d2139408391c925cd4e3e5a085eb1691291633682590e8e1694522887d073e245c9ab86430d714d5e2d28917251a43ec36087fd0ffe07048864a458eca16944fd86c70cda096453c8a7f1a86348463b8ac5148a46bc9c79357275b1d1c48b91dd251a1f9441287fd0ffe39f47468bbd038238ca9d3c22b0fe645729d2c5470e014e6e2f78b7aa6af16948d79356a71f16949b4839f21f62cb29b4c09b012e1d1c83c826503e208b494c8b38a6af29dc6738747111a1a8433685f70cba233c949c7e5251b169448b91e124bf1f242b151e180d607149b551dba3ba0cbc224914907ea46ee14d806aa35f1f1c29386430abd2c2e6878d430f7646a42a18a3c948b1d1c3638a7f18ee416c53c8d431ada34843368ff1148a2ea45ef8b0b217d29163a38a44a0b700fc01e872a948b223453b8ce70bee1a8432e88cf0fca19b45224add8d8e29e46a184c116b635b453f8c771a1e07f47d38705189e24fc4a184bf13e63b948288add124140462f78b668cbb1b1c53b8ce714fe31dc69688cb03324574393803d0cb93fc659a839b205527ee3b2825917fa2e2c6f089fa9de31914485914a93f71d1c3368bd71dea29dc6738c0313f63bc277ac87d0bde0e545b98ca9176927ee5eb874714fe31dc4fd92c1111a1b1482d85f71dea40447f8505b85b21fcc4678435087a11045e38bb50662104c6189149074a05547c9932d237540462b9856f0e5a08b496b8bb49deb223433681991de93fc63508b15169a19f24fdcbd7258219b42d289fb073e43ec5b949fb8bee1d1c5a68b1517ae1a844fd866d21b62ed45a18ad093f729fc63b89fa9de3300c5eb874717423fc4960874723c221443628a7f18ee2c545a6866d0bee1a8477888cb02ce2f1c8089357088224bc5da4fa7881a3e9a808c56f0e5a24bc1168bb49de30e6c44688cf1de231043f28bc7176a245c19b84491e5e0a6c9b581c524a93fc65eb92c123c229fc63b888d162a2d3433685f70d4227ec77ac8cf16171f94522c9170b4a4db435c87c9260127ee46581990e521c9c115865d8ade19f212cc7650e8e49b4522825917fe19744fd8b0b171e1d1c43e838b072a0e7c5dc8b77065e306c8ed90ba961729e46a18ac518362ddc92f85f117e92b163a384bb1d06030a4fdcb8f180e49b45ed8ac513f62c2a597c2c5165d2b1677a8a7719ce2f6c9438ac518213bd65ed887d274e17bc1ca8ff0958b234421a8a790bd62fd448b8ac507160e7c5bb81c7222a125432191dc958b2d5458e88cd0fe619fc562465d84b2301c3b28bff148a49b477a89fb17ea19742f58bda9deb1d1c8088a7914ee339c9438ef4a02319b45c7901110f93bd6608866d171e1d1c77a90110cda29fc63b8b8f20b62e3c3a390db177221c433992930bc613942e685d3020e010c32492a6a1b729dc61e8a7f18ee08b4395837109ba03bc2f0505b8e8e232c73e928d17713bd63368ef520230e541cf8ff1977232a45bb4ef597b629fc63b8d2d0cda2c745aa8b0b158b245c2d28d0f26d21ebc56286b89dcb003c11384e10e55130626087bb0e010d9e1168371032e4e6a12cc895148a1d943a38259171a2ff41b38ef51dca37846054ef58e8e29e454d887d11a20e2c1ca839f086a2edc5ba832f12f13b9656d8b1916a20d0c6a18d0f0f3a37946a48e2d03f612ec2a1816f1dca2a74496887d0b820e7c5ec8c1b16e93b9649389db112a233446887ed1fde103a1b3cbfd0e8e17dc3518a7906ce302c32e8bd926a227ee322890b21b51976325938f0cb91a8e336887d072a0e7c5db8ca916e90d9e3368adb16322d446a18d0f14961e746f28d491c5a0aec310854302de017449f89ff04de3244054867724b22fca137c56b220d096644a8a450eca1d1c2fb87e704de096455d8b3106ce233454e8e6716be0ec482d8b92876322544668a9b1496343c54e88d71d4a1e746f28e2d1922150c15d816f0ad240448834367a0b619b45988abb0fce2e4c1d8887d26ee291c54d8e3516be41c41b384dd0ce62e021d8ca7914fe29dc6a18d0f18ee339c3ce8de51a9238b45af8d2d20e20aec2a1816f1ed5096693691af1bc20e541c5926d04b20ec459c8ee516b909661cf87e7112a233477a8a9d04b2235c733879d0e0a33a45bd84bb18364e921d8c3950fce225493685f70762291c54d8b5f20e24eb451c8c6118e227ea1d8c3950cda0e7c2fb8d431a1e35b435183b117791a8e6f28b5b1a9238b42a186a30b8205bc31f49fb8ade4eec17188d51fe21294270851b13f627ca9ddc56f007e066403f894f13c627d422293b909c2260c25283d10f214eb6336839f1c6a09643ce83b119d13b96197915b10e23b928adcd431a1e456a8d7cde110fa29dc673907114fe31dc5af8a791a8635b468787e724a208b444a8a49275a) (ReplayFast.packedGroup 6 0x29e453f8a771a8e34846738ff1119a23443f2843515ee0f8496f8b9925420e6c53f8c77274e1b1c82d8a791a8635b46908d0f16162d6c5318f8b021a251c506894287c3289c1f085cc95ef2e7c5e281fd0736471472883e1063631ec2ea40138e8e030c60d801310fa0e2c7d785d310e22bdc19792a7158b39bc7ad40138d8e1d1c53c8a7f1a8631dc6b6905b203a29dc67388d1086a3d4c6c08a791a862c2c5ad801321b6298e56290b2802710d47a98b49178a2d4c7f78bb302be0e94009806b15ee0b141058c4914c528364d9893b00524102351d0b317890fce12c8367144e19b450687470eca09641b38a2707e62e343518a77187a339c53f8d2114f2343c336925b17e619dc33a8c0b111a2b6c58c8b510186319c5e4923d150a306c58d85cd16ea01ac310839f055a22ac3dd8c991fde0b7446781f105d2004c7e08bb698cf030c3368a2713f647143f28823104a1ff43ff8c9503ce10d46eb81550bc60b1c2e64a278f8e149c2d084d30c92157a1f9c25906ce19b41f98a0d8f92469c9c2873f0ba10fce3b2825906ce19b406183f3257622344fd87fd0ffe3a3422681551ea649c49c243f381861d9412c83670cda496c3a383f31712283443e85f116ca289c654928a941b2e4c5c486770cea2cc457c8abb14f229fc53b8d0f161631dc6738d2d185201fc4a789e313ea28345c18a85189e2c6c156806a941b339c36383c913f61f948ae88cf0e4e11149dc836913090fce061876506ce19b43a383f3153a24b443e839f144e4a2c654939287e7030c3b2825906ce19b492d874707e621f41c5839b073e28348218a278716306c57b85d31f5e4a9c33984e5144d283606191c513f61f944118825119e10d424943f381861b1c3b2825906ce19b492d87470bee29e453f8d431a1e31dc6b6905b274e0fcc50688cb0e4e39f426e8c6716b62c2c82986731671414e2b7819900fe278c2228c410cf928363638a7f18ee416c53c8d431ada348468788cf141a00249508ff117322f145ad8f8b0cee414a506c8cf0fca29fc63b93a70d8e416c53c8d431ada29dc61e866d1836418431091a7055a417485a8a0d1692436e2f88b2ca16b306c3368b7b073e436c2e98c6701be4ea2506c8cf0fca34c44e88d0f161622bc85a8b71073e283285ac6771852313c54290b38be22daa506c66d178a10246278c290312064c9dd932887e719b48e289fb0fca233c73e84351ca20cdc1f9913293f747143368a0d07c2476418b829b20ba464a1f0d1c5234e27ec938831707c1418630c892b274217540a992a2a03b41845fc4c678cda29163398bbc941b44e419885cd13f7469c14d8a450f510d9e12c836717b227ec2d086a726a127ee5ec9351141a2f621b3c25913f60d9a211c42318cd3bd60048bc695bb006485a4a458c260fea511d0b3118119760fa826686cf0d9c3b282590cba2f5c60192c1111a2e2c3a38a2314ee19fc77a4a23922e16943538ce71445197612c865d170a4c4c5c285a50d4e28362f7867f26ad1976522938f148a0d9c12c865d17be28341c5839507360e7c5d78b9b16da0cbc438897915ba32a2562c88d14f229dc6a18d0f1616339c5ad8a851b023fbc4684a0d911a2f545658b090d8e1d1c43e8a4914f229dc3f287f11a86343c5858ce7158a2d6c468843518822f0480e806700d21f1c29385a124aa157c5a5885b0dd2188401288af02ae283280ecb0915962f544468a490fe221f453c8d0f1616350c5ad8a7719ce23446208bc1086a1f948e28f531736393c7c587af20a6361422185f105422ebc4598b6c98832a147f7465d948a197444692ce906f3d4c8ed843518822ef232eca45106e0e2c1ca839b073e17ac5cf8bb316e21974438832f12f22b763489218906f2914363836704b21d1c43e8a4914f21f943f88d43158a2b7441b806700d214dc3e385270b4249542af885b0c4218449668a7719ce234421a86c714fe31dc82d8a791a8635b46878b5b115e17ac1ff83f7178a10247f7483794ee339c46884350d8e29e46a18ac50e8e46bc34886951d1a20dc5d492a11c9e471415087af1b0920de34a86911d1a0c4421a91dd1ea64bec1d28871065e091480e8493009e20dc2834add8e8e1d941b38a4510fa29dc67388d1086a1b1c53c8d43158a29243f282592376019c03487c70a4e168492a855f10b61bac37486210c3e086c56e8a6926ea02ec95092d925f52b76363887d14f229fc63b905b14921fc46878add115e17ac1ff8b9f14c602ec1b051bb8e8e0d9c522887d14921fc412c92cd235f29dc67388d1086a1b1c53f8c7720b629e46a18d6d1a1e2c2c5ad8add0bd62e7c7a98bc51fde18f45094a4584b229141cf867f235d288e46687e51446191c8de51af8b4a1a9c9ab4a458cfe2912511cf93144542fe3ff8311089640dc24b4a458eca1d1c43e8a7f1a4209642d286a706ce291485f8bdf111a46ba85fc7470d8e21f453f8c7720b629e46a18d6d0b4a1a9c8dd888d275a4a345d487e5217d46ee3a385a50d4e46be9498a489ea744e41988e5187ee0fd40a791ba948b1694353874726d23fc21b3c25906ce27ee7a98ef10bd639421b3c2590e8e0d9c5c68bd918161a8c4fd935085bb0b7c64a82dd05ce097a4fdc66d14ee339c53c8d0f0b4a1a9c4468917251a1f9441287fd0ffe32540f384350382125c096c12d0d7d)) (q (ReplayFast.packedGroup 6 0xe2c21a82a916a50f6e0af8bcd172219b41ed8c7b24b648f21edc66d179a30543638b5916422b8c3a38bdd09be2fdc33a867708460d9c7f783da89bf19b4946419b802630543b28b9118021d1c0cd801301a61f247c987c709be469c63d84fe89bf1d946048c011722305426f815f111a1ebc3638b5916422b8c3a38bdd0b9e2fdc8b0863508460d9c5478a891526313c7338ce71462281c9d38d811385062e0c586a88b9f19fc99744df829e057c3d786c716b22c8457187470cda4e145ee932f17ee19d433b916108460d9c5478c4f1cce4e9c61440d39bc2034a247cd4707e717141a840d38186004c5c88765180230243a385f7182a034c1d8803707c3303c44687470b9a18846a48a8f1a1e399c9db92d2833717dc1d8866d1812303c3f386c707924ddc5238e6103350ec66048c0f0fce22345ac8ae30762233473681ec806f2f743b28c01182a303c3d88b9118121d1c1f08bcd006e2e9c7df8e4e806f19b45718b2116b23024607803717761f9c1d2832f26ee291c54d8e3520e2088c21a882487c319b45718b2116b230245c88c0f17ba00dc3f386c707924ddc0cdcc0f18122d645908a47153607b492490710ade2b3201bc7b1111a1b1c7308a471a86343c5598de50982352425f863d006d034e0098c15111a1d940618b911802034c5d381fd03360fcc1f08bcd247a101418f864109be173c54e80c713720d4a1f0c7650026034c5c88c01174e066c1f98a270b66305444680c318121b1c5ac8ae30e8e4a3c8e28bf707c22a7454d88d71a1e38dc5ad8f8b196e01744f784c3094626ac18d831d1ca211245dd43f3944e030c336925b00122f3424791c514463d841f9419b8026034c061819b00122f346b683b507e70fcc5278157067e4dd468e83fd0d2a0a8400c49fb8dd60cf47d949c3985216440c686a88337004c0cd44df91a2137c0b38bcc89bf169435391c5119a23443f2843525624a3477f8e5106224ab49a5419b922e169433f936d091e066a1dacb4b1ec2096629391c483371ffc8e5933a81a7004c06180d3144e47741f985cd0ba6469c06f83171656293a069c013182a1d940618c0118121b1c5c8874717ba09645fb89fb179a066c1da83670d8e108c31a8343111a2d645908ae307e61a54348933b0ffe472452780a71a5e2a7454d89c31cce343c542805d124e250c49f89f712c2034c3f88aa909bd034e3638ee51242414425f85ed01a61722697c8d116a610d45dd83a50e850ed65fb83670d8e108c446848f1a5e0ed43f88d81153a399c73e915d1776088c19783a5104b21c41c043b597ee0d9c3638423111a2d6457183b5153a2a6c6878a8500ba24fc4fb8824876b2fdc5a983b5177534be5fb888d16b22b8c21a88d1153a2a6c7338d0f150a017449f89f7104a1fc473e8bbb10e24862412ce6717ee2c845718ee520a226ac1da933c8337004c604876518022e4460a8bdd0d8e09645fb8367018627ec5e68747084618d45ac8b2115c619b433a867707e6123c70583db00ce149c30f8efb1de2178c42b88710f463b5c5dd8d2f0fca2094701819b1c293bc63b181a52675382e33a8b5916422b8c21a88cb188210ec5478bbb1cce0cbc1d2887122ba088c1c043db911a1b1c1ed87f31c164e9a1edcc29129e27d41ed436796b61ef41b343db93461dd4627815f150a10243358a8f1512186473389cf026e3b9414683da93f70cc42098d6d1ea630c41fa852713f6055415086e9265a00726b6ca230a5a1ff45a592b50f523b4c8bc8d1c9447112c226933a891f1ff42cd84e9091d09662d28259122e2f3451186850d024cec3ff930c9447169435391dd122e1d1c8f0928d062e1f943fe87ff267607047198bbb26b239f212cc5a50d4e44e47a982590d0a1a0499d92b905421bac37484b5149d27ee5a58157149d108e3dd84c106cf309c8b04259a2720cc412c8c751256185c527852d0dd60a8c87583fb02aa419a12cd3010536312425a83fb149e184c5a540138eca1d1c12c8367144e004c5c584230f5e1f143e48f931806469c63d8ba1073621f453c8d0f010213fc5e3442380261d9412c8367144e27ec3258ef11446108c77a49fb81861d940098b8b06ce09643a38c03251e22346b68ba100120e6c5e3887d14ee339c1f087650e8e004c5c58d6d17420e6c43e8a7719ce09641b3928f00122f1c60180c3144e19b44fd87e5192a10d493891a723b135b6009876506ce4a3c0618c1b164d2cae14c8b2a87e71ba4297937a802709641b380130c961f14941401384b20d9c51380130f9220ac4168f93234e0fcc63d80091ada13fc5e44d6d98f600248d387af0d8e13fc5cc8cab170513fe0a78417245213fa63dd1a718cf039c2e843f38d8605ec841401387e61d9412c83670e8e030c9478013171a302c4468c6700122e8c5e4839b10fa29dc67383e098cf2fcc0618c1b106f17c45ba401384b20d9c0618a270e8e1b1c009884d257622644468ae716ba2e4c41b8ba926160e6c655887d14f2350c6a390c5235a0d441a6854502d6100241bcc1b262e20da009c7470eca09641b38a2707e6030c94780131712319c0048b83238a0f8454e892d2516112419b8e5087c323343f283e098cf306c506c5f116c9004e3a3876504b20d9c51383f301864a3c0098009141a21f4945839b27262bde5cc8a6390e2368a506c009144e) (ReplayFast.packedGroup 6 0x477a98bca8f1eed4c4e010810a8cdf19bc5e0530da27a2eaa96cd27f18094b4e5ed87e717c14b365de88f317654af65e788f317894ae65f988f318154ad61c68ba6a55b0ee41ae52a388ae116499d529b8fc2083438d5293842e1c6a947c21525c14a360bb806aa517010c2f152858a864e92890c905224145c698091710c2d463e2c3918ea5073b4c30c4c49858a31228e7c4e9239d49e60cf81a90265420684085e2a4e70edc1038362a4e30edc6604c6d8a4e31b292dc313092148fe43491428e17224c3854e0791ee381a91bc80908ae239a917cb1b1af548762a7861ea41b2f049638fc1175d47ee4499394a3df156c2e64e49883639228efd1df00251dbe19284050edd22763b88b9089bf227426f51e188ae43a28efc9031d792b064358ac0a3b30e6c57f51cd8036007450f4ebd8d263af28e4c7b5151946f62ea8af306be082c8d34fd590d647ba71fc159003a38fa232c46511c53af64348fd5261e1a4c0d48ebca377071435f51af87821262230c46113f602228bcc619255e17521f5c6e90a5e0faa8b0c06526f944ce42c835ca16b115c9c1508d88b21a64473506781f6010a830c9010ff61a0c768502d853640b46248a36a0bb1b1c6528ad50e01414e5ba85ef17b1410e8208b6d0bd62dc2820c5f10bde2f527f9cff3173d40de5cc839d16d540b614d84b4a0430bd40f282549fb322647ec4ff99cce38d27dfc0e321053db6108806a9c3f343c45683451ed9376e41b8bf29b9b306c6e684c9222d373660d9151246e49926c3cad117ad2af611c922e84ef29bc13b45cf8722387a0bdc17b02fa0d72154c8591e96445a009cde10ee2004a102c0ad01a9004e0098205182e0aa45e8867f17f648f46e6927885531d940098b95040a301460686c7182e1d1c1549291157a376c5d59273073632ac513887d0f5e471453f80c318ee173c34886951b0d376e5fd92e325352af6102801325790aa633f82059bc21dc40098abd17f60aa41028bd1182e48f46e6cdcd22a24a6a6e6c013247a469c5fd8c170be22df460d80e5077246540614abda4b60aa60098be1182e0aa492743dba0a247ec48d42a980260aa2102c20511d64a449d78013040a4a44154cbe11f7e305a102c0130eca301460686c7157a08141ed82a887cb0e745be43db98ea373449591c5146e1f1c1ed4205957a004c3b28c05181a1b1c7fc8be1234e192410282a98ee24a12102c4150f920a6c15484b5190a376c51b820507ca0fea7fcc0131ff12af60098c1720424b8c5be925b157940860098c1717c217bc5be921d249d3fe660b8ff1a49e3efe2d285ef272d230645e882b1181392614b820b23bd376e3098157264a28da6e6cc75125628dc151833d1ec20fec0d2814f1f2620ba6c3c82f243e28dc15084b4905b0cf41fd40139bc2004a1f0c82d07c23592527c1ad20410bde18e88950d8e07f41c68e611dfe291a0f6c2f707ed004e00992910cfe07b226fc31f130907b60f68ddb00264a443b28c0111d6137a353cc710f0d137e60a8c090e8e1dc49d78b9117ba1a9c60787b109be0ffc20a841326d62e9c0e381fd1c9e2de452180cf0732361a0f6c013252219fc0f6467386221ffc81b41ed80264a440f688eb275d07b600992910cfe376c009929111d61d947248c0103da1d1c3b884df979a2e442d28c15181e1ec460486c121f607040278b7909be4ef46e641ed8b4a1ae460a8c0f0f624c043238771172216946078c090e8e1b0487d81c1149e2e9c7278a39194e07b473084dd0ce62eea527c771009e0cc47df82c927120b4c25a8475149d3efe06185630a0e13a4626933b1f670a4c1fa4e4980264a4433f80132522376c47586a78d4e4a343fe87ff239a4cea6edc01311d6376c7d98e078c96381c8a588b91aca39240bb923e9f67376c00988eb252219fc9d74f6398e228e27aac7dd1171376e6f08dda9de300747fc4ddb9de2376c0094f53a38a112c24b4ef19bc23bc277fcd431a8e3d545044ef5803e03aa778c01311da4a445ef85a521f64e6a632c8951ec5183e632860f0c22108414d931b10b60fea172c43508760b945dd474390e20eb400bce510e86005a772cbc5063e2e7a172ccef075a0b9276bc7050a8a1f02728c3392059360e4388d828b9f14bc2e7814f0c9a187271bd08d1f2538568e28e509c1707dc9a14c41940e31026b6c3151ad935ce18c83b7122e477424946a78b461a9a6b6c3b7084a245c24940138ee2004a697cdc9184e3e7a63dc6370f7628f2566d15d05ce233a01bc7c9006d293e07583629447106c108833106b5281e3de84071eed270e7cf893e905f1bac996882f003524d601186e9241920be3ff91c8904b245c6c645cf8dd214bc25c8e4b1f2d13fe102829905ad13e61e081c70935108e374852f15690f860be86be87b7149c5a543b18a4e060c03542a98dd214bc99690eb0209066e0c1836281a71f9464a403788360c5414d821105ad004e6f0801317221d946008c090e8e17dc60a819b01a60ec4336803707c212ec27c86731ae5034e009819b179a30543b280d3103620bc41587af172230046048b5915c61d1c3e48f930f8e057c1ed84ff17ee002415481b1084631ec5ee4423911a1b1c8b0863508460d9c5448a93189e339c5188a070d5236042c844ffa60246f226fcba7080a24d2154cbcd084e38cc24d84971776))) (q (q (ReplayFast.packedGroup 6 0x8b41324e079c82077412a4dd382860f7263ac6e715e530d616282a69867090c7f2469790d21a5a4e3c6db138d289e64f821300d524ae2498499238a477416a88fd82fa10ca232c86b08c911864f884e086171d84a04415982b21fec47e9423061619348d38f931206381a185c159186a0c2c34987fb02a6374c495801b25110c2e34988fd2846056451387fb011a118432691a71f2631d4211830b105e215c4208edd0bc613dc9bc44618d2618640ac8461011a30ca703c317107d31d67c9928091bb2fc44798c02858f46d443e41598d2623f4a118e07058e135c2699237120631d446e86170c3e19348d383171baa056489791a091bb240c46e8a7b0b36375441e83170fc531d6481844f23410b1e34988fd28465094163890318ea201c2e6864d0c9238fc22c91a098eb240c84691790c9a469c32483171baa38fa299cf2b0c3d0b1ea12869311fa508c29986491d863c040aa846318ea187c16388e51e56209c2824ec39d86055c9f5861e9e031a4ca12923f003a006c9734c7582aa118c16388e88a67185c30c8c7502aa3c049f5801b0a66011ca0285a11c994fae2cd93eaa84b1a4c91b54238eba477a9e3c3b3009a4f1a815cb3520562cc28dbc30f236d508660190c51725507e6018d5f181550764348eaea3ab1dac8ea5123a66a448c5b3541b8252141aa07c25504f144ae10982789e5715fc2598f2a9e6f0f0479b5107841e44aa3c6d40f17911e2e3c5878c99432cec6509106a83330443648c02a82f139c25c541585da1da2a09c38d1775054e49586170c32149c0a48f9302a54d169a283dc841b1b841068716a8230ef4831540f974610146055349892a4d2424c540d98062ea46558b928f1721243c5426b8626124413582d69e4b0cf47924e9d837a3a72a05cc0f18021ec460a54098482199275ec33104a6106c16283fa91fb23f475e540790b612e2a02c019003a0102892c6dd22e93af675e8e84901f203c89253efa7de12cc9f84f1b9e362bcaa01c08d010e0cfc9d354018d663d4a755c88d1d562332161c2c3054d4ffe3d7904aa7fb16142c4873aa74f4e9c1fe53fb85e60bbc39e521d85361f243d24ec382ae3b0c63a47378e6e2102761d21d1d854e7e44a8787273e3c129fcc045008e1d029fbc01d00364a2a9fac091011e3c0430b53f397420c745da50cf89ce433a9f8c7411c4e1cea9f7c5830afe1cea9f6c73d0b0e1d029f5c57f0a094fa62ce86c0a7cf1b3c3c444b583da12d419e8088a7cb16743408845062e11e498086bea7c73de46bd53e1838a1b0a9efc88d11a236847bb53dd90b2215c1508f2ea2c722348b153db85a6087a9ecc2c70c314f5e1848f528f9b1b7414d87cd0f554f564468da4813f0c7404f53d380be0fea9e8c71905a61c529e7c44f11c94afe95f8bc6a79b033c1a952d3a5a62f6256fcadf163a2d5462853cb95ae2c545a68c50a7930e3c740477387861dca9e3c30f047e09fa4f2c6e113c907b60f683fa895b177c07d84e5095a27947ad53c59eb603ec2f253c38f622e929e0c1091dc542f619e90bc9e57187c79586188963142c2588e7e9d470cdc22d8ea2a77f0b441104e779cee233a392c725115d4ef6296861ca7770ca44904c6d98da01aa9dbc5a1108d3cc63eb8f30a75f019410b8c9e9c4344e4035814f146528de7108a36a75b0cc489c913b06ba085c070806a81871c6c0618716a74f419415346998d32204e23188e488c3118419f81570955118640982a108c21ba429787aca74b234446684350fca27ea9cbcf9325613f3e449889918313aa644c83251f9d1a5e48193a50d2e3aa49519396a74b240c47286972545163e36e858ea743245c18887c30ffe20fa9cbc80911c54c0e18982131c814bb627d8982a3cf135403547a78b4a1e9a70fc02d1c3d25063f78940a2ef013498140a590da02921b3c8ef06cd0f8641583e0961723b4585516f8d42479a8a4c76522ed37b64348dec9a5b109c696433b867645ba20ec41d229137ee4858d951e3e35e26b3c90f1ace37ec6774f73912e3dca620c8ef1881250647789409a971d2c6a54167918a059a1f0c05f07c1440e04d92ec9c13112c8814a33866228ca6f6c69b1c1134b60328dec8d6b1d2469646738d6a19ca697c88f1a5d49263a593a6990b01a464252418b9649028c5c6cf2491341644b8d049b670ea46d950cf8046462a83dc917219d00ce18f80328497092c83d446190261182890c68f22414d9e437936692a71b4c4a952578fba495a81ec31f207936264498d88a45b21c4916516d8dc245b28d1c871234545be438916e998721b46615149865e45227cec6eb1f393d564868f54a46f240c91b529b8dc24a6a137c53b04dd1bb643786eca48f1a2492351f7866647da8b9c09122e5441e29d910691f7219c47d52bb918a4aea884c4af2211017e16a805ea1b30c7c31a889321b239aa720c3c11c814e563e59092a70b1fac118929ca70702ac9a1537d9df6178a9bbc34f09be26d29bace7516054db689b821526b14dae1448e1ca26f083c89b53698fce2aac54d8f04a6b30a0413e830f04a94d5e99b87690f554d4642382f3103103ae05d817501d54d2e3a5879c85ef1d2c17b53338aba1554423532f85a622ea05ec2d3232a0d6c05e80eaa65b0bec12a5329a6663012558c3331561473600c91cca64b0774022476d8eda) (ReplayFast.packedGroup 6 0x3b8c0228063004a17ac778939d162e4b9c3ae87650ee2287c7ed866d248e079c26d8a3f15ba225c0338f5b25ea09ec88e88b5072a2922031c01b003a00640238ee324ba011499d801d003600648ef806325ce3d6c434869e80c7006c00e8019008e01040318a1f8b4a141a031cfdb03ce283c00d801d0032011c77184bb2212018c58b92e71eb64bd43b287710cda491c88e8a1f15ba3ebc13d8897045a21f4524926f14f21f9451a8d430f4628763d791a880c7079c50e801b003a006402380411dc6018c2f04a1da2123f6c8a88cdb141e006c00e8019008e3b8c58b92e70bca4bd43369247223a09ec44b85d10722038c52488b58fca1f9c7cb8a3480c71abc45a4045a676006c00e8019008e010477180630a1614342d28ef10bd617c49738a1d004a44340f384d70bca30844348044941f006c00e8019008e01043a38a6903ce29ac507933a94d7006c00e8019008e3b8c43185e494d31d1c00d801d0032011c7718063143b2c5c4368740941f1d248e6850b0a1a135c2d280250bd63bc2307c5a50eba1432246c90d1b6109ee00c801d003623c44768ef114d2221451a827b0fce21b40f3427b91e23bc400d801d003223b45348dfb04f637847ed80250b4e336c8938a0f063e3f0c4428a351ace287c36489ab153a12344388a6a891b006400e801b008e3b8c21d88d30cda178213dc01d003600644768d1514d10116778921f0d3e4cec00e801b0032287c3a4911d11e2011c13d887d072a0e441cb8a1d19b60114886427ba676007400d8019143e1b1c3a4911d097623c402394050cda29e453b8d4319ce1c043828c6516a61ebc51a8a0f04f63a3444688d1086a3d6c73f885909a6385213dc1f10036501400e80630032183c6be8cdb03fa287413d827d0832123446153fb89ba1782945d28b0ba54fde2a985590d7d4fb66b280e7200d4fae5f0863518314f661979062a42721b42ed81ab27e10efe43183be9edb0cbc19980c124423db28b6c04d103e208428787131c8129ce659909b01fe484a19dc853073a0d3a19cc6ed09e6090c3ac886d0db64fb4619833b27f20ce4539916d2781252621487d512914ea62c3850ca6f3145c3f487869a27344c43e535989a2175402f871a94470edc5114a3787d628da992cb4502b22d8298bc891177e05645d8528b8ab2174293cd039262d49c60328666a4d30a1c1eb4f1b95e602e478d525ba4d22ef27d5cfab17793d067a08c18a4872f945f687b117d137a69fd8de8a027223451e88af0a7e058c8d94f6d8356177a7a6cf2700d53c965df8c0d045a38f276ac21700d5381e19f8f24821f0c7451c8a43187a267c6788e3d04c6043c1a84dcf893e1382686cd0d235136de76a8bed17f2188c5ef4c938d0e47c2210c8bb1172108478f4abd910e1b543df49bd8dae282239ccdff129d1cde36d8d5b0dda09ae2298c4c843f139c2658508825701341e093790632490c7208063037a04ac16982c505a249e4135412b809a004c18c83c12486390411e8737037a01ac10f8739264a139c2658509137a1a5c24d81a9030204aa4dec8311d911ce61e080d71e991cde03380690b42087c26a8d7b0e6e1422186c3191c7503de1e0804d1c0e09fa009c0f7078201340988f3701b206f4009830d0e72178427292e6861b004c07b91f08027013400987711f6d004e07b8f37037a01341e0813101b21ce49d4804d078203dc79b81bd0e72373c09880d9061a004c0224739840e2af400d4045809a0f0407b813101b2039458b8045198626fc3b8936d1cfd004e011801d162e2cfc92e85e510d2218c34f801326b248ec7b644b18aba198a189c69b1db90c361e080e104d3070c4de40f78ee203fc07b873904d213a477142698e7209a41868e41040e03ec27285db251503de07b83c1009a0394070812109624ce418984e50a1512c60118207226e36dc00d84e91cfd0c4e99c84c723ba01ac189927081ef0f04026876120264de407b8ee309d61ce4286850b01ca4ce42be84cb0962324a07bc7610782013480980f7035206f404389bd09ce0384286850b0aa6477492d806aa6f30904186827ea683240c6c65271a33a09fc248837904a94676048808d061a09fc05184908e730f0402689bd0a1a142c0e1855306fb47748ce806a84d30f04026913304d209fc24289bc84d30f044de83c110b20d7c1348207226649c402681bd091204c4026837d04821ce403185930a190df61be825505fa155a7a6c0f7037a3d32987c39d064603241a852899a861e740fb8dc91a1e1b246a48e2d250a0d142068a09128637fc31f4ec98db63b22940c57d0b121b028e7c5a717dd44ee198835d2276039c169806aa35f2f0c0408b9c98932f340198ba6926b312449a518f8db63d7a830c435038e46ba299c28b0f1d0566299906102b13f9616782d5092d3cae10b87168d33050c9a14683a1960f7a299c1590d063f9434c8533231e3b42299cfe5284a056434188691f1a14cc79551798c8e4c04897c213193d1a667f281590d324c3c7c6508d8f6e1ee44a14a35803a006400d8a348d330564341846302aa1a649ec86430c313f9648081588d2f06f48d74465901211920accd7102b21a5a349c6db0ea61cea0acd1cf0d2650944348f2b02b250748214ce386ca0292299c1a9034a14cc6714f2b80324fda780c90326813b0e0f2824c9c7f)) (q (ReplayFast.packedGroup 6 0x1b0a72ec42b21c5369632c8f2c991f071c2298ee30cb2323a6cfc3112489335e0e388eb08aa1264188868d90d63744890868c9627071c48683b90852363424d8d2d062e359478f88bc94db19547174a018dc6335a25ac3df096a182a45ec4291c5d12c645e84b111751a36346801893ab39b473e48f9a25a181a40dc6210c0d1f4678f88f88f1b1a343c64795992e15643e8478d8d1e006225aca0113a90cfe25a81ed03d60cfc043476f84861d7c72e90052446391a301c83d107e167488494150f510f0e3fe87ff00310eee2728c20834b247425e8c4e821f1f0c3e38f930f8a1ebc3f287ff0f2a1ff43fc881b103a208440f87930ff600640d2819f14da114c0878c191806302c1dd8ba9177a302c601819f035a10d4226849b25760e2c3018b930ede0f0c60a476f886a300c6058bbd17520e2c3018b9307822dec3b785cf01e21e3451c8ce7119e11dc93e478d8e922c945ae815f2352417425d8b1b17bd1dbe6058c030e9227044e28d4318ee46a4a0f84bb09ba1412301c31d1c9e367c62a43bb8d8e2ef460c83c5179e36345c9874b1cfa31dc24d83bb138a283c60a43c586620fea087c7fb0ff21f143e187930ffe1ff400c87c714da114c0cf81ad103e208440e87e50f5e10d40878c05181a2efc363849b07160f145e883250c0636345ca874b1e11180e5e88bbf181a301421a8bab0ede2e541e1860308ee4a42301ceb3285202021e2c7ff0ffa4e72087c7fb0ff21f147c987c90f861e4c3ff87fd00321f1c53684530f1a22340cf81ad034a208440e87e50f5e10d4226849b0716369441c810f078a2a3c54489b91ce2339c4e788d3192a3a1436389ab0c3e2c4c1e18ba70c062faa589cb1318aa2dfc5c386038c063622742c38b176a300462a83c317150f1644687af078a2e842028081116223bc31090e517e10f161c5888d103e1f943d78e85078a0f0c5d38405010222c493a862123750f163f287af1dc21d2c1e24ee1911a1ebc5bf8405010222c4477862121ca2e221e2c6c7078a4d942028a86878b291c5268d471e163154589410f87162f1c5d68b991d0a2f341e183c51e322e0c5b5874b1c9e08b40874e8591da1d247704da5904220740cf849b0716113444681ad103e1f943d784351b1a0eec7428da511da49d45c88bbb237608b48c4930117ba2fac6008e050b4e2f34853c325214e3f02742c19f035a06943108187255643940738db68f1b067c0d68821103a1f9421a8bfd089a126c5e4838b1d0a1e346c683bb171a30243a788ed1dc33b8464a478d979222343d78ba30f1a020445888ef0c4243945f94e8587162a3c54489b919ce325460483bb07862e8c57f8b8c94db067c0d6881d10361f943d7805f255643942298e8523060ffc21a929123ba4714a1488ad18322fb460a8bf91806302c5de8ba90ce20e445365429951e2a244968ce7119e4ca460b8c0d0e9248d2536c749149120364068a6ca5170eb46924357a2720d5c945490988b62422a13c8ef0ce23a9aa12c3f7271205e403540dd81ba021a9e4d1c507ed44d618e93c883931b6c6f187170ab644d20bdc17b039120b6151882ca83b1fcc21e88cea143189c8508e2aa377245c8dd50358da240d2a0bc45908ae0062a08c4d723a9502627393fd89921412995c6e509e64c7c343932a983b3074043532ba4ba484c98f5203a312480a821c0e70cae17427b6c86d0db6463c76d8f6c817321b427685e5263e06ac05c91ff0eba4882138d043265502e6276886d263e17940d5802101724fc43ae8fe3244239fc332804f04e209b48fa53f18db61d5c91052e785a6086a910d3fd27e13db67b692e69d63488427a8019082611340a88eb0a80f22ac60c5405a80e0d6a9fcc85906b54fbe22683f4a73b113400c533b96fa0e5c5df52e790da0ccc91085e4866b0cd42a892478ab64b9a7a6c75f063209e239dc86f2432482a2a8c3b71f6247747a6433590b6216419983350ebe4fe4264875f10b20cd4199885b27f2154468a875f0632216419a833310b64fe41db91dd09ce505c39d93ef103a491a973c55d0b99491e24d819f125515462a89416a4671fe437187c71082152c3d151cd8ff24566371909aa23b21b439e510da38a113424b4cdf90de090c3af8cde9fc7201440180189f872e5c5bf8fc51eb708b47634ee3921e33bc24a4e8d89d63da266fc6e319bd36c660a8eab182d35f61d489789a4f039c0354cdb92021a24473488b99ce30f45a9888b1605018e026806298fb07741264c4d8b4e3ca2619ce6118fa283a013c1f70016009c1a6816b1fc51bb61de804d0ed60854a08913726da378c42c833509964fe219cc86d18660ce412186ed189a06a41c284f324652c5e07f8cb28d3b1a7434d801895bb00ec01e8e3d160129ae46682eb11a11f2e1e08d2688cf04fc9a143d583fa195480385cd018e12ec1ea408b8dba1f2c45c87150ab236aa044c4670031021e0458089010e0062534c74f276128d63dc840b1eed10061a8834d02d60afc2004a0f872a08b457848cb9b021fc42b7872c916b214c427874d1cfa232c9834889913622223e8c7cb0dba1f42431c1f71bfe282213dc60b0a7e22aa0f3c8f322b1018e2d287710a19011e18c87711e7501163368b52803711541bf4019803a006400d802510c63d6a020c59f1c99009699d8a0f0036007400c80470082) (ReplayFast.packedGroup 6 0x514622c920ea6ff1ebc7a6931ea42b3f8c27981069e9b245c343868b1dd33f8c00c8311107d26f619389bc9d3f081c7a640fb90da49742ef80ff01f64882432cfe310810efe74f8bf087570eac5ff87bd15bd0eae3dc87b1279500d61d583bf1cda219401a940b072a3eac77480dea3e34774236937e9dd30efc1d58e6d006a502c1ca8fab1dd2040490a925c9dd321941df8e6d006a502c1ca8fab065e0eac1c587af01be26fc57681dd1dd226fc06f8aed03ba3f9c080832f23e211b41ad51f18aee47c2750c8dd11e63a7e3d88bf49aa71ec43de8b551cb6301a01ac035075521961df8e6d27860e6ca05891307160e346a98faa87cf2f6c3d88bd6877f0e2c5c983bf17520e341cd8fab2816219474f43bf97260eac1f38fab072a502c48983be87cf0eac1c5832f1d42502c1f3891701be11c485d92ce87cf0eac1f38fe6a89f11442298018a7470cbc9d14fe790e2486406f43e79fce0eac750940b1fd61ebca278db3137e47c494882230cda1624a2283e6a89f04041d54fe7916e0eaa750c9131fcd0eaea278fab07565134736839f1d42502a9e1d3c317410eaea278fab17262dec1cc839f1752502c48983aaa89f513c5c9839316f5513e7368393289b2ddc3d88b72a897245c8ee849509260714a24c31700d5511e3c688e6a88b1d742cd883c9f0f240c400844f1f0d271e43388010ea6412c48189c71dc231f20d1d4450346007aa22c0bf0346056a798c1c11e61510e87d8d819f461e3236ccd810fe21b62a20ce47070150fe3ac91dea87b07dc382543b872250e618e8ee68def071c48b87ca8b8f1bdc2e35437a7b24a3c89b94358dbe021a9b6c76b26d9212e0fb884b1ef54b460e383af09313c669688f18a40f2f3c2dd8159161d358e18c890308aa358ca198d91033a481aa19c455075a124aa18c3190b4a1dc402388470f8a1f543ee8d651be250be8dd81c50b1249165279245092d50b634580ff1515022643580889cb72c2c35a8c508e6f1d6439b8e5aa5a3056496850978646032c1a8484b9096213c4298efe834b425c381870103ee0692a0ec6e50dce4ce2975c19303324baa844c081211247ea934c325124224744a7924b24d14f5e901820d01b5311672881068d5b194c8c486ad0d5e4f5a55ec02b1889000e0018abc946f056451b502d82b240b294ac73125293b8e44a8ee2a80721cc0b342e59d0e0b929bcc899283930ce3a68c32a6cb1b3c9bc524d82a2500a8b8c68522e135f61999364921305649264157866e242206fc32f1af9021e06f80868297052c043415182a2021a083c107010d035e06b808681b7036c04340d981b2021a076c157010d02ee05d8086814f029c0434021804203b20adc02102b5007e00f815a8217007c085542b96da2dbc5338b7aa85317bc5ba542784121dac13c45998b3213a4282542581c6195c6d74c23809a308a0bece070acd05ce0be8173105950561508300a7d71a74409c81300314efe0848e8ea6cb083c0f74edb961e22aa562cedb15893f3e9f58bfa802f21c400b414d829a021a2ddcfcf1d662f3a167c84f109622ac2dd870082ff157424a849302fe0b3c03541e990ae216c1c281e9227d4bf607292fca65f189ca1352e58e9608b44cb89c1148e2a6c12f8ee72492232c88151ff827a3142622c6070c0a05842508c44a11701e403d87f4a0130c740fe908a81f703ec8ff4d6f9ade0d32786c621201128a65f98a2917f537de42d8f0d1bed4b567f18664a577166c28652ab8936124c0cf90f69bef1b94373808689e713cc6fb51e5974a22545d551c39e8a4794608512987f607b415347e1a3863c843f091289da31a24768527d88761d52110c221277e4cba922c2ff0031488e34d88071da1479644d8beca3c319c463251d7847a330a8e0c5172381473e32c8ceea25b006407e84531d1d44860d591e4a08f089c82350e9970e169c5c24f5580d201943318f548cdf19bc5f050e3890a06f41e192d4a13f49b478c8a089913023c0468818811332246458465011141765c1831f16fd03160628086991743a43c68c8aa00b427c5d04f3188b2125a0f5c17922160fdc0f582a682072f4418f8baa8087040c0214f19a3ae2f2c44f8be89e13473c5f04ee388764b92770c2fd05de20fa4fec56b051626a44fe807f0cf609ba72bc1c7122e126a125c86d065e26fc0808e5704953a163b28f30916715741698f931af61f8a346c32f08aa21ac1c0868d0f1a239c90788071c4e093c0e081dd09324a641f488290ca61afa346c689246d0b36232868c814b0c4422b849880370e2c5bf8fc5073a2d941668b89014a23cc478810110e22e4c5ca801b1bd6478440a40a5859a2dfc1ce8b6507223f147428b830012240c22a8465014a22ca742cb7f073a2d947e2838b1b0539b65c787b117153976268871a99af157402f9424859b2dfc1ce8fc50716335c48b8b65038e465c1668c8f9cba3c7a166cb65038e367c64780190b3a465c3108b7f17260b3424a843508aa11245ca8b83257639ac5448ce711a219b487d42cd97262d940e38d9f191e00642ce91970c420ffc02f82cd086a11542368b9525621f948b142cd830a2d940e382cd0931323e5b29197038e114c647849509320614166c2cd08660cdc4bc4cd796fe0e745b281c71f8a0e2c4758cd7172a23b45c98d9f191e00642ce8e5d1e3e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1914827cbfb1ae2413a9faced327e931ce0aa8c72a8df1d7c8ef546d88064d0aa35c5070a1e13b48ef54699dd632cc0d5810aa8c70cbc94b53a9983617342e98b1b009e021c03584e5275151868fb9066a66f112c99b85271c29517e73d81aea8ab1d5c8ef54538d9a0cae19589849c4b249c4a1897112421284712535d90de4d9c9ae8382a89b036c2e9521b80461bac90d54358f6e51529fec871075a2cfc1c19459289e517c2f453c78ffe1e9414a9254a1031eec84084c09b4336848b453c38b3e135428750cf865e433c88b53a98aaa141a9c1ca372636469a9acc0e50cbd4a6e3d788b0a4c7036c2e85243838244321abc3310dd60d5c0438360a4371e943d585830a6144a69408818a233021c1ae4c7590b61b9c372808718e9439e37286e7010d42066138a3ca0af101404f4faba8b2054c00c4f6b8e9247346064c7998f207b430c861d0b02006263cc15518f13a8608083e719522cfc34380189a4739a42a4465f8cbe085c69185d306ba134488b465f86be197c1b14e6d81aa002c9c1465f90b64d6488b442f9e4210bc32f4e698dc250d232fc65f1e421f7c10b8e6906c2216c72e91169cd33c8410b865f0fbe172c38d929b28693936313921a9c2721b465980ff27e24c7a708c6e710b936b6111880c90271e34409460f89da183a38cc7190e3a1b8436f8d7b0fb2105c0a5912881d3459407492a89b0318cc4a1455380d6462435c85530b991f4621587d087db0bfc1f64d538382006267bc6e5020d2d1e82b85d2962f4ea440c4a6f90d21a7491f908092db498c69c458d89ca4ff21f3c8710d16384a1dfc58710310eae3448869120237cc76e42e98e560ba43934369914200d4096cd71281500d61d58b1719ee00d43a492d9236a0c643a3926b11423d0409683bf12da0da47d58b270b1a03dc7208013009a0f042f58091011a29bc9f9827f07ce028c7138b470446469473b843b28c60fe450980bf18c7036c0984a1389ca132463148e5809a23921b4ccf7006a1d2458b91b50e8e04b44398b27009a32a49e38e691f6e0684012403591420eac7a0812d077e0da465685eb006a17c41f38771289a373402693c307223eac472cca91cd24f1c7db81a100310da61d5926b11423d0409683bf12da33dc58b926d1b5a518453c8a7f14ee343c63b8ce720b602144728bff169a1ee46328e3520e22d7c33b82e71ed624a454289f713c24ee41b48a0891cb04b41df88a107563d044b68cf724d602146878b171b5a17c42f5944d07ce37349e18f8b1aa63e047c1946314c63eaa2c6cb2700264c721d5c3ab0afb21a48a188691206505c47243ab825a0efc45081592486189c8e1890312da2c5c3d7866d075616342bd94170d3a0c44404883f0e8e1dc401a945310fa0ffc5408e11092d0eae3d78fa30d3904b63d7812d0b4a36043d78b17122e169488c896d11421ca401a887d14ee339c2be804f025a19b44398f4124d623343f292b1107a158c18891df24863a841f391890d864c440e2801900d61614726412d91420eac0ac91c30afa513448b896d162e1ebc2d291190e5200d443e8a791a1e04b418b946a825b48dc48b8d4d003207040968f308e53245c18c90e68757245c439896d19ee2c5c93687af11423d0493588df1cda00d48da887d14f229fc53b8d0f18ee339c82d86d90b4a51b418b8563108e1f948ef8a49119e1ca473e924328d208ac1d580510c66284c4f0546d8afa513448b946ba70251aaa34c8730f5e066433d88cf24861f948ef883ca8ab1ee463290711ed62d7a1d5cb1724da33dc82d8dad28c20eac6a9918b17fd4e068c48db8a1cf169487348df8b4a237a7c4c6331f1133de58b945491bf0c6448b87af21cd15f648b93150f5e15f49c0878c8afb1ebc58b8917038e15f433688df07ce25b44508f4124d633dc01a8a490fca169436190998ac6462267bd26b11423d043d78b17122e071c2be866d12da0c643e5857709f210d4a2781ad11a23eac00c8a9d22f624b42d18cad23ba0e449e148df838e245c58b87af19ca33dc2bec747236a44643e591450afa0bfc46f881899ef339433681c7122e25b43d788a10cfe470c92185a528863d047508a8914ee299c65683ff071633dc01a4ea18b4e18b44b694611142339c4f388cd11a229ac66886050fca06442b68047075600d484c496d914225b4a0588ed1e823a84a3483110f1a0c5c47585a5262a513435c918928d717bc1f35469914225b4a058ea10f5e23b47a093811a9a006422c8df8a70316947d14f15803235362ce938092db25b46a648c78e960c740fe834d137626d463b8c3d1cfa231c62a4d4d877e22844778f149a3f0c7468f809e962f228458b940b1226228458b8d4d2815519e48094659e061e34470537f8d0e3baa616cc2d21352c5ea32937f077e17c458b944ca6ff1d749bf54518382245c41485a322191a3e3479450a8cb3f8c3d7875d1dd20efc2f8887f2899426602886331a26058c3048607095215b43bb851d163a4262a31cbcb0f622f1aa30c7bb0f6e2ffaa2fc5850afe185aa2ec68728b71a2c00c52158eba21bc2768e4528b6042490a545b89da4bd29c0c9032701516634a86910031515e41f8c9b103151565fe87b1180d514e45080351d4246d468951198e8e44648da4f159e2a3d0280cc31723113ba648b8fe320323ba29bfc4ed26fd) (ReplayFast.packedGroup 6 0x10144498d7102b2218c43c862711621ebc23388f3180223ac36e88770ff63c043d18a5b8b02442438d49a78ece260248acaab181121e65f588f317c5218e23381591ae2351c6878893080a228418f8081115e1ebc3108db716463eec4818863206605641a1839b07220e7400d8bb116de1d9c18c8455228a326c34b88091fb5218e0ac8d711a1e224c20288af1f76119c59188a11b6e18841e48ce110c60e2c1c8839d17662dc422a8c3690c710141e48d0f19c22b4c5888893115e18cc040854703a227446a3831f195e0af44a185fb14121b1426b8c5290172744625877d10f117ee2ff8dff039e40f2233c90302b21bbc6878d7110162fac5f188f301020da43fd8893080a22bc2fd86210f5e274418f885f1022119a405c6ef1a1e224c202886311d6202c479862711620da43fd910510ef35c491192a290bf1ea43d1828310ae3a541eb480b914235c443188eb02b2351c6878d43112610145fb89151162217c0ff8de7072221dc9668dc9194a11547a1880b2571217e68784051126245445886310c662b4c588815903a2292c18f894310be3d0c3648a090bfa37fc144878e90bf2b4c68784051126245445886310c6607444a1895f128e26a449f862d1ae22fdc58888a110c627446a3831f0eea1fec56092cd072232bc1a781f71cda37fc699885e922b35c44318d4717ee47645c488eb0dde1ebc1b487fb11ff1dc48a248799f720f72431c1590dde35c40e88d471a1e224c202831f079202044578f9f19c20da42a38fbb0c662b4c3fd91d912862e244818ad316221ebc6a38ac1228a2ecc3a383911e46443c431485f910e28223dfc2bd2422430a3b9c38f26ea2d4a39bc07902851bd631a88ef1cd5119e88485cc83a307445ac8d471226119c6578f47166207f480b8b4c88cf119c5b086f5169223bc7a3804a8deb244c48a8b3920fa0e3c596446790be23fc3b98b2d07322cc20e8cd47080a0c7c23380c7069e074447588ed11e62d8443c8b4883a3351c202831f08ce031c1a7839d165a0e4459c805500a201bc038805300da07449e5835303ee07c41c591d9166221cc39b8b4115de2abc4e88d0f112602044578e2d0f5e0da437a862114120c643df8b450bfe37fc4d293428f7f0faca3780db047609e2233c7371682343c449840508ce1ebc75c88b088cf0f242028d0f08ce2d1419d8b491a8e0154028806f00e2014c03681d1279647643948b3088cf1cdc5a08d0f112610142fb932511da3ae445741d190e61cdc5a08d471a1e224c202831f079207445a2932511da020445787af0c42119c025943f0ba2031c1a981f101861c7436e924088cf343c449840503a24c9447688af0c4202043d7873716822d14439846707360e745988b2d287e0ae47df93d72105119e39b8b4103a2343c4498405264a23b445786211a8e33620e8cd0f080a0f2419d81d116910cee4798ce083a3074439b8b411a8e101418f9059069e0cec1cd8391165a2cc47508b3883a31cdc5a08d471a1e224c202831f03a2020445888eb11da23cc3108b61169221e481941d18f5e074431086271692119c1cd8391073a2cc459c8b2d0ece0c6448b92d11936513a233c7371682351c7f041d18f5e224c18f8a090dde2bbc038806f00da0154557805100a627446a38d0f080a39ac47588ed11e62d845a48879195e07c40e8904b193240d444487bf14b62684233891a90f30e6c1c8839d16622ce4596831908aa4b4239bcd0f1126101418f8737116239ac6b88b5911da4c942d38a0910f22d344d38765169921e66a38879221d269e6b88b5911260c7c68787371cd623b499285a714121b1420288b10f5e351c38b81f110f2379a39bc7371ae22d6239bc62d168a18d45a48d47080a0c7c2f78b2d0e6e16f45a14737934e0c7c202862d0bde2cb45a28635169218846a3873701962d0e1a7839116862ce239bc893063e2824687932511da02045a2806f00da01444e8873712de26940a181d920791cde449831f14122cc43d78aef155e014c6a384051316430c6f38391167251f449086d70da63dec5aa8b51169a0fac3988736a8fb127436586d10e622d3439b8b50a1871bd486149a79a1e18b499288ed010221cc037806d00a227446a38893080a0c7c1cd8167069e47ec6c480cb0b7a050c5048971134e07622a1c5450a8622c2a3dc28912a551e63198d12a8ef0c4448b81c71cae126402f917aa8e30cbc4df8aed12f14f465df9147865e451a776ceed115545e61c5849aa25f13248b285d28edb084c4c0464b81da0fea106c15922f21db4106864b183108366b88159041a1b8436f8857182e44bc5fd85eb0be22f845be84d7289944be0ac864117c217bc5be90671a8908360ac8d71182e08345d593af28ed08360ac8d71182e228410688eb252251e4980420d86860564a3d93d117c244bc1069266a7a30564a3d924ea2f345e46b88159182e4f445fd86db0ea64ebc8d38b1ea7a31b6c9808647042e51c28bcd1791ae251549e8947ba602245ca3cc3170fb23d629e8c1591bc235c4a2a8c170db62fec9489267163e08368d3864d27a21f6420a8c9f09a2083416280ed1c0e0fea8bcc6db0eb245e4897d1a70c9a44ba8bccd7102b21d6436d8c1717c245e49275477a602469c93b54759ae22e541cd8c16a8e735c460b54719af6030a32fc5cb0cbd192e0ac864b17c2)) (q (ReplayFast.packedGroup 6 0x2de40e383190932028c71d8b788a870c7c6b88467080a351c6f38353018e010c0ec8c0111424a442a18b91073242945bc411b838e046c72b454388ce35c418f8893080a351c6f38353018e010c0ec88a125221a84475802b071607444e88d0f1a860d0c1e4831913862de406780cd17ba2d0c629859d193621143d788fd0ffa38144588707086a303c504854323f636241428c818bfe18fa629c319289e23f43944b439a861d1c3af8c090d8e333a4e1cd7108ce010c18c84051a8e379c450929111d60e2c48ac96f038e395ca27877102350766450929106860e7447692db214a2df208dc59d19362114663805f21c9010e6a3831f080a0d4c0158de703a227446878893010222bc2a3816d02361bbc0ec8043124e44444b88961122a0e74504877d07ae0f740c880ab1686050a48ac1d11a1e224c20288af0102151c6a3831f06a600ac08d86ef02da010c88881d908ce35c44e88c17122a2eec504843b1385245618f8d7103b207446878893080a22bc04085471a8e0d4c015811b0dde05b40219111122a1ebc6298b79019e3fd45ee4c53821a0d942338d71182e343c4498405115e02042a38d47063e0d4c015816d03a2010c62789cb02361bbc88881d91bce0e84615cd0f010235c44e88893063e28240b389c38efa47ea021cd47063e10141a98d0f112622bc2e18042924b0d0c1cd801b0722270a021cd47063e10141a9889313a2343c04082b307ba02ac09b8d77032210d43dc81d9023622bc0b687af018e379c4508343079224941cd8391073a282400d80d50d8a256c4b581430bee338402189c397661bdc99a404380862db46db896f8632180e48b92d080871d9c1e487170e2a08242688731018a03e40218b7116ee0f0c48b8602924b35c45ee8d0f01021ebc08d8d710f72303c39bc6dd1db107666a3831f080a0d4c6878893115e05b43108081018e379c6b881d113a216f40568737056635dc1ee81910bfe050c4b7895f03b11cde05685bd02da18842a380c70056249c4b081d981aa0e742ba411b9a8e0c7c20283531a1e224c457816d0056379c0ec85bd015a1cdc08d80d49247249c4b88621026e17fc0a18beb03120fac86b882f0032041c59f47379a1e224c20288af0102151c23381d113a20c7c4ad896112d6249c7cf82b31aee30141ee843f0bfe050a0eccd47063e10141a98d0f112622bc0b680810a8e00ac6f38d7103a228240ec839d01922c84600888713850766449831f1412343c04083690eea351c2028353115e05b42a3802b1bce119c6b881d113a20d0c39b8c01162a3014888839b263a0acc6bb801b19be0f745fe80ab0da61b44491892512e225844d481d91687299c06a47379a1e224c20288af02da02042a3802b03a2274418f8f9f1ef6249c4a3897112c226a473693430c5a1cda591c6a10c7d2b0636e80c28e6f343c4498fa7080a22bc04089d1063e16f40658a090286064439b41d9887a10fc0ec8dd28e6f47ec6c4873703b117ee6878893080a22bc31980810a8e07444e8831f0bf62b0257dd0cd23f52b063df8a0894b707446878893080a0204457863314b64232557cafb1411296e2a381d113a2224c202831f101617ec504480b91261b5c3dc880a91fb124c929892a8eff48dc4038d5321c9119e3bf880708ce23f41f68cfc91fb37e4233486392020b3242fcb2115c630aa3c2ca4b13a2224c5908ae317d62eec6048c4b027a04fc7dc92690f6e4d923bfc46712023b42358c8e311c2115c3c6469788f21b02233c1591ae227446a38893080a0c7c233886311d61ac45fb8bf111fa1e1434b8bf50dba1fec42f87a505060f5c21a8a5b1e011a5e3c28d47080a0c7c6b886b117ee1a5c5c4839b069e32bc0f98fa110c6119c5f888fd15a62c440ac887903a2280c4e88d0f1126312c55788b10f6e202c7dc8a09207a16bc3bf818f0c1203343368b7114df48dc5374aaf95a62c440e889d1063e18c43198943209617ec5558bf28f0b1ac434b8b891a8e35c45fb839b195e07cc7d0846717e22b4c588815910c621e445081d1140627446878893080a0c7c3d787c31af622c47a1815f0c62312c4a18fb90bf60f6481e8aab141210d495c8785241e19b430646979ae21ac45fb846717e22b4c588815910c621e445088eb03a227446a38d0f1126101418f876706321a5c21a845908aa115c8fd8d89259a3bc409e813f0722158464d8caf0f5e1f0c0e788b11e86312c9344697914235c443184670d622fc46a38bf711fa05644758d0f1126101418f8343155e0d3c06386970f5e22c43108daf1b6d1a5e18c8767228a326c4d388091de22f5434b8c80955f0c643b388eb07160e441ce828109324b345b8812703861ccc64f48fd91d610144508343079207c46f3839b07220e7400d92cd16e20c641098455286623f43e546b19ae20564431887911d6119c6878893080a0d0c4798627180222c43d786b1155e303c36e87fb0f4a2ab43b39144955f343c20288931ae2056443188790c4e22c447988eb0f6e1ee45608d7102b2218c43c88eb0ac221dc21a8aae90ef35c45718b2103a227448fd8d89050e04ec8ff46b19a1e10144498d7102b2218c43c8627116223cc5718b2111d607444e88877181e1edc560856115de10d48fd8d89050e04ec09e86b095df201c34d88e695834a8c557d1a1220a20248cf48779a1e) (ReplayFast.packedGroup 6 0xf240028073000e2c44101833b1c5a1a620ecc043005a343c4768081112610144578547057a07444938971127e01dc4e8831f06861a8448b81c70a861efc3c28a0900361f2c21a91fb1b12073c05a85ff0c7e050c039905080ef35c4687840511420f2403b927503b2012c12b85750ee6338458887388ee72dbc37ac5f117c515d603b8d71114249d40ec804b1a1e224c20288af01021ebc02181f10bee1bd43b989a71ae2228493a85748deb17dc0ec8d0f112610146b888a100ee49d445786f50aea1dce31a85ef16e115d62ba8b6c8deb343c6b888a100ee49d404083690eea17dc0ec8893080a22bc2a38043057a00b40e889d11a8e0c7c2d986f5266a0d3c67d8927128e25844d485751cd91bd66878d71114201dc93a80810f5e224c20288af0c420da41f5804b28de0c6402181f1075a1cc413c823b020e4ff22bacd0f0102224c20288af0a8e010c15e802d03a2351c18f839d1efe17c431f41d99a1e35c4450807724ea02044498405115e151c3108043057a1ebc01681f108ce07444e8831f16f23eec5fb85f710ee1bd47c58bdd128e26a40ec8b910f7e0c64504857517760eb413c823b13023004a0581f71c5a0fac9a180a7124515d6021802d1a1e02044498405115e151c15e81d1124e25c46b889d106860f245a780b50286432c975877283b30d0c12b923c80ef35c403b889d16f215d40ec48fd8f862b022bacd71080a224c687804303e207f46008d47063e1e041cc834f018e34cc7bf81d1123215d45f5863111621ebc3db88fc8aeb2f74320857492332f740fe8c01164200b40f8818f1232420c5f54919a06a312c604906d181d07666b8889d16f20764450834307922e444e18bbb071e24624e1c917075a314a48ccd0f080a224c18f8d71113a351c5bc834f019e2f7448c8f0d1161246646f8b9091fb424c60748c9805a249c4a187bf12e2248450485ad028522760ec86a11a8e343c449840511420f2447688af0a86227467d8784913b245c1a1838b266a314c00d478591260c7c0e88043005a343c20288af0102151c3df8a09057a1a846a3834f0b7a18fc39c90031611150e0218d0f11da020415e8893080a22bc2a3802d03a227446a3831f23b2500c1cd8d89069e33ec8888c2b0b7a320203bc6a1008600b40e88d471a1e224c202831f0e8e150c4768081115e151c15e807723b2500c1cd8cfb195a444449690a880ef23b46b8807715ea2d9439c946f16dd1ce60218d0f01020af44498405115e151c01681d10bf6360203bc0431a1e23b404082bd112610144578547005a07446a3831f073a17bc7bf88fd0c7e250c03b85fa8a8735c444e8d71008607f43b28c0083b31a840218d711a1e224c202856103b21e142a188b10e722fac43bd45528de44c460047399ae22c84021802d03a227444498405063e18cc318873907b240f41578fee8e7318c43198d711642010c0e88893063e17fc09f873917221d9c3af8c01181207fc48c4739964200b40fe818f18021d4c81a8c088a87245c2ce81d90d421e144e18d7116f22c842b0808f1a8e101418f87af1146150c5f58739027621dc3db87bb181e30041e187670ac62e441cc8781069e2f7406391f88e73010c01681d1140627444498405063e0f6481e88c9087e10f40e787390c0d21de02182bd0f5e35c4590802d03a221da4e1cd71164215840478043005a07446878893080a020445787af0a8e0af42a18beb0c6621de7f78877181e44441e181fd10860c645c847858e8e1584021802d1ae207446878893080a23b404088af0a8e0af42a187850b6623f457a8b6f14b618cc888894303fa17ea47ec0431a1e23b404082bd1126101445785470e8e00b46b881d11a8e0c7c1ce8f7f195a18fc53f8da718ee10fc0b38fef087a1efc82d8af90ebe32623c2c0431a1e23b404082bd112610144578547005a07446a388a1063e50ac1ce85ef1efe32b45848bd31fde369a2a1c7af28aa477c54b836883b3167448b8d0f112610140ec88ed010222bc3d78621107a162435c437b817e17a20ecc59d122e010c0f88d711a8e1014450831f06860f245bc837b17ba033c3c09057069e2e445dd838b063207621bdcd7116f216740478917008607c40e889d11a8e343c4498405063e0f241bd8bbb169e10ec1c7813723f6073c15786870a86300457f8b910632294442388450f5e1ff47f188b1181e188430d878486f707c41a1837b172207f460086870a87167448b8ccf19361c7418b84d9231246ec035437b8b3a245c4508319075a0766423827911fa0dec8aa404388ce35c46a3840511420c7c1a183c91bce0d4c1c580c7008623ac94881d90a86270c5bc838f019e0e645dd8bdd17220c643b38c531936331c2ce8ccf8fb235ec8c491ba9387119c6b8831f080a351c6f38353018e010c0ec88a12522270c5c8838d214a2eea5a1c59d262a220c2c48621253620f24e1c8a108ce35c40219291038e150c18f8893080a351c6f38353018e076459088eb071607444e88d0f06321d9c3e5811b086a47ec6c481610156270c00c80a305fe4e84895883f181e1ebc142828911622abc8fc8bdc955f00ac31d85bd155e250a4e1c1c716861f2a2a1c4671ae20c7c2028d471bce0d4c063804303b2228494888eb07160f242a18bbb071a0e3c5c88b790632071c24c92f313862d0e0d491ec9387))) (q (q (ReplayFast.packedGroup 6 0x30345be86c72352261425d85b71fee2f82087cf930f8630146b88c171ed61ebc0218bd10eea17dc08782590f2614b4139921f1212054a139cbe1084e35c460b831104e617ac43e8bfb0716245c6dd427386220b645f0842702be001c4508aeb16c229e453b8d431a1e274461e82cf115622b4a29863b1f9e101c4a38927122e07144d489711c66125c8bc828d177e10d4192868306d909660878d71182e242430b410f98ce3e4a021c0071ae2305c02187af0f86301408783370662381c96d852f03e6188471b41f39ae2305c7b58eec821f010c08786e90dd61e5c3cc80ed27a61872087c10f0542112c3ff8f2e821f010c08787c71c29043e6b88c17089a487c296810f156a1eb41f183f118f2187c0b2d1a71211043e087804380860cf437583b516964cdc226852d243d010e0b28be11ae2305c021924e831f14b40c790eb0031010e1ba82af2602381c076804304b231e2003c8a11d6649ac8c181f3000e0f741578e0704e62d2c021837526010f764508eb324d607cc0038f9286f30a6c1fd4007a306191c0034375882a40b2157c6e90a5e0fac98d930083e707cc8278be084e7149c0c791c500d64cdc6398dc5205907ce450918324d63acc0b28f930c9a001e0a78417000d07661db8d8a82cb059437486eb01da063c0219185234e4714816418f8dd21bac076885b0f42149c8e283fa82cb059499b818f0a4e14b48e28c730031063e5a5938282cb381c19e852f2705050e03580cba31234d2021cb4b146d001e30e8c790a5e381a001c405063e351c6b8846700ee305c0038b9528ea47641a78c05018e000c7eb90c68007351c202831f08ce01dc0039475069e031c6b88c17172a4764602804303e6406c1a188a1247a2ca401681d11406343c44980030196250c6ff8a09028622c4310862d0ba22f820a1c80b2221032e2fb891728ea0d3c06383430c6222c429f854917c23c2498286050cda4c52001cd47080a0c7c2338077000e51d41a780c71ae2305c5ca91d9180a0d0c450923d008607c4687889317de000c0a188b10c76032a0a1c7b711fa304a001c46700ee351c6b88c17000e2e545f78405063e51d41a780c70086406c1a188a1247a2ca40e88d0f1126050c45880030197420c5f04003805a251c52e893f03e641440658a090006063a0a1c043005a351c2338d7100ee305c0038b95203607444938971128e26a449f91d9180a2fbca2a8343114248f43508405063e51d41a781f316522744449863f20a2032c504818f155e1b446099343181a1f0c0a181891dd1001e139816504ae119c6b88077182e010c01681d113a2343c449840511420c7c1e48bfb25220cec04088af057a151c49387bf12e228240ec80070016073c9a2427388ce01dc18c8d71182e0d0c48b827307160e7496d891516f909ce23380771ae2305c02181f11a8e343c6a18893080a0c7c1a780c706321ca43b880470f5e39044588b7d0c42033c5f08549180a175c98884bb1fc646a4606416588ce01dc6b889d11a8e224c20288a1063e05944759291063209cc1a78a2502c22df483083d884e7119c03b8d7102ca0c64450929111d6305c4e8834307160e7496d8b7d12de10d4a278d89023604eca378bee82cb119c03b8d71182e27446a38d0f1126101418f8343115e2a140b28cfb17f60f641ce92db086a25bc5be41d99a1e224c20288af008627448fd8d89039e17fc0034077808607c42338d71114201dc002807911d64a440ec8b91063209cc60087671c8109ce4e88d71038e2e443e584351b1204dc1e083191cae010c0f88d0f11261014450834307921bbc157827302be059409d843311622fac16a940b10ee046c13c883f289e028c1f687f923da06b49968cf31a150abe4e8843523f60a0c6c48d71008607c418c8893063e02d409f8a0917d61b143648e0510ee303c9f287a504f2028c16a917084e7010c4e88d71038e2e443e5843523f60abc0e78d8908ce2c840e88d0f1126101418f83c907ba09cc0c481ad06f20dd445843798f762322139c1c717221f2c17d83c10632028c234811b06f209cc09943dd9ae22e44186c3c1061907662028d0f1ae2010c03b800500f223ac4508467252207f460081c71126169498a87651686445431088b10f5e211c188945a80f335c40028b2100ee010c01681d113a2343c4498405010222bc15e854700f207648fd81cf07ba095c0fe91110efa010c0168d0f0102224c20288af0a8e0af40e8893f08ce35c4450831f0686296c504923d20a22c8a1eecd0f0102224c20288af0a8e010c15e802d03a2250c6b88b21063e1efc2fd800714110766021802d1a1e02044498405115e151c15e81d100ee001403c8927139a25846b8810d1a8e0c7c21d81670f7e0e841a78a090b7a081203ccd7113a2351c449840511420c7c1a183c902be18e40b28cfb17ee0f641c58917038e10d49a4400580ee27446a38d0f1126101418f834311da22bc31080050c723e9c0b28cfb0a860f641c5801b086a0c644928603186e2f52002cd0f11da02044498405115e151c02182bd005a07444e8831f124e250c4a38971131626a40ec804b04ae1efc50480050e72001c00581cf07ae0f7421f8142800f010c6878081057a224c20288af0a8e074401689471352250c4c5892712e2274418f82031c5a4d0c05a814300f2064457d40059126) (ReplayFast.packedGroup 6 0x1c4028805501ba32646b88b590e9a026c04b8265044608b459c886b065e2cca10eca7f1a422d84036806f00a601c4028805501ba32646b88b590e9a026c04b839b06ea07841328b3d1672088c22f833710d60e244819121279d0786036806f00a601c4028805501ba326404d8097071a38fa0e4c1dd137d03760e48b3501ba014c038805500de014403691cd15be095c61d8b5904c24f2c2de8b5d07e2078410e426183922cd461d8b5901ba216442d82570ea609840f0902304321c4c26582cb1c0e1cc459e89c7120e2d8427b84830096245c423426183922cd41f88de316ba135c2a18b408443200435841c981ba095c3ae90ce81bb03745ae805300aa01b4037807100a215d49e58c3b16b21d3c0e481f104ae098459a839b029223ac11043ed8be217bc5a486551681098606e8b5d00a60154036806f00e201442ba93cb18762d643a791cd15be1b240e481f104c223ac21483ed20f2265c6a187030f5e0a544618b491626195405c43ed9bc210a4475838b073e372c59680e501c22c4c258426180a60154036806f00e201449e5874f07da052206ec05300aa01b4037807100a215d49e58c3b16b21d3c0e481f1239a2b7c04d80970b7a1e7459a8a43133e41e41308395073e088c06e8b388bff23ac47888ed16922d7432a87d5244d17ee4378ef68aeb21b412b81c909da1d5c36d8f690e823f8c4028c7d02124bd2241c8eb11da45245ae41c980a601c402a806f00a201b48e68adf03922cd461d8b5909062d742de85751699150e029807100aa01bc028806d239a2b7c2de8543169916f61cd81fd0e9e29a46ac90788aeb30ec5ac87531bc6135c5a085438bd62d242f78b2d09ff50b41af448383922cd461d8b5907e30e6c029807100aa01bc028806d239a2b7c86a93cb03fa1d3c364814920f223ac4cb8d430e061ebc7b3805300e20154037805100da2b7c3648d430e0a12ec6a38b3d1e320c7c77f83511d8a2d020e4c1c916b221843ad8cc8839307241f6c395073e2ce459683e3852a36cc5a4435f9fc6386a0e4c35f09da095c14a8b490392013c05c8eeb1966010434592991f2907261dc81c701ca1d742d2911526560724665894c87bb1a3c3449237242e3b721afc3dd06be0f8a1f2cdfb16910d7e4798b4906be0d8497783b9084a1204796918901710f761ee87470e9e2d347b683b903910f768e683dd07c743e45ae43dd80a601c402a806f00a201b456f888f10fa29e4687836107fe38b445693ff16990a965a482958bd617c45a08dcd165905260a4887c83af0e6c47685388293337483c41038dc61fe43e287a3107a152c677848c81bb26fc59640c38992174a021cc1924c2507a003cd71182e040c00383eb0086215c37580c316fa03742f88bfb0ba24ce46a240dd81862df46b88c170bde2f82061cd71182e010c37581490206001c1f5926317c2419c79f924e80870524081800707d6010c5e88d71182e075c5d5800314f203740618c051ed621f491a838b073a1cc45be900b041b513c4bc40c38412030a06ec04317a2075c5d5800314f2040c6b88c1701ba0a545be839d041a21f214ac0070206402c0218bd103ae2eac0018a7902920fac6b88c17052a30147b592350e62513c8d1429582060374061420d9ed62b0460240dd8206010c9ab8527000e402c5e881d71756000c53c81491ae2305c18c80dd00ca084c16893c7180a00647b5915f1d3a0f9443e40dd8206001c1f5806b01ba17440a940dd9ae2305c06e80d726e5075e0a48103000e0fac0218d71182e0a540eb821126ae149c19e806b029a242430c41d7800e040c14a900b02920edc1f58d7128de0c648e68279041a10949a693f905ae075c12a420d8206052414a800707d6010c106917e852b05241db8103000e0fac6b8820728de0c6413c81e50f560836293833d02a5075e88b83a5243234041b1838103ca4ce20a4cb950206010c5e88d71182e052437187f90f4a075c5d58aad06ea1d1c38b8fa483af052437181030ff21e9454b800703ae0a547d541d782921b8c3fc800724aa319c0a94149972a001c081804317a235c460b8c0d23be1d341ba8bab041a054c0a485271ede075a0a4c3eb00d647748b080e723d6052441784d70435075e1f5911703ae20bc1e1917f0f521b7415282ed165e2bcc41f848323d5052603591dd029206ec0c3420d9ae2305c0218bd1172a30343a683751756040c0038317041a054a1dac6dd1e550dd6001839b15d1083603483eb23ba2cac0f9c0870ba1001e081804317a2001c4508d71182e18841068c051ed6054c32091a70c920ab48e68c0d23be0ed41ba85cb172a48f40f991dd27a10ed60a991a7055a1924320820d180a35c460b80071ed61884081804317a2228460691df06ea2e5491e81f3177e0cbc1d29299237a082c49a808683e735c460b8aeb16522d841928395045a4c1c0f98d1324a23b1c21b84390f7610242b88c5086eb0c5c6b88c171ed60dd48ee83b70422518c27f934d281d0dd60038d71182e2eac2028d1325b60e744728b7c867b445c2a842af9552089c6ae857109c109ce0e086b707864ac212cc3b91cad054e5f08d71182e24247f8410f99ca2df2081c1031ae2305c7c986470c9a49da081c7c3180a1ebc0218bd1000e35c460b8f931ed6043c5d581030006020453c8a8f151221f446b91cd073a)) (q (ReplayFast.packedGroup 6 0x436a3adc09716621d9c3ea911b1d8233bc45d429f812e2cc43b388eb11e223cc5b08b5d053e0c643ea933319de317a39dc59d198e1ae239cc8f31a2a2d7235bc59d00311a963298f2c8067025c598803316a2330c69d86e70dca1a667f190af19650ce60e08cc4806700cc19c8b490b7a2d8447580971662150e3b885a51dfa1e3402387290632201c00c81c11e62017c35f4339812e2cc44798b5d1a2a0c3419c43f1942645d426b86e12899044648094671e06201c409403380662cf404b8b31061a2cb40888b5d0832243468a94312081044604b8b31061a2cb4012811110fa150c2f7874916922d045a683878e520a963ec81d1a31224f2088c097166221cc53c8a771a1e339c2a18b49122e011c39485a507e21f943d78b61111a28f41c388cc8067025c598869916ba1dc40198a790d4a000c48b82a5166900ce04b8b310d322d7418c8771000a2ce4012887310fa150c3a48b49169a011c3948ceb22da1ebc59a8b2d006607441f8811113822c0c5b046a5812e2cc418c8005167201c4037806d00aa01440298a7914ee350c0018ce7166a0edc6758279279607c43a48ca50f5e00d48a287e50ff6138c5b04699921a1a64677842d012e2cc43b883191aca4eda34cc09716622434a18854316911a363b5821506b6216c341cdbd222d180e24785bd91d6025c59888f111da2d245ae85758e5250c43ed8cee8a87025c59885f1061a2cb2247c86916c10fb63b591988777052c03543398d4a2cb214fc8f311e22d745b087d518b500160028b490776123a002c06d00de014c038805100aa0fb404b8b31075a0ce464c854316ba00141dd8574800b0fb414f8b35012e2cc421a844908aa513c59e8b61000a23b454d90710ece0c6448b8c9b0f862d522a1cd6707db0fb41ddc731053e0eec59685ef1682132458d912e87db123c5a483ed0a8515d604b8b3110e20e0c1c08e51021208fc83b92c28a87025c59883ad12de2cb42f78b410ee21694438858d188a0e0a1f6c05300aa01b4037807100a24f2c2478b49053e2cd4012844908aa513c59e8b610a8632643a4859d0aea29e465683ec8aeb167400183ed96ba1a1c48b90fb0d720fb45964543812e2cc41d6876e891f025c59890db08d704048d192f519520f8e2c2944e86eb0e9c3b59436853f025c59883e3165a17c45a483e710e2455400c944f240900960128b35073a2cb41c88b39012e2cc43b8809711ca2cc210ec88d0132027433886271d1622ba012c025054907be48184291a824d020f0c8030e7505264468917063229e453b8d0f19ce233c21a8d912896124c0e083ff07863ddc1b4811f8ece35a2012c0971662009459c8391072e2cd40098b2c804b025c5988025023e3a84596411f812e2cc41ce85ef166a2d0469b833c804b21c44398097166213941f38c210bbe2cb4343839d004a513c9028b3481bb398c398409b991e445204bcd7116b2025c1cf8b2d072a2ce41cd83e31669025e10e806d00de014c038805100aa037464c81ef0fce2d543f2809b012e35c45ac874d03c22d746568a7f1a4209941168b39044623b412b8871023e0e9459a902b06ea1f0c36e8b3d066e11244fd8f2f0f4648b41c48107054214ac00c411f853e2cb4036806f00a601c4028805501ba326404d80971ae22d643a6821d03c22d746568a7f1a4209941168b3904462a044b488ed029207c404c83e5167a0dd459a832f07020e14077811f018e11aa1f2c337237d0a7e036806f00a601c4028805501ba326404d80971ae22d643a6821d03c22d746568a7f1a4209941168b39044623b41d789bf1b062cd41ba8b3c83df01b4037805300e2014402a80dd1932026c04b8d7116b21d3410e81e116ba32b453f8d2104ca08b459c8871111a23b4524866d044631dc0a481f10bbe178c26e84e509d204243938b5f0e62041c01286c516aa0a7c0f741e183c22cd41f2821d00da01bc029807100a2015406e8c991ae22d643a688f11336078459a842900da01bc029807100a2015406e8c990136025c6b88b590e9a09941168b39065e41e40f8835b0752436a241c32f08524a5a0f0c06d00de014c038805100aa037464c8d7116b21d3412b8343090629fc6909079205607840f88b39121a08746b88b5904ae123c5a4916f167a1f849c7448f9ae22d642478b2d043a231406e81010faa16943b28c93203e4e549a8448f8bde353c5a044839ae22d641a1821d00da01bc029807100a2015406e8c990e9a095c43e88f1169237844429127168a2b7c59e831f18662ce42418d672055120e10e806d00de014c038805100aa037464c8d7116b21d3404b8099132e26544ce8889194e25a42d38b5f168213744389007184217940638b2d01de047a10ec21d16ba34545a08483169235c466a4483843a2d745b08d15168223dc036806f00a601c4028805501ba32646b88b590e9a095c04b8dfb0112359c59a8b391f8a4f2c815822d063a07f44cb848f1a9508766b88b59043a23cc5a48b6107e3169467e8689247e32f491b819d00490a56052878d262909861d2868d04c2374210ecd7116b22d84036806f00a601c4028805501ba32643a6821d10fa0e2c1cd8395073e2cd459c8b2d12060a546e88b4904c31e340e38d9e843b2d846b88b59043a2cd41308395073e2ce445b8b2c84c3087459a8a7f1a422d84036806f00a6) (ReplayFast.packedGroup 6 0xf5220ccaf50bde2c242f88b11068600f401f8ec710fa2c5453c8a7f1a9e135c49e8d0f18ee2c942e98b1b0c4239ac82d80e922ca2c14362903e870f2bd401e803f08322bf41ce846b1d8e2c542f885ef16220e1c584446b80f223b44788b250aea2c4220cc41910e217c45889155243110661d3832f10e20e0c9028e510212006408384ef0be2177c3438b1080f301e457e89131642245c58885eb0be22c246e68af487e30edc3468767042a47743eb8f98879b1b7c77b43398bd62c2215fcd2322e901e603c8903165101e64898b21007a00fc03c838b073a0e441cd8af516022be46c18b05121a2c940018a471a722c7448b8b11057e1d1c47242bf92262c8401e803f0bd635745848b15054b1dac8924209984211ac272873080f3244c59088eb007a00fc7638b15122e24345888b25041229e453f8a7700f231dc61e8b051a722b7419b8b1d10e2159a104c03f007a244c59088eb1d8e2c542f8887d0bd62bd43a3874d16120fc457c41ef95ba2bf20c7c98104263c820bac005112223bc3138e2b115e181430382bf0a7e058c88841059a722c72081d17501331b8436f944c812f0c9c9dd4071879a2342037c32f0486482c1d391ab1c8e50741ae406d97822f3c5338bc280ab2c3c44f8bec80a70a8c14d8151028e149403540518f8a3a1c4868cb5174e22ec677890d0f8a3a1c2d08053180201445c887712235014e36e914880a33a1c67785a100a6014460b4053885633bc20c890d0f8a1fec7d18c9723d101460fe80531d0e24347ee8bdd1bc201442d38419179a0c7c1ff8899130a26d41a6941319de16847438419179a0c7c1ff890d1fba2f743e2878106a62de406390e31fd9014e4868e870d8e1b246048c0f0eba040a028ce8717d500ce7358405151e26e49e64005812e2cc40028f4716b10016029805500da01bc038805101324f2c002874916a200cc5a484ed0e8e03ec86d403380a60154036806f00e2014404c93cb000a1d245a88097166200962d28917008e0ce47f14005800a0264019809716620c640128b6102b204145a488f30e722d745a08f5503de17bc3b88b2d229a3902082c02516c200144758033020a0bec22c878d0032201c30188e0820b001447580251f1a2d82012c5bd000b00cc04b8b3104460094029805500da01bc038805110fa29fc63b817515be082471a8b51047a090444a8a7914ee30f40c78ce7000a2ce4082843506d60dc4468831d01de19b459a886d1d6217a2082c03304460094029805500da01bc038805110fa29fc63b817515be082471a8b5110da025c598802510fa05d418c8a7914ee30f40c7810516ba243420c8d41092d041601980971662088c012805300aa01b4037807100a202649e5887d14fe31dc0ba8adf041238d45a8823d0482225453c8a77187a063c6738a4b1a1e352415287e510063f8c4668c91249a19b428885f9020a2d12152c05300aa01b4037807100a202649e58d490c42025c598875f006608f412082a5168a13cca2c92e8854b014c02a806d00de01c402880992796025c59881e7008e2d22104c02510fa29e453b8c3d02ea063c5b0805300aa01b4037807100a202649e58033044600944818f87089e326492887e5091e238a0c7c05300aa01b4037807100a202649e58adf0d92343c0198223000a2ce40128b3d1e320c94578836f14122d8499280ef0b4e2d0467e8d151692079c5ae4175804a014c02a806d00de01c40288099279621f453b8c3d0066088c0028b390412326492887e502ea2cf45788fc116c210d4481910482eb014c02a806d00de01c402880992796009401982230412326492887e5000a408443e8a77187a2ce404b8b31031e10d4996836b1f3a0c7420b8b35078a05d4939418f80a60154036806f00e2014404c93cb004a00cc1118209193249443f2800513f609549ee8eef16c20a7c5ae888d031d0a7e20c848c831f014c02a806d00de01c402880992796009401982230412326492887e5000a27ec12a808d0122408443e8a791a1e0a7c1ff91c51a261f1c31087a9031e44245a285cd14ce2d0214fc05300aa01b4037807100a202649e580250066088c1048c9924a21f9400286c7204221f453c8d0f1a860fe41fa8d8510b60c6c70387af0f8e3e4c3e487ad141212bc39f910b059e17545a04209804a21f453b8c3d10da00cc1118005167200941048b3d15e23f045b084351206345a104c09716621d7c18c92331fd21fe43718033047a090490e91c500d613cc9048e07029611340dd90af28bd02762768e128133025c5988099122e027404c82091682025c5988767122e0c646b4829f16ba17fc44682a50e691dce53c8a771a1e339c7bb8e1719291d6e40f86c28e6b245c04b8b31063200cc1118005167200948a28c9b108e1f947139451167a0c9421d8e76853f1f546778a6c8413026404b8b310ece00cc00285ef165a1e9c2768319008e0bf407b409d8a862d8204ccb49053e025c598876700e201bc03680550132014404e80530412240c4868b6116ba22342f58b41224a135c8ba919906ee24f42e98adf0dc21b7c64c862126721f9c6818d5484132d241048d7b0bd62d0410ec4d7163508265a4809716620c643ad8b5d053e1d9c0198005193645147708e27043a1dcc42b87350e2e082412a421d902a51645278b61168a0ffc10e47739d5e)))) (q (q (q (ReplayFast.packedGroup 6 0x412110c04124c907be0828621232d041601d81050c42454492d4105976600ec5de8111007e0ee406180fb1a260ffc082804115310446446931681f7004c5c087470e9a1d3c07d4105a4ca3a6a061cbbd01864b3201dc429020a49945d785eb00762eca082c041175e37ec488409b8416036201fcdcd007e0e5404d40fb976a01e45db40c3838e23ac4768295177d026e5d7891100af0ee401ec1c7007a4452020d11701ca030a01fc0131b9a2e142f58b89038e445400983b91b9a2e142f58b89007b169487d947728b900ee0e383b9121e026a01cc6e710da13b46da8740806b1f942714025804a00ec02b8b21006a2c441778afd1b9a2bd41cf839715f203ec58040358076009402b8b21007e2c642f88af51b9a044481d8fc4804b015c590803b007e2c640828a77187a009458885f115ea373481d81ee804b09840128af9020a29fc6908057164200f401c8b150e9e099418180350082090c5928057164200fc58c88ed1d122ca201ac243164a015c590803f163200d43ae87f91e7501060828a7f1a42009457c824b15fa29e46878243164a00ec0208af522a24b8c9c886211db501060128af9162a041453f8d21007200f402b8b210e9e098c0f8803b04962bf401f8b19021a013c2768cb31dd6010434591dd25323e540608360820b088457c81051622009601f8025163104161108af900ae041459042218442015c590874f04c22c52110c0571642090c592803f163232b443e8b2910ce0882177c05716420e6c57c805716420e441ce8b011d422bd2110c243164a015c590803f163223ac47688f31652088458842b5a46e0062130c03b007e0ddc58c410582220412125cb1500ae2c843a78d188487345401d4111807e01d458c41058be22bd207dc03f1632022e3b08243196613b407d8cc28077015c5908b090076022a07dce4519ed00ee01f8b19007601d457c403b9612015c590803f163200ec3a78b1501f617ac27f8b1081f7015c5908b09011717bc57a40798db6433c74293af26a900ee02b8b21007e2c6401d8395073e2c0481d8af4807700fc58c886d1612015c590803b10fa17bc2f588eb09da1d7457a8b11038e16944a69315285a4cac88a93f1199500ee584803d007229e453f8d2104c607c401d8b0100f22bf468c808b15ea00fc58c886d1b462c1400190d51649022e02b85ef164101e601d8b01007200f453f8d2104c607c453c8d0f007e2c641d28483164a01e4586824b017101e603c8b2900ae2c84476832f1612388c533403b807200f453f8d2104ca0c0c53b8c3d00f22ca45848057164200fc58c803b20aa38f41b88b0515fa10d420985eb01722c441dc8ae480f300fc58c807907ba2c4203cc05706722c8203ac76100e713b407d4057807e30ec58c403f9ae22c8403c803d007e015c594811115ea034c58e86cf020a0834580807315f20f0418c8075138a31dc397872b0fca1d1c3a49145108a155c58a87d50b36505c4954075960201e401e803b15ba0dbc57e832501162c12039c075007a00e4039803b0e9a416c526899f1e16099413182b5060e26b44ee837106de0c94223420d9ba206fe232869c820b041457c839507362c0445b8afc820b01e40828b010722004c57e4105820204146e84111964201e402b8b29037e08340889223282d04464348111160a1a2491b807901a62c74367803d007600fc5778cdb191600643f28b2503821cbc5238a4d00063c2c57e8d9104c22cdc580420d8be22c42069c8690ff6034a0dfc10d072e0e741cf8b0115fa2be41668d62820b2cfc34e40d39022505c471408b90d2104c19893cf1c121a7202bc0571602034c57a8397020a2c441068b15037e2be43a68765011506fe1cb820d162a00f401d803f037e2c7469c8a4d1e16415471e8b051c862bf20dfc767224a17bc584408b841a2c5403c803d007600fc0df8d390e562c74428808b06de2c947858a831959083601e803f0e9235740dfca4d18ee3c2c53f820c81a7015c58080d3162204141c8839515fa004c57c410591e200f401f8ec7162a06fc57c874d10fa17ac53f8b0918ee1d948928104837f00fc01e88f11d8e2c5402b8b0100761d9c0df8e3d07e22bf20dfc03f007a23c47638b15138a31dc69c8b1d0bd61f0c36e8d6b1611034e02b8b0100f21c7c01e803b007e16940df87470e9a1d2457c8b15009a0bbc1ea8371138a39c463b8a9d1a722c743e1808b107a034c59243d5886a1bda177cb0107160e449b68afc837f01e401e803b037e271453f9055160a08341c58391072a2bf457c84131b85083601d803d195a38f45928dfb15f906fe03c803d007200fc6908c771a7235743968b1d162a1f943e18843107a0c0c3b38af9072a099202bc05710e208340df8b110bd62c2461084d709ca3234a2641bf80ae040403c8c9305de00640df83878d1633fa177c0570202324c03c944f05dd083658a8057070e0e2c61084e509d21cc410642efa4620bbc9684387807e00f43a48d5d18ee29fc02b80791d8e32b44788b25162216940e383af191e220a02bc871007a00fc57a838715f21d341cf83d515fa17c42f78b111612015c58a8ec711da2c9432a93ed1179015e82180571a9e135c49e920323022c942e98621042e23b47348f711dd90f5657a839f0e9a17c42f78b11161210644768b251a9e449c58a8b05063e) (ReplayFast.packedGroup 6 0x78c0ef820f06663afc07d887325220ccc0e5802300e2019c01a8dcd007600fc00983b9021a37bc04d886d003e0fec090829509ba0a72090c87325220434232829509ba17840918e7f20ea1f1c7b2409b821a03fc9f785e109ba13b414a4071806a0ee40388153013604840c381bd0d3e3edc0938129226617920c3c121013600d40a983b9030e04bc2f280e110b24fe403582cb058a082c2488339035a056c0d1869e830f048404d803500e2054c07d8dcd0cc2004c1dc80ff0d3e3edc2bd8589024614141b1826100d602540c39137099602fa130c3b906c60b2c8ca884083470fec9794121813603ec439803500e2054c9488dcd1b6e00fc00983b905520a7498f85e101fe0d741ad935501c2048c0f882c505a6085c16581a30a1646d424883fb097628fc43e84690ec629e493692cb1a861c1495f409b806a01c40a980fb007600fc00983b909ba13b427284e904c20ad40e1806b0242178c899809b27f10486090906704160d8a15ac87325220ee40868339226e0a5415a80ff0032112c1888490856b04bc2f180e1254a4fe2130c3b90d3e176c0de81ad025e1244070944882a70ee4537869d08ae09840e1806b0612054a130c69d08ae0ee44818494812b3a6410d407180e2070c0de806b012a098476e84e9056909860e1806b07721a74184845702a7240c249409581f621cc94881bd006a00ec01f8013077204343ae8765062e025424981530d3e006414e844b04a3137414a415389d20a740a982d30aed025618b87650eba00fc6e6874701f621cc948887d14ee339c53f8c7714f200d48c181bd0076004c1dc810d105611f44118095053a19b434f858102a60b143d4926d04a23d5c8a04251864a2d4c7848a0882a70d8c9fc81210bc9025641187650eba13742748295003239241498251060101c61dc807109ca13a427e8339026604d407f80e1003201ac184820b0922126c415932080e303ec1dc887300e223ac9488edd014a1a72038c747006a03ec6e6803b007e004c1dc887d14fe29dc63b8ce7187a01c41548edd263e17842ef80ef06ba0d6c9aa885701c20b1416982cb0346124424d83fb086a208c1b687a5064a4502038c3b90cda00e434e845720e900e68c19075086a234493b403590e6508c07d887302b24a4401a82ed23ba09842418dcd007600fc1dc803906720f5400c80710b76025418d88590552179433680ef0622124421a836d1ce22a744688152812b0ee401a82ed23ba03ec439815925220984241803906720f5400c80711b9a00fc009846b0cda0bbc1888491086a0bfc04a91e300d502560ac85bb10e64a440328ed30846025430e8a7b096e47cc8da887d14f229dc6878ce711a21062235c48323ba0ee41ae9355255e4a0a1eacdcd0d220aa49fa9354807303ec4398159252200d417691dd04c2120c6e6803b007e004c1dc810d0046072c19991370072136c28283d508ca166c235448381fe1a542f0446b803220bc1888831093511962dd8873252246d443e8a77187a339c53f8c7714f2343c8a0824b08333d047e7940687ab31cc038859b003109860ac803b007e004c1dc810d10e6137427684e523be445c19c9137052a31cc13042958b760a52176c03501f621cc0ac929105d90ce606c9067025d0bb603483b910e6508c2d082ed08260cc4639807104c25164282855926dd0bb6009887328460bbc0ac85bb05d90bbe53984ed14ea4974373906685db1684439942302b200ec01f801307720434176812f05de141426e84e528c20a52177c0671df615342ac861c85db1684439942302b20434176829509ba14142a685591edd0bb603480671af63a1426a82430e390a560028025236a21f453c8a7f14ee31dc6738c3d1d6a0a5419284e316a610ec1258ee70ae6002c4b2429597922f1c7ad8b828497001401289d1064a138c5a9843b160643bc773857312ca01fc05880af135228245a783df056242aa01ac0fb10e60564948803b007e004c1dc81c3037a508c14a824b09ba13b427284e9222e006418882ed0252036489b91b510fa29fc53b8c7719ce3ad417785a128d6156c4178841006a4502177d1dd00d6082c1ad42ed89ca445c1dc8cc1037a13a400c831109ca445c276887328460a540e18dcd007e004c1dc85a105da0bbc33685e3024e51ac2a6855925e10bbe0ac85bb06ba056424488470aae35ec3f291b51492054a176c4e900320c44272911710ae44cc2ec8e8515e612247e893330c31092ea118295037a0ee4125831105da16842868505024e04a42ad85e5108e122489942ed838637341dc91dd0cd601ac17683632266082c2f281271df6419c7d6850a85db04a4090850b0bca215c9d78a3f1edd0a7615485e102420d7214ac1bd04c20a54125d4590032166c12542958662104c1dc844b03da3d5c14982a1053a38841ae80ed0b4204a472c923a84c30cc420984e509d2006422581ed1eae0a74076424ba63e17848ef81270a1903ee6f084291b9a004c07d424383c6036436f821a83df03641ae4111961e22ba082cb9311e62e2207dc90d129234b425840c387ae0f7c0b190ca80e3112c7ab82ed092100ee082803b0cfe090a01dcbb104860014082803b177a04441dc80c301f600fc0f78d1307fe08845d785a710fa29dc6738a791406343c56183430cda1a243028607177e01c4809424399ca)) (q (ReplayFast.packedGroup 6 0x24424fec87109da1d74722932b020e17924f7cb6f17860e5c21d83251b7e024a341c2150d06418a4f0c83123e9277648083111042511a358c8590d61273618b910c91270c746c7464b8b4a3e8c3c693810d820c5c0e08f1484331b8442d8aad0432192c44942138eca135c2d281d10a1e084c027462b8a2a18ac30249c78782355a4e1c3a50b461674a27944a934f169488a899da4ae3c7a27cc31909f1266e53b8c3d19ce29e45788225049520ce24888330929265648b876706324f8c8a2498b971a31945c7497b83061b0a010c02120cd25be3388ce713ce234453580850c0e06443304969860a1aa24b2cce713ce2b22196c899065a0f4415a88d30cf609424a7c295134905460a883f6860b1594182494b895e1c124a3c585070a06b405149459af624924a1d28f227d0bd617a8ec29283077412743338666370249fc9a304a124d62778f3c8263036c833813084d3038c13449299dd621b427686952441249e428832106461c1400893b4924b135c04c8ed892470e6c0fe8a190a7124863b885a10a1d09a61e082688aab1f946af44eb84aa40843ff87a4876713ac95d427f89a601aa13ec04d076609fc00c823f04fa01ac269850f0aaa17322c9c0fd184509fe02683b30b2601ac1f784c904fa08ec07c8c6284fb09f4165827e8b27134c2c9850e923b30b45f34911a3062444a32491ba56216742d192430031246603483170536486c8c948ef91de31ea335c74b1dfe19aa48ad187119d227637086db1139244e5568fa892232284434918292130cc48794431830610c41ae490783de263c11948fd87263152472ccef1c5d238e84d8eeb19661d74401921291c30a1c142867c91bb27bc59d48c98b0a463245bc1ad1f69227e3988107227d1f7e4fc8110831f1dac49e821d0fbe063a44ec6df01f207a2182c1e30609224e0349270910f0ccc7084877840e4b82439cd6511863c8418b92aa905f1364417473d90de1cf2435ced52531219e0738e69252601aa430c7651301217e0d580c090631b7c37080d8905f1f5c38e41f983f2102c791482b840e0762411c16f05dd205642c885b09ce3da2409cc0f174a0e445dc4811a36a3bb2405c36911551f8660b8c0524a230323dfcc151c5a30020bec9e502fa4932325c6df0dc2192a3d5c0ed0c391e9e03889848f331ee43db81108f2f31ac33e46298c1a1824235862902451e4e7e28b91256a2eea3c2c20f1ea11e067ba8bd88b7b28845478a9d0c0e18145a985bc8ec70984088473f83c6044204bd08722b900960128096800b001442f4739800a444239ac0051f991cb601280051c491a3600294348127009400280928cfb001401291c0834b001401281a48cd700949724661804a00144f0463f800a009472d4603804a001455e45ff804a00144fe4027800a009a2ecc025000a43722dec005202515ce00280252511100600284008aaf0014846454b800a41221edc02507b514fe0028025188114d600291008a17001470f4501804a440a27fc005004a19f227ec005004a383a25bc005004a492a258c025000a3ee2257c025110d02a6012800501510ade0028025056d123e00291b2891300148d84483804a00147b9447d804a00147e3446b804a37fa232c025000a1402213c025000a2b5220cc00516ad0f560129094867300948284313804a00146fa4309804a00146a84301800a00947f742ef800a18fa176c02512f50b16012800512c900460128010856b009448e429d804a001480a4295804a2482130c025123509460128005185107be0128005129d078e00280251295061e01280051251054e0128005128901fe012800500fd04a60028926824f00144a3405d800a0172091c005128504860028c4e8223001449f4105800a32e207dc005004a2502069c025000a3832052c00518ad026e20993ee80e34cf45e6406da662303201fc7710a0900ee60b8bcd181230045dd86c71d5100e637286e7215d00d61dc803d1b9a00ec01f8013077221cc07d80350cc200e41ff91dd0826109c03684d500aa026c03888eb2522034c43485a10eca35ec74285050abe3d3c6f9409b807247741dc8013007e00ec6e680fb006a104c213806d09aa19843a385a11af6163c74285050abe1b7c274853480ab0154903406d87fe01b2038cdb71a264b3a036c06d0eba0bba036cdb7236a01c443e8a791a1e04440368bed17be302c6018325013501c6475887325224ae406991c3257a0c9446e8e91020a08b443491b50b4236dc03885e50bc6137434e8d5d1f46291c3d78d431a1e427c45887010b6e2f7a038d2bd064a23ac43992912572034c082822d10d246d42d0810d01de03fc1b789c1138a427c63b812109ba177c189869d00e23e8c093855b0a0d026e2d3889f1f9501c64398019014a026c2ef929104a100e61dc803900e213949b140a580321a7c04dc903014901c61dc803927f20d8c03885e502464d8c26385070a96501201cc07100d2004c1dc80390436026c36f8e848137445c0f7403983e201c46e680fb006a00fc00983b90666083c0ef81dd03c6026c0948f5f0072176442e4039a36a19b46db887302a64a448c1887d14ee339c0c381a300721684a0d41a38b4214120c3c87d14f2350c25d855b0a9a1eac93692cb0e0a4b645244153a16a1a72094c333255904864278e2921d1026e19983b906ba) (ReplayFast.packedGroup 6 0x26740f088c284d3245c67786590b461f6c45f8842824b245c0928cef0cb2168c3ed86bf090a210a092c917024a083c6b288351ef1083e2d1891720f6239441d92dc824b245c4ce88c323763592029c2a10536014c00c852122e60eea049c7890f161b5429e856b0fbe146a02dc0b704d210d405b8b9d0d4235c45f5805b17de083c5f6918311da04942ce944f032e2ec45e18edf0006270454d943b21de024a092c9171ae22fac02d8bef041e2fb44769183024a10d405b8b9d0d424ac442287af0e8e32b453c8a771a1e339c61e91af192a11245d8831d1dce3e14049420f824a243c2d292b1133a07869f08d64832f112c9ce405b824a10d422a844f08b2115c3c68bc30032016c482859d1a9a21144ce83e11181016e5d88d7117d602dc5ce8bed08ce270402d85ce824b169409282f128b9049623c847b0d8102de48b8d7117d615dc05b88ed17de049440488070f1a00640e086c10b4620a48ee8f30824b245c6b88beb0aee02dc4768bef032e116422b81250f1a1a5c6b88beb0aee02dc4768bef08ae1e3422c8125122e1ac416688a1256229b435c847717a6195c02f88b306b5065e6b88beb0aee02dc0a2c8ed0197336c5f740b7922e07246b88beb016e2fbc1668bb101962e1c0a28be70e9a08b443e8a7f14ee31dc61e81970d12239c78087e5253a2fa20cbc435089e3f045e14145922e02dc5f788010d1e04940a283110f1a1a5ca234145816e2fbc34781251002245c3ae8844824b245c2ce85a30032477491b845706224d3a065c917016e150c5f740b7922e15dc48881c91ae22fac05b8bb1138604946568a7914ee343c67380cb063205149588845157a1d7c0a5882517ce10d40e290711f262fa2065c0b701962ec2092c9c3074a245c6b88beb0e8e065c5c3874d0e9e2f9c5f286db10de3a146f4812508a6512a0cbcd7117d60c641b881e117ce0fc453940b78aee07246b88beb06ca02dc54e892d195a29b45e980e5170e410c3948d7b066a05265f2874917cd03966b88beb0e9a1d3c5f3837717c902de1b289170aee24446b88beb016e1f9446688cf09c619b421a8bc30826052c5c380e50e9a05245f388211bb23f8a0a5c319076e124a0a4c74708260cc448b8577114235c45f58b870e9a1d3c5f38be5006a16947f186db1ad6013c0e08e850e2e087c35f8669041e052c1fb40e5816e35c45f58577039232b40a280e5170d05161db814881cb35c45f58577039232b453f8c77122202dc3f288cd0cda245c2d291cb07863f8c0a240b7832e162c2d28d7117d615dc0e4891d195a29dc48886a114f2343c55e825901ca0cc41e48b6f14fe31dc48b884525621ebc7768f77016e2f9472187530f862e1c0a2cbe71cc22fa205bc16f1a860d0c5678ac303e20aec29a840f250a276442788510d9a1b2c4b58261028a03c48be80b6958732943ae8be6957b0ffc8ee88ad0b461ebc95849ef8f7604822c5c319170e0c4418b8d7117d615dc0e4891d195a29fc63b89170b4a517461686c117ce07140e08e6100d600645f4852109d2162a48ec3651ae22fac1b88319170e1d343a78be717ca00d47b641978aee24446b88beb0886325446887e50cda065c1b88319170e1d3448e43718e8e3cea0cbcd7117d615dc488844311a2065c64a87e5031207246568a77187a2c0c1b88bc304462af44f7801908960a846434abd9ae22fac48888d10cda32543f28be920e224724f7cd7117d615dc488844311a219b42ce90fb16de02440cb81c916062f0c2098371192a1f9448b89ef17ce08b45c38319104a246c55ac1c51f2527be37180f306e221b46d646f581d648a22bbcdfb17d903965e18c3d19ce35c45f589ef064a43ba065c0cb17a635c45f585eb156a2f8a065c3a501962dbc9ac80e486ff2f8c6b885f117d5032e6b88beb01961bd2135c3a5065e513c248817b033a02349d1837f10de2502065c3a5065e3ec406590bb228e0d6c0278d37254e21ac035808725ce0b2c26489c32562287c135944a8197109406591dc839309a40e48abd17a60e2c6b88beb04422dbc1cb839f17622e1c237c32f0aa2194c4e189171e5a1ae42bb846f158221c47284ac19a3607ca1acc3590ba115de19785510632124ca2791ef0aed08860e386a523ba088255ec1c904d22ad66b88beb0bde29d45b741498fca05220e4c2691ae22fac5f18ab5170e0e7c1ca8bb1157a4134072cb6f01ca4bf40e492f8957b35c45f58ab5170e0e7c5b78be304d20e2c2f5935917a52ad61348d7117c62fac0098aaf8be22dba54bcc591e69164e36386d90c7d09a66b88beb173a0e6c1c8839d170e2dbc54b8bb104d2164c557427d84d2164c13e4aaf8ee209f22c9c1bd0b250d2e381834b11592a5e6b88beb073a2dbc1c88bb107362e1c5e98101167e2a5c54cd45d19512a5e6b88a8397d617ac5f149e18632395a376c76b042a27849ec86ec94f72fbc480c901144929d66d98034922324445874a738e922f92537d42d1fc529b66b88beb0bde00d45b74a5d97ca056460241259fc60492341c3b70d05296e370941094a30c643fc92330aa2205419e419f8632124c6c69145033e3f8a527d11715890ba63638d5d05d2241a13dc63104f528fe82c872494030cbc5004a378dc64a7a512c86924463c0c9f5427b91222884547827a943332ec23549119142460c7a289010ff6))) (q (q (ReplayFast.packedGroup 6 0x2e7402d8be31ae22fac45081c910f202645e18055063e000c20285eb14f22f4c21583710e92188451f8be4813335c402d887911422fac1bf8b9d17c62b3c2468bd308ae2fbc8c1809906e229e453f8a771a1e31dc6738f8b010a12b45f28f9f0c7e3e0c29e454385ce1982256c48d17a6026449e43719ae2016c43c8beb08561d2449e8be48133115c5f7848d17a635c402d887917c62fac31080990cda150c2f8842b06e22dbc3a488570bc612b45f2454388ae2fbc02d8be30c42026433a86771142460c2468bd31ae221e45f5837f173a2b3c53c8a7f14ee343c63b8ce71f1622ac45787af081618fc5f28543176211ec0f187990e6e2fa22a1cd7117d6016c5f1845717de188404c867710f222848c1837f173a29e46878f8b14fe31dc33a8acf14ee339c457840b0c7e2f941ff866d0792112419b8ca910e2159c5f48269170e3cd4945819d21ed026622b848d17a60dfc5ce80990a7b2ec402d8be31ae22fac2f88a6316dd0266450918317de35c402d887903922f8c5f5831d0a7a110c7c180e5153a1d24738892d17ca36fc1b884d701322dba29ecd7100b621e45f18beb0be22dbc29e842b06e21d245f284d7013114f66b8805b10f22fac5f18acf14f229fc53b8d0f18ee339c7c588ab115e02143d7840b124a18fc5f2448d9ae2016c541447b8882307a233c41306620d841ae83b704350dee37586e90f4216042bf837b0789116605484e288af21a4481857d0d3a202488f437f86fe0d9402d8be31ae22fac01a8aae885735c45f581c910f90dfe5d8842b06fe2dbc65485851fcd05ee19783a510e2037c6808491021205ea215cbb1184210aa22ac429091910ae02d8be31ae22abc5f5437f80b60dfa207c3a5065e0e021f0cb071faa0eee150869c86e307246b88beb195a1d1c3a4917517c90bc687784fc849f06ac659420f81d217420f9c76b0ed9078673181f2824b35c45f5874f0e922e1c69d8be681cb35c45f58bed230234a465640b7875e0cdc9ae405b80b6245c05b881f02922fb409286210d72016c33680e517de20243c640e580b602dc0a48bed024a188448881c9122e1f946b88beb11da1d6c0728a488293207c41089170fb63594677865b285d051617f81ad0b120062092c05b016e208448b8d7117d604944768bef1012201c3c680190efe017c79841259222072402d80b7103e20843d789171ae22fac77680e50d864a04360805f2489039605b805b1ae22fac0e281c11af63f8c0a440b7922e016c6b88beb0e522e1c05b874d17ce3f8c0e08cff1ae22fac3948b87016e1d345f387471e9902de0728621024a2fb439485a5122e35c45f580b7173a078453c8d0f00062f0c10781450c9646245f78317082a23b451e88470eca24641b4420f824a2fb44888d7117d602dc5ce8729170e0e6c2d2805b0fca3394a21866d17de23b452441e1824a2fb46b88beb016e2e743948b870736169448b8cad17de192ca218bd30bde2dba072c12517da35c45f580b7173a1ca45c3839b0b4a245c4418b6f01ca07846568bef0bde192c5e941e1824a2fb405b8b9d14f2000c0f08bc2828b05145b741e181ca04945f689111ae22fac05b8b9d0e522e1c1cd85a5122e016c3f28a7b26461ae20a2cd71028a2faa072c5a5122e220c5b78729170e35c45f580e5028904966b88beb0b4a245c092888316de34540a2c5ef17a504966b88beb122e016c32a8f1f17a610ac18b85ef16de071c6728125092d047e18c811e824b0bfca2e40a5960636fc07880a481970c74877405b816e2e746b88beb00b604945f68145019626545c381e117d21f0c36e824f17ce1d341078a7900062f0c7b08d850f462ab402983f71c0e309438d41e180b605140658995170e04945f68d7117d607841278be70e9a0bc410743038b4a1d9441e42f183c2093c5f3805b028a032c4ca8b87024a2fb44888917016e2e746b88beb14f229fc53b800318ee339c5e1826917de239ca238fa30d661852134c74d23161b3c47686d91cc241c463281990cc1093e06589170ea6169441e41e180b605140658995170e35c45f581e10e9a386c5f34093919e0b8c04941e19ae22fac0928bed00b6245c0a280cb1af6071424b89dd17de23b441a87af122207240f08eec81972f941348145024a2fb448881c9122e016c6b88beb016e2e743508acf0b4a011c5c381fd019629e453f8a771a86343c6a380031a42339c61e93b117862fa47b082cd17de23b416e8cb71f3e0bc412784970606097c1b887af197e1c0c82f88ab10a2171c411437184463d8441e8d850eba2f9c1168bb1066e48a402987a310ae1ba405f8388849f35c45f5812517da23b402385a51222072448b805b016e2e7456781c7038a07045b78f93003241fc4218563288a1584090848b00d6093c128852128763e5c5d8885710b60e02178c9170622185455a92b0859b245c47390bf288d032e0928bed00b602dc5ce8d7117d6075c06542699ae22fac3a78268841f07246b88beb195a032a0a2c5a507fe245c10787af00be05145f293e11af505160a28269808e2e1a0a2c12517da24440e4805b1ae22fac05b8b9d0e9e07f481c8a8f028a22b2107c3ff024a2fb448881c9122e016c6b88beb107a210c3a384850622511c5f788ed1a26078631086c2824b016c092891704d2078410786b3106a125a0f0c269122e) (ReplayFast.packedGroup 6 0x44b20f5c18503d522667e18422817b0b5405e488da81a117a441c68924cd21e63c58eb490d31d9c513462b8b4e18aa42fc871113d21261d494708ec3243c647412b8ec204aa2ecc02f0bb121160348ebc90774b3c22f4829a8ba4b0a410c4512051093e88b824e816f513c05b481f8dd224d21d9c75d0765205e372922a841b240c106409b8662026a409c3a52745203e36d8c7482ff017c0bf4575921e15d2406c8031d192026371880c9003226c9b247fb8ed64c0a1bec3b706f9087e3ab821e8fc31b848ea47cf8dc6203a2f3c9fd0bcd1bb680e845e877b0ef437643b58f9e0ed23efc6e11af91f6e37391d689e721b4279408991ee02223dfcd6511651eae95b842a8f4f40dc21547a19fe6108a3cfd399089d1e4e96d94728f1b3fac22f478b9f4a51ca3bfcb270775006e00d859e8edb3f8c3b6461b8c3600c230fc61f00611dbe4928b9a8edb1d7c6ad885b0edd1d8e49284d7245d1d6e36f86e1020d1cde44c88d087030e041d283ad001101de5a9807715351c5e6b8906e8e1f35c440946d59ae21e4a365cd710fc11ace6b887be8d6335c43d340719ae201c2002cd71000900ee6b8803a8d3b35c4869469b9ae236c234bcd7118911a3e6b892a28d1335c4948464b9ae248f2308cd712611182e6b8927482cf35c40b345bb9ae225d22cfcd711721158e6b88bf68a7b35c457144ab9ae2303a1e3cd71078d118e6b88bba88bf35c460a444f9ae22f72211cd71174d0fae6b88b7887c335c460443bb9ae230021d8cd431a190e5625d91a8867f2cfc2288d01001102ce302860b032602ca175cba90c4e2e7a166c22f1eba3b1c2b887f681c7038c7de427190fa05963a48dda8283050430441598e9640220a8d26d058e29e45258789171e2ffc6558ba4828b167c284401d9ae209c2003c007238605649434007800e460c3fd801c817712ec8b340559c0e054200ec007230601540b28145003a1ba41dd87a4803b00740b2800700aa460c70384ab0d3900766b88165000e00c44488145003a305402a918300a61ba405d869b0d3a1a2415087a90ac64b3a029c7a500a61e8a0b2c007230601540b28857089e23a20b2c00723063aec00381450f4601543d282a12306118c93d8018828b1f0c0038055230605144758a24828b1f1c003803111221ebc02a9183109205141b2833708be3f540b2845b1bd905966b88c15281a44e41f04145a2b235c4003803111222ef46018c1523021dd44268c0b02ca051412b8395045a0b1c763925114ee15c417587f7187a29941b7819500fd0516003803111223e4c02a8145230505966b880070062224460a8c0b177a3e4c02a9183109a4c1c0a2cb931206113c20b8319059a4cfc634401d800e01548c1844f13f5001e0ac85bb000e007470380ed05461bac0a287ad1e5e14b40cb414582b216ec0038155078500760ac85bb000e05540a7852f003a185c1e186e9084631b200ec1590b76001c0a786111f260faa003c1590b76001c2978cf50d2e1874446947302ca33d4297801c800f05642dd8e07000e0cfc1fb83fb105a0a6c63c853d035a06a430f83b10189001e6b88159028a22342dd8415000e192c9809290828b05140ac85bb082a47142938c9d0d1e1eaa0a2c1590b76381c0a2852d0f3e065c1fe41458c3e05642dd8e07028a0ff415094588d2f05642dd852f19ea1874347801d803a108a347cd71182a4c048d392ce803b1624374829b26360b541fc8f1705fe0072325d3bd0c3a065c293852f1c0e385222dc2a108b646da314c101167d18960ac80308bcb445c15484e510be17922e3c6290c4a18222c5c78911c21e1a0efc1df186915fe49f828a8afb4ce42a4457785ea236c1fc456b8aba153c3d445638a6244242a785d48a7b347400c44f5866e39bc85e8106895b44e489d448d9f2201aa06ac0d506a510ae6b88bcc870b146428a8762862b0c5416b437f865e0e14756913e86e3048487f40618dd60182162c23303a6003c70e424b9a620c94125800b05890a36734870f205d093e37086db10ae20c407c83a91285030e14680c2839300444be41ab8dbe397204cc323052900c604c8be700623baa092c05b0cea0942072c6772116233203ac1fd05b900c601881ab013232cc5f3405b94f229dc6878ce701f62332018c66d1ae2016c127809917ce2f8c5f5812517de460c34f856106e22f94018874f170e01d4557403181322f9c6b8805b049e2fb443c81c917d60dfc5ce8be3159e10ac0728a4914f229dc1758d431a1e000c6738f9f11de3e2c5e18127024229941288f83176200c45c393b10fe90dc602d81250d3e162404c8be709ea21b4349412581322f9c34e88171c3602645f3869d102e35c402d824f17da21e41bf8b9d17d62f941b88003080a29e4499842b170e0904092437181322f9c7c38bc2849f0dc404c8be7091a14f4127809917ce1234256886d00b61a7c27a85890d2514f604c8be7091a12b46b88beb06fe2e7402d8be5121a14f45f486c90ac61a7c7f1856b170e32ac3d794448ad70c643af8cc68ac724342468d7117d6016c5f181ad0342158c3e58aae8ac702645f3848d095a35c45f5837f173a016c5c3800919562f0c3d78f668a7b02648e68be6895b23ec34e448d813240321b8c05b17c635c45f588f108ae2fba04ccd7117d6016c5f1904d013234545f6409986fe)) (q (ReplayFast.packedGroup 6 0xeec3d783cd118a22ec475837500110ace36788950a7a169c3388623135621547fe8797144210fc21e82bd05663344302813f0a32145c082895700090f3646280970776192c1bac3a525ae1b841e6400b80f2025c1dd84ab0f5e3454005842b06ee1c5c76c83e10c16117c1ba83f10846000c54d907109c610d4231875b0e650dd63058895118a167c325837508c610ec1168e770726193a1bac85b06ea24fa0e5c43b1e21002e04b83bb06ee34543058097077601e42b184ab0e2e072c22f87af0016249426b87651db221842a4804f07de216c3708e6905c7065c489400b87c21b3c1e485b3112a14f43d783f10ece108c2688e070016090c05380ed0afa2a7454d82e3135515f644a88cd20e219b421a861907ee19248e242e38d9e1edc3dc88951a1e292c4478799025226842d884a9094e25b2121c6e11e1d002e21187b70f7216cc29e87af148e343c555888f04861e64005800f12fd090e44a8c77153e233433b808520e2291c52586cf0792090c10c84a90f21090e36783c9112a14f45238c771a1e292c54f88cd20e20214336867704321e4470e851113fe185c02e8945111e108a10cc2e30afd072e1f0860b08be22541dd85630f5e189c8f08a9b1a1e2b64555903507fe16bc0e584d71db2218412182190b99072e1f091e11536343c54e8e670d9e0eec29e87af07e21d9c211888f0f32155c1308a0b039613442be825707761d441f68cd289a31b7c26887148ca3112479a464f924a0faa146c767042a365c146871c885f1944327424389ae17348838b1b085e4ea403485f680f3025c1dd87af0cbe090c2158071063e108c1278d97075e037c4df876500f244dc576424391f2118c18e8423012e0eec32f8f51042e0ee4209831b06ba390c1218e85275923e6531865f8636025c1dd87af0cbe118c038831d0846104c00e89350c4210bc4a2897511f20f124bac7af012e0eec32f807108c60c74211801d126a10bc4a2831b25fe06ac2fb87af012e0eec32f8463063a108c00e89350ab2441c60e48f9826e23e24a2c6490c9a01ac10b8c85052e094c0d58086926b025c49a83ba92531d1c3a9892891f30c6c2b18457231e51cc344871710990cce77a83328cbf025c1dd87af11f224d400e8375874a0dd432f8943a20e0f3672a8871079a217a49fc3a51f6248044354935927a007247cc09707760074211831f0856112418d87af1db22184370875b0e66244a426c853109a19c447c88cc858711241fa83e51c12124c79c82c28c9f193c03543c5878a07b40ef49299cc20f8204bc6ef025a025c3d7842b121a3d9a155c5630ce2169c69f88eb1ecd025e3778457025a1ebc04b856328e619c44884097855623dc04b46958d2a1a4400c491da07623ea488c90d117722ec45c864f19dd23de2d982e59182007204bc7af09561bbc0968457055623dca3983e10e2e0b944748096920b0a24482409788c622543648ee3153a26e421d8ffd15461ed43d9853d08460bdc2cf8911067204442018fc9013e1bec1f5809704460c32488c6c9051207dc482c22f12ad0b96377812d0a7a12ac2b186c90f6a115ca3982ab0f5e23dc38b879707c2225447484231222215426f89831ffa33c451c8c77086a2414172859f0e9607f4862915d1f92088c2ec9231212e24661cc83ea92230d9429e85630d921ed43cb88950f661ebc48283d50672272c08889110b3e0b944698a9d13723f5c2f683a0922307f47e489bb18c216dc86249058d920a240fb89050b3e1d2c1138aa912ae2932482c289121a225417288d31536274448242e5921a0b9432788b8920b3b341eb48fb8bda0faa3cbc8950b4e188c4d58ffd144210f421f87970c0923de18f842311d3243465a42ab8dde0aac09648e780e2403a472c46b02451f6687388e28557345422741bf91ee06fc6f5421385f20aaa0e8c1d1284a25120e8c21303a21f6443043299406226c4de888906520e14059476f973e108c3d085eb0edd238689186f70da9236e1a1839d0f4e000c5bd48c7863e4dda460c75d00e5068e26381a2912321bc37382492881205e12092d4901351748a1801885f726fc17d80de855f1d2c157438d871a231a000c321000102ce42980b2833f1d7c0cf43578dd20d5a3abc689254101e63ab807883d701940f540bd80ca02f2029c06100a518ae44d862a849f1b7c12747cd90da205a34fc86d1011199e03287cc8bef17dc33346698bee1a7a331c5f70cd118762fb8662803f17dc00f415b8bee056a298c5f70a6105762fb815c8063187401846178c2e00c230cc619006103b60768030829b053401845298a5200c2324c6490061193632680308ca3194401846138c2600c20a7c14f006105560aa80308a47148c018464f8c9e00c234ac69500611a1634280308d031a04018467f8cfe00c2323c6470061191632280308c87190c01846418c8200c2296c52d00611a4634880308a3f147c018452f8a5e00c2293c5270061223e45080071f151dce4508007115d1cb6015872c8ae7223c2b9458b9136162a157c00f055d009e47687728003000401340b3909a02ca065c3910195067e1db819e8e33163c38c41a58e1206922f2c891214114fe477853e808301042f248bf8ee22942237c3b708dd0ef6494902480670c7c019411b922e046a03cc3bd00f111c623891f091672244726489f875e) (ReplayFast.packedGroup 6 0x26ec4da84fb19ce30f4469836b06da19b407781cb130a1b3c1f087531dd205540e081d3889a06ba0e5c84f0b5616a430b85110f220b840e9894e834f051409d800b0f5e04b432285dc82ef0b6414541458276051422f91270015051e30a8018828b0acc22785a702760f24231800b095614f43d783690f7218b40bb94730396167c48b81450f3225ac0ef8147038a070477483e1045a0ca45238d3909ba16944238505062e479a0a3c4ab08c60acc09d83c9089e169c1b487b90c5a05dca3981cb0b3e051429e879912d6077c00587af05a2051c1f58ee911423d34226808d122e43ec2d186bd03d6198a0a3c9170b4a211c18b8ee9021a013c10f8e07034e11348e2806b028e0fda168c4ab08c60f242d3862d28e6167c0ef891706a6471430a91290605077e29e875312520f841948a46828b05dc00581cb06d21ebc0af81df05a201ac0a2876506a7168c48b8847107a0c4464480190b12161c9fb8504828b168c48b81c1038e013c3b284d50606211c0a283110b0e0062168c917062e0b062d28ece83bf057c005891706d204ec3d787531dd207040ef89cd00d5077e00583690f5e04ec0d3c7531dd211340e0808d122e412c76481df099e4fdc70381a707f902a6005891706d212ac29e87af0fca1c5c3a98ee9107e20f40c483170b4602a4035815f0f31096e3b38917063207046b4910c8397237c005417782762404005413b80161ebc12d812d0276245c2d283031f46201c00c81c1197904ee255825b08be1edc3dc807108563c64159844f08c614f4a39843b02ee18b41a98a9d0276229420484e316a634c43cc87ef0cf6078a0bbc25b025a002c3d781770ea63ba43428eea82ef05dc215846328e610ec255825b08be01c478c800b0d421ebc1f087170d9e4da45558ffd10aa229452389d7169e0f5c0c9828709fe15bc397822d0e52167a0c2d1dd0b4643ea0bbc00b0566113c33f884f0856118ca39843b04b6117c09680711e3212ac29e87af02ee061442b886d07c21c5c16886170c32144409b81cb0582057c3cc833905120f7c52c879085833bec16041cb8b46153487d871507d61d1c3b3859f0726072a160c2c10bc10b4621d86430c8e01ac43483170b3e0b4462a88fd0716395c1f542d1938227140018c77084624a49d741858cfe061430f86190c860b042ef41858cfe245c9be81c50c8e1af20bbc67f085610ec78c84ab07fe061409b81771df60f644e98e670bc6215c742806b10d20b441e641858cfe10ac22f84ab0c3e1864321818523ba0b04219842305a2000c52385df10ae21a41e6cc9f075324a42cf4375871e0faa160c4b30581096e005891700e210ac78c82b3089e118c25587af07520eec34e88bb0f5e0dd42d3825a86eb10eca3987d118bd096e4d58a9d10aa275c3da87b311421a8429e87af04b60f7c1eb8163027a0ffc0888121154e23d462f845928e5096e45086a104b61de44d58ffd153a19ec33c83748753359c00543758ef20a1c27181e3154a23d21a9c5a720d626ac36b877d0ef612c425a413b93a62a741ec83d7027a04ec3bc82870222234c33c81e2861f10d424b8493038e0f1a184c1c50cae125c35e84351c310ace00587af0566247c09642b383a2002a155ce85275e48e2005c00b04b7115ca394097803a01e61d491371091002e04b83bb00f2002c120c09d0039073e3ac86db100a09041878665108213dc38a41a38ece211ca2b883f05fe0be41fc83f5029e216c700886880f31ebc03c800b056612ac1f0844f06ea1ebc04b83bb00f2002c0d1825b0956113c1f088c505560acc721842304ae1c5c2b1845f039e118c19b8449075a21c41c18ea31ca21d6c08481070d2a4e9c00c8529029e13bc30b8ecb0971073e36788950a7a0c2454d9071010a3e0c220818703c609444ff87991f4e10340688a8f152226e483589ab09f60d4c1ea81cf1c390c263db87b9112a14f46878aab1f4e1e642ab81210672282c1849071010a3e0c220825086132a7473387511eb90ace21587af012e0eec03c800b0346096c25583e10d9e1c5c462844f112a158c155830908be18d41f884230c2243642028a910b5616a4755916309f619dc33a843d05650c263d789108567061c00289ff26d50aae47588bb0d11096e25583e10d9e1c5c462844f112a158c2d386711a7e3ff4475868906321d9c1559457085617b421d83eb0c52118a0d1c25b085612ac1f088c50016113c03c87af034623ac34482ab1175068e12d842b0016068c531801c84bb1d6c42e41a3812e0eec12d842b07c2167c159846300f203642208443045a002c22784ab112a158c29e87af0346108c1ba845f0c6a17b412e80d1081a1c9212ec7b70f7222543cc8557024e078c49d89b30cea021401483071a7e2a74184899904b90dd615589108347002c227856303460ee447d41a388560cc4209800b089e025c1dd856306ba23ec0d193ac8567118c2cf838b07261b541f5841306624eb41ae81a390623a1206cc59f07c2118c1168717095622548388e77153a0e2c1c986d51cce0fac20983311cc234e43c293ad06ba1d1c26e81a301b1096e2cf84ab07c21b3c38b800b089e225403c85630a7a1ebc159837508c610ec116891108be182c31a936922c6138c9ad8e7708122a8c12d8799120a0ce21bac4ab0ac601e4005844f07c21c5c2cf82b3012e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c7ce80ec838714bc37487a2826b11043f98231122903fe3738ef2816b1b5418c8281084602d409a82f3071600f4095877105fa0c3447f80ff0ac603dc7208841204208e499688eb1206243418785a10f26117c01091a5008a002c38b932f037a10ac1fc83f501da21645098f4b0f3e19b438841bd80064242022c7a91b0a10ac93e852f00061e948338a9b10ae01142f140218ee21fec3b1806b0386008207fc1bd01fd09de8108276871f0a6c98d81970c26140a1bac46b215a0a521a5c52d0cce0d4a16ad0ed0dc601843d1852d0a5e149c0cb8019238a0152168ce07279104ae095808f061d0a1e3d1921d0a4e01aa140c2810daa0c6409a8771061a036e5098e4103ba419c06d9176850b0bf447f42818f3e0bcc1c882d1213902d609a86d5071602d418c819283530c646b2890d0735064e026877122a60b4c140413585e6448c1ba8422823707dc2ff40d59a86343c1a540b58f86035436a82f3016a0e4422b8bab2246046c095913c81ab02d489180d50ec61e7a06ac7c301aa02d4179839108ae2eac1c59123086a10ec5cc8d7b0386105c41940d58daa0bcc05a839108ae4794891838b01a900860268f3701fe04d400c80210302467206ac45717561ebc18c87d5175223b464a93d5153618d46878b9f115a0ffc72b40b582361bbc17986d50716108c18e838f07d60ea43c983190faa35ec3eb87c3000e117c0e183cd0e1e02d4475860b09f2017c06a87d508be0ea43c9838b0daa1bbc08d842305e60c741c78d7b0fae1f0c003831907d6070c1e6870f016a23ac3e581970856000c54d876711a61f9438b86db223a1f2c05181a9035a2a2a06ac66d22d502d60af83eb0a7a1ebc12b82d5032e10ac001840501021c2c8448a9b27be2a3c0c9828505120a1c7828d311372078c128878312b6261c4d5820307aa02d406a42d583860c643d7849109320ffc20b881d1eee4f7c2158a890cda422467382d505063c1400c90f10e2d03fe07f8f3687531f5408d868f0daa0e2c18c87d7120624aa16ac1bd1d3a03fc16a928d035d0e6e21689c682371ebc17986d507160c643b387d51af61f5c3e183a907360f1c2118563071e046c1f543c78daa0c64179838b22460e4408d8b9e87371e4c38786d50ece0c6404882f3078e448c1cd80f6878f1a84305838b0846117c1c783eb03860f1c1e6869107360f8438b90710d9e4f5454d939f0c42000c288861b029e10aa1e6c435087612448e2842a878f4cbc1cd87168753240c6ea439b8db6294a1c1c06b029e18621a9c1cf0a5a1a0430b432b8a4e185a194d45d0d790bb60c682ec8043342c01042f38daa118c891838b05e61dc4186804d06320a040ee832885fb0c343b8831905fa03dc401812a86532ecc02684630bd62ebc5098130861f1dc418c80910b36219407b42f388c60b4689186d511c2339403188b706190ace0a7803085230d0c1cd801a84b7065c1fb421f810e410c3ef8291240507ae1cc88bd0845077e438936727820e0a0e5c0ed0c31069e893842a825b0cac1ed409f80d20194331400b8016027c0d39258813f072c005812d013e245c6a0409f801604b478f8317013e072c0d38917092e4fa4a27412d8016027c4fe812c839f190c323806a825b04b40d3800b013e1ebc3b289170b4a211c188872919ca013c1818863162d072e0d3800b122e1ebc0e591cf025a16943b28847090a1b020e5c09f001627f40e7800b122e027c3d7886303be1ca40e541df88a211b4a2b41cb839e027c438800b122e1ebc0e5883d107e1674188847f277e00620e5c7af0016027c43181cf122e32240e581a70016077c00c41cf8eca073a0efc9171b51073e0d3800b122e04b47498cee834f002c48b809f0f5e069c09681cf122e230c78f86af0d56267418b8589289e125a0e7ccef0cb222e20d3c7650f5e002c48b81a70d1600640e5c3111eb1069e2ce85891079047e48b811e828b0c4417e8842827747141f284811e5902a618882f91085027e00587af027605140d3809f08261d9405480ef8c86191ca2480ee81531d9448b81d30b4a0c0c42382f300321a042c18616813f002c09d8145034e359c22f89170c4a51cc054846309561ebc211831d043e027c3218647238a01ac18b80ef0e8e1d4c3b383e10b3e08b41878c7e81df245c64d8847032e4b7204fc463084605143129473001604ec0d38d6708be02a425587b9112a0f24159844f0a7a1ebc07781cf07d6027c4dd8c7709f6074c0ef8ee907c21b3c68f867f0c32072c2bc93fb1a71077e3b383a883a7245c3429044839f245c0e381a3039e071c48b83111e5a3d4a0d1c59d0d021afa077c1450c4a51cc23180ef0886110421a8423001604ec0d38d6708be245c255853d0f5e0ffc206879903c615840d181c70c2a073e00c81cd82aa1a1430c41a3922e068c00c825b03820f1c24a41a38c4a0c4424983c7039e068a077c7af001604ec0d381451ace117c10f846308460c743129473015212ac3dc88950566113c29e81df03d60ffc452840d1e0a39dc3cc8a9d1ce2399c835836d01de074c1f5913501e2073413041d3922e1894a3984630956071c27c859f01b224a477481550d0a074a10fc423122e118c36a838f0ece0c641f58c9b032e1bda0f5c31d122e359c22f87b90f5e077c04f83eb038e19fc35e41df8c4a51cc44a83c90a7a) (ReplayFast.packedGroup 6 0xff44d589830fde1fb4510862b18d6034c30286070a3204fc09e800508ca08940ed42f7813a00b414fc035003905e622a890d02f1027668a8457013a014404e947305ee0274211802d08c60c742b1829f085e09042158671056d0bde22b809d00a20274a3983bb089e108c0d4859f005a118c25582f711ee0f8215bc42109550a7e4868a56813b345404e428597562e945cb8b7f173230cc5d1409d921a0adc3ea8f67053e00b40d4801d1d361dbc62187ab08ae027493b8285171230cc5f942b79a2a0adc217442991e219d43f68a48856f0b942148457005a02d40d488a1236a10c43ba92770bd63a6c4788acb17362f5c5c2878117b20c7400482c7195646e411682b7124629fc79185451a42020c0b5854a886306a458f88f10bd61622214c457121a00b405a81a917e22e245d987d3173e2f5418e81bf17ea1f147b386d6837f169c0fe874f0d9239ca016c1bf065e0e94214890d005a1c3447484310aba1872214c429121a49947d888728aeb0bec00e442187c21c5c3678420853f24340d48ccd22961e5467742858aea49da0dfc1bf1a2a24340d4801d075e22748a441bf837e298c68a801c837f06fc14281a90dc206fc142829f17f617ac68a8be0853f0a140d48291085e0a7c78c81bf06ca18345f88b8917ea2f14772874f03fa1b2468a8bd521be3bfc2d387b5148e007426f903b147226d45148bf30e0a3f5c84b8aa90bb118360d482911e322284478916f0ce22f1c5638b8317964b7c3a785390d92292453c8a7719561fbc3f687771a8e280c67387b31a0a100433088530322183214fc29f1a2a06fc14281a9085e1b5c370cbab173e2e6447880088daf49dc14888970aea2fc45c48ee517aa07f42d391cd17e61b1c4c28a39136a0fcc8624575a2de1eaa196c871003a32a46108101075e251c851428580a2108c1dd869d050a06fca3942858ac610bc142842b14c6345436b42858ce2014400581a90b3e0a1468a891d089d0a1618f84ab112a0f8438b8e4f1472339c6538c71130a234c92488010b5e16b421f832c8353345448685750352082414245758aea007224cc1c108a61262217c90d085d1b5e47d844e885f22ec3ee8d65085e3772333c197092d0e3e36e838f0a5a199a36ac1ef08d613fa355c1f11afd0bee17d8941137d1a3e5b6839d17350fbe34a83ee8ccb169c311896487df0fbc30c81550031197e2f78b688cb305942a84655a286513a327d39300351916a0e85d08c5f4bb43c4462992c6094407a88928c2708bc14789728bbb1e046518bc0883f230405c43c58af24ce44228a3282f335e420f833119f2359497f81790789164661c85908b132f545c292d317b21d3421641fb8eba13b4332402f8d921ed40fd8702805b35e46ca842e805700bc015802d229e2afa2c1cea116e916068ab8ba08aff19fc654456f912e19e42b486048a8706642a145578cfe177a0eac1d504650c2e276830b28ba3baa2aac1fd20e515360ab80188a631a1400c414d829a186228dc2a300a90266190809889630c7c23584b1134a51b4091451789ba1552006c00d094a11f227bc07f1fbd12d637485250f4512ce293803105030a040aa83c2893721b4443416590b201020aec1650efd031623581ee80cf019c19788770baa13340838017018a4bdc0ae44918a46021a236cac100d511660e386a4885b225c3388a48854b02246094275811e23220c7c93d09ae15243b5818f054a0fb410e87e10c42002c8ba845f1af61b7c4c081f3267201ac2f185a1124219b413a9333108223ac3f288d91d4e51ca196c775001600140828289065a291a082c53d03de04144fa84e10e5d0f4e42983d30c0d108622785a711361dd4005853d130626ac7fe84fb144210fc3c4858b0c5e034a1fec46311ce10aa123c4ed10da20143ae85a509e60c2c123850d278a013a196ca4b27cd07ae19681eb13fa0f82196c1eb07c23c7c3ee865912160cb436d87531b550cb621081eb07c2191432a8f1f0fba242c44a832d089e169c03887750d3a26144da89ab14aa0eec231842b001614f41a183fd016a3f5c21687e51fc606242c5442d8fba41ea210cf1f0fba242c21043fd8e8e1d7c804859e83d71c7c0f5432d9b26108a0f5c3e107fa0fac3ba800b065a07ac6b28149038a269a0f5c5750b3e242c45e88c30bba359c0f5842307fe10ac87083ba865b0f841fe8575009e167c2d2890b112a1f9c462877500161b3c29e86450caa3c7c8e7899d0cb6113c18b87dd1912169c4238d670e8e0eec216881905b20bfc17c82d703e2329451c8ce7194e31c44c28b5f15521e1c9f388010636129419690fd085510b61dd844f0b4e22543f3877500161b3c29e85610b0e141c25d8ccb1e3a3fec24e815b1472339c6538c712492398455493e708c60cb4538842a87fb242c44a87e70d9e0ff467784f90b3e465c2d28f1f085a0c5c3ee8747108d10b668a844f038e19143b085a7075e0ee42318e7908450ff60e38da487c732a461b83e318410fbe296861682e716740118e071f3a32741518173082e160483486be87bf008c7ce8c9d00ce14c21edc06b12f60d721ecc1c508f24e5a1ebc643039e477418b87c904e6126a1e6c78f0f121fb428d43c78ee209e21d4d11723a2021a1cdc85b0dd61ba488c439186b6216c88b84cb0e350c3e3168c4c85e7014c6184281829e)) (q (ReplayFast.packedGroup 6 0xd1c1f58705204e290c547899f11621ebc3de87bb02421ca46ef89af0b3e012416d41d780161ebc0f881fd03ae167a19cc4490855064e18c83c103250ca6016844f08be0c3e00389170e521ebc1878f290cfe18846dc42f78c764202152c007081a18f406887248503102c0ff9278845318843168284834f001c3f98acc81ab03545eb815917b21e045cd8229029200b400385a50e922f7c56586a111da32b453c8a7f14ee343c001857318ee339c61e8f9f17822f6c36c81a710a605b431f818928762ebc19b8871125e42f43748107122e076c2248c930712335c0a28018834f00b4003874917be32b453b8ce711da29fc63b86d90d422b2c53c857317b6000c5e08a09063a2ebc43881a7005a001c5ef88ed0d422b2c3a4857317b6343c7cf8a031f1218fc33d828111a1069e2ab81a7217a4eaa140c91703b6064440d4229973608a4347416d800e1034689816d1905035622b80d48377053c7c9828081ab035460281590376169417b8747236a17bc1528b7285ef00b460188ed0bde2dcc1148cad14f2343c0018bc7122e33940e3867f28ba299c1ff8614850b19fc92c40d582b2035414287490e9e0bda142c00702b206ec06a82850b4a0ca460686c719ca00f40bc867f28ba0f045df85a706222e5418e90091a0e1ebc3f292b08653001c114815911da32b453c8a7f14ee350c687884b18ee339c61e8d9b1f3e3e9c0d482f70d8e2c2c35a86d9024e044431f8991067250ec1198a091d8e1374031905d14c62e0217bc5a5171a1dc4152c04d00c6143c2728ccb232d0a1601680070b4a306460587490d8e0a144758ce5007a05e433f945d07822ef42d3831117260c748048eb71a0d0a1601680070d8e1d245738229021a21f453c8a7f14ee212c63b8ce7187a1b641428a090b4e16ac1ea867f19522ef4a1d8628850b00b418f831d179e298c5de4229852207ae6728063061a22dc37b40d58376056406a80b5045205549b8800703d623b46568a7914fe29dc6a18d0f18ee339c61e8d9b1f3e3e9ca1d85ef0b262dd206ad37102aa0354114c7492851035600388ed06ca16940f5838b0c9e0e7448b87290632011c2c187af0fca1b1c06a8a9b192a233421a866d092605fc35d41eb800e23b46568a7914fe29dc6a18d0f109631dc6738d9b1f3e3e9c0d485ef16ea2d943638b0b0d6a444c4c882331c62011a0edc5a51b721b0c339945c83af245c18c83ad09320f1c1e1823f0d6e4ac20ddc02d175605642c08ba911da075c05a8b97195a24b480881bb0c5a169c0168007157e2ea46e385bc837719fc6724027922e1ca418c80470f5e3e4c3f283c30376009a0ebc179202106fe0038985147226d41f987068353001c476874f03fa075c53c8d431a1e351c4258f9f1f4e32dc84b81110bb2252a03ac007019601d45c041a78cfe178a0acc8c10eba13b42d2932b129a143426d804f0ab61ca20aac02d273504fe20b8666827b245c18c83ad09321db2044c15503a641940e74007800e00b60168d67005a37ec04440d381724c6406985ef16fa2da46198b7481a72f845d78c3317b1022668a802d110a034c1dd869d085e12ac005844f084606a42cf802d0b4e226c044947303d604fc1cc813c811306a42cf802d01120f74231815907c104fe25585a70352167c01681eb034e07f418f84df136a3a0409ed19707d5034e21781a901a604fc09e8457172904fe0698457180904f6069813d027e06fc22b8c12837f0c740d48291113606fc0a4c45717c104fe0d4813d052200b40a4813f054a2ee20a4cbe110c62eba09fc89b005a17bc09f912703b504fe5b4808916f904f622b8baa81a700b448781a9118a034c5c285a50bde2d940e391970292473c32d8f1f133a359418b9281103245ec24b40d381a600b409e8bff17ae04fc8938bc683f7065c00c81c1092904fe0168c3317fa0524568413d805a449c01680d3027a071c1b28897107204fc5ed8bcb0b4e10ec67289a7029219b43f2926d1ff904fe1b28839005a04f405a8897035204fc0df8bc118662f640a4c1c7121e465c2d2875d134e3c7c0a4908e827f1b241b280b5112e23145cd8b99050a169c21d90a7044629bc0fd413d805a4c648938365107206a402780b5112e00b409e81bf178230cc3078bd8827b40445cd40d3805a06a406981c7027e04f45c0413f805a034c0e3813f027a2ed209fc02d224e00b406981c7027e04f45dc413f805a034c44b81a903b60a4409f41db805a071c487813f03b62ebc1d78d9f0ec20ca20edc1bf107205e61d7803c827f071c5cb813d875e1d848cb40d38352034c079cb850bde2d92069d319005a449c0d4864f112e034c5b68b6716e62dac18f81be81a700b489380d30bde2f5a069c1a90c9e013c016874f0bde179c5658b9b178246e45ec831f01a616bc2d680f31472290ca3d899f19e2286480d83511362046416d40f3863e1b24382870309761ecc50f84c309ba27a45af8261149a0a24113895681a72f0418f8bd90d92225c2ee8985148e28e45af870509ba12ec50f40c58e96238c1f0402d9a2a00b204ec5ad0b5e0c9404e836b06da08a411280f30189027621c8437096e140432e82b480a307d412f402d805a252404e402d85ee014422b82f70d3a12ac1dd9473112a0bdc22785630352167c01684630a7a027421781790c46169c33880710856) (ReplayFast.packedGroup 6 0x339c53f8d211406351c0fe8cab001e0b7442784af287635fc12880ab0cf240045244075805a00ac44691cd283100ae00387af005e1c7c02285b3046e21f40ef8a7914fe29dc5408d431a1e351c6908ce7187a28c401582b306d21ec43de87bb00063e2403a86e302420b945c08b830ff250ec876806100a613f4128824d086a15842b28679003206bc5c486270d5217c439a41af8f9a51740e090af035d0b9600387bd10fa29e46878f890f76049c4d98307024627b44c881210f6229dc61e8ce714fe34846a181fd001e097c791943b044a22a4128846b0cf2120a159c007005a21f453c8d431a8e00ac53b8c3d19ce1c7c9858bbd063a50ec159864b17f2100433887b30a8a151c2898482846f00b4095878c83bf001c1b287af005e1c7c02285b310fa29e453f8a771a86343c6a38d2119ce00ac1728f8906d21ec43de87bb0006049c09189911366278c53289ed001e077c5c486711a0a0394695400f83fa0b74183825f046e003c36684c30e09077e48b87f90dc62e0c19b844900a643b43d192292716246c290847f03bd0b9601682b30c962f3c16aca630dd90ace3d781bf922e1d7413b85a5211e46220b7c00709c61e241588534825747341b4402f805e1d7c09587a1008e1f6c9958698827f071409f402f805a001c0df8ba116fe14e453b8ce714fe348453c8d0f1a861d3c1778b9717562afc5d4871f05e23bb4456862107fe05bc172864b173e2e6431b8f830a6a0aec01782dd174a13f43fc843505aa3e4c0a782b30f360fe2172c02d000e2ea45d0853914f2343c45683ff0e9e3bb43108a77187a339c6a18abf0e3e01142d986a1122e0b943628851200a1b2477390ef0ff213f421d8b9905aa48740e68f9306a600640e2861485e300b40038c3d19ce2e5c5d08ba90e3e1ebc1b487b10ff20b545cc883908763b9c17841bf800e00b45d08b7f0e9e2ea40df82fd1dd906fe016800717422dfc29c8a81146229dc673874f05de2e5c5d58abf17520da43dd83291a2606fc3258b9f091e19c47c1816914d625a20dfc7f90f5e245c0df4329805a0bf6310827705d50bbe4fe8b9f0be240ec5b342e582de1c0c94282bb05dd09de3ae91972622013c7f183b31e7608a61888018837f16943ae883c8293102c0ff90388093001c2c94045808a02d4106802d029201243449473008a02d411484228327298c1f5404588ae00b4003814908460124227801d01a2117c2b18635077651cc34488f707c21b1c114846305ca167c3b8831905fa064c026830d078203dc720827704724cb40f891a5008a002c40581bf151e16e44dc835085cb001c363836703fa19aa114c01d033a298c025842a83af2a5c914412b8116064c09541a996e2298c5e241498092052405a81d703522e6a0ebc049029202d484e81a985220676104801c829301240ce8b9b17ae05240168007003a2f7c5ea88f315960b945ec874910fa29e453f8a771a1e000c63b8ce7187a3e7c44787ab010a18fca1d8a63175d067602492c1009242740ce85eb17e6115c01680070d8e1d242f58ad317f20074344927710fa06a453c8a7f14ee2e246878c7719ce30f41048f9f1f4e1b6474d94390c7d067602482e482b31fe416a40d5922e071c6cf8a988093012406a8423033a05642cf419d922e012405a838b0ee21ca40238319023a126443893db05a60f0c7288df10e76513a0acc38b0732042e01e83ea8093115c02440d1863e0c742158a6308c501260ac80d507760f84363844f08460124068874b0b3e1ca408587af0b6e1bf40df410b805a03540ac83e107761d2c2cf85a50d8e113c211845f122e1ca418c81370f5e0fac067819d03e2047423181d70b4e16d433f86b90d82017c0e781c1059208a4202842b018211dc0cb844b078e324c085825481830fd442c80c10bc508a6003834f1ac222c20ebc02d000e113c21180cf0e96167c363845f130a0ca468f8a11114e172208ec319008e245c1d68499023a0f1a0cec35119da1c1a08ec871047e389ca2e914281a3001c02485a501aa05641dd83e10d8e113c21180d1097616dc2e28a09130a291c4da835103fa167c0238517007d0346024815901aa0eec1f0844f0846034408e859f026f064c394411d800e1b1c0fe90c5110228e42dc898481a3012406a815907760f84227842307d6033c440859f000e169436389170e52011c3d787e51ff636742d384dd0cfe00fc2f085570d721b04665819d10e24c4a024c0d502b20f841dd80490e96167c3a38423063a118c18f842b063621c448b84490e52011c18c83ad1bfa05fc24c873b1c4d012621183230642113c29e86a101a212fc1308a1b009204342fa4049805a0f84a398049089e171422f83eb023a0c8c1908ca5148633c41aa907f0816176208ec31d08c621c425d8323063607f4213859f02be1dc43948047104216647c98818809300b419083230a7a113c25f8261126e02644d885c10b8a12ec18e8463063e10ac18d85a508be1ebc00587bd0dfe17642068355137626e46908c770e52167c92482db060e0124014825f0a0e04741118951245a13a409b854c81a300b4211885307c21b1c227845f01a2075c3808a41126208a42e441d78846113c1f086c701a200b418e846310a6113c22f82290b92285c63081d70e090346003802d063a118c22f853d018e034406785c30692))) (q (q (ReplayFast.packedGroup 6 0x2372107c02d182200ac60c9261005e23ac60587490106011402184dd0332089c1078a9d11ae099e2d28729007e1ebc1ca4227805a0b649c2945d1489083e3a4915d0446056426e820f0b4a1ca401f87af097646a47b18800841f1d24363818713ee0546003872902a213843d78a390a321a9a0ccc6410cfe36e20acc007005a19ec4698435087e110c5e78bbd066e21c46fe41518e52373c741402f805a00ac5d48083008a00b43508c0b0e921b1c43e8a7719ce306453f8c77034e00bc087c91703b6474c394402f805a001c6058c1910fa29dc6738a7f18ee1b6453c8ae724c2010c52488cf09ba19b40cc81ef09fe177c4388bbd063a3d740174083805601148da81590106083c0a888ed181a2e54363810f148e04643f283c31cfa0f9c5df410f800e23b45ca81fd181a350c6a38a030006393c5ad90c517a2228c45287bb044e0d34729885306420c8c396860320fe19b40874151841e020c0ac802b008a05441638a790006097c5e8415182b2083c041802b008a001c1638a79236a350c6cd8a7719ce29fc63b891704ce1b1c36c8151000e343c7cf818903821a2c31f86bd1f121902114c917078620f441f859d0451099e48b82c714f2000c1778bc8841f020c1078b99008a097e48b82ee844f245c32081cd1b72445434086730031083e0ac8bab005646d45d18cad14ee2dfc61e8083141e2e5c022819587ce05461e18119922e0bc2041c159005646d435080450b6649b41b48151041e23ac4768c13172a29a40fe8a391486329c61e899f19e2476408c8c0d15722efc792831d045a315473e8195069a097c04187e90a0104660038bd1181a329c55c8c7115d605e45be907f261e099c1a68351130a0464131822704fe102c16d846b136109fe320828484cf0f9c438915500320c4419b84490642099c29b91c51ea607147d9806a84cf099c3209189055a08aa133cdb9222a19fc0e2822b055a102c1aa80c704fe175a115c00702220e144d08532841f0da493691b5058e32ac53c8abb0ae62e3a0a8c00706d200ac8da8bab17462e945bf913d11da32b49288a4902a229e453b822b044e350c6878a4b19ce46a45468f7719223c141e585fe82b300b401580451752302c9858c1902b223ac1078267179e0bbe0ed91890ca61f2418b82ef04e644341e142fd87860bba133c02d0eea2e4c13389c1141e2ef41f383c305e3076c8e982ef8b4a42640ed4267805a2b9c6a18d471c9e431480d8de70a8a100c2a5420f805a001c60c815911d64c2c0158c0b175246d4022926104ce2f3c1778a471536010c674915d09ba21c453182230bbe5174356831102760c2410742ef805a001c1338bcf182230649308b9318162b9c8da85b31a86351c5258e4f218a47243d787b30976100418d831d06422ef4224887114c60f9c02789270b4a455450f849d0942006446a82d9028a02a414583891352176c08381271b724e040af8641082a007c1fc42b3805a30446058e4f0f6643145738c770086127c4934267805a304460c926118161b1c5c98ae7236a0c7c6198bbd10e20acc4cb8a471572010c55484dd1842155c0278b7b143e12eca1088811472290c08c84df19e2099c235901b05cb26c418342b3863e1b1c6a18d471fb2393c86291c91bce0d4425187b3080602b4091904705290566016802b18161b1c5c98ba9236a0114163888d14f229fc53b8d431a8e31dc67382b3005a2ea45c98c0b261643142a2877502b22f3c25d87af15ce100418e8bbd14c60f9c1e1806110522d1c0ab4159805a2b9c0ac901b0a950ace016800718161b1c60c86d9034e498452488cf1cfa0664a0186608057115c01542778156077a015c277005a00ac126868884ef00b4015868911d6086602281df8eba077a000c46b0be20002015c45700550566201893281f751742ef402f88d62822015c02f005600e2049d1a503d900e63af88e31dd613b46598039102e1a52039c1f7043100be022802b005e01cc460877e80b700b40038c0310fa29e468788ad081629dc6738a4b1dda18e431b8ad70852016c07d8093279500be13b8045005e05643a78b89118228320acc2b310f900be016864b008a00ac017878d17264c2c5e7887d14f2350c172888d20be2144a0c84bb124605640638f930c9a1752172c02d10fa29e46a38bcf15ce1ebc0ac8c110f66100418e82d585aa2ef213bc045005601ce3208276805701cc43e874700560114126831905bb00b48e683bd1dd632cc01c941d0ba2174c7f186690ab2166c2fb90b710810ace53c8d0f046d0936055804481ff1d7c995886d0ff23fa43e780ff2412517485785e280e701cc53c8d0f008a08de00391cd11c632cc405941d1d7104ae02a801880e700b4015875f008a02ac03986ec81571d7c2d294090fb61a64185407591c61914659402b808a00ac6028075005a300c0558747046e2fc499787e510fe1dfa055c02d000e300c77686210c4e09dc5f84075805a04ac601402b805e00ac3c5802d18322e5429c8a791a864ec48e68c12805700bc022802b00ea02ac3a3874f046e2e2499787e50be221fc5b24237922e077e13b81bf2312017c18b8f3b1fc6375c65940ab800e1c7c2d98eed0c42189c0558277171106be48b90bf28b902ae0038eed0c6621f453c8d430e1218c46878f9f024627b409389b3132204440908a77187a) (ReplayFast.packedGroup 6 0x282418d800f150a18e45cc880b115e0ffc4b280cb83760fdc0f681970d2a0166296861e801f00b40038b9f17561d24363868910fa29e46a18d0f041e29dc6738a7f18ee012433b8f8114922e649868007005a2c2c5cf8749009214d47c18d13172e188417583ef0376055a000c02d008600bc344802b008a30340008a7904e232b416383c10e8e0c6406d8e3a8003001c00780450b6600ac0178ba315b62fcc6878d4711de223c7cf812312be01643a391b50632000454e892d04e217c41048e41040a1aac5db4001800e01142d9802b005e2e8c5f9800f00b246d418c874700062f24429800105b229ac0498bb701ee43bc61f827081270eb4224938d09ca005a000c007008a16cc015802f1746343c7cf8adb17e623bc4478129001e351c09180590e8e46d418c80012162000c5e4874f022227e44d0812114c2277c4c68a4b046a0a2c0928c0701ca06ec27e80cb086a111413889b706ca284c72080f71c0e024a092c007109e1ec43c784a90799032e0038a77187a2b6c090812480b3001c0018bc9195a29dc6738c3d00b2032c5db8a63106d01660038d0f1f3e2b6c477888f024229846568a7719ce350c427805901ca1ec46f2850b0f3901660038d0f1f3e2b6c477888f0252280c001812114c204444b5813121622634091895f00b208d46568a77187a339c092c9df12c6214c09284fd088a0dbc05885f101e904c60038cad14ee339c338842d03ce16bc3138a6b0fea15b4845814080b3214c1788922801f01142d9802b005e2e8c5f9800f0e8e46d418c805914f209c4056c20907820c34509804d01ee08e40984059800e16cc00791b515b6343c6a3800311de223c7cf8bc9024602b450486f10de622ac7868350801f001c56d8cad14f229dc687800319ce30f4477888f1f3e2f240908111024629840078b8d00b202b450486c524da1b2425781bb01ca030c33686750c3e326429380cb27162eda061c00714924e943f280a70a5e1eb430f82a10d2902b656d831d01322edc24e83ad0892005a02cc00719ce19c40f3862701ca120a007c007195a29e468788ef1f3e223c09189ed024226bc4c68939022229dc6738a7f1a42351c6a181fd001e0b6c6bf831d141212bc0648028808700b4003802f0d1200ac02285b31752302c5fc8c190e921b1c43e8a7914fe29dc6a18d47149631dc6738c3d0db2069c13382bb10a646b406183c902b20b545de8ee702a6061c03f90b113fe26a414580430eea06ec02c91a9094616c405680b11906173c1ff8435105a0fe405382a10a5e1a5430f4059800e1d2443e8a7719ce1b1c53f8c770db2069c61e88531dce061c52f815313b6258453c8d431a8e46b43e0805908220d3c178c5f10409010e0168007183230449308043094e387216ac02d18160eb443883e51a4a088c92884f524c10566003802d0e9221f453c8a7f18ee29dc67381a70d8e1b645fc91e102b23e0c16a40c3805a001c605874910fa29e46a18d470576214c8d68a7f18ee29dc67381a70d8e1b6461e89d117f22f3c7c0815300fe25c44d482f1177a4bec5788b0320e2341411780c285e300b40038c0b0e9221f453b8ce70d8e29fc63b86d9034e2fe47c0815314f20aec12b8a4b0b660d94162877502b242c417484dd18421bb20acc5ad02b10b16016800718161b640f7898f030e27fc608926123c20b1471a42bb800e00b4605874910fa29e46a186c71fb228245e7831d177a0eb42248871002e3a8c1f28d250446042492880190fca4984159c81f097628746124267800e00b460c802b18161d24017868910fa29fc63b8a7719ce069c36386d914f2280c6a38d4317f22ea457380450b662e4c985888d0c961d5ca1087af0a8a100418e8bbd0566099c0dd938b0c9212ca133c02d000e2b9c2a284010646214c3388d0508fa1284493402f875600ba107c0070f7a22b415d870282a3001c3a48cad14ee339c53f8c7714f223b4041840928f1020e0038d0f11da281c3a486c70db22c2c31f8301219100be0178083021e0112017c917008a0664022802b005e083c4768c0d0e92304c5d5836924da020c1338a47005a01146098bab15d60da40238729026e08ac3f28b7d0976134c3938f330fc628e452182ad05a631c4678811d100232445df81510a2a0c744f98f7f0241099e3a48aeb1a86292c0018ca51b922f440f881f7044e2df4023811d0fca2efc648831d0a2a099a113c917044d099e6a38aab1efe239207dc871066e208407d422b8b4a011c725803e844f13e422c91c4841f001c0178369008a083c3a48eed10fa18841d88a78841f245c0228199000e00ac6038c0d17462b6c02280830632245c01785b3041e270453c8a9b10fa1d1c79d8729026e1f945ba88cd119e19b433d84351b724e04310817f055a35241d68a8f15222edc4dc84fb063a43bc6488f7f0cf9083e003926d122e1a846878a4b0ae6202c3a386211e761cec3f2881919220b642fe800706d2343c52580031ef628247cf880b1f120c8c318822a805f020c022810f005d056601680071a8e350c363874915ce061c0f78a5f013228248d6846b03ee3b5c652402f805a00bc475802b1816020c022820f148e31dc6a18a9f0332056416c8047077e099a0acca4b1a8616cc0168007182230649308c0b0d8e011c39482671912161c71387af02b246a44008787030e)) (q (ReplayFast.packedGroup 6 0x69c7c081f7120d0166003802d28e61b1c34485630846117c2d9877500fe0f24018867100b247f4715932f145a2a6c5478a89152a1fc43f988d111ae0524381870103ee033405680b2819b00b4003845f1c562a244f3853d0a7612f42f285c70b5e064400240b3805a001c22f853d0246048423582511f06055a02cc007005a158ca3983c90eea1b1c344845f0a7a1eec02c8a8f15122a4c54a8e6719ce28c436c81a7014e02b605681e3143600b4003867108be189c18286a9036e17ca056c02d000e117c2068627036604e47c1817108c603340c940a7800e19c467388d113ce1eec3de862700ba00bc4ff82511f0606440ac896e80b3001c016845f0f761ef42b18627079251cc344853d111e22bc0178007025225c409186710d8e01645168a4715361b640d388d106e2062c1284059800e27b43638d4300b240d450484c3287a11aa02cca031a8e350c0598347068a2cec8a74031806206ec0cb869100b101fe01680070d8e108c22f853d08560c7c0018405148e2a6c36c81a71f0207bc03f825112be26a405380ad115a1a5c93c8a8f151243344d589cf207a058410240ad800e101418f87bd005e223c31c8a890e4a35bc4e781611c15029e016800708be108c21584050a7a00ac01788ad0d2e49e454780c903fe235c0d2402f8f7a27ba015c007080a0c7c31c80cd0e49000622b802d014e00bc48b800118063014476802b17fa2e8456b8045015a4b649368bff06d2030c3a391b5008e1ca409b85a51912163404c8a9b20e2319421a866d0e8636e49c0932900be0b240604099800e0da46878a4b1f12202c51a87870c62048c28c85fd01322822061c00711da32b45248eed14f217e49c340ad805e00ac02280ad021e46d2056c02d005e245c0008c03180a2e840228cad14f2000c1778bc6814f00bc02dc27f008900c60b681bb238a140c1fb829b1c0e01ac297864d006100be0008bf1005601140178747236a1dfc021c319015900be01680070002300c60288ed00562ff45d08ad7195a29e453b8a811a1e339c518888f010a00bc21686710c4e38ac45991e10fe61ce42a086a90be20bb2017c02d000e00046028c0311da00ac5fe8cad14ee339c0428ba114f2000c5e38c3d008a2b5c02d816d0376010c8e2882d176a4fcc017847b1dce1b1436886d304a20ad405381250185016e01680071806301447692d917fe0da4524867700b5010e0b681bb271500be0168001180632b453c8d0f11da00ac5fe8ba1008a16cc5da93f3005e102c7bb82bd1e4500be003802d180632b453c8a0911da29dc673808508f630f477381532162078c4bb825113122574687888f150228c453f8c771a42351c9e585010c6e02842a0802f04060bc46bf402f916a08b413286a906de04540dc400f863a1b1c091812708d626a40fb86128003115c016802f0d1200ac02280430002003c06d8bfb0e9221f453c800317a2350c6cd8a77187a29fc63b8d21031203dc0ea8b9504022efc2248871066e04c46fe8c1304461fac92842019f0a08c436541d58d8e07f455c40f7800e1b1c3a4887d14f228246a18d0f041e223c0a0812714ca278c4d4812313da044400185b301ee3c1c79940f7800e1b1c3a4887d14f228244af8bd114ee30f453f8c771a8e350c2d98775051e03dc5ca8131177e075421a819706d6173c2b0822f01621fdc7be829483ab1d240ea844706d6173c11780b108d60a540dd816d093a0b420eac77513ea1b1c03d87f727661c9a098c44910e24a2c08483c30261062618e8bbf0be2298c5be4141800e1eec31b8eec81b7001c3a4887d14f2000c3638d431a1e083c0158d9b14ee339c53f8c771406351c01780450b662c2c36c86b501b6223c0248123024e017409481110cee3e0c4af898f13ea26a44ff88d118ca0a3c0c8814101ee0564858823327663b1a0acc0070b5a189c28e860881ef214c49180f7040905060038045005e1d2443e802b14f2350c6cd86c71a1e083c0018b0b14ee339c53f8c770db21ad406d888f009219dc7c188d1086a048c4fa898f14120c6c04c849d02ae050412b81d51d8e13746e791a906d2062494a88388283001c18d804511a210d40a08159031306ec9e4816d8c921f1c259415986d232ac4c54157800e189c4b74141863620e485190b281b7001c3a4887d14fe31dc53b8ce70d6a29e458580030d8e350c687820f187a351c2d98573178a2fd406d816d141201240938111031250ec4d483c317660a3c0d4844901ee2e24098c3ad08b6005c159801881ef07f44a990c5261e128c13040db800e1d2443e8a7900062f143638d431a1e083c53b8ce714fe31dc690831d1766036c2068f891a2606ec310815707dd036e18e8bb310e2000c5e2844906361ad458587490092048c0938189013226cc1e1849d060e27ec083928b071215545c4400f805a001c02180010e921b1c017868910fa29e46a18d0f041e00ac6cd8a81146229dc61e8ce714fe31dc50180450b662eac5cf8b0b0db21ad406d8853001e2a1431c8b991a92202c45783ff02c605a407281bb24522e5c773825102a603dc4c489eb2162095c1008fd2824b14bc336861e81ef2e5c4298b7f113208b41b784a7016216c2072c0070c7219c42d686090d52164428e40db805a001c0178b9f175600043a4802b0d1221f453c8d431b3629dc68786c70086) (ReplayFast.packedGroup 6 0x2ca015cdb90b4a011c3b8866d28ba163477182ff005501de0009473000e0014211804500ee23ac04982ef0855024e2cf83bb07c21b1c0b88405071a0654231408181221ff448d4077808a043c002405d80b60012029c4491d2d001e000947300a601140008423000a0eec0b8800b05021a7448b800700ab077c02280ab0009001e2d984230a7a1a840b884ab0ae62a6c523800b07c209fc38b90711c6a0d9c5af81a718ca1374336867b0832177c0f789a310e2118c18e843b1eba0b84235800680a70004a398053008a0014000842304fe0eec049877502e214f4202805524f20f840fe80ff0b3d0156363831f000610140408a47153649e45478a8906ce069c0ff81f711ae08c44e7805d250a027a029c045000a000421183bb02e214f43d7891704fe01dc9bf80ff0dc61fe42cf80bf085643b41ef8053243a517448d80552312121435e40bf83fa000c4c98167132e2a6c3198737034a08d4017867b05be094203bc045000a00040b883bb04fe1eec3de877508460f84363807704be108c0b8853d0856184418f8993151e2a240fb8231139e027e2d683fc80ef0eec1f081710f761ef429e8633005e01dc049c25f085501de3638003148e2a6c1b381a706020944039c67b0e6d017618f829b08d60a744d282d0800b115c002405984ce23bc4478120801f0baca39842302e201dc16d808b08c50016175800128e6158c21183bb02e2011402c8747000a0f84007805d085601cc2cf81fd018a1b9c3729225196613b403a8463215e02fc96a8621063a15dc1ff835480e7000402283bb00b200141f08747063200e616e803880bb000421183bb02e2020454789b915fe167c045846324fa00e2007d1cd001500163a382eb28e6158c21181710b661c7c363874b0b3e010c007800b09561c5c002932f079201745478a911512235c27d8ce7063632440428c6520e2328433b870703fe01ca02ec3c902e214f413388ef111e049c02e8121135227dc0498a9d1536399c525831b19220b8469c8569094a1382049c08518ca41c433b809304a21104231400f87d61d2c2cf86c70e8e108c0b8853d0eea003c00283c9006219c4715932f23fa2a3c3f887f30e46270454d89b9031610d40538463063a09c41b781ef04a203c404f89a303ee25641a682b1051d029e0c687430b361632002c3eb0e96167c18c86c7084605c429e842b0d2e0c7c001808101922a6c54780851f0226e41188caf03e207dc0898463075a0f1c11f80a70ce216b41a28004814f16cc0e48695093a029a089c003138206f43918af0814f21c432a874280fb05c40018a9b0e6e01dc21a802b8e86118a007c7750e96167c0b8853d0df600ac2158031001e2a3c54489b919ce41fc053400f8ce205c4313853d005610ac3dd87bd0d8e223c3b9802f07fe104473880a715362a8451881130ac201f40c68463063a003c118418d866e21c494588212781044e29e81710c4e19c403d837104a21aa40d8811311261944231407b80f606d41b886a8814f00bc33886270f761ef4042834506e2029c1288a2b031910465178a9d010a0d141b88251031b0634354402b8f761ef4001802b153600bc0428f81060209443f981a480b30bac00094730ac60eec022805907c2104400584ab0d3a000421183bb02e210845478a8911ae39c467393b10f3a3c742cf81f70116118c18e8271040a128c01c8671265e16bc1a287ed0009108600083bb02e201146a4862100e910460008045077601648e683e080ab1b8c43692290aee1d1434f87cd2412065c02a4007800e18ba09ac00702690f4e00383d2801b001c00643fd800e12c2096c00702590dd600383fc813f001c1ba402d805a027a206c02d0bed100e0168662880300b446d43f3805a1bb2125c00704950c16003830487bb001c4cd43cd800e341a134c00704d10f2e00385bc877b00b435943b3800e20421d8c0070d610e56003880a8713001c7764385800e43ba1b6c00728750d9e00386d8810b001c0424355800e35ba1a9c00720690d4600390a6869f00b434d4349800e232a1a3c0071a250d160038a6a865300b44954323805a5082190c0070e490c6e00393e68617001c73b4309800e4e92183c02d0ead0bc6016926085db00b441d42eb805a1a22173c02d19d10b6e016864a85b300b444142d5805a4bea168c00726850af60169252857700b430542b3805a1e3214dc0071e510a2e0038ab284e3001c773418d800e0632133c0071f3d08e60038cd0846b001c6984233800e4212118c0071355081600389848407001c50441d5800e3e0a0dcc02d15cd06ce00388cc834b001c4674193805a30420c8c00711a5062e00388d0831300b45de4171805a117a0b6c02d175105860168b7a82b300b45ef4157805a302a0a4c02d17f104e60168c18826300b42194129805a1f8a092c02d1805046e00388aa81ef001c3c440db800e1e1a066c007115902ce00388b0815b00b45c9407f805a2f3a02cc02d000e1a24a3985630846117c29e871f0d8e016400584ab0e2e34bc03f80ad151e2a4454488d71cce13ec6738de50e0632449f381a702362332056d32f1a5e1b1c4778d49111e18840938121135202b433686750cee185c1288511273e32441738ff914a902b60038c6524de2a6c17090f480ff001c363831f000610140de8a87148e2a6c93c86d91c6a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d7c0b084dd02f2018c173405f90fa17bc271874d01b20582014c00701a218840488029174600040e88b9b0b4e2e6455f88ed0eca188448b8009174a1b3c074874d16fe047c18c8729061e100c02f8839038a3be2074c8ed195a0e241a38a7f14ee102463b8ce726f21a32014c8ed005210144c9834703e2000c54d88ed00020744074905319ca05e4336933081d323b43a6811301b203a408e80f281d3197c5d740d982f200f41e08b80805300040e88bc117921d940048029195a17bc3a68b6b03d62e0a014c8ed14f200a46878c470e5103460038001018f169448b91150d720714a2e8d7b01830c4416040bf922e191c20b81a3028d024e0ac8b8517b61d340498cac815f1b743e1834b032e02fc1e181cd0c860e3c0e74099922e1d942d287c300120b040e08685062e073c35f4091800e0084000402994f229fc53b800318ee339c5e48b8304d22f2a010c9170cfe36e401086471af5008648b867f1b720b0418b81ce80131f0c11440078002001c120800106ee001e1758001000e008400480c1084651cc215844f0ac614f40b885ed003a0344531876500522a6c687809900164642014c4630eca05c431a859f07c214f404281d5005212ac005871701b21b3c8c8844105362a3c2d485ab1cce0412014c1d5010a08b415286350132265c4e08c551c7a11040f18153126e26b44b3802901ea28147ff85ab015e0c841ff840b01220444338827b03661c8411840998eea18d43778d0f14061dcc1ff80910b4e19c40ba40918122026418886948183001c93b82eb0042002400380c701d22fcc5cf8b890e9a21f453f8a771a4231dc6738c3d17e62e243a681490bde06a45d9919b08f60db40fc8349018103a61758007004200242f580c6819309a45b240c797362f645e08b850e9a21f453f8a771a42339c61e8bd5010a2e143a68159003a17c45318baf258e11ec1b681f90183078c2808a148043001c010800081231f0c36e809107fe47141aa84b303e2156438e40918376026441686910d2a13ac0cb87ff2829008618c8767003a0f041868e41009a06740ee82550122008426a8920817f06ec4db87a50f460a1c0e182a10a5a105c09540a990e24a2c0c6809f0e861d6c8e2852909de133c25c409f8892298c0eb40998376187c297852d1c0e096a03bc30120e1001e00382eb0002063c0048099085501763b386dd0f86163c12184d109b201f4434866d0ce219340a64007800e000402e807705b1017617580070012000402e8077060d026603b800080bb000403b805c812729fc53b8c7719ce09a203bc4d70eca1524081917523322c6c4f280e910b613a4171871880bb2f245c1874d10fa29fc53b8c7719ce09a48188bca800f001c00087630f41016e438876709ae09f410e854900b603a4274944e800f001c00087670292135c081802b8be20582003c001000e00ac52d87630ece45d449e821d0a920fb436f8d7b14fa4aa40f985e304ea01ac0cb864902fa19a2015cedf0ec60bac01584050d45001e0008017000d016e3b385d3163635ec53e87330e29005e19b8449075a1d9c4388a63002e3a8c728856709a23e3c6bd84171e6a31641fc400785d6001c18f84050057152449e80c70c420c82003c767178a09f48594005a0e231942a18e34800300041d58004800300040028045049a245c0ef4001800e1d1c0009473000a0eec02283e10d8e1d2c2cf85a500b623ac0238729026e00ac231805d0856043c64480bf23120b2402f858d0156381c0cb8c930af20fea02ec423063a1ca43d780470fca05c4001840508762a6c0c8866d1b7209fc08786210c0212aa015c0050e521ebc02387e5063200041dd86c7084605c402283ad00ee126421583c3063e000c20284ab153600ac310864102fe180421a8190805700040b88423008a001403b842b00062a6c02383ad063212641e1802b0955016e0008171084651cc00383e100ba118c089842b000a01141dd874b0b3e1b1c29e8917008e1ca409b87e5021e12ac02d8c8901322a6c0d990710cda10d406480ab2701017600280450002001c1dd83e10e96167ca39842300ba10ac03bc9170e520c641d684491a6e0ca202ec5a502e2000c54d8917008e1ca41d687e503660694336843502fe1ae202ad21d0919001e00388eb00ba011402a800480bb0004a39800508460eec0b8804507c201dc00584ab0e2e01742cf81fd276228e45218ca718e233c471a8b5f1cc20c6c657822309ba118c141842b0892308443885df28ba1ab409d809e80bb0004a3980770e2e12ac00583e1000e0174475800508460114049842b044e0314231831d0152462432b83190b4a011c394877119121efc0558435032e31fc343822308ee09e2055c2c9082a3f9435780c0815300146ba8197000a0114113800108460314231831d063212ac1dd81710192517434580fb0d8602a40e280ab01fe47bc09440ff85924e2407f83f8815702ac02240fb8b465002054c227018a0324a2e86c30152051407d809e81ff056c70340fb86320ffc24083c703e239943ce40c99aea1af435c81c50382168c00c91c500d60a4c06040c581f611240c684ef0e8502fe1138319008e1ca43b88db90e7651740cb82f9013e02ae92391c4813f42e41fc4093808a001400083bb0d8e108c0b88003080a291c54d822b005612ec3108f1d184e) (ReplayFast.packedGroup 6 0x2e0c5e28bc7228208b45ad81d5010a494431f87e502be18e47c9834703860ffc88b92652165010e175815700fe04e4092814903120b543a4887d14f229dc6738c3d034a3e042f8824a807f00ac01f805d008a1d1c021815c808b0bac43e8a7719ce01146028bf1176a10ec682404585d621f453c8d431b3629dc61e8ce714fe31dc6878045080e10240398c0d177e2fec36383250282079c10082030246049c2358a65059901ce175815117e619c4036405d800200ac32c805b8c9234d201fc03305d62f245638bad17a22f145e386c70e9221f40a08a7914fe29dc540892d1a86343c5018c7719ce28c4107836703aa18fc0af8639068e0e546a483ff02d2058c7c9803f0ce2012e07283ca807f00041db839b007e21649fc85510a4e4d5a01fc001076e0e6c18c885d1e26445c275852f26ae0f1a015c2eb007e055c09c812502921b1c3a4887d14fe29dc63b8ce7034e012c026802a80b30004175874910fa29dc673832f24a2069411184350701012e09c807f10fa29dc6738f8114fe31dc53c8a4b06ca095c1628001074e21f453b8ce7027221c419785511f622084025842d1a0a1f9421a8f93096a1d0a025c6490d2a0caa01fc03f05d60b1c53c8a7719ce29fc63b887100960162026c00105f64bf2025c001236a350c6cd8d0f065e0bac1d2804d06d249b41ca804b019a2ff46028bf117fe102420383670c6e01da026c001065e013202cc001065e2f245e88b8304d22f2c026d0d11cde021c97c404b8002343c6a182eb22b6301c6098bf5041e0122022c2eb10fa0d1c53c8a7f14ee189c3198c7719ce2fcc5698bfb01062fc201fc00110e20cbc2a880e3008a134c97a85df021219a42bd803e808b0004438832f1042038c34a85de80670d0c000401b852e0fe200bc67f039e0cac1c1400f887e01ca003ce2b023618b45ea400390e2038c2ab4001801e000c00080b5027a006c00393931232108a003c001016a000c007813d122e001c10c400f800202d40018ce3002e000400180b50116006c211839907d60d942dd800f14c610aa00bc4570002000c05a808b0522193c16d8af68007000c000820d0169000e00180450846000405a838b01aa0fac1cc859f002e108c000838b016a03541f583990066167a022c003000202d41c580d50c9e005c000838b016a03543278033808a1694087872901c6047401f855b05a604a200bc5a50e52038c08e8713007d000e00080b500b2108c026800307d60e642cf8033066e005c196403380b251cc2b182eb009a000c019867102e2189c211800107d60e642cf87a7080a0d3c38b85ed00ba113a019c001071602d421183eb0732167c18c805b0ac605c443880a90f4e063c2278635006607c41e3823f0d2a038c2f48e5f0212041c00c85290051000e02c83e128e6108c1758001016a0364086856302e20d94531842b00961d540018257087a10fc54d83a1010a078c4e4404d80b2158ca39842305d6000405a8045009a0fac1cc859f011a19c403e88710ee2038c2c692f50bbe166c053407d8e8601f419c408d884600041f583990b3e02d443880e30bbe1a54410873101ba1934897404d90e20e2c0808ca91842161406c8669011a06840d68133009a3a3a06ccca90d2a0404175887114c60cfc215405b8476509a02cc05901b2016c00e40a9889202a2071c4e509d2513c3a1405b8002193c02d80b481b303640718d99173d038e00080b504120a4202cc04501b21e8402c8001008a036432782eb016a21c41c5839d16e62df45b88b750ce21d240718337002a11240c683e50e86088c9378b770dd20f0c2958f97082e027a071c39d02c22dc45be864f05d602d443887a708021d5454d843523c21d0c5bb84e50992207c97a85df014f04243344059808a036402c8ff28093343c5428f810091016602280d900020bac1ce8b7316fa2dc45ba80010c9e16cc05a877100b2112405340598e921b1c1ce8ab702c24e4c05a83650f4e100418f8a4715361ad40428f8103de09440a989f500b22a3c11890b127660ba206cc001016a21c41c581011952298c1f18c210b0a513c4bc873101c6036434a889f0032103418c82bd1d39036617580b5167e0cfc1488b9881af189c5ea40d1809e1d942a484d7127a060c28785a1081902de0ac808f8bd60522014c4e51f35000622b8000800f245c0e383af1b3e001c047845301fa126424a812f062e060405b8130800f21bc3a986db1fc6006439e86930b3a0924278883d01f235ec06b812e800300a400380010d163baa00ac45d002900061af8000819f36840d940918f5e0e22031c68b0382245c35286bd20324432014c007000200a4048803d80be1d9448b80c700c6033c027803d0182471423f9332819f031c0e887650b4a245c28693c309d2100c00c8311027d030648b8ce5038e1854a2e4063818e074448b811f0632011c20181c5250204fa014c029000e017e0e08917070d00a6014842b0002001c048842302e2101418f83e128e61d940e8844f0c5a0024255800b0e2e0adc36786008053001c00081d101a218840488029181a2eac5e88be10b4e04e420281d117c21d9448b800918261b3c46384df019e2a245be80b319ca1ebc060945c8053001c0008091005205b403f81d102b2169c18f81570eca002417881931112291c53c8a9b00be21d40c981570bde)) (q (ReplayFast.packedGroup 6 0xa03ec001065e0e947d8913710d6217c32482b880db3ec44358649127d017696b80008093000426b893d0a92016c43386210121010e0008bc50be237345b5402b83c20002013c63d08121dca001c02b0006009c0ac80010bde00d40b0403f80020edc33f80351b721ca405e81ce804f009c001802b11da2f8400085ef006a2df2013c027000600ac0ab807f02720494021815903121b1c3a486a1064a21f453c8a770406169c01f4027800600ac0138bd7000217bc01a8b72807f10ec1928ce7187a00fc5a9402780ba1a84001802b004e30345f08aeb17a22efc363874900920c9443e8a790406169c03e4027800600ac013800117b217bc01a8b74807f0e1411a803e804f017403686a10e9232b453c8d431b362c2c0a8807d004d01b6001802b00d9020e000867f122e071c1dc83d70d7901f6000867f06d2245c2d2805f03b61b04002848b07ad01b60008bc10bde00d45b5405d8002000c015829e807f09c427f4003800600ac0ac803f00020e9406a8154800700fc015800317ae00041d280d515a1000e015803f00da0004015803f074a000c476805c80db2f6400083a501aa50a2001c001074a00fc015800300bb2f8406a937080931b1c3a4887d14f2350c26083890c5a009a002c7af06d20f0c42140038e9221f453c8d431b3600fc350802b1616000c00281510092009a02cc00110e20f9c1228556809300041b483a5122e0f5c0ed400580020e944388b8301aa0dfc1f4804f021207c486284bb048a287a001c74910fa29e46a18d9b007e00140a88002804f1d2443e8a791a861b1c687820f14ee0e2406691a90812208c25f8111059e04b2002ca7719ce1b1c53f8c770e920d9c1b28005004e2f2a01fc02b016e00ac962802b24ee00fc8da82eb058e29e46a18d9b14ee29fc63b802b0f564d4c1758d0f140e339c6a1887116161b1c02c804902a21f945148bd500ba1ebc7c991a9059e057c25f812d0221017600083a505d621c419781c310be1bac3d187a50a5a0794a278380807f0674015c02b00ba46d401f815700fe04e409280ad0d8e01140c48a0f186627140c98c771cfa01463f28118808b245c022403f800201748da802b208600fc47588ed009608846068aeb17a230145ca8b7d0d8e01145df8325045a050c156806d10f239f402885711472290c61e8205133e0dbc08a809c80db08b43638a47149a080c4cf8f0b06de0454132826303ea11ac62a84c505c901460008bbf181a30143638221009e2e5443c8e7d09ba1f9450f811909763cca022c00120860f9c022944f08a21a1c6ba92c30aa6194c1059298808b00044e183a510e2410c207944b00d2491c2a9814528b900fe02e91b510fa29e453f8a771a86348463b8c3d1b3600fc0228c0d177e2f446028b9510f20c94363822d16b63154100836f1cfa080c21c8571094e02c428081ef00a20a52022c03f00ba46d443e8a791a86366c53b8c3d19ce00ac022807d001e020c5c68bb700da0f7419284e315e22c0c33c838509ee0894078825118960ad2022c00114ee339c53c8d43236a190433f85d10b9a12ec03e8045065618649a381e105524abc10582990dd6430203ec05f011500fe02e91b510fa29e4015803f000230141f3832f20860e9448b915b00fa304a01fc001005600fc1f3832f00ba46d443e8a7920860e94045808d17fa456c48b807d180d023600091b510fa29dc6738a791a86366c8218151122e270c0468435289e325434387e524fe0f64360408d80020e94a2580690285022e0008a7719ce29fc63b904317922e0c48b8269179601f67c982fc807f190401f85d080bb0004015904300ee01740ab8139011623ac1db831900e611bc03e408b824a1b1c3a4807f03721a8443e8a7914fe29dc63b8ce7187a4de41b3806703120c945a98af104e2080c11786d480cf11bc000405d800200ac821807700ce017447583b7063201cc03ed2f3078e017c051407780020844103918908d901ce0008319076e35cc0a58d910b46194c9238359038235d49588e27078d0176000802b208601743a381430b4a01a42c6833c80bb00ac02e8c0d180a01cc000405d90fa29e46a18d9b14ee30f46738067005601dc02e807d0107003c0a885bf176a4ca4192843b15e2092c1a980a480fb00046739043176e01b41db8917111619b42a98859084a3c9a033c02b00ba00041d383e710e20cbc410855128ba006432980670bbe165427786bb075101de0008bc917a22f1c476874900e721f418c8a791a1e01cc2e6862123120e241ca84250f5e09cc41240738e9221f453c8d430976237c8d4405d84fe00aa025c8eb033101161b4926d264e1c0493f84e2807f19fc1f392af0c3100ae01982eb0056010c01f82c7236a29e453f8a77150224b46a18d0f140631dc6738a311b3601740228bc9175a2f445c18bc5178e16fc5858e6116b6075419d86270ce218fc0b48163009501768da82eb058e29e46a18d9b14ee30f453f8c771a1e01740398c0d177e2fec52e8b9510f21b1c1928141150a2d6c73e8c55024215c425b4073a36a0bac1638a791a86366c53b8c3d19ce29fc63b807317fa2e2c5078bb480e7343c1758a0700e62fcc5db806d02822a147c08325070a19d439f40739a1e281c0248b89141e2eca02ec001236a0bac1638a791a86366c53b8ce714fe31dc5e48bad17a2) (ReplayFast.packedGroup 6 0xe8a082c3610001040e1ae800081ff0cc400040fd8836000207dc413000103e610a800081d30edc00040e587720002069d1510001032e33f8616806b00040018a630069023e00084130662032a001c457000501f65c2839f16d900e66e68000801f0004074831901a61d7c19a88bf06d2003c8ee8551067a37dc0cf885909ce205426488270e821424109826d062a349c1b1400f8002168426988410fca4cbc324807c800700040728003011e003c059803881eb200c2cb884080730004072800f01a60c643af8039053d03a6000823d1d3d004e009800081cb48540074067815a0e7c0b0400f801e000c0728161073e02b41cb818901d2019c079c5ef02b103a600783f301cb003c0008a7505da0004009804d0069038e00089c3122e071c6cf80df0d7e190c0e791dd062e096206fc6810a61033e5ba8397176d00fe00091dd1ae6209497982ff1aa5003e0008003007e023c01f800f00060e2c0228059015202560008179009e011402f8245143e033c016855923ba100c04a819a819f000402f824502f2013c50f8871122e36e46ba945d289e0d04a2584c710bd01ce5ca839f16f900fe000800f00060e2c1f880df007e038c99d88ed004601cc051c62d0632245c2d2804700be1ca400287e5019e4f54336843502fe36e2039cbaf072e2db2011c0010632245c821807700e60f1c979932d0146008c0e086a50679038e00081c70dee278407181ad08d247742d194771e5900fe06f800f04fe245c01f40e3800206144f040df80020c64007891700060e2c19780dd90e21264410880881af2b841e340d580024d54032809c812f2ecc1cb8b7080931d947a44043800221c49e08812801f00040218003001e0124047c0351f5d0126000829f0006000418c82eb071600d43b8933b00da154402d85a109a6491c2c688410b9a174c3f2862107520ffc70180491d5501b60b28000801f010c047800f0eca01b404b400f8002000c06e838b01aa0cbc43d82eb01ae1dfc00e8fb116ea2df455b8b7116ca1b1c3138671001e28e45448b5b072a2a1419d88ef0222048409183ff13e21044a318e6703e22cbc157870508d612ec11885cd079e213420687e50ad5003e33886270d8e339c65389e70d6a16fc0078d05030e07bc1e989f7040a0abc23540dd873e17c45c440d780020cbc026832c81ab0004438832f065a373402d8fb123ba4a6403582cb04d602663489142811f0004197877101c606742a885a109a61412021c0430f55000e04c80d502b2000c059808e81ab000400180d7066a035406cc91704ed0356000809900060354068c001074a034206bc0010132000c06b921501a9035e39481be81ab00d41f940d1901e0342069c0010ea61b6c341408d8c660232068c5fb0001031e31680d6816f34b400040b5800221b43fc86e3016a3c4c52787cd09e614bc3af82f5185d02d6500800081630ccc000409980020264001891704ee02c401a80b881673bac123945c816302644fe8002814f107c000409988ae00040018099053e000481d80b881330bac0018075a42a0106000803506ee21b447191cd0fb201d411b80410d8a0da42e98559151e12ec97788d703e21c1c3bf406f800240ec3ae832f074a2244437837700de37dca31880d04360b2c135409780ae0072036c00100da00d2046c4090165000e22b800280ff00043e186dd03864d82003c74700ad000e0008007027201fc0ab800307e202b404680b7012e062461980090325025e0038003011a02a405b408d80060244000800700060fc4056808d027201fc0ab82eb029219c404b8189141e39d45a940978116000a046c001000e04e403f815700060fc4056808d05da025c0c48c330132064a04bc003000e01fc04680a705d9017636e805c811b00040ab83f1015a04e40148189186640c40c940078002001c5e8800307e2023404b9277172a000453a800901a5025e003808d000602a493b408d800e000c3b18091259101f62af84910ba901b600083a50eca0cbc12782aa805300041d2832f00d9001e0008029000e1d1c00183f100ae023401a804f00fa031c2d280092786143c05a840309961c4c0c1935e811b0004003874700060fc402b80a9012d01f614f800080530004003874700060084014829f00af0afc0004029800200841f8807d005101263388bb2800f00040468049195a29dc61e8a791a1e23b400183f1000e02a402b804f016245a400487af016b245c3b285a505820c0c2868311077d02c65ec866f241900263b2805f0011015e02b8000815300041f8832f10e20e9406a825d06fd001e0008a791a1e0a7c00083f111da0cbc1d280070b12299c1ff857506b5001e00088ed000e1ebc1f8801d00020e9419780df1fce0bec3fe847106b5023604680210005029e00083f10cfe21c41d2857f13860dfc1f48ab110be085c0e791bb10d63bec291861a814b14bc8bf409d80024774035821707220002046c00100920a7c03cc001065e0cb2014c001074a21c41f8876500f244dc02783e906fe217c3ad84cb09ca00a474287150a1214a48ee883504d501260018049011a02460009043240601a44358425042e245c6bd831703560b5c88b902125de087c734886728ba327c2e58d751aa6471a046c00100061d8c1f880d0811700041f8832f074a3ec44358d7b09b2250a024c8ed0092))) (q (q (ReplayFast.packedGroup 6 0x40c0c28ed8802f001401a8167002d015e0bf89e50dbe072a025c0f90ece07344178d7b01ce04ea00bc87d000a000c08c8057002e17bc0254067800603ec01a86f50345005e00b800480af00140018119002e01f43b28056809729dc6738a7f18ee00d400183c916fa2dd40648b76802f00d40019031003a00f4057400d802e03f407f81bb06f2005a002c005006a0584079800d01b2019a00dc1f508d60812006c457000603ec025800502ae0034092803501fe04e40338089009e01141738a471a8605d40a1801b062e12ec2648323235207c43d7810505ae0a5c043408980c2000a033c00500a9012e00286250272019c02582ba80cf0014006862502720bc40018157024a00d404480ad00ce014c928822d0311022600180fb001a03fc07481a702060454043400d800603fc637800c80ab00d41f9400d800a115c09c8003001a097c15d400d800a06fc05681570006014c0c4822d006a019c02a8457027204940dc83c90a7229e453f8a77026a280c63b8ce71d8e0d240ec81ef13ea097c0a486711a0a0abc270846b001901560188002800b01540028f8700050156002803500aa23ac1758277017101de226808880eb03fc0f680df0c3101ce07f81a7027e0592030c0ff00ed015600280350172015406c800480ab01d4002401f800603ec01a80ff0ebe059418c816d01ea067c0cb891703be0fda00ad21d039201840cb81b101ce0152002c457003e024c0028369002a00d400e80cf11da01f404d8d1122d1007e049800524da00d400a804f000603fc07d807311d623b41758b95181a05d402285a502862efc0348317003612ec7998a39194e39f43f288430592054c16981050b964acc0d2401b82ea050c03180fb143e174c27284e9010e065c00f801a80e700149368369002a00d40618c0500e602ea061c093000a49b41b48015006a031c0228faf01762ffc93f80c2818f00149368369002a00d400180c700a63eba049c00506d20054065811280fb00d400183c900fa2f840498bd8822700d400e82850c42033c47683b300b23eba067c03526e5032e001800524da0da400a803500a63ebc13f80c7806a0bac05d877e818b00bc12840a3806a414a040c0351b0d00160408035000a23b49b940058006023c0408015013e001404dc035058e0e2c04a8fae800b000c07d80150102027c0d789170136056c01a80ff14f2343c08d805f0b4a0f0c00c80050d8205cc649848b02a9027e01a801c8137000c0478621018e245c0ed40818006020412f82ea812f03ec04d844d0a350206001808f002a00d40298faf058e29e46a18d9b0792020431083b3068e1ebc12f877f012e1eec0af8126812f000c20680690a9e15645a581a080a703ec0298b2f0325020600185d101ce00ac7ce82a301360f0a00ac0c5002a000c01a80ff01f603a40be80eb0205005600180c5090e00d400a88ed26e1005600180c5090e03a401a8015003a17bc0518b7c802b000c0628487002a027c001926d06d2031401a808116c6033c04b811b151e235c7338701097608ac00e40978006121c07480fb006a03fc3108635012e245c0a0867f0196074c70481c50c320064075851f02b1027e936836900060f2443e838914f218f431d8d431a1e292c6cd80cd02a2083c1588bfd180a2ffc93f831a810303a407d88710892014c04f8ea31ca2051c153401581d2000c07d815b002a23ac1758113063207ec0e28f93010100560018015018a121c07480fb006a03fc0a2817b0c5a169c08d838915124cec4b280a3012d05ee047800282b7112c15081a4828b031401a87af0e52007200ac0e901f603fc4388015028a0634224811f0e8648a4751881f02b615641f7413f8c9206d2062c457000603fc06282eb00ef03a40ca811d00ed02ee1c4887d0c4229e405d85cc818b077401a800301fe0c640d38165032a07c40df926d018a04fc5b1870318c206d45488621023504fe1c4862103690456001815d01fe05940d380fb006a09fc3248523027e316430b81150d22065a062c0fb089203140bd41df98b204520eec1bf06d1076633d8443031506fe0018037806e03fc07d80e9034e05940d881c7037e1334292937a80030bec000416f878a0002019c03302dd075e1ed8000839b0a3400041c985e600020e3c39b0001070e24d8000837f0ea400041bd86f600020dacac10001052e0a580008363119c000419f833e00020bdc17b000106b61358000835728dc00041a9844200020d3c82b0001069648480008347451c00041a1a75200020cdc3f1000106664248000832b07640004193a8c6000204dc09b0001063e1da8000830b39a4000418386ae00020c0cfe7000105fe94f800082fb34240004087810e00020bcd117000105d68218000817302e4000416d866a00020b3cf6d000105962a8800082bb288c000415986fa00020aacf1b000102f605e800082a712b40004151806614d20a6d1330001051e6b68000806f00dc0004145a3b600020a0c825000104fe5198000827b4b8c000413b84a6000209bd1f7000104ce94c800082634774000412f98360002096d265000104ae9aa8000825326fc00041278066123a090cd3d0001047e20e8000823b3ec400041199c86000208ac9550001044e6c68000821f0e9400040e781ce0002070c0e100010436197800082130d6c00041078066) (ReplayFast.packedGroup 6 0x69427d8015850603da009c005000e1b3c1e486210c7218dc0098a9b1a1e292c06680f705620542009c0ff18ca15f4336814f00ae35ec42b8ed88023000c000819b0b3e118c1c983e1045a51cc2158071001b10ec18590310e2d0006001800d002e0004008801328e6000c0028007089e169c1f083bb0b3e1d2c07d83c90d8e169402f80c1009e006c255800b0e2e00542318e61079a291c1938d4314962d6c6f280f7097612fc283802509d226940bb80188037017c2d280fb122e056c0d781db00321b0401684e9038a01ac2ac8a1e802f000c0008011002651cc001800503520f841dd859f0e9603ec07f89170d8e097c02280630956002c38b84631cc2291c6a18a4b2696379407b81f109760a0c08485cd23123214055819708ea28ea009c0fb01fe245c0a084f9029607140cb80610d0e03a448b8729192636e43df81208023000c009859f001a004422785a7085600041f083bb0d8e51cc00a8463087608b40258350802b043c04a401380060034008800107c2000c227891728e6004c00a866d008e1ca46dc855d007d005600185a707761b1c1ba87e5008d004e18c80e9122e043406e4011800600040d483eb08560f841dd86c728e601142318071087600442cf874b11fa271463b8e611cfa01442554011808a03a40114001800a001c001800d077651cc1f0856305d6189c338801300020f2407f80fb0022113c2d3866514222a24515919111de299c3de815102d205ac0b1801d0d52172411c8a630df2280c23181351536075418240118006158c33883bb0d8e005c23180370b3e1d2c00d87e5002a004200dc9d50365005600286710f5e3e4c3e491fd01ce2a6c18481b0802300dc07d815b002a215c37481c70306025c5978019037a1ea2000c003000a0eec175800d0ac6189ca3986710026004422785a70076067400e810f021a04a40808181000206640f487fd0212079405b8c5c8023000c2159473001a158c17583e10022167c00d846300e200d41f5812f01a602dc2ac840c8037000c2cf94730ac60bac1f0801b009a0faa00dc003000a001c1dd874b085619c431386c700364cbc0d98eab0f7a1eec54e8a9b0812399c501812324922aa4393846b0ade007a00dc003000a10ac33886270fe21fcc00f8003000a001c3f987f107761d2c33886270d8e38ac8fe8a8f15122a6c46b89e71f02062c65283d3003607ba00fc003000a001c1dd87bd0f76007c54d8aa11a1e28c4542807b0189007e00280070f761ef47c0818b060a14fc1808a93036e32c2008c005000e000c21583bb05d600342b1862728e619c400983e104ae00442318071007610ec5a985af0b5a2a7454d8e711a1e47f44778a85140e00bc08889cb04c208bc7e08373022e041a009c003000a51cc25587171d49004608681650f8e01a4074831910e2208402187fd0a421ea43b480d6801b000c002800707c20eec36394730026007c2278033001a12ac00587170072118c018859f0e9639845238c771a86292c1458a9f2696379406d80f703ea12fc1418011034a27fc21a826f032100c607d80ff122e03a427c8e0901be03a448b8729006236e201cc00d01f603fc48b810f2452038c16180eb029900ce001801328e610ac019846300e200e42cf800307c208b41dd874b08760104255871718fe012e1c583930215010600183bb0e9610ec363808307d623f44e28c771cfa1f9448b85a503b6497c0e740398066004c33f8917008e36e4321803e806701640094031817a073a00fc27f0027000c00294730ac60bac009801f089e18d40188a9b1a1e023c1ca403181f6023c001800501fe0f84255800b0e2e0e548388a91086a13ec1fa82830635007e001801305d6158c1dd947307c2005c231801f0b3e1d2c01884ab1cc2399c54e8003000e00141dd8a8f11de29541f086c70956002c38b8395077a18e4019401f80e6004a00bc13d01f6112491481df00a5004e00182eb0ac60f841dd86c728e610ac00b846300e2007c22780130b3e1d2c1168041153a2a6c73382311a1e39f439585a900721fc423040138026007201cc003000a0eec477803880830014001800707761b1c17b813508763e04042873703c6061c4fb8039151e399c11884892772357201cc003000a001c1dd8027140e044200fc003002e01c4231842b05d6158ca3983e1003e167c01a803907d500d60018005000e0eec3a58135045a10ec1c988fd0616270473887f11a86343c54e8b5b11de2a147c0873e803f005c036805b02c9005e03c8017021a007c087811d00b621c4098813300d60c5c04c81ac803f04b406986490261005e08681650c9221c441086950086147c30b4007800614f2002c1710007001c01a8167000e000c0028035002e0aca001c007006a059c00380031f0e001c01a80b9003e00143c588ed000e000c07d80d900de010200fc007006a005e05c801f000f001c00b8003009600f400180fb000a1d1c01a80ff00ee01546bd80b1009203bc076807480ab071405f404b800e027a024c6df0091001e00b80070009005e00b800501021d240514017800a46d43a3800301fe05740d38165036216842c68086800b115c01a801702c203cc00281d100aa005e002801711da0bac0e880ce802f012c00b8005006a000c08c80671f5d012e00b838b000a00d400180ff00963ebc08f80fb1af6)) (q (ReplayFast.packedGroup 4 0xf0c0e094511cf61b0200ac91702b61f0c36e80fb01fe1e8c90e81c91236065c23c84730b3a14840eb400d800a000c0009473002200340058717265e07442b1400da0620002004c003000a001c008800d089e169c215800128e60f8400484ab00161c5c367932f0ac602a403883b106ea08c4544867b14aa02342c540098002003400480138f861b743b28e850092063c0bc812b00390036001842b0002022c048876308c601c4175800d07d50046001800128e6004401082ba8023000c008800128e60f8400980fb011e12ac00587170d9e0064001800501fe113c31a919127aa2a4421a84fb002a0fd2009c00300220004a3983e10856004c255800b0e2e005c00cc0210ac5005e0018007000a1b3c227863523224f545488a8909f6339c07b808505120f4418983d50535004e0018005000e10ac008844f0002066c2cf86ef28e60f843ba86dd0f8601742318071045a10ec00b84e306162a6c1c583931a1e27441f580271aee020c2b191910e7214dc04e801300ca03840bc81370149005e00087c30dba00443f2807f0f4621642938009003a004e07280d48023000c000827f0ec6158c175801107d5003600180010336167c1c983e1045a0034a39401180060014000802928e60f84008808f0956002c38b86cf00264f5405084351522) (ReplayFast.packedGroup 3 0x3014e0002001c00106ee115c00080090006001407d886d035605fc0e18cb30dca05ba002d2150001000e00180b30001000e001800b0b3e0bac2b1842b28e600241f583bb001a118c038800f000a001c1c9843b0ce22d4c54e8a9b1ce2343c1b58e3911de281c542822501e20444091846b095e3aa2007c00300120fac2cf8463072610ac21d8071000202d4001800510da118ca34802b046618846878394801b002c06880008017000c00280010ac651cc074800e80132304000c45700060014a398011001a002c38b932f0ac6000401e8008801b002407d800d01fe00040098917002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455912 : (runProg 6 (evenMask 217) (s2455912,get4 s2455912 0) p2455912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h96 h100 h105 h107 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455912 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2837 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z866,Z3675,Z866,Z866⟩,⟨Z1486,Z4150,Z1486,Z1486⟩,Z2287⟩,⟨⟨(R u71 Z301 71),(R (R Z3099 u108 108) u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z3863,Z1003,Z1003⟩,(R u96 Z1625 96),Z2410⟩,⟨⟨(R u107 Z510 107),(R u120 Z3298 120),(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1158,Z3949,Z1158,Z1158⟩,(R u100 Z1838 100),(R Z2562 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3481,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1370,Z4033,Z1370,Z1370⟩,(R u71 Z1999 71),Z2712⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z2889 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z3737,Z897,Z897⟩,Z1516,Z2329⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3158,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1045,Z3885,Z1045,Z1045⟩,(R u1 Z1647 1),Z2435⟩,⟨⟨Z554,Z3321,Z554,Z554⟩,⟨(R u57 Z1225 57),Z3973,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1881,Z2595⟩,⟨⟨(R u71 Z721 71),Z3517,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1400 u32 32),Z4056,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u120 (R u100 Z2049 100) 120),Z2745⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2908 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3782,Z931,Z931⟩,Z1552,Z2356⟩,⟨⟨(R u65 Z408 65),(R (R Z3209 u122 122) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1079,Z3908,Z1079,Z1079⟩,Z1710,(R Z2486 u108 108)⟩,⟨⟨(R Z601 u5 5),Z3373,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1263,Z3993,Z1263,Z1263⟩,(R u6 Z1921 6),Z2644⟩,⟨⟨(R u96 Z775 96),Z3574,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1418 96),Z4079,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u44 Z2128 44),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z3027 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z974,Z3820,Z974,Z974⟩,Z1575,Z2376⟩,⟨⟨Z459,(R Z3258 u125 125),Z459,Z459⟩,⟨(R u7 Z1122 7),Z3930,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1768 u36 36) u43 43),(R u121 Z2523 121)⟩,⟨⟨(R u6 Z638 6),Z3417,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1320 u122 122),Z4013,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1958,(R u100 Z2683 100)⟩,⟨⟨(R u65 Z826 65),Z3610,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1455,Z4122,Z1455,Z1455⟩,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2841 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z875,Z3697,Z875,Z875⟩,⟨Z1491,Z4155,Z1491,Z1491⟩,Z2300⟩,⟨⟨(R u71 Z309 71),(R Z3103 u108 108),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z3873,Z1022,Z1022⟩,(R u96 Z1629 96),(R u107 Z2414 107)⟩,⟨⟨(R u107 Z519 107),(R u96 Z3303 96),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u96 Z1191 96),Z3957,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u100 Z1848 100),(R Z2567 u58 58)⟩,⟨⟨Z686,Z3489,Z686,Z686⟩,⟨Z1374,Z4040,Z1374,Z1374⟩,(R u71 Z2004 71),Z2722⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2895 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3757,Z903,Z903⟩,(R u96 Z1520 96),Z2333⟩,⟨⟨(R u1 Z370 1),Z3178,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z3896,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1658 1),Z2459⟩,⟨⟨Z564,Z3328,Z564,Z564⟩,⟨(R u57 Z1232 57),Z3977,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1889,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3524,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1404,Z4061,Z1404,Z1404⟩,(R u57 Z2072 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z141,(R u57 Z2923 57),Z141,Z141⟩,⟨Z939,Z3787,Z939,Z939⟩,(R u96 Z1561 96),Z2360⟩,⟨⟨Z424,Z3221,Z424,Z424⟩,⟨(R u70 Z1093 70),Z3912,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1721 100),(R u57 Z2493 57)⟩,⟨⟨Z610,Z3380,Z610,Z610⟩,⟨Z1277,Z3999,Z1277,Z1277⟩,Z1926,Z2649⟩,⟨⟨Z787,Z3581,Z787,Z787⟩,⟨Z1428,Z4084,Z1428,Z1428⟩,(R Z2142 u58 58),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 (R u107 Z3037 107) 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z3830,Z978,Z978⟩,Z1586,Z2380⟩,⟨⟨Z468,(R Z3263 u125 125),Z468,Z468⟩,⟨(R u7 Z1129 7),Z3936,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u107 (R u100 Z1777 100) 107),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z647 6),Z3437,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1333,Z4017,Z1333,Z1333⟩,(R u7 Z1971 7),(R u100 Z2687 100)⟩,⟨⟨(R u65 Z834 65),Z3632,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1460,Z4135,Z1460,Z1460⟩,(R u107 (R Z2222 u105 105) 107),Z2818⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2846,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3707,Z882,Z882⟩,⟨(R Z1505 u32 32),Z4160,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2306⟩,⟨⟨(R u71 Z313 71),(R u57 Z3111 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,Z3877,Z1031,Z1031⟩,(R u96 Z1634 96),(R u107 Z2419 107)⟩,⟨⟨(R u44 Z531 44),(R u120 Z3307 120),(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z3963,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1852,Z2583⟩,⟨⟨(R u7 Z700 7),Z3505,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1379,Z4045,Z1379,Z1379⟩,(R (R Z2034 u36 36) u56 56),Z2726⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2899 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3762,Z916,Z916⟩,Z1526,Z2337⟩,⟨⟨(R u1 Z383 1),(R Z3183 u58 58),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1065 6),Z3900,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1676 65),Z2469⟩,⟨⟨(R Z577 u108 108),Z3337,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1249 121),Z3981,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1900 u69 69),Z2623⟩,⟨⟨Z739,Z3547,Z739,Z739⟩,⟨(R u96 Z1408 96),Z4068,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R Z2086 u43 43),Z2758⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2927 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z948,Z3801,Z948,Z948⟩,(R u96 Z1565 96),Z2365⟩,⟨⟨Z440,(R Z3234 u59 59),Z440,Z440⟩,⟨(R u70 Z1100 70),Z3922,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,(R u57 Z2502 57)⟩,⟨⟨Z618,Z3386,Z618,Z618⟩,⟨(R Z1293 u58 58),Z4003,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1941 70),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u1 Z802 1),Z3591,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1439,Z4089,Z1439,Z1439⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2787⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 (R u107 Z3041 107) 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z985,Z3839,Z985,Z985⟩,(R u96 Z1617 96),Z2385⟩,⟨⟨Z477,Z3270,Z477,Z477⟩,⟨(R u71 Z1144 71),Z3940,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1784,Z2542⟩,⟨⟨Z656,Z3446,Z656,Z656⟩,⟨(R Z1347 u59 59),Z4024,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1977 7),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z845,Z3642,Z845,Z845⟩,⟨Z1468,Z4140,Z1468,Z1468⟩,(R u44 Z2242 44),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z3713,Z892,Z892⟩,⟨(R u96 Z1511 96),Z4167,(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z3118 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,Z3881,Z1037,Z1037⟩,(R u96 Z1638 96),Z2424⟩,⟨⟨(R u44 Z542 44),Z3317,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z3967,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1869,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3510,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1389,Z4049,Z1389,Z1389⟩,(R u100 Z2042 100),Z2733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2903 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3775,Z925,Z925⟩,Z1546,Z2345⟩,⟨⟨(R u65 Z396 65),(R (R Z3205 u122 122) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z3904,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1687 u105 105),(R Z2482 u108 108)⟩,⟨⟨Z584,Z3352,Z584,Z584⟩,⟨(R u121 Z1257 121),Z3985,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1909 6),Z2640⟩,⟨⟨(R Z760 u32 32),Z3566,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R u96 Z1413 96),Z4072,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u44 Z2121 44),Z2762⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z2938 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z953,Z3809,Z953,Z953⟩,(R u96 Z1570 96),Z2369⟩,⟨⟨Z450,Z3245,Z450,Z450⟩,⟨Z1110,Z3926,Z1110,Z1110⟩,Z1736,Z2511⟩,⟨⟨(R Z627 u69 69),Z3410,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z4009,Z1312,Z1312⟩,(R u70 Z1949 70),Z2677⟩,⟨⟨(R u1 Z811 1),Z3598,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1451,Z4117,Z1451,Z1451⟩,(R u107 Z2213 107),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u44 Z3071 44),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z3859,Z999,Z999⟩,(R u96 Z1621 96),Z2396⟩,⟨⟨Z503,Z3293,Z503,Z503⟩,⟨(R u71 Z1152 71),Z3945,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1828 100),Z2553⟩,⟨⟨(R u70 Z668 70),Z3470,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1365,Z4029,Z1365,Z1365⟩,(R u71 Z1991 71),Z2704⟩,⟨⟨Z856,Z3661,Z856,Z856⟩,⟨(R Z1478 u125 125),Z4145,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2278,(R u120 Z2833 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2838 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z868,Z3686,Z868,Z868⟩,⟨Z1487,Z4151,Z1487,Z1487⟩,Z2289⟩,⟨⟨(R u71 Z302 71),(R Z3100 u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3864,Z1004,Z1004⟩,(R u96 Z1626 96),Z2411⟩,⟨⟨Z512,(R u120 (R u96 Z3299 96) 120),Z512,Z512⟩,⟨Z1163,Z3950,Z1163,Z1163⟩,(R u100 Z1841 100),(R Z2563 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3483,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1371,Z4034,Z1371,Z1371⟩,(R u71 Z2000 71),Z2713⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2890 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3739,Z898,Z898⟩,Z1517,Z2330⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3172,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1048,Z3886,Z1048,Z1048⟩,(R u1 Z1649 1),(R u44 Z2436 44)⟩,⟨⟨Z555,Z3323,Z555,Z555⟩,⟨(R u57 Z1226 57),Z3974,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,Z2601⟩,⟨⟨(R u71 Z723 71),Z3519,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1401 u32 32),Z4057,(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u120 Z2051 120),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2909 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3783,Z933,Z933⟩,Z1553,Z2357⟩,⟨⟨(R u65 Z411 65),(R Z3210 u122 122),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1086 70),Z3909,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1715 u36 36),(R Z2487 u108 108)⟩,⟨⟨(R Z602 u5 5),Z3375,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z3994,Z1269,Z1269⟩,(R u6 Z1923 6),Z2645⟩,⟨⟨(R u96 Z777 96),Z3575,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u96 Z1419 96),Z4081,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u44 Z2130 44),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 (R u107 Z3028 107) 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z975,Z3823,Z975,Z975⟩,Z1576,Z2377⟩,⟨⟨Z460,(R Z3259 u125 125),Z460,Z460⟩,⟨(R u7 Z1124 7),Z3933,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1770 u36 36) u43 43),(R u121 Z2525 121)⟩,⟨⟨(R u6 Z641 6),Z3424,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1321 u122 122),Z4014,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1962 7),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z828 65),Z3611,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1456,Z4132,Z1456,Z1456⟩,(R (R u107 (R Z2219 u105 105) 107) u108 108),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2843,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3701,Z876,Z876⟩,⟨Z1499,Z4156,Z1499,Z1499⟩,Z2301⟩,⟨⟨(R u71 Z310 71),(R (R Z3104 u108 108) u122 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z3874,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1630 96),(R u107 Z2415 107)⟩,⟨⟨Z521,(R u120 Z3304 120),Z521,Z521⟩,⟨(R u120 Z1193 120),Z3958,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R (R u100 Z1849 100) u108 108),Z2570⟩,⟨⟨(R u7 Z694 7),Z3491,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,Z4041,Z1375,Z1375⟩,Z2005,Z2723⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2896 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3758,Z905,Z905⟩,(R u96 Z1522 96),Z2334⟩,⟨⟨(R u1 Z373 1),(R Z3179 u58 58),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z3897,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1659 1),Z2463⟩,⟨⟨Z574,Z3331,Z574,Z574⟩,⟨(R u57 Z1234 57),Z3978,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1890,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3534,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1405,Z4062,Z1405,Z1405⟩,(R u57 Z2074 57),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u57 Z2924 57),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z942,Z3789,Z942,Z942⟩,(R u96 Z1562 96),Z2361⟩,⟨⟨Z431,Z3231,Z431,Z431⟩,⟨(R u70 Z1095 70),Z3917,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1722 100),(R u57 Z2496 57)⟩,⟨⟨Z612,Z3382,Z612,Z612⟩,⟨Z1280,Z4000,Z1280,Z1280⟩,(R u70 Z1935 70),Z2651⟩,⟨⟨Z792,Z3582,Z792,Z792⟩,⟨Z1430,Z4085,Z1430,Z1430⟩,Z2161,Z2784⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z3038 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z3833,Z979,Z979⟩,(R u96 Z1614 96),Z2381⟩,⟨⟨Z469,Z3264,Z469,Z469⟩,⟨(R u7 Z1130 7),Z3937,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1778 100),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z650 6),Z3441,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1344 u59 59),Z4018,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1973 7),(R u100 Z2689 100)⟩,⟨⟨(R u65 Z835 65),Z3633,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1462,Z4137,Z1462,Z1462⟩,(R u44 Z2235 44),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z3708,Z884,Z884⟩,⟨(R u96 Z1508 96),Z4161,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3112 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z3878,Z1032,Z1032⟩,(R u96 Z1635 96),(R u107 Z2420 107)⟩,⟨⟨(R u44 Z534 44),(R u120 (R u96 Z3308 96) 120),(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u96 Z1200 96),Z3964,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1858,Z2586⟩,⟨⟨(R u7 Z701 7),Z3506,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1383,Z4046,Z1383,Z1383⟩,(R u100 Z2038 100),Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2900 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z3763,Z919,Z919⟩,Z1532,Z2339⟩,⟨⟨(R u1 Z385 1),(R Z3184 u58 58),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1067 6),Z3901,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),Z2470⟩,⟨⟨(R Z578 u108 108),Z3339,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1251 121),Z3982,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1901 u69 69),Z2632⟩,⟨⟨Z743,Z3550,Z743,Z743⟩,⟨Z1409,Z4069,Z1409,Z1409⟩,Z2117,Z2759⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2928 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z949,Z3803,Z949,Z949⟩,(R u96 Z1566 96),Z2366⟩,⟨⟨Z442,(R Z3237 u59 59),Z442,Z442⟩,⟨(R u70 Z1102 70),Z3923,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1730 100),(R u57 Z2503 57)⟩,⟨⟨Z619,Z3388,Z619,Z619⟩,⟨(R Z1294 u58 58),Z4004,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1944 70),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z804 1),Z3593,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1440,Z4114,Z1440,Z1440⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2788⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3052,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z987,Z3841,Z987,Z987⟩,(R u96 Z1618 96),Z2386⟩,⟨⟨Z480,Z3276,Z480,Z480⟩,⟨(R u71 Z1146 71),Z3942,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u107 Z1786 107),Z2545⟩,⟨⟨(R u70 Z661 70),Z3454,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1348 u59 59),Z4025,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1978 7),(R u100 Z2693 100)⟩,⟨⟨Z847,Z3644,Z847,Z847⟩,⟨Z1471,Z4141,Z1471,Z1471⟩,(R u44 (R (R Z2247 u36 36) u43 43) 44),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2886 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z3725,Z894,Z894⟩,Z1512,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z3122 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,Z3882,Z1039,Z1039⟩,(R u96 Z1639 96),(R u107 Z2425 107)⟩,⟨⟨(R u44 Z543 44),Z3318,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1216,Z3968,Z1216,Z1216⟩,(R Z1874 u5 5),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3512,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1390,Z4052,Z1390,Z1390⟩,(R u120 (R u100 Z2043 100) 120),Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2904 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3776,Z926,Z926⟩,Z1547,Z2346⟩,⟨⟨(R u65 Z399 65),(R (R Z3206 u122 122) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z3905,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,(R Z2483 u108 108)⟩,⟨⟨Z590,Z3353,Z590,Z590⟩,⟨(R u121 Z1258 121),Z3986,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1912 6),Z2641⟩,⟨⟨(R u96 Z768 96),Z3568,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R u96 Z1414 96),Z4074,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2122,Z2770⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z2943 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z966,Z3810,Z966,Z966⟩,Z1571,Z2371⟩,⟨⟨Z451,Z3246,Z451,Z451⟩,⟨(R u7 Z1116 7),Z3927,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,(R u121 Z2516 121)⟩,⟨⟨(R Z628 u69 69),Z3412,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1317 u122 122),Z4010,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1950 70),(R u120 Z2678 120)⟩,⟨⟨Z814,Z3602,Z814,Z814⟩,⟨Z1452,Z4118,Z1452,Z1452⟩,(R u107 Z2214 107),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u44 Z3072 44),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z3860,Z1000,Z1000⟩,(R u96 Z1622 96),Z2398⟩,⟨⟨(R u107 Z504 107),(R u96 Z3294 96),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1153 71),Z3946,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1832 100),Z2554⟩,⟨⟨(R u70 Z670 70),Z3472,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1366,Z4030,Z1366,Z1366⟩,(R u71 Z1993 71),Z2706⟩,⟨⟨Z858,Z3663,Z858,Z858⟩,⟨(R Z1479 u125 125),Z4146,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2280,(R u120 Z2834 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2839 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z872,Z3689,Z872,Z872⟩,⟨Z1488,Z4152,Z1488,Z1488⟩,Z2297⟩,⟨⟨(R u71 Z303 71),(R (R Z3101 u108 108) u122 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,Z3866,Z1013,Z1013⟩,(R u96 Z1627 96),Z2412⟩,⟨⟨(R u107 Z513 107),(R u96 Z3300 96),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1164,Z3951,Z1164,Z1164⟩,(R (R u100 Z1846 100) u108 108),(R Z2565 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3486,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1372,Z4037,Z1372,Z1372⟩,(R u71 Z2002 71),Z2719⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2892 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z3746,Z900,Z900⟩,(R u96 Z1518 96),Z2331⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3173,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),Z3887,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),(R u44 Z2440 44)⟩,⟨⟨Z556,Z3325,Z556,Z556⟩,⟨(R u57 Z1229 57),Z3975,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1884,Z2607⟩,⟨⟨(R u71 Z726 71),Z3521,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 Z1402 96),Z4058,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u120 (R u100 Z2054 100) 120),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2910 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3784,Z935,Z935⟩,(R Z1555 u32 32),Z2358⟩,⟨⟨(R Z417 u105 105),Z3211,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1089 70),Z3910,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1717 u36 36),Z2488⟩,⟨⟨(R Z604 u5 5),Z3376,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1274,Z3997,Z1274,Z1274⟩,(R u6 Z1924 6),Z2646⟩,⟨⟨(R u96 Z781 96),Z3577,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u96 Z1420 96),Z4082,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u44 Z2132 44),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z3029 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z976,Z3824,Z976,Z976⟩,Z1578,Z2378⟩,⟨⟨Z463,(R Z3260 u125 125),Z463,Z463⟩,⟨(R u7 Z1126 7),Z3934,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 (R u100 Z1774 100) 107),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z642 6),Z3425,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1322,Z4015,Z1322,Z1322⟩,(R u7 Z1967 7),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u65 Z830 65),Z3613,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1457,Z4133,Z1457,Z1457⟩,(R (R u107 (R Z2220 u105 105) 107) u108 108),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2844,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z3703,Z878,Z878⟩,⟨Z1500,Z4157,Z1500,Z1500⟩,Z2302⟩,⟨⟨(R u71 Z311 71),(R u57 Z3106 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z3875,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1631 96),Z2416⟩,⟨⟨Z527,(R u120 (R u96 Z3305 96) 120),Z527,Z527⟩,⟨(R u96 Z1194 96),Z3961,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R (R u100 Z1850 100) u108 108),Z2573⟩,⟨⟨(R u7 Z695 7),Z3500,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1377,Z4042,Z1377,Z1377⟩,Z2011,Z2724⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2897 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3759,Z907,Z907⟩,(R u96 Z1523 96),Z2335⟩,⟨⟨(R u1 Z377 1),(R Z3180 u58 58),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z3898,Z1057,Z1057⟩,(R u65 Z1670 65),Z2464⟩,⟨⟨(R Z575 u108 108),Z3333,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1235 57),Z3979,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1892,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3545,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u96 Z1406 96),Z4063,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u57 Z2081 57),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u57 Z2925 57),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z945,Z3792,Z945,Z945⟩,(R u96 Z1563 96),Z2362⟩,⟨⟨Z433,(R Z3232 u59 59),Z433,Z433⟩,⟨(R u70 Z1097 70),Z3918,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,(R u57 Z2497 57)⟩,⟨⟨Z613,Z3384,Z613,Z613⟩,⟨(R Z1291 u58 58),Z4001,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1938 70),Z2656⟩,⟨⟨(R u1 Z795 1),Z3585,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1431,Z4087,Z1431,Z1431⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2785⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 (R u107 Z3039 107) 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,Z3835,Z980,Z980⟩,(R u96 Z1615 96),Z2382⟩,⟨⟨Z472,Z3265,Z472,Z472⟩,⟨(R u71 Z1139 71),Z3938,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u107 (R u100 Z1780 100) 107),Z2537⟩,⟨⟨(R u6 Z651 6),Z3443,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1345 u59 59),Z4021,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1974 7),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u65 Z837 65),Z3635,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1465,Z4138,Z1465,Z1465⟩,(R u44 Z2236 44),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2849,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z3710,Z886,Z886⟩,⟨(R u96 Z1509 96),Z4165,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2317⟩,⟨⟨Z315,(R u57 Z3116 57),Z315,Z315⟩,⟨Z1034,Z3879,Z1034,Z1034⟩,(R u96 Z1636 96),(R u107 Z2421 107)⟩,⟨⟨(R u44 Z536 44),(R u96 Z3309 96),(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R u120 Z1202 120),Z3965,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1860,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3508,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1384,Z4047,Z1384,Z1384⟩,Z2039,Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2901 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3773,Z921,Z921⟩,Z1534,Z2341⟩,⟨⟨(R u1 Z386 1),Z3198,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z3902,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1682 65),Z2471⟩,⟨⟨(R Z579 u108 108),Z3341,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1252 121),Z3983,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1904 u69 69),Z2638⟩,⟨⟨Z746,Z3563,Z746,Z746⟩,⟨Z1411,Z4070,Z1411,Z1411⟩,(R u44 Z2118 44),Z2760⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,Z3805,Z950,Z950⟩,(R u96 Z1567 96),Z2367⟩,⟨⟨Z443,Z3242,Z443,Z443⟩,⟨(R u70 Z1103 70),Z3924,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1731 100),(R u57 Z2505 57)⟩,⟨⟨Z622,Z3390,Z622,Z622⟩,⟨(R Z1295 u58 58),Z4005,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1946 70),Z2675⟩,⟨⟨(R u1 Z806 1),Z3595,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1442,Z4115,Z1442,Z1442⟩,(R (R Z2168 u105 105) u122 122),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u44 Z3069 44),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z989,Z3854,Z989,Z989⟩,(R u96 Z1619 96),Z2390⟩,⟨⟨(R Z496 u43 43),(R (R Z3290 u32 32) u56 56),(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1148 71),Z3943,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u107 Z1789 107),Z2548⟩,⟨⟨(R u70 Z664 70),Z3458,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1351,Z4026,Z1351,Z1351⟩,Z1979,Z2700⟩,⟨⟨Z849,Z3645,Z849,Z849⟩,⟨(R Z1476 u125 125),Z4142,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u44 (R (R Z2248 u36 36) u43 43) 44),(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2887 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,Z3733,Z895,Z895⟩,Z1513,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z3123 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z3883,Z1041,Z1041⟩,Z1640,(R u107 Z2427 107)⟩,⟨⟨(R u44 Z545 44),Z3319,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨(R u57 Z1220 57),Z3969,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1875 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3514,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1391,Z4054,Z1391,Z1391⟩,(R u120 Z2045 120),Z2738⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2906 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3778,Z928,Z928⟩,Z1549,Z2348⟩,⟨⟨(R u65 Z402 65),(R (R Z3207 u122 122) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1076 6),Z3906,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,(R Z2484 u108 108)⟩,⟨⟨Z596,Z3357,Z596,Z596⟩,⟨(R u121 Z1260 121),Z3987,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1914 6),Z2642⟩,⟨⟨(R u96 Z771 96),Z3570,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1415,Z4075,Z1415,Z1415⟩,Z2124,Z2771⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,Z3816,Z972,Z972⟩,Z1572,Z2372⟩,⟨⟨Z454,Z3247,Z454,Z454⟩,⟨(R u7 Z1118 7),Z3928,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨(R Z630 u69 69),Z3413,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1318 u122 122),Z4011,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1951 70),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u65 Z821 65),Z3606,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1453,Z4120,Z1453,Z1453⟩,(R u107 Z2215 107),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3074 u58 58) u59 59),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,Z3861,Z1001,Z1001⟩,(R u96 Z1623 96),(R Z2404 u43 43)⟩,⟨⟨Z506,(R u120 Z3295 120),Z506,Z506⟩,⟨(R u71 Z1155 71),Z3947,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1835 100),Z2557⟩,⟨⟨(R u70 Z673 70),Z3477,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1368,Z4031,Z1368,Z1368⟩,(R u71 Z1994 71),Z2707⟩,⟨⟨Z860,Z3668,Z860,Z860⟩,⟨(R Z1480 u125 125),Z4147,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2281,(R u120 Z2835 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2840 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z873,Z3690,Z873,Z873⟩,⟨Z1490,Z4153,Z1490,Z1490⟩,Z2299⟩,⟨⟨(R u71 Z308 71),(R (R Z3102 u108 108) u122 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,Z3868,Z1019,Z1019⟩,(R u96 Z1628 96),(R u107 Z2413 107)⟩,⟨⟨(R u107 Z516 107),(R u120 Z3301 120),(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R (R Z1187 u32 32) u56 56),Z3952,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R (R u100 Z1847 100) u108 108),(R Z2566 u58 58)⟩,⟨⟨Z682,Z3488,Z682,Z682⟩,⟨Z1373,Z4039,Z1373,Z1373⟩,(R u71 Z2003 71),Z2721⟩⟩,⟨⟨⟨Z35,(R u120 Z2893 120),Z35,Z35⟩,⟨Z902,Z3756,Z902,Z902⟩,(R u96 Z1519 96),Z2332⟩,⟨⟨Z368,Z3174,Z368,Z368⟩,⟨(R Z1053 u69 69),Z3888,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1655 1),(R u44 Z2446 44)⟩,⟨⟨Z558,Z3327,Z558,Z558⟩,⟨(R u57 Z1231 57),Z3976,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1886,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z727 71),Z3522,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1403,Z4060,Z1403,Z1403⟩,(R u57 Z2070 57),Z2749⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2911 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3786,Z937,Z937⟩,(R Z1558 u32 32),Z2359⟩,⟨⟨Z421,Z3220,Z421,Z421⟩,⟨(R u70 Z1091 70),Z3911,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1720 100),(R u57 Z2490 57)⟩,⟨⟨Z609,Z3378,Z609,Z609⟩,⟨Z1275,Z3998,Z1275,Z1275⟩,(R u6 Z1925 6),Z2647⟩,⟨⟨(R u96 Z784 96),Z3579,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1425,Z4083,Z1425,Z1425⟩,Z2135,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z3036 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z977,Z3825,Z977,Z977⟩,Z1579,Z2379⟩,⟨⟨Z466,(R Z3261 u125 125),Z466,Z466⟩,⟨(R u7 Z1127 7),Z3935,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1775 100),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z644 6),Z3427,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1327,Z4016,Z1327,Z1327⟩,(R u7 Z1968 7),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z832 65),Z3620,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1459,Z4134,Z1459,Z1459⟩,(R (R u107 Z2221 107) u108 108),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2845,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z3706,Z880,Z880⟩,⟨(R Z1502 u32 32),Z4159,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2304⟩,⟨⟨(R u71 Z312 71),(R u57 Z3110 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z3876,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u96 Z1633 96),Z2418⟩,⟨⟨Z529,(R u96 Z3306 96),Z529,Z529⟩,⟨(R u120 Z1196 120),Z3962,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R (R u100 Z1851 100) u108 108),Z2577⟩,⟨⟨(R u7 Z697 7),Z3501,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1378,Z4043,Z1378,Z1378⟩,Z2013,Z2725⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2898 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3760,Z913,Z913⟩,Z1525,Z2336⟩,⟨⟨(R u1 Z379 1),(R Z3181 u58 58),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3899,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2465⟩,⟨⟨(R Z576 u108 108),Z3335,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1246 121),Z3980,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1895,(R Z2620 u59 59)⟩,⟨⟨Z735,Z3546,Z735,Z735⟩,⟨(R u96 Z1407 96),Z4066,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u57 Z2083 57),Z2753⟩⟩,⟨⟨⟨Z188,(R u57 Z2926 57),Z188,Z188⟩,⟨Z947,Z3795,Z947,Z947⟩,(R u96 Z1564 96),Z2363⟩,⟨⟨Z437,(R Z3233 u59 59),Z437,Z437⟩,⟨(R u70 Z1099 70),Z3921,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,(R u57 Z2499 57)⟩,⟨⟨Z616,Z3385,Z616,Z616⟩,⟨(R Z1292 u58 58),Z4002,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1940 70),Z2662⟩,⟨⟨(R u1 Z798 1),Z3589,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1434,Z4088,Z1434,Z1434⟩,(R (R Z2165 u105 105) u108 108),Z2786⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z3040 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z3837,Z981,Z981⟩,(R u96 Z1616 96),Z2384⟩,⟨⟨Z474,Z3267,Z474,Z474⟩,⟨(R u71 Z1142 71),Z3939,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u107 Z1783 107),Z2541⟩,⟨⟨(R u6 Z653 6),Z3445,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1346 u59 59),Z4023,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1976 7),(R u120 Z2691 120)⟩,⟨⟨Z840,Z3641,Z840,Z840⟩,⟨Z1466,Z4139,Z1466,Z1466⟩,(R u44 Z2239 44),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2850,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z3712,Z889,Z889⟩,⟨(R u96 Z1510 96),Z4166,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3117 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z3880,Z1035,Z1035⟩,(R u96 Z1637 96),Z2422⟩,⟨⟨(R u44 Z537 44),(R u120 (R u96 Z3310 96) 120),(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3966,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1866,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3509,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1385,Z4048,Z1385,Z1385⟩,(R u120 Z2040 120),Z2732⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2902 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3774,Z924,Z924⟩,Z1545,Z2343⟩,⟨⟨Z391,Z3204,Z391,Z391⟩,⟨(R u6 Z1071 6),Z3903,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1685 65),Z2476⟩,⟨⟨Z580,Z3351,Z580,Z580⟩,⟨(R u121 Z1255 121),Z3984,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1905,Z2639⟩,⟨⟨Z752,Z3564,Z752,Z752⟩,⟨(R u96 Z1412 96),Z4071,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u44 Z2119 44),Z2761⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2936 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3806,Z951,Z951⟩,(R u96 Z1569 96),Z2368⟩,⟨⟨Z448,Z3244,Z448,Z448⟩,⟨Z1105,Z3925,Z1105,Z1105⟩,(R u100 Z1733 100),(R u57 Z2506 57)⟩,⟨⟨Z625,Z3403,Z625,Z625⟩,⟨Z1307,Z4006,Z1307,Z1307⟩,(R u70 Z1947 70),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z808 1),Z3596,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1450,Z4116,Z1450,Z1450⟩,(R (R Z2169 u108 108) u122 122),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3070,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z998,Z3858,Z998,Z998⟩,(R u96 Z1620 96),Z2392⟩,⟨⟨Z501,(R u120 Z3292 120),Z501,Z501⟩,⟨(R u71 Z1150 71),Z3944,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1826 100),Z2551⟩,⟨⟨(R u70 Z667 70),Z3469,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1354,Z4027,Z1354,Z1354⟩,(R u71 Z1988 71),Z2703⟩,⟨⟨Z854,Z3651,Z854,Z854⟩,⟨(R Z1477 u125 125),Z4144,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2276,(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2888 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3735,Z896,Z896⟩,Z1514,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3124 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1043,Z3884,Z1043,Z1043⟩,(R u1 Z1644 1),Z2432⟩,⟨⟨Z548,Z3320,Z548,Z548⟩,⟨(R u57 Z1223 57),Z3970,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2594⟩,⟨⟨(R u71 Z720 71),Z3515,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1395,Z4055,Z1395,Z1395⟩,(R u100 Z2048 100),Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2907 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3780,Z929,Z929⟩,Z1550,Z2351⟩,⟨⟨(R u65 Z405 65),(R Z3208 u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z3907,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,Z2485⟩,⟨⟨Z599,Z3372,Z599,Z599⟩,⟨(R u121 Z1261 121),Z3988,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1915 6),Z2643⟩,⟨⟨Z772,Z3572,Z772,Z772⟩,⟨Z1417,Z4076,Z1417,Z1417⟩,Z2126,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z3026 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z973,Z3817,Z973,Z973⟩,Z1573,Z2374⟩,⟨⟨Z457,Z3257,Z457,Z457⟩,⟨(R u7 Z1120 7),Z3929,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1758,(R u121 Z2522 121)⟩,⟨⟨Z633,Z3415,Z633,Z633⟩,⟨(R Z1319 u122 122),Z4012,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1952,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z824 65),Z3608,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1454,Z4121,Z1454,Z1454⟩,(R (R u107 (R Z2217 u105 105) 107) u108 108),Z2796⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3087,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z3862,Z1002,Z1002⟩,(R u96 Z1624 96),(R u107 Z2409 107)⟩,⟨⟨(R u107 Z507 107),(R u96 Z3297 96),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1156 71),Z3948,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1837 100),Z2560⟩,⟨⟨(R u70 Z674 70),Z3479,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1369,Z4032,Z1369,Z1369⟩,(R u71 Z1997 71),Z2710⟩,⟨⟨Z863,Z3670,Z863,Z863⟩,⟨Z1481,Z4148,Z1481,Z1481⟩,Z2283,(R u120 Z2836 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455912 ok2455912)
