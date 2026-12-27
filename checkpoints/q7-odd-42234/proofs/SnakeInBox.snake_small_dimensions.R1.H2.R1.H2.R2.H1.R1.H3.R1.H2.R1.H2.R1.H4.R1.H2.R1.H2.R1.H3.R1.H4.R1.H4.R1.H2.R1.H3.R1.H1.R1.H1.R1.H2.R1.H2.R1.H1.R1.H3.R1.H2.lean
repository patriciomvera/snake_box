import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (lf 11879686315) (lf 15772278987) (lf 132507057873101)) (node (lf 118209782145171) (lf 11437260579666835947542) (lf 1080978823360118984) (lf 9445818464107209818288)) (node (lf 6375612447) (lf 69823216705583) (lf 15101305037) (lf 3277077)) (node (lf 10846928735012546469922) (lf 5167980613) (lf 1603340847951921188) (lf 3244363))) (node (node (node (lf 147339658756124) (lf 123158187999296) (lf 147339658756124) (lf 147339658756124)) (lf 4228243495) (lf 14027432133) (lf 69826438324303)) (node (lf 119307817394327) (lf 12953526455) (lf 1531274456746983444) (lf 140203773386943)) (node (lf 1318945) (lf 140200551866543) (lf 123710025162959) (lf 3326245)) (node (lf 26940786663461) (lf 56630687883331) (lf 130857454854310) (lf 3473751))) (node (node (lf 82814444134824463330082835) (lf 62126769446959) (lf 7449731143) (lf 131407411994799)) (node (lf 102815008792731) (lf 11584834534455803985946) (lf 6510288983) (lf 3187075)) (node (lf 123708011454621) (lf 11806208975238779502624) (lf 12986944728738600517664) (lf 3359031)) (node (lf 8560118009301034123428) (lf 1646665) (lf 128108608430249) (lf 3424615))) (node (node (lf 47830433718291) (lf 1080961229026328744) (lf 62128917192783) (lf 13577312605488242360368)) (node (lf 6241394717) (lf 12953559227) (lf 14967087259) (lf 3211529)) (node (lf 93469629776035) (lf 9445602263833815416992) (lf 9445746397716005126304) (lf 3547567)) (node (lf 102816082649251) (lf 7969930299079227113608) (lf 130857723322538) (lf 3473779)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 5436448843) (lf 130307833036972)) (node (lf 963870386419851410) (lf 105015642742935) (lf 680003) (lf 679987)) (node (lf 6375858207) (lf 106115691405495) (lf 53332690001999) (lf 3424537)) (node (lf 127004935774371) (lf 112713432342723) (lf 1892455) (lf 3211601))) (node (node (node (lf 13691617436) (lf 1753174) (lf 13691617436) (lf 13691617436)) (lf 11879702695) (lf 15906480325) (lf 110620845065368920025317422)) (node (lf 119307817394325) (lf 106115288719513) (lf 52232641470535) (lf 1153061708313116862)) (node (lf 53330676293663) (lf 7084410014100092207262) (lf 14967038159) (lf 3457321)) (node (lf 31339370061861) (lf 113812943986883) (lf 130857387475110) (lf 3408225))) (node (node (lf 84672462880915) (lf 11215908654132681343016) (lf 14966989007) (lf 140203773452463)) (node (lf 12550643867) (lf 104466222637226) (lf 6510288969) (lf 3260675)) (node (lf 1008911880453079192) (lf 106115691323553) (lf 141302345490653) (lf 3522871)) (node (lf 8560118009301034107016) (lf 99135754527527676485877828) (lf 128108541313192) (lf 3441003))) (node (node (lf 47832446984211) (lf 3691405347) (lf 62128917192777) (lf 132507192107217)) (node (lf 10537361557) (lf 12685107357) (lf 14899970202) (lf 3260685)) (node (lf 1315075283132653602) (lf 5570601027) (lf 876643) (lf 3490115)) (node (lf 837765199746654370) (lf 8560262142083443753096) (lf 1941613) (lf 3449251)))) (node (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 5436448837) (lf 69826572574827)) (node (lf 31338296188951) (lf 855785096552431766) (lf 6241853523) (lf 25502122044)) (node (lf 14966595743) (lf 106115691372719) (lf 69825498701855) (lf 3244315)) (node (lf 100617059360931) (lf 13691846853) (lf 13208364209916567371814) (lf 3391829))) (node (node (node (lf 1695919) (lf 1884262) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 5436465227) (lf 132507192090799)) (node (lf 7969822186296669536392) (lf 12416524441) (lf 12617969311018801217558) (lf 141304358904001)) (node (lf 10625612834976808796184) (lf 9371810785588483047582) (lf 17114587295) (lf 3244331)) (node (lf 89464347826477860678565896) (lf 127007486189767) (lf 7047274537) (lf 3375461))) (node (node (lf 1946361877) (lf 106114751783081) (lf 16040714443) (lf 9372026984762365821102)) (node (lf 12550627475) (lf 1548349) (lf 123709622509769) (lf 3350935)) (node (lf 2885984291) (lf 141300197728417) (lf 141302345490593) (lf 3440955)) (node (lf 58827831894059) (lf 128106595147973) (lf 13355938164705535475754) (lf 3375473))) (node (node (lf 87421443301523) (lf 11289668611578869858322) (lf 114912858317001) (lf 132507057856689)) (node (lf 14832378013) (lf 1564735) (lf 1810525) (lf 3211535)) (node (lf 11611218085) (lf 97322144410151951708749891) (lf 6913024067) (lf 3375433)) (node (lf 3020251173) (lf 113813212455107) (lf 7315742797) (lf 3391869)))) (node (node (node (node (lf 110512261243017) (lf 1490998) (lf 110512261243017) (lf 110512261243017)) (lf 4228259887) (lf 14027432139) (lf 69826572574799)) (node (lf 84628054252200188107210760) (lf 35737953558553) (lf 1531274456747098180) (lf 210015244501054)) (node (lf 12819095703) (lf 140200686117023) (lf 15101321431) (lf 3277089)) (node (lf 819750800968704162) (lf 47834058006599) (lf 131407277777063) (lf 3539285))) (node (node (node (lf 1812111379) (lf 1966192) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 5302214727) (lf 140203907735759)) (node (lf 32437539397651) (lf 33539064487979) (lf 118761685827734) (lf 141304291786944)) (node (lf 123705863954585) (lf 35738222010401) (lf 1843297) (lf 3211569)) (node (lf 97318121808009) (lf 127008023109831) (lf 7584161833) (lf 3506533))) (node (node (lf 10537312403) (lf 132503030833321) (lf 8781650092566125297862) (lf 62129856946257)) (node (lf 1946378261) (lf 4094124061) (lf 123159866687640) (lf 3514795)) (node (lf 3422904355) (lf 9445602264933595545776) (lf 123709890896033) (lf 3375425)) (node (lf 102816082665643) (lf 128107668906181) (lf 131407546245291) (lf 3482023))) (node (node (lf 118208171548823) (lf 103366442385556) (lf 132505178579145) (lf 132506789224625)) (node (lf 1302559) (lf 69823350956087) (lf 6510321741) (lf 3326223)) (node (lf 56628003282983) (lf 111063963566275) (lf 7315677253) (lf 3490121)) (node (lf 4094009381) (lf 129206375243971) (lf 7584194637) (lf 3506557))))) (node (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (lf 11611234469) (lf 15772246211) (lf 132507057873069)) (node (lf 118209782210711) (lf 11437260579666835849238) (lf 1080987069898670284) (lf 9445818464106941382832)) (node (lf 6375596059) (lf 69823216705567) (lf 15101304989) (lf 3227927)) (node (lf 10847144907794660253730) (lf 5167980613) (lf 1603338648525766692) (lf 3293515))) (node (node (node (lf 1417373) (lf 128655746220096) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 14832771277) (lf 69826438324271)) (node (lf 119307280507017) (lf 12416639145) (lf 1761367) (lf 140754603065566)) (node (lf 35736342749213) (lf 140200551866527) (lf 140202833862871) (lf 3227943)) (node (lf 31338833174565) (lf 56630687948871) (lf 1071984270166769830) (lf 3490135))) (node (node (lf 10134659219) (lf 35737416605737) (lf 7449862223) (lf 140203773485263)) (node (lf 10671595675) (lf 11584834533905444192282) (lf 5973401673) (lf 3195139)) (node (lf 123708011454617) (lf 11806208975238511067168) (lf 12986944728738600452128) (lf 3408183)) (node (lf 8560081976655523119240) (lf 44535120453701) (lf 132506789159081) (lf 3457383))) (node (node (lf 30238650343447) (lf 1080969475564880044) (lf 53331750395977) (lf 13577312604388730732592)) (node (lf 4093878293) (lf 106115557187757) (lf 14832722075) (lf 3178765)) (node (lf 1351717) (lf 1597507) (lf 9445746397715736690848) (lf 3391811)) (node (lf 129204361715875) (lf 8560226109437932765320) (lf 1071986469458493610) (lf 3506547)))) (node (node (node (node (lf 1597587) (lf 109961363914776) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 5167996997) (lf 131957301805228)) (node (lf 1253401) (lf 104465954168998) (lf 679955) (lf 203416228479026)) (node (lf 10805829787) (lf 106115691405487) (lf 69825498701911) (lf 3490073)) (node (lf 100617059377319) (lf 112163609419970) (lf 61029942616135) (lf 3244369))) (node (node (node (lf 148439304618014) (lf 1835104) (lf 148439304618014) (lf 148439304618014)) (lf 12819243183) (lf 15906611405) (lf 132507192090855)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 12617996333166656897094) (lf 1153061708313116862)) (node (lf 35736342732825) (lf 9371810785588751548590) (lf 17114587351) (lf 3522857)) (node (lf 57727649128485) (lf 118210990497987) (lf 1908841) (lf 3440993))) (node (node (lf 1220629) (lf 11216124826914795126824) (lf 16040730831) (lf 9372026984762366017742)) (node (lf 102815008776339) (lf 104466222637210) (lf 6510288921) (lf 3285391)) (node (lf 1008911880453062808) (lf 141300197744801) (lf 123710025212065) (lf 3178809)) (node (lf 1400875) (lf 99135754527523827993837576) (lf 131957033337000) (lf 3457387))) (node (node (lf 47832447049751) (lf 3691405331) (lf 12396644407632502292552) (lf 141303419363561)) (node (lf 12684861595) (lf 12953559213) (lf 122060556288154) (lf 3293453)) (node (lf 95119098552483) (lf 5033746499) (lf 811075) (lf 3162439)) (node (lf 1053937981860438178) (lf 1663051) (lf 7584194667) (lf 3187075)))) (node (node (node (node (lf 40134926082057) (lf 105565330604086) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 6241787981) (lf 62129856929839)) (node (lf 31338296188949) (lf 104465886920854) (lf 6241804357) (lf 69826438225983)) (node (lf 10671579287) (lf 106115691372703) (lf 69825364418639) (lf 3277083)) (node (lf 127005338427555) (lf 1630279) (lf 13208337187768711561254) (lf 3424597))) (node (node (node (lf 13825851550) (lf 131957099724906) (lf 13825851550) (lf 13825851550)) (lf 12819226791) (lf 5436465223) (lf 140203907735783)) (node (lf 7969822190145161576584) (lf 106115288604825) (lf 119311441649815) (lf 141304358772929)) (node (lf 10625756950164884652056) (lf 9371806279240076607646) (lf 140202699579599) (lf 3309867)) (node (lf 97318121824421) (lf 127008023060679) (lf 62129454243913) (lf 3391845))) (node (node (lf 1243008891927830546) (lf 132503030849705) (lf 14966972615) (lf 9372026984762097385646)) (node (lf 837756402579759250) (lf 35738222026797) (lf 123709622509721) (lf 3416479)) (node (lf 3422855203) (lf 106115288670369) (lf 123709890961617) (lf 3522875)) (node (lf 58827831861283) (lf 119311039013063) (lf 13355929156955920744490) (lf 3408241))) (node (node (lf 100615582834835) (lf 12684927125) (lf 123709085573321) (lf 141303419347153)) (node (lf 14832345237) (lf 35738356244535) (lf 6510321741) (lf 3244303)) (node (lf 94569275629730) (lf 13356277955) (lf 6913024035) (lf 3408201)) (node (lf 3288703013) (lf 13893214411) (lf 7315742765) (lf 3416479)))) (node (node (node (node (lf 11275534473) (lf 105565599039546) (lf 11275534473) (lf 11275534473)) (lf 7449485359) (lf 13758980293) (lf 69826572574767)) (node (lf 84628054252200188107194376) (lf 31339772715033) (lf 1531274456747098132) (lf 1720444884026638398)) (node (lf 14966579351) (lf 105015911309487) (lf 15101321423) (lf 3178789)) (node (lf 1035923583082487970) (lf 56630151028807) (lf 128108608413863) (lf 3359063))) (node (node (node (lf 3422724115) (lf 2080894) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 6375989323) (lf 140203907735727)) (node (lf 32437673615379) (lf 34638576115755) (lf 999917878962077846) (lf 141304291655872)) (node (lf 123708011454623) (lf 35738221944865) (lf 53332690051153) (lf 3309873)) (node (lf 128104984289445) (lf 963883583378350274) (lf 7047028777) (lf 3539301))) (node (node (lf 10537345173) (lf 132504104607917) (lf 1712209) (lf 62129856913489)) (node (lf 4093878299) (lf 4362575917) (lf 119311374549144) (lf 3547567)) (node (lf 11208532131) (lf 9445602264933595545760) (lf 9445746397716005191888) (lf 3408193)) (node (lf 129204361732267) (lf 128106595131529) (lf 130307900137643) (lf 3359091))) (node (node (lf 118209782161559) (lf 1499191) (lf 132506252353741) (lf 9445818464107210014928)) (node (lf 2214846491) (lf 69823350956079) (lf 6510321693) (lf 3522835)) (node (lf 56628540153895) (lf 1613893) (lf 7315726405) (lf 3539273)) (node (lf 7315234853) (lf 15772262603) (lf 7584194605) (lf 3539325))))) (node (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (lf 12684992683) (lf 1053955576194228418) (lf 131957302051020)) (node (lf 819742003801809042) (lf 11437260579116744491030) (lf 1080987069898670280) (lf 9445818463007429755056)) (node (lf 4228112407) (lf 69823216672815) (lf 123160135041180) (lf 3277079)) (node (lf 96218610196643) (lf 598085) (lf 1603340847549022244) (lf 3342667))) (node (node (node (lf 1679517) (lf 1572928) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 15906513101) (lf 69826438291535)) (node (lf 119309428007063) (lf 12416639129) (lf 52232775721031) (lf 140754603065534)) (node (lf 35736342749209) (lf 140200551833775) (lf 123710025162911) (lf 3309863)) (node (lf 57727112241189) (lf 12027664488512367419458) (lf 127558852591782) (lf 3277151))) (node (node (lf 10403094675) (lf 62126769446957) (lf 14027448523) (lf 140203773485231)) (node (lf 102814874558611) (lf 103916399583387) (lf 5973401625) (lf 3219847)) (node (lf 864779649745649816) (lf 106115691421857) (lf 12986944727638820388896) (lf 3424567)) (node (lf 8560118005452542083208) (lf 44535120437257) (lf 131957033582792) (lf 3359083))) (node (node (lf 47830836387863) (lf 1080969475564880040) (lf 62127843418185) (lf 132507192107241)) (node (lf 6241624093) (lf 106115557187741) (lf 14899970250) (lf 3195149)) (node (lf 2751766563) (lf 4765294659) (lf 9445746396616225063072) (lf 3424579)) (node (lf 129205167055019) (lf 8560262138234951729288) (lf 129758144315562) (lf 3539315)))) (node (node (node (node (lf 1597603) (lf 1245208) (lf 1597603) (lf 1597603)) (lf 15906218149) (lf 6241755211) (lf 1957999)) (node (lf 18143619768341) (lf 104465954168982) (lf 5839151171) (lf 25502253148)) (node (lf 10805829783) (lf 106115691405471) (lf 53332690001951) (lf 3522841)) (node (lf 127005338443943) (lf 13423386818) (lf 61029942616103) (lf 3342673))) (node (node (node (lf 1433759) (lf 128658296356966) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 8707854109071898132676) (lf 140203907735787)) (node (lf 7969714099905612644488) (lf 12953526441) (lf 103366625961301253300994070) (lf 140203706269886)) (node (lf 53330676293661) (lf 9371810785588751548574) (lf 14967038111) (lf 3162411)) (node (lf 89464347826477860678582308) (lf 127007083520195) (lf 7584161895) (lf 3490145))) (node (node (lf 1677893651) (lf 106114751783085) (lf 13893198023) (lf 9372026984762366017710)) (node (lf 10671579283) (lf 103366643761306) (lf 5973286937) (lf 3293443)) (node (lf 1335331) (lf 141300197728441) (lf 141302345490641) (lf 3359035)) (node (lf 58827026571307) (lf 99135754527527676485877768) (lf 1925227) (lf 3285391))) (node (node (lf 10256632915856673923090) (lf 3959840803) (lf 12396716465226540220488) (lf 141303419347177)) (node (lf 14832345243) (lf 12953559197) (lf 14765605018) (lf 3326221)) (node (lf 11342749859) (lf 5570617411) (lf 811043) (lf 3227975)) (node (lf 1417261) (lf 1486230763086635074) (lf 7584194667) (lf 3219847)))) (node (node (node (node (lf 145138219417609) (lf 123157516910646) (lf 145138219417609) (lf 145138219417609)) (lf 3288719403) (lf 7315529805) (lf 69826572574823)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 6241853509) (lf 210015244632158)) (node (lf 12819095707) (lf 140200686117047) (lf 69825364418591) (lf 3178785)) (node (lf 127005875298467) (lf 47833655337027) (lf 13208364209366475784230) (lf 3473749))) (node (node (node (lf 1204243) (lf 1917034) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 6376005711) (lf 132507192058063)) (node (lf 7969822190145161560200) (lf 1531963) (lf 122060287959238) (lf 141303419248833)) (node (lf 88521357631641) (lf 1581121) (lf 140202699579551) (lf 3457325)) (node (lf 128104447402149) (lf 127007486173379) (lf 62129454243881) (lf 3424613))) (node (node (lf 86321931657363) (lf 132504104607919) (lf 16040714439) (lf 9372022478413690945710)) (node (lf 1286173) (lf 4362575931) (lf 119311441666201) (lf 3449251)) (node (lf 6644080675) (lf 141300197630113) (lf 141302345474265) (lf 3277117)) (node (lf 10994520702001000833058) (lf 128107668906183) (lf 13355938164155175485482) (lf 3441009))) (node (node (lf 118207768879251) (lf 1548453) (lf 132505178595529) (lf 141303419314385)) (node (lf 14832607389) (lf 35738356244511) (lf 794717) (lf 3260687)) (node (lf 1368103) (lf 13624713411) (lf 7181459523) (lf 3424585)) (node (lf 4094042157) (lf 129206509478091) (lf 7315742797) (lf 3441021)))) (node (node (node (node (lf 13423018121) (lf 128655343566906) (lf 13423018121) (lf 13423018121)) (lf 3154468903) (lf 14832738507) (lf 69826438324327)) (node (lf 88520954929301) (lf 35737953443865) (lf 1531272257321074708) (lf 141304358887647)) (node (lf 14966841503) (lf 105015911309471) (lf 17114603743) (lf 3195173)) (node (lf 1035927981531652258) (lf 56630687899719) (lf 131407143297191) (lf 3408215))) (node (node (lf 3422740499) (lf 35737416622121) (lf 7449731147) (lf 140203773485287)) (node (lf 1270031589472165906) (lf 11584834534455804051498) (lf 122060220711062) (lf 141303352131776)) (node (lf 106113677893785) (lf 11806208975238779568176) (lf 53332690018337) (lf 3162419)) (node (lf 101716705222793) (lf 1035941177416278210) (lf 132506789404873) (lf 3359079))) (node (node (lf 85772108734610) (lf 132504104607913) (lf 53331750412361) (lf 13577312605488510992464)) (node (lf 2214830101) (lf 4362575901) (lf 123159866572952) (lf 3383707)) (node (lf 11476967587) (lf 9445602264933595480224) (lf 8302034753247350751392) (lf 3440961)) (node (lf 129204227498147) (lf 128107668971721) (lf 131407411765419) (lf 3391859))) (node (node (lf 100615985488019) (lf 31339772796951) (lf 132506252353737) (lf 9445818464107210014896)) (node (lf 2214846487) (lf 69823350956063) (lf 761933) (lf 3178773)) (node (lf 56628540137507) (lf 5167947843) (lf 7315431461) (lf 3162443)) (node (lf 7315365933) (lf 13893198019) (lf 893005) (lf 3359103))))) (node (node (node (node (node (lf 141841429446674) (lf 3506559) (lf 141841429446674) (lf 141841429446674)) (lf 15906218155) (lf 1679437) (lf 131957302050988)) (node (lf 963857191877664914) (lf 105015777091735) (lf 712787) (lf 811091)) (node (lf 6375596055) (lf 69823216672799) (lf 1826911) (lf 3408153)) (node (lf 100616656707747) (lf 630853) (lf 1603340847951675428) (lf 3178833))) (node (node (node (lf 1679533) (lf 1638472) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 14832738501) (lf 69826438291503)) (node (lf 88520954912905) (lf 106115288719529) (lf 52232775720983) (lf 140754602934462)) (node (lf 53328528793625) (lf 140200551833759) (lf 140202833862815) (lf 3424553)) (node (lf 31339370061863) (lf 12027736546106405347394) (lf 1071984270166769830) (lf 3318163))) (node (node (lf 10403111059) (lf 62126769446953) (lf 14027448519) (lf 140203773452495)) (node (lf 10537361555) (lf 105015911211163) (lf 53332287348809) (lf 3227907)) (node (lf 1008911880453079196) (lf 141300197744829) (lf 123710025212113) (lf 3473719)) (node (lf 8560118009301034123400) (lf 57729796874249) (lf 131957033582760) (lf 3391851))) (node (node (lf 47832447000599) (lf 3959873587) (lf 62128917192781) (lf 141303419363565)) (node (lf 10805813403) (lf 12685107373) (lf 122060556288154) (lf 3244301)) (node (lf 3020234789) (lf 5033730115) (lf 843875) (lf 3457347)) (node (lf 129205167022243) (lf 8560262142083443769480) (lf 130857655943338) (lf 3252619)))) (node (node (node (node (lf 13020446866) (lf 1376296) (lf 13020446866) (lf 13020446866)) (lf 15906349229) (lf 7315497035) (lf 62129856929895)) (node (lf 31337759301653) (lf 101167352037526) (lf 5839151123) (lf 25502253116)) (node (lf 12819112095) (lf 140200686117051) (lf 69825498701903) (lf 3195163)) (node (lf 127005875314855) (lf 13691822274) (lf 13208364209916567371846) (lf 3375445))) (node (node (node (lf 1695903) (lf 131956831289446) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 1695823) (lf 132507192090831)) (node (lf 7969822190145161576596) (lf 12953526425) (lf 12617996333166656897046) (lf 141304358904033)) (node (lf 53330676293657) (lf 9371810785588751483038) (lf 17114587343) (lf 3195179)) (node (lf 89464347826477860678582280) (lf 118211393167559) (lf 7047274569) (lf 3514795))) (node (node (lf 1946329107) (lf 132503030849709) (lf 14966972619) (lf 8855513644349823500462)) (node (lf 12550660251) (lf 104466155389082) (lf 53332287234073) (lf 3326211)) (node (lf 2617548835) (lf 106115557105825) (lf 123710025113761) (lf 3391803)) (node (lf 58827831877675) (lf 99135754527527676485861384) (lf 13355938164705535475786) (lf 3342703))) (node (node (lf 10256777031044749778962) (lf 3959840787) (lf 12396716473473078771788) (lf 132507057856721)) (node (lf 10805813397) (lf 864795044787617948) (lf 14899822746) (lf 3162383)) (node (lf 11611185315) (lf 6644359235) (lf 7181492323) (lf 3342663)) (node (lf 3288703019) (lf 1486246156383649867) (lf 893035) (lf 3375485)))) (node (node (node (node (lf 145140366901257) (lf 128655075131446) (lf 145140366901257) (lf 145140366901257)) (lf 3288719399) (lf 6241755205) (lf 62129856897071)) (node (lf 84628054252196339615170568) (lf 35737953558569) (lf 6241689621) (lf 210015244632126)) (node (lf 14966579355) (lf 140200686117039) (lf 12913153249393488019486) (lf 3211553)) (node (lf 127005875364007) (lf 56629748359235) (lf 131407277777095) (lf 3490133))) (node (node (node (lf 1543675923) (lf 139653681234026) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 7449747535) (lf 132507192058031)) (node (lf 1269787) (lf 34638710399027) (lf 122060287959190) (lf 141304291786976)) (node (lf 106113677910169) (lf 35738356260897) (lf 9371954918370892693662) (lf 3178801)) (node (lf 128105521160359) (lf 127008023044291) (lf 7584161865) (lf 3457381))) (node (node (lf 10268876947) (lf 106114751766697) (lf 16040845519) (lf 1974385)) (node (lf 2214830107) (lf 4094124077) (lf 123709622395033) (lf 3482023)) (node (lf 2886000675) (lf 7121298999747529801888) (lf 123709890961569) (lf 3350935)) (node (lf 10994736874783114616866) (lf 128107132035269) (lf 131407546245323) (lf 3457393))) (node (node (lf 100615985504407) (lf 1351829) (lf 132506252353743) (lf 141303419314353)) (node (lf 8117414157133615939732) (lf 69823350956091) (lf 6510321693) (lf 3293455)) (node (lf 56627600613411) (lf 13624729795) (lf 7181459491) (lf 3457353)) (node (lf 7315267629) (lf 13758980291) (lf 925805) (lf 3473789)))) (node (node (node (node (lf 13423149193) (lf 1523770) (lf 13423149193) (lf 13423149193)) (lf 7449468971) (lf 15906480331) (lf 61030076833839)) (node (lf 119307280507029) (lf 1405158271937216536) (lf 1531274456344330260) (lf 141304358756543)) (node (lf 8191210140627843104918) (lf 140200551866551) (lf 15101321375) (lf 3309861)) (node (lf 1384489) (lf 56630151012419) (lf 130857454854342) (lf 3424599))) (node (node (lf 5570256915) (lf 62125695688745) (lf 6375989319) (lf 131407411994831)) (node (lf 87421711769747) (lf 11584834534455804051482) (lf 1777753) (lf 3162371)) (node (lf 123705863938201) (lf 11806208975238779568160) (lf 12986944728738600517712) (lf 3195187)) (node (lf 6789194545579406164104) (lf 1035945575865442498) (lf 132506789404841) (lf 3408231))) (node (node (lf 1237015) (lf 864788446912544936) (lf 62127843434569) (lf 13577312605488510992432)) (node (lf 4093911069) (lf 11658630518499585654812) (lf 14967087307) (lf 3178761)) (node (lf 11476983971) (lf 9445602264933327044768) (lf 9445746397716005191840) (lf 3522881)) (node (lf 129205167038635) (lf 8560262142083443769540) (lf 130857723322570) (lf 3424627))) (node (node (lf 118208171532435) (lf 11437260579666835947558) (lf 1008921229322191048) (lf 8892402629997261095088)) (node (lf 4228128799) (lf 69823216705591) (lf 761885) (lf 3227925)) (node (lf 56628540203047) (lf 565315) (lf 1603340847951921220) (lf 3195211)) (node (lf 90673421238059478307651620) (lf 129206509461699) (lf 892973) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180430180288ddf1bbc01549cf840e07aa4e6c225044609fa183c3071397144434c45178a2e00aa375c0210f4e1baa4e4c6870afd271e2f6868e884b19f421286828e731fc43ce46c38d86001a362c24900421b1439c49c5803202aa4e1c15f059127063fe865e937f18f435649bd8c1a167a4ddc17d0ae616424dcc61d0d2926de236885590aa00aa4dac507096926ce29586ac92b717dc4d747bd92b61ef24d8c6b508fa1a0a4d7c65f0d1e26b63f887d2935705d402f82908c0f0b3c16480eb10c9181630280270c0d1dae3f5876a9353063c14549a7831e242a4d2c26705fe0afa4d1c84d0d2e204e17b8812865b0654149432b865a00b419549a18fea1eac27d869101be150244bc3070f83145434c434d912e1f021a3c34d068e0a2a4cfc4690c1e16cc2f6865c933b130449c499b862601dc1464823903a0b544114999852e265e133899585e609fa3eec7dd0d1521ee2b7887a9327094c31d868293230c9c353498f8ace15a441646ef8fd61bba4c6c3750809262e2c787a50afd1c1635686a3061e1af2036c02b00da1bd43e687049313023449849878bde1a324c2c2470cc5260e2d6857e92ff17dc4bf47938fd21e4a4c0c5f7090e130c4bfc3851087210c24c497b848e16e432f47b58fd21ed2384c7e90e11257e4bd8804919717dc465895f0d191dd63f4877492fb15bc30e895091db183447647498ec21d224bdc7c30b1d24ae0058047125525e631e86a292ef0e14250497585660d5a4b9c4ab0b1e1e863e187a0929f131c4a74971929a1a524b7c1890b4125b6178828a92d70e4c25547d78fb21f5a4b4c2f70d2d1bce379802a92cf183434047ad8f5e1eb24b2c5ed0d19258e00580d11255258644085d092bf224c3f7495d8cba1ff63fe895b8ffe1f424acc8e50d29255e2a0869112ab1fc43d449538c1e15bc2c74937872624da19bc3370a812506265894092a305ec2c8494f88d214fa369c17b0d16164436987dc8e8b1fa43a2494d9006252e3f487c0929301ec15480b2928f01ec0594869890e0e741c284ab10d212624a2c2d10d21250e2618930914322844984941825e150249fc067095d24f6123865e9277183433f4939890e126249bc60d0b1d24d630886949267234c2c04931890e126a497c1950b5124b60ca85a492571014277475f90120cfc36dc6db0ebd24a630e858e924f142c34a41a18342197a36ac6d50f69249630e859092470a841b04921870615fa48fc067123b0bcc14045f18ad217c41c3857e923717bc34746c38fda1b0a378c6f10055103e2ea85d1081e0fb2371c6e300411e561c2857e8d831e542bf46bf8d821afa48cc39d0955210e4218792922f15fc48ac8430f691df63f5877c92270dd420d838e92230a9c487c18f038d243631b81930b41242e153828a91df0ee4477490988561822482c3b7120a167c25e86370c6a241e0418032920b00341db859f0b4a18dc0cc4903884e0e3a480c451088a1a0a47fc3170d5718ec35548fd862a1a9a47dc2b3028602ca47cc4d70ac523de1d8859e91eb16f42d048f382da23c60c281c48eef1f643bb48ef8c6a167a476c1750b5123ae0ca828e91d30bfc45f48e78d1a239644f87ee91c7234c2c248e185f21a6246fc89909551e7e3f4879e914321a4255479b8ffe1e6a3d2c8930f611be61ce858e886f10d421b46d1855a2282365c02b0da21be228bc6f50d961e9428b48dd85e222fa46dc8d30d2923662fb868c91af0344167472b8db61caa46ac6250d291c9e3f4872691a7227c3d846dd8ffa1b743d8858291a30ecc25c48cf862a228a466c6d50f25232e30a88c98ace163a463c5670b2523162b386150b5a1642461c309051923060c785a0917f142c34c48bd8c8e1a8a45dc3b30b3d1e5e0c78796917308cc0194437886e1a5245bc519096d1ece3f987b28e171ebc3854897912e1a5a291c5230d4d22d616882ca8eb318742ca47418e821ffc3ac48b38d32110c34b470f8fda1c3a458c5f70b5a223a220c4ab08821a52457c6190d2922b612e835e8e530b5434846d78dae1ca2455c5291153100427747f18fe61fc2453c18f051d1b4e36987be914b141c25b48a385420a32450c25d06c11ede20184ee8f2f0a8c14746d98db21e5a3cac49d0f6e1f643ca47918fe61e4244fc7ff0ff9227629584bc8e471f9c391474d8dba1d323bcc6d90ef1226e1d184ab0886163a44cc79f112f1fa44014895876616923b6c7e70ed9224e3ff87bc91230e142c1488f8ace1602446c21503a9222e22a887e9113079c2f348878ad217ac2e848858c56179a441c5690bde173a440c7ef0f8b1ffc3e2487f846e00ca43ec06b00d221e243dc27f0b221d1c3e1c7d90f8521e60be817f108f211c0034877864614d4356487581a213a2439c37f0afd21c636b87b690df019c140486d82f609fa434c8690f3521ae21585de90d31b743c7486786420b3a432c5e10bce083c20f802890c7135425c486184660582378c6f10dcb0084362c6c50dc9217e30785908d7f1afc003485d8806179242dc00700421afc3f586e290b31ffc3a0485590aa1bba42bc207059121563f5878690a71004428c52f09c9213e17082ca909b0bfc34b484b876612d2424c3fd06f1211e01586c30fda1bc2422c6f10055210e34686d58daa1fd2420c3750bbd20fe41885ad107120f641484c11055) (q (ReplayFast.packedGroup 6 0xb3411789ce92db16e42b486110afe25ec3d987d288271a3c34682dd05b6104c54648cb863e0b22462ca950afd14ee274838389de03d420e8028843305d44b641a18bee159c2d6861503421a5410c858f1316232c3df894b082e1ecc3f887d5111e1a3c32e80e503f2008421b853b0f1a0e1423542198c2a068434b82190d2a16b42b385f707061f543e987b50fe2223c2bf868d0d1e105c07281f90f790e0e30a81a10d2a10fc1c18697043204242d685670bee197437786cb0f0e1dbc462857f10e21fdc34684130a7611aa462c43f06ca10441d2850b08d5068630a85ad0ace17dc4018801100a1ed44a587f10fae223c2bf88c503421a3434781f9029e105c07284658dd61c7c0b443838c2a16b42b385f707061a5440188050f6a1f5c4f1857e8707119430a85ad0ace17dc3ea87d30fa21ed43f8889f111e15fc346868f0d2e07e41c180e504321ef63728aac88cb18542d685670bee197432f8465078615fc3d88871113e1fdc34b868d0d1e086455680e503ea1b9210cc6150b5a17dc1108219118a1ef432f4ab38a66191c3564ab18d66148a557c11301092ab621f848d821221121cac48d072a12c242fc56f10bd2aae31585a0955311ec2b24aa784b61a02552c15103e2075a551c79f09612a8628988288ea71d4c3fd4a9f8db21d8a54ec5690e7d2a6e1e8837307152a661bb844d07752a5e4698934952b21c439a4a9386022a4630d8696951f15bc3b04a8d88d62a2e010878c951315a4543c5eb0afd212e268884a94af0a7452b41a9867e06a41a04a8589f62a0e16c869095030b5c2fd868e93131e7c3c98989144d068646285f70342223a53fc21b044606ba53ec2d70d1d29ee26a8a1a94f305ec4ff45738ae605dc2c8441b86ea106c1c547198e3204ca4b5c48712d529de3f8874292bf18941cd895f11a929d624684aa94e7121c255436f86de0e9a538c2f70d3129ae53584e494df15a441a4a6d80260f2a535c11709d929a609887198dd21c62533c1970b5129960c8828a94c71d3c3ad4a618396178252fc4bf107a12dc03d880c94bb18944dd4a5b86060c044224a598bfe1dfa507c267141d295e17b8a5094ab1a6418083030d221a3429f8a2d05ae10543784a53883211fa528c2d5025e0cfa527c5670b62160a526c6d50d1d292e01b848f095d292630e88308e271c4c05e4a478f861cd2220c5130881237e28988df11a928b62878a2c86fb1bbc1be88448137014404d4a458b7a22ea1bec6e306fa1b0a521c3ed0ece2112520c3b30b5128fe2858a26947b122424586c289e71bbc42286f30d8e1b8c279837c9477057c0f44a398e8620041408699114b017c4524a378e7a1ec42c04a3580f6234626a88d094670ee40194a31816e13a2517c3850b76126434388908e07086c11181ac86fb12241be849880df0a044e6870300dd28b621b853e94570e142c34575891215d439f4a2983ba1782513c487095d2896243873e9447004c1e74a218c56167a50fc611109913ce27b84f30dc92876244848b0d7d118e2798462943701ec25b4a1982f205dc423446388c614fa50bc07b051928563be86e29427099c14b827e94230e744b947118dfe1c42507c2ff050128362b7861d0ec2200434a4a0b888e11fa504c30306021bc2169c6c90e0107fe0b382d30486073c0ff4741848e1d020ffc5f303fd1c0e38186f2940f1f7c3b08800940b13cc501c38709312806363878093ff099c13f49fd8892114c1f349fb85e60b5419e49f983ce181a4fbc46708c21bc24fac5ef102d27ce118823502c127c60c985a893df246c41a492593a2177a434c031089e179c3c181e8902716f42cf47ff8ade24923f2c7e50d321f7c40947eb8fd617bc41b47f38c1e173a3f6c11701a51fae3f188368fd3263c3f3c5ef0afd1f9640d88e110211f8e2b4857e8fc317dc2f788328fbf0bfc34c47dd8cd619b42ef44cf9056203426788268fb7020414647d9840217823e6c02501a51ebe2ef87830c151e9e179829706791e8e20183788f07177c10385e68e83099c179829702f609fc3a0833c8eff059c4474757898621a2010c7570041001e3ab80068e431d5c390402b8f4e00aa366c7a70d991da63d387828dd31f3437446cf8f9a1b3a364c7cd0d911b1e3f386c68e071f9c38146ff8fce1bfa138c7ed04e11d9e3f6877e8e5f1fb4397471d8fda1c72376c7eb0dd91cb63f5872c8e7f1fa439f46f78fd21bda3b0c7f30fb91bee3f986fa8e9f1fcc3a7473d8ffe1cf2020c76100811d4e3b087528e1b1d8438646f58f5e1bd23b2c7af0f450dc63ec837083ff1f640ff468b8fca1a2a3b1c7e30d151cfe3ef868a8e7b1f6c34547358fc21a2a1b8c76706e11bee3b183708def1d941b846f58ed20dc2138c73f04e11bb639e827083ff1cd40ff40418df60102015c6f700551ba637a802a80431bb401046e78dce0082367c6e90041001e36780068d9b1b3400346c98d92001a363c6c7000d232e2d688ca9317159c4c547598ade1d624cdc2a9133523fe35888fe911b07bc446498d883626324f6c019016527ae1dc85a893d315842ad814309b51ff63fe869693cf10042ef49e5827a0d824f1c3c30cb9278620084e493bf100431f85de93bb00641f349db880211623e5c7d90f9527661d984bc93af006405a47c78fe61f1a4eac1b30b41274e0ec823893a3) (ReplayFast.packedGroup 6 0x1ab25f8c23503312fbe4a68b6c83d317942ef823103d10ffe11781e8817300341ff81ea809f140c06184e880831b94361804f0172010244ac5c111292fb6040829297d719243564bad82262eb2595c3b908ee2caa5f4c0c905992e6e2908b9a971f170c5c74be7822a13a2169c2d300a52f9600c83e297c7050c2b14be18c721a8a5efc5c30d092f7603f800e849717a422d867a81c713d428587570982121c4018801100e1e4c3cf87f10f5a24e449884ab0d1a1a44381838701c60e8c2ff8b4a83df07bc1254a53888a294a142c2ff04ce0a125edc071001d2f6634688e511c12f5e100825e8a9f153c0a08bd593a21a025e9c18b12152f464c4854093ef04a44fb4bcf92d223945ad4bcd831207125dfc385177d2f2e0cb85a097931d84400869a92b325644c34a4389ea261c3fb87cb110e220c3eb87f50f6a17bc2b489170be2197432f837f08c208545214bc782b2075a5e2cb5b1787239453847e78ad21f9a5e0c385073a2efe2d7898a977b099c5da4bbb883a10125dcc4f50bee2ede2438bb5956e1a325d9c11906512ec627784e501da034a5d7c0230a092eb602380d297571a9c5c986a297530a641798a509307159c4c14ba7974613bc27280ed174b108c2824ba3888a10642414ba1922613bc27280ed084e14120a4c18b0515051e0a3814901de00640584b9f83ca181a5cec2370c9d2e6e1d784b497330efc5cbc3e507ce10841c74b958456071a5c9c11911152e4600c81c8971f00640e34b8d846a00ca5a0c083096d23b613388ec967f16bc59f496d8b5e2d02437c5eb12d91fa614c886e8c9b17343f4464b8c9600c43264b3f8ace2cfa5bbc5b716ed2626262898894bf132c52f4b358ad22cd2434c45710d124a62b7892894b316c452c47958ad21e52594c63716512e2e31e85a895830a9c5604a3b845a28ea5b2c44d16c92abe0238aae91ef23dc0194b13808e2c4a3ccc70d0f312e2628484aa970f0bc434b4b8585fe27fa5c1c4f513392aee16a8aba9703143c46a4b418ace2d025bfc15d02e50e7e363839f0b1d2df60f385e096f7061c1454b7990e21fdc5b849c9939212625bbc38509ea245a5bac06301312dce2b6814f0b0123d631988f496e313d43464b6f83ea092a5b6c5670b2128fe2608a3e96d7056c0b94b6985f2159c2d8817b069a16425b3c8030f3e289a3fec6110ffa25ea5b2c37707792d8e00480d2820b1a6408284ae96c30b7427f8690870313f41c0849896bf17ec122865e96bb019428a84ae88831e6c44f844096b70b543474b5985b60cf2437c2f910dd2d5e20184e496ab0fac2724b53824e15020dbc293036e0a325a8c125067d2d3e06882cc969b17bc2c04b4b951611b248bc5f7122d210e2f688429693252c2c74a11890e28425a3caf1067d2d1627a89648f2b16dc3ca4b4381a213b24cfc99f09ea1f4c3f88964968313d459fc385122d2cf63b0874310dd2cee05a80b300860222546c3e7151a0fa259cc309167203a44274b3980460c24150827905160b24165815f01ce05cc0d98356966f097433e4b358bd6173a57ac28f15ea0a32531c00b00b91e9e17982670f4e298c15e4b3383ce1792598c2e705d200a2430c5d7041a21843034b2f8d1a1a442fc82d90dc51e562f58794965b10ac07a8028965718d42908458965316fc490c18d0b41118e2fe892088bb118c29f854108ba037c3784b2786321a9a592c649062e1a9253ac47d0d6a1592476c2ff109a23b413f448d825a13dc2a0436586ca29d2075c0eb01a510d621a848c8e07142c29f41ad8ace2c8c0fb870303592c8623e85bd07c51dfe258843f095d07de447877f164106b650c8845035a07dc372470382f21c0c2c84b2382ce2c860b2885a963f0a9c18489a8963b020c1464abf8c822afa58dc63d0d492c663c48b178026288c57583ca962b18ac2ef4b138226021a334c6690ac12c46121816703592c3e2aa84e8961b0d6c1ab86770d6d2c2e30e86968dbf11dc33d40158dbe0052584c2fd0de12c1e27a8938960b100431785de96071394580c4570bbd2bfe321852f0d5903fe07f81010d31098e115826295fb0c7c57dc6ad0cd61a9a57cc07b09a622da57bc31f0d592bd6119819a95e70cf43478af18fe21d6a577c2a902860d5a576c26b09161d82575c43308dd2ba62a2843508d92b9e262893e95cb0c8416445a7831a169a571c62d0d792b8621f858e95bf1c8c0c14add83ca179a56dc2370661219e0f288668733144c1cc84aa95b3184434b4ad786fe1b1a4b3c9670d3125de266897695ab18843774ad3889a16a2568c4fd0d1910f621e836786ce0fb2567c94505951d5603584ae85bf1b3c3aa82de959316d45644acd861e1a9a565c2e105912b26307856f0da52b1e18189ca958b0d0c06f833c81c32b1419f80e101ba24c2562c0e501c624c2561c4d5096d273612089cd0cbd2b060c5831105212afe0f285e092cf22cc28b45798fe215e4346471b8c5629122bcc7910ec215e424c46d7943a1c6c0b441af8ace05ec4ff87430e8e1ecc36b87770f8615fc0d783cf0b2217a411d845b12cd2af62b5856d0d7d2aee12387a695730e1c1bf885a956f1cf43f74ab5822a0ca2556c025004618223d0c4b10f42164a54ac3a10746211a3a4c7490d152a361b983be840b0b2c10282ce8e830b543a049e3843a055c0ea49cf8596))) (q (ReplayFast.packedGroup 6 0x1f7c46987e2931b146c4c6851f198217242768bad187a00ca660c4ed175a00cc640c197052527d641b882f0d4216ac1c683d907a20f5c2de85c319020dec4fa4c8192060e3c48984ed004a009c3f68bad022e002425c85370062115c0cd8c6105420a424facc811075205e41584cb10191f9e40b82ff0fcd20de6608cbd17421ad4481881c8fd720dc3f586d5130d20761ec83d70ab51f9e3f3881c902f205c4fa87e2998332f42de882f197f0dec2d58c99107532f620d838b195b109c2724c99903e209417b8c6a9903207c40c82ff18d520be1c683d70d4220bc3588afb180218ec419c2550d0120be41785ab06f620d42f7864d10e2325440f482f8b7a0e32411c691130e208a30ac82f0c2a1844416482f905e187441947cd8a361162350c6a1195a1f341ba85e518fe210416384ef023a3262544cc91106a2a2441c47cd8f9a320465dc4f106f616ac64fc8350ad2327a65cc7e1192215fa65ac1df0bc932063e68427072216f43508cad06ea0dcc6438cb505e20dec2d58c8109de0b1c42e8c6a996f11640194c818d4232b41ba8373190e32d41bd811d190231fc420862f0065320608e82f1190132d61908323006614bc31c8458996714ac657888b0d4532c6297864313b532be29584b4995b240c3e64cab823200ca434c00d108621a4654c11d0065210e00584031085329e2818028994b1fbc44f8697107532860178ca0993b08dc3514c9988ae00ca350c6a10f9a327426f8c99023a240c00688690065328e2b3891694f31d1440f880f106229e440c4c2d846e30b2650c0310665327e48b883899231ee436c893910511a863e68903190e320c48982f106f61a8464e811d19033244119823705e2320264ec7cd1226240c0058843908613ba62fcc5f0fe91a86005884309de047434f86a10a5614bc28e803304561a0462d484381da045406947cd90861f3448985e5058e13b264dc9e10065210e4218c9b0f99322641d8c891061326e4898c79193200cc43484e4993308dc2ef444f8066113c5a1499f906a209c4158831133e20e264bc0310651262e1ce898a992b1fdc5ad882499270f5c210847e8f9b1f346494c91992200ca3e6c7cd12260bc419084e506f631ee28385ab18db31ec63647cd8f9a324e4898c7905e2324c0198c9109c9324e489885100653246283851b10761a6440087f1106a323e5fd882a950f20ec34c88030f6a20d454388388f9b244c27684e50f9a323a63bc04518ed323e48984e5191e08cc11b8c8305e20dec640c5a91901323e28e852b06f6316e41e8829090e316a3e6c02d0f9a08ac11b8c8706f61a042de8c8e991b011c6468aae991f16ac178869f18d5323663b80b499171f843474c89834220e23e6c38d0722002c3e64c8787ae10841c84c8588421a02177c025004e0bba641c3d106e60e32638c16f042121fe0f08160908731c4421800d06f6244c1c683d109ca047443f803313e20474019832116660bc4640c5ab18d531fe11b822f0bc131c6006838f122600946384c7d8d6a1a0263dc7b1113e1a6441d4c7198e231e608e811509cd31c60048c7098ef03a406944c7904e20a4263882a98eb15bc2c84c73862a3062421c843005e244c004800d071e0094638c0d309d913ae29784ea98df244c2764c6d8fce20d2635c83b18d320d44188b0b11a61932524ca491069319e357855a9087210c006837b0b56244c1c685bd16660bc427285070a5e20ec34c880318cb1ed4631c64d1069318612f86bb0d01317e3da857e98b720e441a8c5b10553176414850b1055210e1bd891316661394294851b0b5620f441c882b09ea210c34389169087210c41a4c5b89ea210a62cc91309c9315e01483fb124931562f0860113a22fa65988be898a708cc19843c9873a121c1e487790ec52f8e35a8be298a30ab413c4c4f82f2187c2c84aa98d6a2aa2626c31106bd312e12e85bf038d31261c483e308320de25e6c16d179923e623e88f8988f09bc39e407f80fe12f2622c17104f127de4fb83429887244c1f14c41864e149c3564c3f851216a23a9c753057d30f60c5829298770c9c0194c058b82301229ac251037d14ce61585350a6530163238c049873100c2ef4c37876e003a299cc2b0a6600ca61ac313062228ca619c3b70b5130c618482ca985f063c15385bf1726269a616c22b0d0121fe22b811d10fd026e095809a9857020425e4c2986260c440194c278c6a18dc0194c25880607a2611c2a31351308612389ae983f065c51984bc87e30fc422c842106f12bae39482bf09e228c21e7c3cb15d60f3a60ec2a30291306e2d0819711ed306635e86a2982f094c33f4ad58c462b52461c2a91185305617682eb0051216e27484e501920fec01442d785860b04136826f05b20b5c42d49718c3a25c43ff42b9900620043e3873f057217420f1c1e30065304e33a855e85cb0b941718028982315a448d85ef12c1303e184828a981b18bc3188032981707f416f48798912122c43c4c0985920b2c0ef80c90051301e2de8635180b0ec42d14c038c6623d42cf83b11171251e1558946969b15a45a64c018a5e14c40194bff8bde2cfa5fec20f041a09e2578caf116b52fee27a89868cd312d425e84d50109199e333866897270a3c2d28b930b4126b64d6865c97f311445fbc4ef113a13945fac0ed17592fce19082c90462) (q (ReplayFast.packedGroup 6 0x64407584df06f621045808c590c1a131c3f680330a62141c278883b0d2a200c3c9882b133a20a23f6c5290a5a00ca263c51b0893147c01942c58592089c1ac425f8986131440540eb83220dd407584e4849b304c2ae40eb83220dd412680eb0a56234c075851d0a5e324c0c8837514d600cc12682c513d20dec2d5881f106a17bc64a88710fc503ae0c88375049a131c1bd86a103220b141ba8a6b049a13b400580eb0fda039c32a802306e616ac65f85bf1076284435d825f006218dc64984489423141c28d80330c6e299c61e46558a0e160c58685ab10760a8461e45838d6a146c1ae82550065131e1bd85070b561952162c19106ea0934162852b11a606441ba84ed01920934162852b0a3a29ac297803306e61a841bd863b0b0616f426385a9045a0b241688835105220ac48d88cd160d160e1bd85ab131e160c0b18a11071227be41a8831104e27bc4154a118052076412789619662084233bc22904210b160c88375049a141c1bd85ab058a19563f0883b106a20e454b87e2858b06441ba824d14d613b4350837b12c219ac33b865514220b1417086bb1076146c0198239032e0be463d4a118caa16f43358373001a1a841648391004e2a1c0f542f990320be4412465586f616ac32a86a110760b240e5898f06f616ac41a88310c9a17bc30e87b10f8a174248cc487123127be2f7896c92c306441ba824d09da032453583730d4225842df89ef16620b9c170842104be18dc224c681045216a212fc03304be11224f7c2c913de089c50849ef801a07ac632803292c306441ba84ed14d6093406486a112c20e240148b3105920764100844900652586350837b0b5617244b089ef0065319622482010591112622484570d0127be12989ef142307641188c8500510936535824d18b200ca506c487141927a631d86b11065258628385290a36284441d441b8b7a16fc20d492790ea003a43fc9350c22270240ec87f032600ca34ec5ed12c2271a30ac6b513d10d4e3e385d084eb079c1674191920606441ec838c8323320c1c6838b0d42244c5a1837b032216f41a98615001e2ccc34e8c5b096a14a413a469d805e00b40678651059e057c2d44615871a06442de8c830d42332434e88d286a70e340c885bd07161a844898b4319a20d4c30a881d001e0b841648cd1138605743f3887e903b16f435c881d0a36003c13ac0330326078443f82750591185666188d286a70e2c4898b43199906461c586a112262d0c1bd85ab03220d4c0078b330c2a249c2728a6b0a523192493cb43001e2ccc32b883b106220a441a882b0c3a038c49346158d420e2c48985ab06f62d0c1a9800f1666214430a8c65806607844f7c6550591160e41e8583192213d4415465585a2192e41a8c650fea246a1a9c1910716244c5a1837b0b8e003c599816d18b613945358529199d06461c7802707160e34350891316860dec2d5864b0b8633340c8898f02c605cc0ae82c905a2160c43887f713dd06461bd838b0d42244c5a1838f0c960e346438c67199a00940c88a750d6a0b840a1881d0592017428d827906a631f411886548323319c6688b430b5620ec272851b001e00cc43f819119a7209463482f910313336599800e8c970e2c4898cd11906321c5a185c7199a003c599816d0c961f346674cd1819e147c2734ccf90fe06140194ccd8a3a139243fc87f0065319e28e8c6698af18b462b46538bbe31643294ccb832e0a2a664ccaf0b2e26ca5e1cbc30e51331e39488e512d126660bd8998998b01dc0194cc38a321392660c067141d32f64a6884c9423131c4188835104e20a430e856f142132c62f6865e9607046c581481b85f2206a651cc5d1075320641285ed16b52c0e08984e6849b100458141db83b609341084b0188022c02636c4010fcf146c27247419052131440646158a621a8457d43d7903e203c4188839104a1d0440c43d184ce2062021c043001d0e2e1c5861507a20f5c3f38c8898b3177c11885e48fcf1f9c30a4a87845a16a21ebc9030a3a214c65e84e509d20f641eb83fb0aba042c0738033150e00a21e8c38b0c2a1f9c6448ba1071618543f385c507ae0f4465885311226177c3228032950f191453cc1db0bc12086066800e902b20c465188388d3b26fc4ef8b1b0a621a745c585e1045a00ca3f3c9df12060e3c48980270bca29ac0f181e88c2b0e2c3508903104229e45448507102a147c28d837b0b560e3401985c1107630744c78615150e1f9c34a481594f22a24283890306f616ac1c7838d1226320c01283d909da2eb425c88149513240c62c498d8c9206342d448218716172c1e883d90b8e1a842d5898d06f60e3c489802509ca13b45358bad0a0e12e441d88150a3600cc6408c3c902b20ec3f0883d103e2a246368bc509ea0bfc41088a31029263665788d386f6244c4c684e48fcf234c3f34b15890e231253cc37b12060e344898c8307b21394657898d8a3a316a408c81b05f2204246dca7910050e2e481898d0716303446d838a93eb078c2f0498d922629aa41bc0c3019a20dc014411789ca045c276441b88362c542e448db9226177a41bca29001d20be145800f032200ca08bc11718ed0e2e41785ab106e0e2c2de837b1076141c41a88310c9a187446d438b905e20dc4fa89030d420dec1c58025131a141c2d5883b187b207c41a88190bde) (ReplayFast.packedGroup 6 0x159c1e086570b560e2c41584f5178e324c609802707f611e4630860d0c5e18c434a80331002033c3f88ace98c31aec6304c9389ea0bc434c88031002201c4a587f10f5a05e45b080210dca1e34416842f0c4a2da440c8b87863a0c6c019482d908a11b40948542871711f46338c130716146c4164a5781a6141c52b83fb08f210b463384f119461fac27780b7170e207c17b82d50e52331c3f7860d0e9a178c0e582c0970f2ccc550c0d1001d295e2838c8701a6159c2d58aa11056328c27a850f0a221fac5e38c99170e207c39487f50ff61d1436d899914ae206453d880c970f304c6498b869933321c401880112961fc40bc8c209927183431388450dca035401485051452249a5e3c5fd16f22852550c507190e17342d5838b103e0bdc16a8b4f09fe13f43728c91100620043a2894b133205e440c8bc7175e2a82648c2d505ee141c2e688b30d2e189c5e388450e8614544cc8829175e2062643ca590daa31625e3c7b30e9e296437586e50e66211408182c1178e0afa5a7c81f05aa141c2e685670b561a4466387f50fde110c31387b50e8a28544cc8819175e20a428a8487108a1cf43b3826f04da0fbc3618a9506fe1bda1c5cb31169e21d45ab84e5001e10040f3854b07160b325a7c67503be21745a782cd001e138c5994c7183ba31c23f5c4030fd532161378a949907150429f80ff0dde1e1c2368387082a15fa63dca85141131866308681044e178a633c60101a62dfa632ca150dc931662ff82db0d1d2ebe23e84d1116e020c6068c590c0619b45d74c6388da1512417c2a1075e0eac614882e98b312d425b8c3d875e0eac04089f5001d30862878511108a1b9427d82dd0d2105e60bc862716d9304e5988c0897c311f435a83dd154f180c55343dd805205041ee4b7f8c020fec5acc5010859090e1218b589613080c5bf417796c22c22002c00502ee0e942c94a15870e17f42bf443b88760d9a254c69510021f1c3f888030f6a25645a6864d1236220c20b81f901ca10e450a836686db10fc254836d074917ce150828a84e31d9c39782708bab1ad40a188f8828b042c07381448ab711f4268855a84e309c400183ed0b9e17542f989e2975f19d42ad4b0d86120b22355c7c70fe2261c39888828573200415c86aa96030eac0074a9b98520a3254bc47b00512a1e3e58804942313fc27e86e2905f1f6c41749e985aa30824e9c073001d15c62b8858e935712f41ea84b6899f12fc25a8a1b096e2d9426784e509de140c5d643cd818e13a2083c6cb0f1a0f32080c107020202621e6c3cb079a1044237499d8a2a1a6a4c7c4c31051239e09586f091a7101c014485b85e226aa42bc4ed0bb60b32171c2e310ad0be617c883a889f113c43a445988b22142420c52f17c120b663f8ca89047239c34b480b8ed21cca1ecc0d107b221d23f5c3ab06f11f3639885ce87ef13a427280c907ee00a2398c4f116a90e0e0688875040a0e0c16546f9883a1412350c0cf040a1a821eec67507b91aae3f889c68d4314ec16543dd8ac20f742af46798c1a28a233bc85b0ceb1404653465589a62f8a329cb050a9600cc06784ef16ca12d425e807909b9152e63f854a8b072d9425e454b8c622e7a26fc6270ddd11661fe800e88370ff401943db804e2eba1ecc4ef083a2cc416582cd045e07aa0cdc6c70e610646068884e81d720c4494883481a71a840cd819101a626fc57d8cbb01d50e2e067803286eb00cc06784ee81a7066c0c880eb084e13c435083db0716002c1ba84ef01da2eb4069810b08b2210420d860d190e0e445d083d90ac61ae4451883b107217dc40c881f0d1a0bfc6524459884e13c41bd85ab072216f464f43db81d6109c0cd819109e20dec2d58913072216f45d08503005232d464f424f8fea1ed43f1419b81d6109c1c7800b07220f646438913032213c41bd85ab174213bc281819b049e034c08585630d5e2052127c6a101d6109c0c88ba11536066c2a385030052244c277839107b613c41bd85ab019e32d412785c70fc2263c0148cb90e822cc40b882b10592080435681bf0c1a05d42bf87b110e2224c3fb8b6d130e20b2127c4590d5e1aac019419b81d6109c1c781911742140c48984ef00160e441ed83d9190e2a6c278837b03362eb406984b5005e042c2b1824f0fba194a127c5ab131e093c2e38cb90d7223ec3a0424f8b561fac35a8c988337322426f80eb084e244c0c88ba10a0600a465a839107b2321c278837b0b56066c5f187411922318a0cdc0eb084e0e442e18913071e06445d08503005232d427780cf001a0f646438a9b0d420dec2d5883b16620b24101819b049e19ac2b1814519a60a9414544df81d6109c0c8839107b22a6c25a419b89be066a2a4c83b103e331c41245478a461554657424f89de033c127854713a600ca2a3c4770f99093e33c824f196d13862b386f888b318e4354867508b1137e11686768323064407584f106f616ac64f80eb084e137c28280f501e2064427084f10d420dec2d585470a5614b41c887eb0b7a0b2c32a8c988a8f03ac21384df032213c441e837b0b560e4464885bd18c5137e0c880eb09e20dec2d58c9f01d6109c28180290a96151c2a484c7032213c4350837b0b56093c340860d09be147428f85070fd61a5440087f110461a44168858289bf03ac21385030052138435082048323)))) (q (q (ReplayFast.packedGroup 6 0x7b63748c7a829f097415686b5182a0d62073c47b18cd034e04a85c30b56209c0698831106a18742f7838512da2efc634864d131610fc08487b10a2e224c11087fe81b713e42fe868c81a709c440f80950b86209c4188507033e16ac069882b01ce16ac04a819f1062170c4138271103e034c4158507029e013e49b804e81a70e142b384c9178e13d44b685ff01b608643fa87ef0f6a1e4c4a5874d01a5036e1c28567100620043da879312961d3c069c89101b61262027c0d30cea013a0a7c2710a0e02542e18023029e328c1ed8210829f07b4069881f012a170c41383851062159c283819f0b56076c3fa87ef0f6a1e4c4a5889f0e9a118c44884cf01b6126439f84ff04da119206dc6d70912053c0a88b6d0d26110c16b810301b5133e011881f104e20c425f898f099a133c40688190a86172433c884c83b709640f6881f0b86209c1c2819f0b561c4c5ab81db104a1cbc5ad8b61001e17f4375814d14521c7c30681690dba25a2073c66d0cde180c07389d0879b2db4110869684e302542e188271062141c0fb82710bd225b433b882a84e302542e1850704e2194c65141f78c0607da10cc50f0a222a1463d86e309be1a5a027c2190052013c1e6800e8e2713c44a287290f7a2092374c5ff14f9039e33a856101ce13a2027c04f1299036e344848b0dae053c0a88b6d0d26189c16182bd0dd2036c389494d960a236e46d8032926f003461248db8c6227d242bc6b50da11ef635a85590da1150e2018379126e2492108c4e909ca2eb42c1416b82d6077410841db82e2009c60a854303b6326a397c4e918da03340198c0d14f1156609d8559181a31f2383c2b302860d82332c4030f0517260078075096d150e35a813b0da112a61fd8b3288730fec079802887170324277435d97d200a2138c1f70ced086623d8b7e83ef0b9c12c81df02e2084204ac5ab012a086440f81f70cca19c433685e9101e20c42e483c10cae16ac4e8860101aa09c45e28825071620ac1ae81210ace2dc427a8bc716f21fbc3fc86e5113e1eb43c4854311aa11b21c5c81f178a20940a0835d903e0bb4491836106ba206414a82f111b61f7a138c0d5101e141c40f8567078216ac138882b0a16143c2888bc716f2282456742718a0e207c5f08825190e2d6c5a787ef09fa227c3728c90843316ac04a81f70cae180c4e886010b9220c4407821901aa17a42b383c10b5609c44158b7109ea2f1c5bc87f50fde1fe4372894b113e1eb43c4817911aa10e2138c0c90cea2cc442b421981aa17a42b385ab0a0e19dc415850f0a222dc45e38b790fea1b944a58179108907de2d5838b012b0254075c831106a18742548695129a03aa04ac80f0b9216ac04a88250a0e20c441a81f71032187415086ab0f7e20043ff8219161507de2f7856712fa1efc3d987f115da193450a898706fe13fc0fb4095906a17bc418861d179e207c41888350c3a2da440c8c870a0e159c2d582b504e220a464186ab135620ac38387bf1002017c03d8bc714be03ac6278b0b101a1ef4097829d00a20252138c831106a18745b48c870ace144c28a848704e20bec422872f18ca07542b98159151e1efa632c5ef0ba230443e482dd0f6a3192138c831106a18742b38c6b16160e1c401880112961cfc3e387ff189e15cc1388844990720c441a861d09a21aac25a87bf072603aa630c9f91872003a52bc0d1070622ac167852d03ca00ca21cc84508da03fc2a143dd85f605da1cfc6250746163a1c5c0d31062159c40785c90782195c2d58439071620ac27a8bc714ae207c5bc8c6107ba0e7c414883d01c622fc46a8695044a31ec3fa8c830ff10e7e5bc8567178e13d41e0865709461fac2968529006618c44fa800f006a324c4018801100e1e4c4a587f10f5a2a1401086cf0dce1b8c3b7878d0e0232643128573073d32662b3800508da1b1c50e853f06fe132c029849e99271a643ef82f110320a843ed43dd90562de41e0865707ba20a407188d519490f764158b790ace2f1c1e0865709460f7464c8c930c4a2354401894b12a22db440c81750be5324e4158b790ace2f1c27a8ca51006200440387f10f5a2a1401086e30ede1e346494ca58ace20ac5e384f50d2a1a643ef862718f620643fa87f914be320e3da87ad19053266251882b09ea0bc434c88031002201c4a587f10f5a2a1401086e30ede1e34649862512a230a440c4c93929620ac002846d143a14fc39f8a5f07a13186418880f0b92159c21c838b10562de452b881f0b562f1c1e085071946142c287851118c22b3c01283fb09de2eb44d54c618a1e0bc43498c7b05fe1fd440c894b05422ebe5b6817505152b3e2b38acf0c4e0d340bc4acf908a1bcc3b68ace96f329642ff8b78959f1cbc2e686e501aa2a1416c85050fea1fbc274894b0e9a02dc00281d70581295e1708a57109e0b2406781e5160a00ca52bcb0510670c2c37bc30d00650f763178475075e276a1c5c47d07161ad440f83dd0a3e146c019863110650f7623e8c67182a1ad42d583dd17c2096c306862f0c6200cc09d8923103232f44a844398b9a159c40785ab104a321c52b8acf103e2f145388bc30bfa200c40084ff09ea1d144a580210dce20ac4cc878510322ebc41486f707de10e4312858e975f14645d746f78ace121c3b0826f04da1b1c1bf83a10ded2b3e4078825190e) (q (ReplayFast.packedGroup 6 0x26ac1ed8113021a14ec1ab4249842e163c2478a94807f001401f85ab1072207c2e3819f0c9500fe0f985cd104a20c42b380050b8e207c41c85ab0bee2d6c16a87f50fde09043da874d116215fc01f804f0c8a190c01983271062252c30685ab05462eba0f9c0050b8e013c2d587530e4220c4085c335107220d42f5860f103e067c35587d30cbe08ec0f984f109d213941f588830f921f2c3da87f71162271c0b182ad05a209e463b831902160d5a0f9c839106a183c2f5865f0cba327c4b284110fea1fdc3da87cb11621fcc44381f304911c86002881f0b5620e42e3819f0ea6192e32588248d3b1f143e8464b906a17ac418860f0ace2d6c16a895b0fea1fdc325869d048a1ed43eb87cb03a622c432e87f3082210c41b387850e4205a240ac36907a21cfa3a9c005107217dc40f804f0b561ab43a9885309d20da405b81151032185c019831710491d4e35688390bee207c2e688310ace13c436e868d102a1ef43fa87f70fde0da43da874d1162085c3a9882513330c5c4c7c31900651d4e16a803e8e3f13d45db461784ce0b545ad82f30ea50da64168c410e3e1ab201fc81904ce0bcc15f82bd0e7e05445528369007e066a29aca2510510906120861712b5092621881d10a6a09224c5c02f192d25a619286ac928b00bc016864e91fb1acc47e408589a6021249bc6b3164d24ae22a8bf89237011c49584ef083a13a244dc3eb0fe521de1d78cae8fe715bc3f9486b88021e0a416cc730d591f363e6868c8f7b10043d747698ebe1c7c59d475f821e04640594713855a05b413c46dd87f621aa36bc3170d591a7e08a86ac8cf3095c1ab4677885613922a5c7bd106110f61918383001d06a620e84ee800b013c0d480051802152c41a8321042614ac28e85071062159c2d5843d0f521e742f7882b1052159c2d5883d090e13d45fd8757144e12ac2a08bb50fea209c01e80fd0f6a170c54a8b4d02ca203a2a5c54b13a2032443340058352013c389804f000a2bea21ec7b30fe21f1c21e427f96921fd2002c04f03520c8419180331082013c0d48321064600cc31c842f05e2209457e88191062159c32b85ab0cda1abc41584f5160a20d42f78bfb12da1fd43fc87fb104e1ed43c987270e8a252c3d686db0b8628545a6864d101e059c1bf829702f6313c141827f007a1b740028829107a03820d4c04f03521ac4416804f03521ac4335c319062e1d7a0d6c9d1160906a640f88310ace013c41281a90a3a1abc36b8829090e2bec16a82f10ed22064133873f0ea21fd457541a99056207c41282d51062159c32b804f0b5613d434887f50fde1fe43da87930f3e252c3d68a15035219dc33c8829160e121c498838506fe1cf444d803b04da099c36188190f121da40d641a98b56159c40f882505aa20ac27a86910fea1ed450a87f90f5a252c3cf87930fde195c33581a9136620a441e8b07090e24c41c2837f0e7a226c01d826d0d861e240d6c46d15f6141c29f41a98cd619b42d58567103e209416a882b09ea1a443fa87b5142a1fec36d87f90f5a252c3a2865705e21a7c24888270b86203c4cc8a5910320c9c1928a5f006610bc4f38835189e2d340d6812d035112462b384f50d221fd43da8a150fde1d343c984c9070a22444b68499094217fc3448489057e0af406c8151092120b657d8c010fb718ec35247bd933220623b4c327064a1d7e42080328e5f0b543f8874f16b60af42f48a608e3f0c940194713861e2bea37dc06b0de110f64c3864d123617bc5a6841705a203940fc82c90dc6072c3be85d1087a174a36ecaf710ee26cc1908033075e19a400483d990ea0f6c1ec46778a5618744208afb0c7619dc01946d78a46187433b88410c7600ca33cc4bf107a32bc2958bab096d19de2958119022a13bc2c1c9ab0b0519be0a085608ca70c844fc800e8c3b14ac35145c9863214c4354454f8a622f9a2a1c075001d085e3e187d70c2e2db410b865e826703f4099453586ce1da439d44df8ebe2c2a267c4d70562016c09f89d6809f013c6444185830a14d2254c1e702c1013e027883a89231b8c16bca1d188e1afa138c601095106b637186e50dde1e240948c62800b159c37186e5035a1dac35f8789105a1434002421987421bea0fbc22f0595076e12a86310a9d05de3e287b081d7002402e40e7855a05c40df40df98ba1d5c41440d3854e02565bd87db001d013e2d580d301d6034c04a88310ace170c41380df103e05dc027879d1002246434c8a710fbe20a417888251032039c0db882b183a020c4b680330bd22c12027c567103e05dc2d585c3104e257c1c287b30f221fc44488a150afe1ba40b185e903ee200c3cf89191052013c41584f517861a44250882505a2012c628404f8a32076c02741f78d3229c41788c7b104a039c41541778b86209c26684c909862034415882915f220643ef826710021d843f8849117862514412814310ad037e2e1882703ee037c3ce88010d2a1a6430682f11826180410c8c611232295c41440df83ee0ad42d585c3104e159c4af83850f661e443f88891142a15fc0b181fb0bd205dc40188070f3e1eb410c89191052064441584f50d22150425082d101be012c6058279025e0886158880c84331324261882b1052064628c867682ef1a5434c860d0c4e0bc40bb8c6103222092108c4630d0e0e02073c0e7029d) (ReplayFast.packedGroup 6 0xc843524b2d805a00c459689be8443207c110882498571ac43514c25889a13ba002c5bd000930760cb88f498330aac00c8ad684ff17dc2b3827f0d192b96017840117611136226837714f927b615989ec83b3076457248819102220a20bc5ed0fee1f2c3f94411882e104429f4c03875a0de22e3c5c717f3006c1f146a58d7a1a925fbc5c103811b5e36b8c18887b10f4019483796ae139427483fb0186274441b431993661a8c18c86bc928b0a94146469f928a1a7a110c8190a961384110880e97eb09640b881c8868f0d1c4654bb986421a9a43ec05f02ea21f414988188d5714ac01883b90d5630ac5dc4be98772167a5f3caaf09792d9e31e8b6708060eec5c588b9045a2c6c33685e096cf2e743ee822f163516de41385b7107111a6413882b08d220e2592c64917d61a8c18b86bc95a71ac459249218c922482424c8490065106e20d800f16ce06243238ad297c3191c0194975826e25d25e3c7e1104e20ac41c85b708d12eee2f788348d57191c3554bb99762106c4b1800e972b16e448b432993160ca445c8b94917b14bc45e4bb796662bf42774baf8c8224825d6cb9313512eae57e837716092e7632085e6972314c45bfc3230d411e8606783230f412d9e0068033077619244f84b4f8c92003c1d6859e96930c845f54b3b8c8e0ed42cf47a1805a1e8259cc90d0065160e10081ea88d311a42c14b3388a6115c2cf47a18f420b3a597c22d0462168212fc25f127121d60678a7c835303440d4887492c71144226892e835306a44b14b2d960a22e444585a0964f08dc3284b078c2217ac2b48a878b9e2a1c34b4849876a2122582c5a5171a167a57ec451089a167a57dc5a108aa1692573c56f0ba12b762da893c91cb121c57343f7839608e20f0c69911ca1a3a0ecc87503c207641fb800e90ff17b443f438381fe0cfa13ac375019e0e0c13a800e86eb00b4017837495af094c567c18b038d07de0fb82cc9563100c3f6863115b92a7e5d084b70fd6150a542c6d50b09120e1f383e50842120a40dc281141e206a53ec4ef177613a20a4c31b029129862f5897a94bf2abc2774a5988520e4252bcb671371291e3c9873f093209ac1348ad6940f0c7c5bd486784d61b1a138c1e710ce31543178033019e0b341388b309143121c45049f980ae01c402448678c62079462a47db8dba00a23d0c20503d515c61d085708d8714c419186a68337066c0ea443d864610f2329c65301a2219a21ec0cf04ea00b4298843d06eb100c1ba46538c8a0794329858b8806179a236c52f15fe1004321885109de0f6c2e482c70bc50e2e1ed85c883db1a6434a82f10c1a27e20d6c401071606b206fc8310ace1b0c41d881f194620f44188829090e237c41584f50342037c0718695158e1a6431386ef0f0e07b43ce87a909561c0c2c58bc708d907b63c887f1140a07b2364c267140d1b0e361883d103e1b2441441f38d4e07cc35146c9890e20c42b387db10320c5446782a10cd60a2c02f883f02ea1e8441c8567090e20ac27a85f70d921a34137826d0fea1fdc3cf8217095e143454a47db9062099c2b386c90cd71ac43358841180226643ed46c990562ee441c466b8d6219ac35346c39062159c41e86c3103d08a60e481c504520672361c8251052121c415883105aa0d9427a87290a1214343fa87f90f2614d43d68b83140a24c4137826d070a0dfc36186c90f122114380824108da1514097812d00a512363c9849a86cb130427a84870e521fd43fc87930f3e1cfc3d68b8312620d94137826d091a150435f812f0dfb1bf4029415782ae0a12514c899123128963e5873493bb135c23e89dc857317b415c49e795022cba3fec5eb0ff90ba61748b388c3b18f430e48df8746237a120c5ad0481085e2d68216858b0c2c1624861822632322a8c1e710c1076e2a881da82f316c40bc49ad8a562fda4d5c5bd180524de29c8a5e9233130c48c46538c8a194a293c527126d039e12b80e69087210c5ab443b832e28ca205c40b087502e601880b886cf102c1b3420f841e2cb248fc2b317211f4628681290a811d4e30f817f18e91c8628589b88d57262c356405d8986121c2b3805c89c3099c14c891e80bb291c02e40e9890e03a21e4c7fb0db62ea2125cb770d0e25fa074c2670ec21d0c3f4405d890e159c39a8871070a16bc27083c90afe18341254045808a03a402e468b8b622d32248c5af0921192e2b383850c95197621584230d09192e54f84988b9310ac30545c5888a10642404245848a256a2c8c50109c9160e4d6868c8a77056c007410b821612da127c24f17f506be00982ff053606ba237c4090f0e11ba085c4b516ca042a247c50104930fcc27241f38c862662020c2670ace121c39a868b118a1f0c1c3837f0b1e16444dd83a302fe21f40208844821b1a8c08686a6836f11ec60a416b928a1722086c92b1739042e2728bf509dd00fe4188005009e16ac2e3803f021600fc02781f30c861914019831901f218344188567000a171c40f88390b5617dc0868b5709d2139406680c302260fec2eb800f0b0606dc014814d1052206412b826702d60b4434787f50fee252c124873e821b001441c85f7103e07cc02786430c8a00cc07c803f0c1a20c42b385c50b8e16ac278868d0fea1fdc4a587d70cbe08ec156810d105214d410b858f04da3212086c3191562))) (q (ReplayFast.packedGroup 6 0x19b625a889d09ba01d42d4800f0b3e06242e5459993a221721ecc03707b2003a286c92b131626ca246c07915850d9608c8115184a2272187c0a5006e1c7c01940d9806e036418780df0c7a1a8c1b2840113be21ac2cc86770c150d9606c830f006e037c4df884305e218f4351881f105220ac41e80a5006611a42868119021e206441282670d7a1cbc27a848d0e861ca42d0859f09c21fd40ba83bb101a1e4c4ca8931052a0a5c02583648b331004442886b0fba28ec2d04575950228444f3450d931e26fa284c6ad15c61a9a246c63d0b7a16fc33683bb0bc22e2c0ccc15f033111a661d89be861f03640528037087a190c200885109de0f6c06487da85a70c7c57f8275006506a636e850481b3029401b80d9105613d40d480df103e09f441c830f105a191c1698032861f20a441a88390bda123440c41a981b20c3c0d488310cd620d4414882b107214342f68b45042e1fda0d4c03701b20c3c0d4444d923e056c0ce42d384fa20b4323860d062a0a8461186d70516136400d85990b3a120c3f0844d08d109f63198c2a81b300dc06c80df04fa206457b831f0d4e1af431c81cc84fb20f406c882b10521e843ce88310a1220d42b7848709ea12b45fd861f0fea1fdc3c98a470f9624e43c0836711050736052803716fe00ca06cc037014a20f44158829104a1e843a1883509ea217c17881cd103e0b5439487f50fde1e4c3a689311272036419380330c8e20b419389ab01f90366414881909c2099c15f82bd0aea036401c81d305a5073601b885f05e220f4414882b104a13d405287a10f521f443ce875b106a121c34e831f06462064019842f039a2fec2b48299052e1fd43f7873d101a203c3c9827d0b7e24e4258837b01fa0e4c23a8be4839b20d424384f517762fec2b487f50fee291c3c987cb0f021bcc49c80e1140a0d9c37381cd0ba5217e35686a70c661af23d0c8350fe22fea38fc7a1019e003453e469d8d7a00dc35180a50d862f82101cac513ed07ae10181ea8a130e8c28445eb8bd6184c0e8893d0d3a221a36bc07712891a860c78c048a131424539467383122bea230c839089b16e440741a98d5a02943508be081fb0e1441340a5805a00c401b8461105620a405283170cd62fac35386ad107220c43228b8d046220d44cf8b450bda1fdc3e587f307d603f41a38bed176103f63358839062e1ab432288350bda2fac4188b450fee1f2c3f983eb0c1a1fd44a5856f035203f44d641a9805a183401881a90cd203f61c9883f0b1d029601b885f064a209441584f5006e118442f8321103e1ca43fd86db0fde1d343fa874505aa08dc36b88290d460bc4016881904ce0afc5d480b7101a13a405288430e3e240c01f88310a96203c248882709aa006454f83e90ce62532052c4ef0642207c1198237104a00b40188a7d089a03f444e84b5007e152c05180a50652203a42fc6a70d5a18ec35e452b801614aa3aac7f10e9e14ba38fcb2d0cda31fa297c2d515d514ae1d5866888c3084c01b84a308c220c406f8653064214ac28644ad906a15bc24384f517762fec38f87f504d609a43cf8a47095a1bcc54a8b888a1b20d441584a31072217c62d8b450bda142428687f70d961f2c3c283670fe514ae31d86ac895b14343aa4461894600dc5f58b2516920c94230882b103e20d440c8bbb091b121c2b484f5177911865f58233005a00c459688f516cd0a4e149828b054a246c043445d9746310a1b2c9c5101d03f600585a906ee2ec201bcc0106ca194c29580df06ca117419a852b107a1914109850715a620ac414883909ea123413d8a67072623643fa87f90f261e7c3d68931095a14fc2a0803701fa0234230806c891b13d42958829090e084c28388190a5e1e743d48a27127e14fc2a0806b08c229a44d080dd091914be329881f1032099c2958829090e15e222ec52b06ca194c06f852b107a0d9432286530a6214bc28388d7105620a4412881f090e13d439487ef08ba30740cb8b670b41235e1b2852b107a194c28386bd163608cc63f8b8b0bd20e4c4148825103e121c25582d50e721a3a22ec79b10b220a440c84ab05e60e4c5c5898d02ea284c407436586ca0c5c295850708ba20c4335885f906a20a4415883d10722d143f885ad10bd1176295882906ca2b4c295883d0a6214bc2838835107220ac62d85ed09ea1a343fa87f90f6a1e4c3cf87ad1262253c208853f0a82118406e845d12d62c1243ec37f0b722c8c5a646a5855a09440c68bf688bb209c2c485ab0b82203c5a6837f02ce2c8c37180370ed60e9c256436588ba0f0429583650d4a20f432b82130a0e20d44158829104a20c427a848717f61fd43fc87930f3e1eb45028a730a7e1f441d189b688bb0d94295883d0426141c4158829104a20c441384f512321e743cf87f10f561a443e882db08b90d9629586a50a0e21f4002890d169e235c41a882b1052209440f856906c9235e31d832101a2235c1658227166211e433f820f083e2d0a43ec6a510fa209c40785bb124320ac4138bbb070a093c41a487d8b7e2482256c48709591a96352883f0d4a141c418852b107a20a441c883501be0c8442f87f1191d1a9629586a5103e20d42b48829104a20ac28383648d4b1924352485f8c1e121c2b7897307420e8c3ce87bf144e21f442f43f784760fda620c76b0749169e2e085a68d4b) (q (ReplayFast.packedGroup 6 0x1ed436d8ac5024f17b42f8887d0fc5044e01b86b3104a1abc41c880f048e017441a842f0a72271c1498b6105b61b9c36385ab0bda0dfc2e587e307821ecc20987d30cc5036601b86b3104a206440785ab0a3a017432386ad05e220d435788390bda10bc2b48297090e1cfc3b08bb50eba1f543a184ff09fa090c14089cd0df5033601b86b30a3a017432386ad131620a435788390b82209c4c084f1050d01760d480370a3a00cc066805d06ca148a02ec12700ba19ac412405d824e06a401980cd0d86207c06c881904ce20a42438835022620c45478743006e147401f84e1101a04e447c805d104d049e0d48033019a1b0c40f80d91032099c4148487106a044c418856f0e7e1fd441c816b1901044e4148487035200cc06680d90d86207c40c8267106a00dc28e86a30a4e18cc412883905aa17b4093868e819b06a40198835006e147435786b3107220942f6834703b20d9405b869f02260334067889d103e30dc30b832d10310d1e41a80370d5e20e42f686b3104a06a428e8829090e0d1c40f8b5b0fea0eec418864f0ade20521ddc0370d66209441a86af107217b41a3881f16b61fdc3eb81a9006614741dd83690c1a0f244bd880e87930c9c61143bb806e1acc41288350d5e20e42f68b5b0fea20a4243881904ce2a721a3c1a9172200ca190c795104d0c6601b851d0ea90c5e44e84d314bd0c5601b851d0f990c3e18f86a685a700dc28e8877021508ee01b851d04750b1e1dc8ab3063e0212149c5f915a10a1e0d4802f089e116432380370a3a1ab4339818902da17040b0841b058e13aa11dc31f15ee114422a8547198507360688bb6835300dc28e81a9050e08ec13f81cd106a20a44188819103e121c2b782670e7a1cfc3f78751052620e431d88ff0d522094178852e8527099c2f68ac9138e2d6c40782d1104a0944156831706b10a1e19286a684ff3274291427d8bda00dc28e87f10f8e259439887f28477192435141cd835200dc28e8bb8835300b401b851d0d5e1acc0d48835107220942f681d9016e073440f8b5b0c2e1fdc40c87cb064a25a45f5823510622fb43f983eb176107360d480370d5e20e441a85ed0a3a0c845a481cd136620c43fb860d0ade1f2c2e783eb198613c42a3839304f9076601b851d09d230942aa84b4810b00dc28e889d010a12d20d4c1a9006e14744b48235064a00b40188292835306a401b86b30d5e20d44148819106220e441284870ade17b40ec881f04ce2adc5ad41d9835220c441a80370d5e20e430785ed0ade14740e68bf30fee1f2c2e783eb0b222cc20e6c0370a3a25944e384f105a207620d4c0370d661abc28e8b490c9225a43f088351052206440f8825090e099c5ad81278ad22ada06cc531132102961bb83ba80ff1d94258403781b200dc09380a5039a06a4019823b113a04644d9862d174e044c27489ad07f6141407980f5137e142425a807909ba100c03f800f17421c4c2e341a98c8606a211dc23b014a00cc06c8127064e26cc316827e84770294019823b024e20ac27a81cd103e036401b881904fe19ac3168837104a14244348729077a1fec24686db1752203213fc23b072620ac27a80d9006e0c64306827d907220c441f827e8477049c41584f5039a207c06c80a5006e26fc31e861d07720ecc1788999006611a441388250d7a03e408c881909921ca416a8837096e099c3fa87ef07b613743c9874d18ae022c15f80d501fa128401c80bd0e22014a093c82b09ea073440f80d9014a00dc41a82d3125626cc178830f113a26b41f583fd024e20c401f827d107219ac412850d0e520b54299807b050e0a243fd800f101a1b6c0978a5106820a7411d880f02da070213ec4171689049e4158835006e036416981cd061e26b41f9802f0d5609f441c8b450ff21eb43fb87cb0fea1e4c3da85ed125626cc18a83fd07d612d425f889d085e13d440f866d0ad22cd433484d50ba6184c01a8047101a074c0e784e90a0a035427981270a8a196c2338b4d049e21f4232430f81b20b4c41a882b09ea0ebc1dc882717fe20c2169c83510560364052803700660d944d9860d061e206449b8083113a0b4c418864f0cae19ac412882b09ea073440f87290ff21eb43fb87cb05aa03e406c803717fe3044441882703a20fac24684e509de20341ed80c3025e00a42a28407086226da187c0d9006e029401983651366183441584f5039a207c187889d135a01e440683470c9e19ac41283c90e510d1e1f588351056217c13e883911022d12187c1cd103e099c06c8037014a00cc1b289b3105613d4169864f0cd6209439482d505e61fbc3a682bf016e3092169c0d9006e029401983651366183441584f510be09f41d98bc6839b20ac0528037061e0c7c57b86a70c1a0b4c41a81cd0c72191c41c86bd10622d142f6856f0fea1fdc4a587cb0ba2072c1a381750b5a31d2187c0d9014a0c3c21e8643080222ac57f846d1112032406882c70b32003a187c82b09ea0364052803717760c3c017869d0dba20c459f88270a5619a400483d88dbb00dc05280d9106a1b74187869d005e2e8442483d9001219a447785ab12411a7634e83af13dd1b764158bfb0fee1f2c2b480d9014a00dc41c870516ee1834413888307d613bc06780d100661154334469d87720edc43a80328cef00bc35541a99156214c57280c70351) (ReplayFast.packedGroup 6 0x3052005c019056603ec2e081e90022027c05084d509ae00cc1d88047182a002c0cd8278801730542e081e900660ec4488808900160e3c1b083e308ea1ada023c0fb0b820064023816a83d3063412881c683b301c400783ad1891073604f80fb0b820acc00c8bcd014209e40a9803300e204640078357075a066e0d985a482d70ec40afc47107c5011e07d85c1056600645e68389084e003c0238c6e81f7004464480a10566006412e85c3171e247c0ad8155182a05b40af800f0712322400c85c308f203ec1f1415f856600640398c890b8611e407d816d07c610a4644825d0cfe071c11a819c82ab054c0e38357051206720a9c031005a09440e388b906ad044e159801913ae0f9c1f2813d0842043660a8c45005103ee159801901f601d41d783ab00f2003c479803281f70acc00c80fb038e247c0ad8085133601cc0c5803307520362042c19d006200b404240fb84ba322206cc00f011203360b681870389028e1bd8913085207a43428c5a810b0efc005808880bb20644188829095a20aa020c071026e271201fc4b700f200ca01bc1750b45004601b851d00ba0044321848f021a1a8a008c011006e147402e8979022620a40f986a30d4e2094322862d00660c8c193881f00822062008c03702be207c35986af00ba14740088369019a036407d860d006603e44148831104a0b5441c883f0ace17dc1208c950d1e21c43e187f51162163c29a81531909004601b815f103e1acc412805d10320bcc1338011006600fc05180850632017c03c8743123a042e14c880c814700dc357815f0d6600fc1eb851d002200cc40f881904ce2094179882900821ab418c8ab51766043c3a184e10442203427488290d66209427885550e521da405787f50032012c3c98943104d010607c82d51072183441f8245106220e441f85f7008100fe008803702be1acc02e851d137e2ad45d9803f161e22da01fc03702be207c35988250d5e20e440c805d04ce0bcc31e83190eb62aec4078743002214744df8ab5108600cc41484e1101a00fc2d0818913f2003a01fc82900ba00dc28e89bf0d5e20e42e08827130213c42a74011806e057c40f881904ce1acc41282f30d5e20e402e851d005a191435683190e861d6c3b98abb101e055401f8011010a017c48e829505320ca440680190146042a008c8311032207c412882909c2203411083290022006441f80fd104e0e7426183ca82ab00dc0af881f0d662094357883900ba099c179864506321d6c55d880f0a3a1ab410982d50b9a2cb463f85ab0b8203f42f486170d1e02dc3fa87ef09d21ed43c9874d09e2161c2bf82bd02aa1a1c2b58aa5093e1ccc01c86cc82bf0174329843c8247180c3ec867c822700dc28e852304fe00cc08c8115116e227427784d116c9043635787bc81f700dc28e80d9019a241c04240d98c8a25a2066c9bf064a11a2042c0370a3a22dc44e84d10aaa2d5c1de405d810a017406688411071033602e8085117a00bc01b851d0cae033429186a3021a32cc2288455061e0c5a066c83500ba02142f688bd1062183c21780370a3a20a406688fd061e209440f80fb16b609bc136819a819b2064414848700ba021445e88350bda20c4307856f019a207c13380d8819b021401b851d019a2b3441240cd906a01740428657117a20a441880fb04d209ac15a80cd107e05aa066c05d010a195c41a88bd056a20a40898830810b017441a80370d5e1acc41c88250bda0334042823b103e19dc5ad883105a61fdc2aa87cb1136330a042c0cd03b220d401b86af10721acc02e802f0a3a14340688085058e0e4c1d78831104e09f42d987bf12a5033641a80370d5e20e42f686b3104a0334418860f024620640af880f0b6a091c56e89e9135e1f4c40f82d10f8e232c0d4c1cb15cd057e0918819106a017401b86af107220a4066883101f6183c2f6842f03521fd43fb87b512961f2c3f98ae702b2073440f826f02bd073641a805d006e1abc41c86b3104a20a4066883101f617b43078123103206a43fb87cb15ce05643fa87f30f6a10bc15a87d70b5a260c10b8b5f06ce202c0ea41a9806e20d435788390bda1acc412805d005e06a44b28b5b09e2207c151844f140e1162091c83500ba00dc35788391052033441880fb04d209ac30785ed085e048c0cdc7f50fee1ed44a587cb02be1fca0b5c5ed0c1e1fdc3e58ae70fae1fd44a585710ea62d7c0cd415f8b5a260c2b8812794020d9a091c835006e1abc41c86b3104a20a4066883101f6099c134826b0227271c1498b6105b61b8c39686bf074220fc30785ed12a61efc4a587c70faa2b9c4468cb081f7183c2b784870bda036639f87c90fea0c52066c835006e1abc41c85ed0d66209402e842f0a3a14e432386ad05e2033418f881f05aa2d6c3fa87ef0ff61ed43a686db01f6203c123833d06820a74089826f0bda2d6c3fb87d70fea1ed42dc89850bd60362089c2bf057a074406b40fb8d420c8206cc795024e17c4235812310a9035e07d80d70e31033601b851d00ba191c35686af0d6600bc0d4898b019a2cec06c86730b3e23dc2d08afd04ca111c0ad815f0c0a0e345ac896106b9036602e8b3b006e1acc28e86470d5a262c0e6800e819b206401b851d00ba191c35682f110521acc41286af107220d42d580cd101e0a5c12380d904d609a408987f50ff6))))) (q (q (q (ReplayFast.packedGroup 6 0xb341648115066108d616582e301da00a2106cb57124d081e35a866e8327064c4f985a0822f205c3a08117097e06ee28c84b4836708340b9418d96662c1208bc7410766029e40684cd104d008e0118057014e003c0c4816d02c2081c2ed81e70b92045a053c02304ee06cc1da8377055a029c32085970b3a00cc0e082570b9229aa053c2ad03660ed41bb800d004606343d785e70f0610ac11a80a704a229ac019418d83660ed40c6803306ee1ebc2158a6a8367008c02b800b14b206cc2d481890f46003a0d9c023001629642eb85d900ae09dc1bc800f03120582011c2ad04f206cc09b8023036a06e631f86410065008e0d9813702860ab4011810d083e2ff42e481b90062114c64d41b98e260ab4019824504a20d6400886b683670ab4011810d083e09e45fe85c90016296411d8251037606cc0dc8afb01562c0c019423b855a1c4c1ab823b04820914018863f0bce113c1ff41b58b3e06d42d44245846a2e740194241822a27e211dc2ad06ae1c4c0078379076a08d42f38c79111508d61ff822f0ded008e01280230c15029e1ab80a7037d08a625e84b707661372112c6111071088631586010cfe10642ef421794ee2d6a100c60108f619ea0f9c18f0b7e2aaa0f4c5610abe11f426d41d994b6267442241cd8762204a0cec20104c1066e1528a16828f2294507411389ae006408941118032286c03d89470222051a0c2c695044a1a620afc2b31159055627e85f50d19054e0318282826b29a42a0411388fa170c1f340fb84ba170c4d8407580f201d459c800e80a3014424d40df95e227ea06ccbf10b4903464688a4500f2309a051c50b117e226453940a1859a0b2408a8ada813f0e14360409d80ee04d402d80aa811316140d28282810b268c408869680e7063c44a407194360a3c14685250a4222e202ec5770ec1013e57e840480830cf419f823d11cd009e08d807080071b2c3b78487144e12ac0368003074d002e15980190016054c01385c103d22f3402e802900820974625891f009e00cc09b80ab00ae027c1d6853a809f11e40b58635085219fa020c15300ba00a400c80270b820acc0f4807300ae0104019816b084e013c26b83b108ba2ccc272407382a601740148027056600642e08bcd00e602141d6800e810b009c15980190b822f34007804f0032009c2e084d708ba300a02ec0270b820272013c04f09aa135c00580270096017402480d101bd0176021800b0566009c02589c5026e054c0868019011205b402e81c704a2003c1c480850065017600582b3004e012c4e2813702a6043400c800f0712017445c80858752057a02ec04f09ae002c15980270096271409b8089036602140508153021a135425f88a306b2036435b8213046a11e433f860100b9028602784d509ae002c46780d9006208d411980710d590216013804b011206cc00582b3138a04dc0a9810d009e135426b834506a2228c06c8031046a01c421280848113002c15989c504f20d3c48f4027809e135426b84bf0016009c1c983d507a6028412e8089119e1ac44c980d8811320a44158ca309ea2282013c04f004e02a402b81530226022401884d700160acc00c804301f6071c06c891f02b6233c139809f0d6e248a013c15302260224018804f09aa135c00582b3003204344e2804301f6009c23881c701b2247c1f188a31186056c1a580a282a7002c159805b027a2712089c00b00320acc09b80ab005a010c07d891f01b209cc189897481f7097405040d98566006422681c681130acc00c808900ae00cc08682510086071c5c680a108f219fc21483e28143004464440898112010c019800b00320acc055825102a609cc48f409f856600645fa809f0051022600c82b30112013c054810d09ae135403880190086027c22e800f0712139421183e2813f006423c83e300e70e24007404f80160acc00c80b111f6013c4f68057026e01cc04f808901420364089804301f5044e04f800b13da04dc00c82b30b8207a401940fb951a0f94241842117ea00a206cc00b00320acc058805700e627b409b809f0112028402788fb001e0eb41bb804309ca2e9454640a1960212ea04fc09f00e6006402780430142095c014847107e632b41f440a1813e002c00c82b30162010c02b804f038e247c0ad800f02e20ea46248028813f013c00c85c107620f9c2388029013b05c412b891e80e7006403989fd0b82010a039c00b13da04dc00c82b30162015c47d807101122c0400c800b13da04dc47d8072811305b40c2803280e712e4038c0110a6d013e159805b027a275a023c0e70051002e023800b00870044027400b808e002c00c8043005e01e4038800d173101c600582b3008604dc4eb804700ee006413b82288087011c00582b30032010c4eb811300e200cc1d789fd0752115406c800900e606740e3825d06aa0d24042c6a9191101c60058113008e0acc00c8251123e071c0b6818b010a01d45804043808e002c159801900ae016c04e809f008601c41f283a9075600cc0448251159d027e006816d11e200cc06c83af172d01c60218389182a00a412b8154808f002c15980190b8207a402380330762044c1f380570896230445d8088808f17041598019179a002c0388119026e003c4eb83ad00b60f9c1f28421182a19e4014400b8566006407d85c1179a002c01781cd03b2) (q (ReplayFast.packedGroup 6 0xf6c014805907aa2f742a1808100662064085832b018102e6241827107b6031427783fb18262cc405c40c5819210e455040b9915607dc3db833b0065010e41580111076141c05184f50e521a4440f82db090609c41ed80db1842084c0d68033002f09d406783750675001627a801110762f0c40f800511c21a5434c81ed103218341788017019a02e4203804305a23022021c4f5008502e647088190d320bc409686e305b6010e4ab812f0336203200bca2d0f521fc434686910bd20b4405c400589ea004441d8bc3103e04b432b88031002201c3da87930e4e1fc43d6868d0d2225042a0853f0bd20b6c40681210672116c20a82710dca06c437087890afa0dec2bd80fd002e00143f584d50086203c3428057037a275a051c82b09ea004441d8657107a20a420d8487025a2f0c40f812905b6028c012840707f61b8c062883111be032c066c0cd030a1bba094c48709ea1a444ab87f50fde04bc09487930f3e227c220849b095e292c47083c3830a01b2051c4f505b6304c17886990146200c40387930f5a2e0c208853f078610cc5a5412d85ba04b44ab40a5814a167a270c5c30032135c546410b9032042c4124457982220d2007c00f0bc1015602a804888971b2c3e744398cca1f6a19dc11d023213bc21c8048835b1fb40d641eb8a1e257a0aec15d03d507f622b844b0ab906c63c887b309321284343848b00a61c0436781f903fa161200bca2f0792005c19d81b0899b28041f64241831e0904260cc29134d0fde1dc82e287eb2eec5ad4107810612f200ac6ef002a041a133c67d0a9a19fa060c26705aa265c4fd82bd02ea0fda05cc2c90172177a007c00f0bbd02e6165800f83ca077c060803307ea02e400744bb84ba0ab41ac44b98bfa1b92256ca930dde15d224fc25d050d123e315867e891b159c46382230301043e3d587f51006268429f868d0d22295420a8c0a808f11dc23d86b5029e3054368810f028222e4023448384e20832159c2b313c911e6150847b08ee30a4191447184ba1c1a236c12505fa137a234c2ff1679119e1eb878a814b2bf4052445d8a2a059c3784385870a16ec3f1414b987e12f2077c0ef0295021e04382ca88b32b543714447886e26da0ccc22d033108261d8847507cd071e22383a4838b071410481c68163170c058423f8c3608fa22ac5f7048e2bca229c619108911465f78696889f0c1454841818de61c8c0c040ad82722f6c056444d853621b2223c76d0de510f60408af488630ac4622442b8c7e179a06bc0d7067d109e59881f688472eec3464225844a20d2210c3d10e79106e0088ca288331c8c379441783ba00a20fdc385112215fc0fd84648827135c5fc42398ce208e2004c28f00120a2a1e8c3d1103d101641d881f106220642b386c88417170410543ff828613541ff8a74844f015c2a180ae833b089c0ce43ff88fa2f8c1dd8330864b050c19243f993360f966138c1a87c317041ecc3b309aa0ca21ebc26910cd08be018832f046e08ba1eac0c7009103060f381df010e03041fc802887a713f4501400f801e00a21e5c2a3031e308c2e08b9287932ba42a043bf855e0a1a1dec0ab015e135c00f43bb84aa1ad40a1828706be083c616417382e609e21dacabf0065010e26a83e107d20ecc02143a98a8601221d3c56d04da1cf2146cccb198a0a321a6c1790c4e0bec1a642338bfa245450a40bf97ba02fa050c2c9014208ec11985a080cb2e1c164406180ca0184423438f835e22645ae438d8a161c0c2a0865913121fd45b843839852332c01943778c222cd21b4c5c1121d0d965978bd70cfd0d5e11b8caa86ab17dc5ad4351827600ca066c2fd139502c600c80cd08fa135c4ee83e906e6015c4e980b0869714945a042238b26088c2c7434985fa0e0a1a3cb470d2104de26a80191832252409b8a1b13fa00ca1a2c6b504ba11f45ef43318a42149401941cd8c6a0732196c6b5184e1b7c613803304aa19f202ec26900b90c9e1558326865312e425a8079031901d61db83b900e90c9e03d88a6864b135c53a41058a2a0412191c6b5182a0d6c1ac814104b600a2190c8d50c4a2b8218fcb9305150aa626982a8863316fc12e8b370cfe1ad4529415f82861ad40af42a9855201c2153c5070ac5092e0c789a7054e2e4a04bc4c90495002608c8008809b0184026849d0f32025a18bc513115d0c5626187b90db224e20d7c2fd0f8104c607f8130834314445a941118556135408841838e4a060a05fc0bf0091010614e804081c716bc0d740cb8342038a051c4c1014503163158924801f031400740bf817e003a043c0cb001d0206040800e80ab0154007405780ae003a01ac035001d0026004808684172ebc105423f952608fc4e040c7818e003a187c4b7097a13441de420b806618fc47b40f188560d6c1ac80f1041600a2038c07b00e104d6285878f0f221e4c44f84410f52268444b818502690a2661a83130b4a06341448c1e85e729342c342e3984e168a169c3b70b3d0b1e0c48894845f08bc53380a517390126024800e806f0e4c01b429981da0b2a03ec07d001d0a1e0a186b506c108d6215820f046909fe12a8c4c81b303642cf405980b2003a13ec453023600ca03fc07f0ec509ce0c785bf175909962b3856d03050986133874913fd09162f084510bc9090631f89ea806300bc018832e8477) (ReplayFast.packedGroup 6 0xd2c41781ba87ab0d84131421b8886086c28b42e58dca0f5207fc0ff16e907d622781f505c9082602f820883eb17ec32f81f50d1d0ebe5cf860707570c340ef8674861b0b04636803286071454181869885cb1b9436282e50cc1034e1d583af1852034a102c30d04090ca6269832889731fc43e387cc895311f4270449989e2098e28c8c6d09ca2d9420184bd0106236c04041bd819e22d207acb290fda03d2016c8ef037a20cc131802d0a5a03d647788330066033c27784e901ea1be219dc51f06750dde3e28376860b2b5437783050d2d0c664e88318844309742df822086a726e44b8880113c60d4a241c5ff097110e600782cb03ee20cc3f688a8876b146421c414790b2227c17f81470d31099e4ef83b484170b04105425384a6099a1b2c62b06ca1782110c5e904422eea1b2c47d0b7a0d92043c5e9010e2eea094c83d025112061ea865e874b0e942ca4129907620ac20d8129105103c640b80f11079021e315808688ef29342c243cd8f6a1e4c2c28477093508ce27e82328193189c1e6400f8192274400744498a32134423e855b0aba13a435a814483b7134423e855b0aca076c1984329865201d445b431f96722a82100c403063d048e35a862b0b7a11f44d882010246095401486750282081c15f844888ef13fc55c4205819e0b04102867488c709742df891088bf190453c4177926616040bb827488a707342de83b3160a06f4496852d1042013a01ec83d0079114607e8b1486bf04ec189835e8127024c5c240b5855e04f402d80b4858f0b1c2e083b30a5a06321f3cc29062106ce0d9824598520a320d9cb09048a0f9c0d9444b809602e2208c7ed082109d656c861105e209d444342c7858e27641058aaf0f6e2f72208c9e1082111163798b7315bd10e625a8b6509c90c3e557830e86ef24d41bb850716a910d651285d085231cdc19f403d905620a420d829114ae1c8446f803d100620043c9879f0f8e28145398ae70b9e0e840ac84cc886703441938827070a203a207c3a1152a1b1c0e8861f0f02103a216c76706cd10ae17c8696883b13441d981ba867f0d0c5b7833e882b1d141e888190e7e206c2b6856b00d504ce099834287ef20a4243874107ed104e1fd842c882300cc06784e8880f308c3cb8119045d0fe6225862887ef2d7440643c787ae1bca075c0eb008a273a1e2c72d0dc50aae1e383c50fc50156155805487cf258c215422b87fa1f9a0c3c16d030e2dec14781bf023208ac19741ad835a2092004c195001100e61d984d10c6e16f423e82d30b4e27c41f3803900350c565dd8835104e03f418a8384838f2eec41a883b106229244dc856f18ea24a419085cf15ce144410e836b038d0d862808675182a096c301855906c107060df81c10b860072118cb270ca208c4565429985c20a620bfc3050c4e05fc22843db81b61b54231422194420884505848e8533021c55f863f10660a6201fc4d3007d0b962278695086a1a5a0c4c1890951021e55f8b7d0bbe100420183fb106600cc172808687ab186c22943c3984e167a01fc331007d003e0678c0d001d0ea651889a483f315fc2c3856d03f211921c6c043105501ae0358069108d0de622f861912ba0c5a036c50700d90dd64118731150d029605287830cea13921b4c67518d907f62ae8481088a07f42f1435d87f613921acc3a10d7d0c46665831086af0e4c1cd84b509a2209a19ec51f03d10cee0198c2714cd0ce62dd8a6c863f0edc1bc4311963a00ca167c13b184d0b06067851f09d10afe23b851b0ac10a660f68032852f305423d8654809f13bc274841d009d098e0198b39165e098a0dec00d037a2412148c8290836283213ac1cb159509c6550804884c72a84167424f8d1220a420d83c3095d088e18482c9181e0b141ac89c30b050826283822882bb0b340fb815c83df2b5434b41ed819e0b2a0dec7ed0c6e2f2a0d8c82b102e132406888268063308c3cb85bf031e00c40418357167230cc040405189ee01420d6c819052e203a0cdc5bd063d06060ca831e827f16fc0c783f680db04fc281855c8003164c1118181000201b2026c4c50099003e5be800e813b0a9404e400d801a0edc06c414d89960e3209bc5bd07f10136245804c81eb03d414c412d8bde093a086c41307bd02c615280b081e3170c09b40cd86222f4a062c5bd041103061508a9a817b083c07840b9855a0432038c4d300e1028e2688b9a80ab00642e08054812f061c1484055831e0da40e282631351010e27a80968073150c43140178a860152002c3350022195c415883b09ea028c00284bf102e1324413871b1062005c40f854917860bdc16a87290886189c283853d0a221fd43f787fb0dde286c3a2874d0db61cdc1e8854b068207bc15e40178146001440b8271002e2ac455080570751005e13880b9090630341ed8016800b028c41584f500220cd435d80050a0e00e43068c0d0a92033c27784e907f617741ed835c8073004419a86bb1056028c002883b0a22143c28384f500861fd43f787fb0f261d143a686db0172207c2a482f705aa031405b88ab09de13a406083fb07b6053401480d50072211410986270436087c0198831067a0af414a83d1010623aa01cc70f147a02f401c849a818b207c15f82c10d1209bc136821f09320dfc42340c19076207c17b8335115613bc3db84e907f6))) (q (ReplayFast.packedGroup 6 0x13d42b383c10016203440b80f1011e200c40088070f261d1439f87f10f5a13145b880db0dd2071c010857b143a1e34250817d01260f22047c4f505fe2b1c5c086970c4e163436586ef0f1a071c3fa87f90f261d143d68b85050a023c04884a1070e0f220e3c0db019903c627a856702fe08cc06988031002201c4a5873f0fe21eb406681a1143a297437740d38ace08cc0bf82ff158e2e0434c86ef0d961dbc06687f512961cfc43c836d118d033626286e90dc5014640f882b066a20c42b3883b04f613d4066880f16f2034c414883d0836121c065810f0e7e237c56381850f261e7c137826d06fa014412740d39062033440785b1105613d425180d3106a108c3fa87f70fde252c3e5889f17fe071a069c2a101e2095c61486310be62994116858b0879033641584f5103e20c4069882712da2eec066882908361d5a066c0cd04ae03c631782be81a720ac27a83351062159c41d800b01e2203406988290836121c065810f0e7e1a644c482b712ad034e1e082a1105620c42b3883b0946034c06687ed04ae10bc23a8241106a2eec524842312b2208c3fa851105e20c044a5809512161b2c1b181750ede0e9201bc60d006d060e0d78ad4814309a40c14023883a06442e582e703be008c03280a083270b9c0ef878309c60b32077c0ef05ce064a07ac5bf01e908d61008299061a08d433a8023106506260b6818884e30d9c2e742558b7e146466182c11756309c4b78926819f033c2de8c0705c620741d68aa084030c2c0f28aca81df19d407741e98bd20d945dd4193801e07dc1d582cc81df003c077416f8b7a0f9418e86d681e716fc19440ef89da0c341fd842681db0b4c0f4805704e10316170843881030f9c290841d0b9602fc0fe818108460204278822a8167134c05981bb0cea0ee40b78193007d030e1b480238c7e21aa00bc5190016005c280835c802f30541c880230402030c07780f301da1c4c00b40ad8b7e133c05689d10189078628381e080b316fc169896f00ae0164177842513aa09e202cc5bf04aa1a0c33d825900b2182212acbe908fd057e13e8c26823b1ad412e85bf0016057c24f8c1508f6109432e8c27023a1852057c05717b602ba0f4c07900ea0f0a0e6c51b056500be0e6816b005e0c4c060832300fa0e241d68b2081ef0f9c31a83b90a4224bc0fe80f701020fc419140018f8600020eecc0d17a907062b381b70a26145409387bf11922db40ba81c102c628dc447826f04da1ec43e2840e824f1ecc4398126836f159c4b983a30742049c3ce87bf100212bc5b6885b0d35049e3d987c70ec215fc2e7826f04da049a0b9c25504b6131c33a81dd036e1852014c237004a1ad412a825b098e19d401481e904fa0d3c01983f309ce132c0228172846f11e435a814304fe131c2b085010cea305412d83be829f30540a78857194208dc1a84327804a053c193851b18510a5e269814302be127c14b811d0666305423d83bb15510a5e14b849e855315fc3dc86d9019a095c19882a9004a09242788501089625da124c02504920c9e05c804509d10c4635a836118d90a26277828909c90afe29482b3880213bc4f0828981da249212bc9070181090631789da817f02fc12085ca831f0a8c0c78797064e30cc00e81870101041e1d9852d020d0406009810114fe259a128c5bd04a107be3718a0903dd052e3f884c48167050c28c84d3016615742e284e6823f047c0a54251854223bc1448310831b0a844518ccb162613a428f818c83fb0a8414788a3097a0c4c21d41dd8d6a0abc1df814304aa096c15f835b0066046428f80ab0c2a016c54b414b854211e430a851f0a360e0a08fc5190d6a0a8423c85610276309c07b831106460fcc59540f7986a052a05fc2a103020a244518311010218fc169405993a218ac2df8b2911de25bc169803300b202fa059c2af09a6050c43080b28187277c0618519007e134c0a184e906ba190405481fc8187004435b84850826305407782b3027a016c12880f7018600ca077cc15005202e412b8c7100ad02a661c80a9005229e40ee8821006502a661c80c313ea031a052c62b0b7e0292024c5bf0c56167c1698b2912de28cc3f68bdd104212dc08f804909d202a42ab80ee87c33054157827900ae016c20b432d8542046c4ef8244863318ac2df8b2912de288416987ed14662f74410804909de016418c42c787c20b1a08dc2a113be30a406085f319960c445898195006601f408d87b6818b11f426b82b100322fd41f484290c1102b623e85bd09ae0ac400c8113179a03141d6832d00ae02b219ec48f04b218ac2f08a3b15550cb66138c1700650b3e2de8aab032a0f9451083ad00fa066c28f882106ca13a402480f313a1066e0c782a3033505ae2de8c27065a26c4556825504b600a4019842902d509f635a813b0679092e07d82cf10ad00e642580390661063613e818c804f073409b845309b216f421184f10496006c06280c11626009c27441cd8b7a0a840c08a21039a0f941d6807d0181114e039871b08a50bd617a8b508167050c15784d30165132e017851b16c6139a012c6b5054200940a0850306460afc61444c589fe2a0a1eac5190d6a050c15784d306c2157a1a5c44305420f521a4caf90692112428189d0869313441a581bb116e303461e404186920102227c5e917763034340444389a2) (q (ReplayFast.packedGroup 6 0x4440028827177625b2000c0150002203c0038084802b00044078007104a01fc406829d107620c41a680510a72207c17b82d5094600542a587450eba200c17a8966802b20c40038825103e00540288001101e01fc251880d053a20ec1a685b10a720bdc16a8567069203f404a85e904c613c42a480a31785025662f8b5a80ff000440780510a72207c003883b011601fc57c80859052121c41885b10ace20ec1198825069a207c00a85cd010a15245e187290c4a14543fa87f70fde1b2c29a83a70f0a09bc54a884707de0dfc1b84085906216c42b3883b046620a41a68c8709fe1b9404280938a2a144c4224085906216c42b3883b0466321c27f86e30efa20a424380150b9a29c40428803100212543da894b0a6a293c1cf826f16460fbc10c407f904a20c4407834d05ee0b5440c81ad0a962da43a187450c4a1d3c3ae80d71349000640f8007104a20c42b3883b0002203403f8819012603a44144093800e000403f810b1032209440f801510622034028853910760bdc16a84a30a32024c04a88270b5e05fc04b84f10a92028e1a38625024a145a04bc519198613a45b28be6812b11f422485c3014501fe003800100a2209440f801500fe20a43a080850a0e025c07e801d09b602542788729119a097a04ac2a318da13942748403028a2c4c126809515ae00ca04bc47d0b86025c051c4f10cea152430182591275025e1518c6d09ca13a42018b13012a00cc0c5828e812b0a8c08a80971041021641488310ace20ec5388bc51786200c2ff85fd09fe1e7c29a86e314e609bc136835880ff0a8c0008831000e014429c8825103e005441d84a3069200740c3807f010a13c433a85490c0605c412c860d0c4a189c0df8c390a2e062c04a80f9065d02161a485191986098c2748403018e274203fc051000e209440f8015069220ec5e28bc30bd21262000c0511076001c412881f05ee0b544188567014620a4243800107a2108420285350fde1454289875110062d6c5b082bd010a120c10f88448003121c045819f0ace09ec05888270b5e0e74261823311be02e428a800104da123405e814b0f7d00062b38735000201fa05ec5af0ace07ec3d2848c817328a453840a380a214e40038825103e0b54418883b09462be426988190a32024441385af02fe024c05184f10a921ca431287ef0a2e1d3408189a48147134c1da40939032209440f82d50fca2f0c40084f10e9e0ea2048c47d0b86044c00c83e906e62a22047c12b068d01460038825103e001400ac83b177629245e7400f907620d45248958800f20c42b3883b001e0054077883517762924010881900a2203c2d8897d0f7e1f0c3d987c715da2014345864d0b9e17440b2837f0396001c565878505e2102c34d405181de29245dd883505c21ad441882ad04ba215c23884bb058a050441984c700a220a45e088270b860d1448080eb09ca140405c40519062159c051882701fa00742d7864d0f62224c3e287ff0b9e05d41f580e70cea330a010c0ef05c21ad41508222802b003c35a88310ace20ec40f802110320f4417f8015101e16c40bd80511052121c3b086d304c21efc52482950536164c1b0880d073a0c944134051906205ec2d882ff00a220d45dd8a4912fa21ec3df829505361ecc406838507fe209a028c5b105fe1ad42b383d5101a11343a387c312a21834028882701fa029c07140518d6a11f40ed8aa70ce9005641d881f0042206417f83d11062159c0cf8015106a2eec5248051105214d424387c91006108421a8bc90b9e1ec40e781d303a2144c0ec871d0ece05a41b3858480a320ec00a8a49177620d4156802107a2206400788310ace0a5c28c8051104e03f400e85af177e011c462864d07360e5c24587b111261f143ff89bb0b9e05d436380e70f0219d41f6820711a5014628c86b501f6156c280814e802b0ab401083d11032003c35a85391062159c41d865706c201444148535090e200c21087610ee21e743df8015101a1d0413e8067181a01fc07d839d104d0056243819f0116002c41385af09860e741cc80c9112e0052028c6b5055a0d8414b851919860c442748403061d008640f800f1062159c41d8657054208dc010883517762924028880f0b62023c4148741090e06dc28a8513024e1efc40081790ffe15c40ec8a190ece09bc29a88c50f92102c441408f8b62203429c85670886146441380fd014e2efc1c28357072e1ec43dc88930f8a1de42b9888314460b5c2374051854208dc40f825d00a220a43a084871782070441385ab068a023c193841f01222b0458984ec81231ad4150825d06be08dc26382490065023e1a280fb0d6a0a8412e835f046e11e40128501017a083c05c888b10ae298c481855707bd01461508237101a159c221882701fa16bc1544021854208dc23c80250d6a0d844e8834b04fa077412e8028801f20ec418882b004213d4007880101961fc441480c50845003e1708051001e031442788dd105101464188835177629242118b0b0fee0bc43e581a90591008641588310ace20ec32b881f00a220641e8808f0782008440785b102f6034c40188010196252c39f87f112a2164c24481c70c4a3102047c4f505fe159c41380fd0b5e25b40f584c907b6192c248817f0bfe122c16c86e50dce211437f83071006201c3c987ad0942068402940219056) (ReplayFast.packedGroup 6 0x40688433104e03f42158385025a183440785ab12de0ac407680588043004441d80010cae008440c80270a7200a4414802d101a045c0338039104e03f400e803d101e16ec02380ef010e20d45378315070a114427e87b10f721e6c3bc839508ce2c5a023c8190536004c02685bb090e195c40f83d105fe330459e87430e8e2af43d987910eee1e1c1088b16807b1ad400085bf055a09740238bf50d0619d40af4039805a20340148829090e009c0108819002220ec000812314de00e4407801b053605ac102881f07a211a201cc0270002048c0168029049603ec1a282eb184e242413e402d805220a401386b500420004157811d101e00b4413801f0b7605cc1df82e105da30541e8847b0a02185428f844f03ba29bc228402d855e11f42ea83250776131a014c027000200e44138029101a00b440780130b76008440c829b022e03f429c80111076195c01e8835177629bc1c282330f621ee444f870b0ef203fc5118b17086e0c143c3403d805a203c0008029022e00e441385190a7218ac11a82890802100c1fd8c15005e13a433a825b0c06117c6388c7d0066154c5ee88b6805f004441d8819103e0bfc1e8880d00260a6c25180b7155e12f41c983390ee61dc43bd874f113e216438682c301fe259c10e8b84805b000401c8029003a146435a85bf055a09740238bf50d0a1a0c33a8c270276199a014c5190d6a0abc0a184d30caa157c23d8675182a096c143402780220cd441d882b09ea009c41380fd099200a401688290836097c3c9810e805b009c01484dd101a20ac41384c901fa13d40088021103220ec016880f053616ec0968835018a207c1e882ff028e28e43d8878f0fde15e451781c70912122c0b286be805b009c014801d01fa20ac00085bf055a0974110831903922dc45378163150900a64158027104e132407e84f50022008440c83351076022c0148829090e04d45c14029855e022c01380fd104e20ac0008029101e007c2dd812d106a18ac01685a9186600bc01e80b5027a12cc055403d800218ac4e889250bc20fec58483e0805f0004315805b04ee015c492816107f60f82016c0010c560abc01081990bce17841fd89d10c06305402d8b6b04f100a6251882b004e209c26484f50022008440c8335107600040cf822106322dc441a8a6f01ea1fd43f787f9103e0f443a2889f0f5a0bfc4268bb5060e28b456a848b0e960a7c0374027905613d4008802110320cd441d8027101a205c0148829083623943cf810e80530084013880d000216f441584f50022206441d871b08461fd43f78745113e00a4407829b005e00b440f402f80021f7c1048a0e80530044010883b105613d4000871b08461fbc44f8819076616f407a881f137a2132013c0010b7a20ac27a801110320cd441d808b055e002c1ec8829083620f4243810f026a1e7c49884ab00960e4c01282e104f216940ad80d8804b121c27a8819103e0f4447485791001008600082a1004e1ad4010802501ee11e411b8829185e0024014880f00360d7c0ee802f062a13c408f4027800220ac27a8027104e03f4264803d003a118c40785bb025a20d408d85e916e21fd43da8793139100f601380fd104e20ac1508001185e203c2dd812d106a0cb44e881b300b60bb413c4027905613d40008027026e1fd43fc880d102e1eb401e882908362f4201ec2510001005600082a304e500060088000801f20ec415812905a2001e27a8b7110461fdc17887cb0592072c2e84001802a20a400082b5000e209441885671076021441a8bbb149200f440785b1190e0d341198051001e108c28a85130fea21144a58091094a24a2028c4ff012e1bac399809306a500f6418883b000e00544128001010a20d45dd8a49007a20a42438567011e20343a0838f11be024402888448123121c46f8bbb106a159c3b38091012e108c3fa87f70f261f2c1388938812f13f427f86e481232eec41a88250ace316416d87f70fde115c3e5889f03e2173c4dc840b08ed014610982fb098e0142047c831000e2094000808517760054414883b14922f044138835007a12a426b851b012100f641484870ace00f2042c0ef000901fe16e808e802b005429c84a30002001c41288310ace20ec28c80ef00fe20d45dd8a4905e20be417e82fb09721efc40089b90a2e10fc19087590b6205d440782a30515005600a880d000e2094042880f053a20ec418834d190e16c44158001056a00144188567107620d45dd8a49012e0bf42368511104603941a984f90789025e41d8a49177620d44188567012e108c00787f50fee143c3da87cb108a193421685ce812f13ec27c86eb0dca1ccc422850f06a502160cf8007104a0054406882b025e20c42b38657010a042c17c8005107620c441a8bbb1492137c585882301ca0b6c400880909f21bac3e386db0e7617441a18215067d02160008007104a0054406882b025e20c42b3883b0cae0a8c0a487ed000a205c27a883517762924211800f17fe208c25c87f70a220bec3d488010f9615142e78409088d005600a8001000e20c42b3883b15f20be403fc8310a3203bc41a8bbb1492014658584b9100100564158007104a20ec4188015101e16c400284f5106a2924007812d16d2141c07e8a7b103100564158007104a20ec418801505f2001427a8bbb1492208a00ac82b104a)))) (q (q (ReplayFast.packedGroup 6 0x7400a880f053a004441d8001022e20a4243838f00720e1c018802d0fea1fbc3fd8793113e1b6c070869704861162016c0111076008441280010036045c00e8829101a121c1c78005002a203c14e8027005a207c23e85bd00720dec08683b1170e0eb45dd868f05a20b2c0f6831e80630084002801b003a005423e80010b7a00e41bd810d07260dfc0138a6f177620d441484870022045c406882510760bec01887f50fee1fbc3cf873f0f96110425584b10d2601840ac85d08073004441d8021104a000400d8117003a20a44068487071e0054407829d004e00b45378bbb106a09ec01c803b00821fd43fd87930db603841e982430dc5010662c8b6102aa1b8a01dcad50d2e200c3da87930e7e161424e803b02ca1bb201cc02714de2eec010801b003a00544078825101a004441d8001022e20a4243838f05f600c43fa87ef0f6a1e4c2208585127221140b3809680630bc4008883b00422094000801b022e0074414880d090e0e3c00a880f053a009c016881f177620d462c868f02aa0f74168842f00ca0b2c0f68b09019e065c019402d977620d424383f505ee2f3c3fa87f70fde1fec310879303fe227c36d80e107a607ba013c01b101a00844128005003a0054407829d1052000408b80ef059e207c41380fd05aa004c2dd804d004e17a44e88b5b012a0bcc06a87f50ad61ed43c982111645009e41380010c56177c4ef8a99067600b200ec0010036045c40680050a72004401088251076128c20e882701fa00c440c82f90216007440785bb004e20d45dd83850f621ee43dd889f0e161cac215810111c1009e40788190002107441385190946045c406853901de207c16a802700810076010801b0062042c00882f910320014000841d003a128c4068539104a20ec2df8039106a2eec020881f04aa13c433a8423104605c412c87f50fde188c0e18745113e259c0ba81528083004441d861701be2f145e78103043500e6008800101de0cac0244031800a000420e80fd104e146400d8117101a14e40088021104a195c0168835177629bc018880f053a004c2dd838504661ee4438870b0ef21fdc04d8b1718b22a2a018c0010f2e308c0188083027e2e1a016c539002220ec00081f301de203c40f829d0b760b5417b802716b6025417987f50fde1fec34381670f26227c36d838111660102013c5bb053a0004315828907f6100432b85e90bfa178405484e909e21a4403f87f509061dd458c401b800a00440108825107600042c486570116006c4148487004e209c07e84c3005a206417c80390b9a18ac0778035103e203c0d68053039617842f48617178a2f3c0818513043e0fe2029c825103e0b541e888190f4e0af411e87510e9e105440088b280730be440c8487104a20ec41a8bbb14de014427e84ff007231643fa87ef0f261cfc44f849d04d600fc37e40399032121c37386e30dfe00fc40188010f262bb4029849c806b20640088829107600042c486570b9a03bc40f83d105aa00d42f4861716b62f145e781030fde144c1fc874d043e0af201ac0010c5616fc0528253098d00b600d8829004e209c26180fd090e022c0028021104a00b441a8bbb14de005440785bb062a0e144628233013e13fc438803b00a61fdc3808c590d9d00b600082a5002218ac0f980ef039a007c146822f00ee04e404e83bd051e27440ca8c3900ad009e00d8829090e004404580050a720084412883b000202b440781e9004e206417c81ad005a20d4537803900b200d4028ca6f106a121c211882317b21fd431186210a2a291c3794035835a2064407847d000216f44148487002214e441284f109fa13fc028849705820dec1bf810d07620eb40198213006a016c40188010fe22bb402e8c590799016e17c8819104a20ec45981af007e1bcc37183d7156e316201ac1631646207401a405994de20d417c88191052121c412883b00b20dfc24a882317b22ed431186210a2a0f1a02cca6f106a0be440c8829104a20ec028842317b21fd425387b50e8a02242bf405185f22064414882509fa13fc01e857f0b0a06940b381ab012e1b8c38b803f100620243a286db02660a0a01fc8251076060c215403d85f220a4412883b0f621eec44f86db085622cc0d782430c46025c422403994de207c1e88ab707e900b600080ad09ae11f44128011107603bc1b2881f13a201b45e24027800216f426b82a502de06041f2881f027202bc5e783ad1379006e00280110042209441d800101a22be407984d3104e03f440c82f9035a203c0dd88b70b760e4c1dc83b700f201d42a1803f0b36006c41a8bbb14de1f8c11987b90f7621c43d986db0fee28e41218b6108461a2437384f107ae330c1f586f480370004613801101de27d40f1832b047100160088021104a0004415800509ea20d45dd84230fea1fbc3fc87b50e12227c3d68029004e06c4406812f12821514283822900be006c41383850556203c04c829504e6042a00dc82b000200440108825000a13d421187ef113e1fe43d680290362009c406812f0a8a116c41d89410a1e141c0d087fb0db620d42de83b3005a006c4828a8907c500b6412883b0002195c0cf819b10320be4215810b060a188c1484029905613d441d8829083604a441e8337117d009e0108825000a004441584f508461fbc44f87f50f6a2eec41a86bb1076) (q (ReplayFast.packedGroup 6 0x1154168801d098e08ec0ef81e70cea083200ec0130c82004c0008abf03ca07dc2c585e715420fec2a8860a8033004c18d8b87098e0ec431f847313b500560008013000a005c407824708c20ebc30681b9037a256a006c0010026001400b880f001220941238003107617dc230882b16e21fd43fb87ef0ff21fec39387d7113e1eb436d897b130a00a4306861b148205d400682f9035a2c44101400d802600041d9810714ce099c1c584108013004c0008005000620ec2fb8335046a080414c882b071613d45b884110fea1fbc3fc8829107a106c3c9879f113e1eb42438105030a1a5424d8a2d0a821bbc0a680dd0e2a04c2001c001000a000c41380431056005c2e580fd103e20ec2fb8461101e0024414898106f208fc27884fd09fe0054006882505aa2f1422e82f2802b0014000881f002e11842fb880f047e209c1bc881907a20bfc00e84510f6a1d142b5856d145601ac14281a30501003600982a1018630a4122818c8013001441380431056005c40f880f0012209417b82d508aa0a540d6829d00e22032004c0010026001441380431056146400b85cb003e03f440780bf001a0024053802f09d213c44bf868717290026009800109a6050c15780b3044d000e0018001000a004c40f883b0bee005c230880f104a1ae417b835505aa091c3fb87fb08aa1f5c36d81ad053a26141a0880d08b6048451a8129178a135c1534003800200141e0881f107617dc00b8461101e173400c8829090e08fc001881907a20bfc0048539002a200c40088050e8a1cfc3f8874f0fae15ac2b68293019a1314374872d0d7e1b940eb806905860a1414080bb034e120200ac001000a0bfc00b84610bee203c11f8487112e0c5c37784ad003a1e1c3fb87ef0f6a1d1439f87d7074e15ac03582850502069c0d186630b0e0e1c2354009905220ac41e8024800700140008013103e005c23085f7101e08fc19a827b0542000c0618c29048a030466580091626131c01984ef080601f2001c005002a20a424385f7105620f420d84f516e2043c3f787f90f261e7c44f84410f5a126c51f81050a8202340014019800a004c2fb8017101e10741d9882b16e21fd43f78745113e006440c87df11da26d414d84d510190066009800105420cb41f3838b0a52278200bc01100020014009883b0036067c00c88270b6e005c07e8043105608d4010802705f200b4411802b0d2d00b60098005008620ac0c4860d005a20a428c819103260832016c013000a0624021882b0042009c40c8235104a006c0cf8981005a13c427e84ff0f6a08340fc81e0804f004c5c38c228043030c00940178002001400c85b7104e20ec00d881f004220641e880fd008600c430d8619004e005c4128bc50c2e040c28b403185fe006c0cf8823109a00ae27e84ff100620043da87f103f21a3a00bc013000200141568827008620ac07e85b70036186c30c80271052146400b880d014e00ac3da8793145615fc0b1868712fe1274278804b06ba305413c402b800a0bfc00d819f0b9a1d443fa88030526033426286e90d1e12b43ef872d03f2018c08187b1058621640ab81d6804f000400280150c32186c2db88270036067c261848708a200742b5856d0f6a1d143cf806b095e0a1428a8444804300140098019104e1e5c6118119008606e44158021031e101a010c0130186130200cc0131076006c1e58819058e20a401082f9004e062401588230d2e13c4401820d0f3e141c4728019101900ae0098005002a0f2c41d802105f2009c41282c7105220640cf861b0c3200b43a2879f00320fdc406810b0056019c3f480a10505006600983cb0312209416388190b8220ec00c82b100621fbc3fc889f0f5a2384014850709ae08342808675182607143af8c528063004c00d8b710d1a20ac278820a805b00143fa880316c23164149889705c9009e00280130002008441283cb058e20a440c85c10036207c1e8835505aa2f3c5e287f50fde183420d87450e9a1fa415e880d0396006415884cf0bce162c43285e1179a0fec02b84310c15008600983cb058e20a440c801b001620340338021046a20ac5b88739147d008600980150796206416388290016203403383c1033e207c1e88117090e0084426880310021e4c3cf873f0fe21dfc258836f0ed60f4c0664021800a20a4243880d00ce186c30c801d0e8a1e7c39f828507ee1064132401d800a1fd440188970959006e2fb8004802b1624009c01100023222002c83900030004008883b00422094002801b101a045c00e8829090e004c40c82f90216019c00a882701fa009c41a8bbb14de014459e84fd09fe09ac134802d101e00f41c2402d890e00040cf85bf006200b2013c827105214e4008883b01de00d4023880e802b0074414801b101a004c40c80670042042c00882f9104a20ec0008117090e0e3c00285bd002a009c40f80ef106a29bc59e826b04d200c4020803f15aa1afc4018a8706d62a8a018c2f9103220ec3fa87ef0e8a1e7c44f8283096200dc215402d904a316402084651572238c01f4027842e330200ac00508fa00042de80210bd22eec0f480ef0679004e00e88290002006c08b880d000a14e401088250cae00544078027106a2eec016882701fa0c5400985bb070a13f43dc88710ef21fdc1e78c59012e1e22016c027106a006c4068021104a) (ReplayFast.packedGroup 4 0x544128a6f1076089400b8829001a203c23082470ffa08cc4ad887f05f6042416d82dd0a261bc2006c0030036001400480010026003400b883b044a29bc00a8825001e1e5c611802705e2146c4118ad9160e13c440183eb09ce1ed4589879500aa209a00bc0010006006c0098009001a00544128a6f1076089400b880f1846009c178852906e9005e000800300260014004883b044a298443787d301fa1fc420e8b4510550056009800300020a840068c0f032a0c2417482e1163e2c346188223033a2c2455086b715de298c13c400d8006006c000881f107608945378017002a003200bc00100060014004801b10760894414848705720c5c1818ad9095a1fd43fb873f0f960aec2e840158006006c0008013000a0024150833514de20ec11283e70a520ee40fe84b500f6005441385b709ba03f43ca8233122e1ec443887b309fe1f143fb87d30ba202043748cb103a2067c36240158006004c000800500120a841f3852903fa01ec40683b9096a12fc41d8225083a01cc415846114862d1427a8955034100365e78824801320d4001c0110002004c0028009104e000c00b880f001a08d44128023002a20a4178898109e200845c381ad061a1154168801c801b0014004838d104d00260028003002e203c0048825001a00541788019035a))) (q (ReplayFast.packedGroup 3 0x261c64584ff05bd001e001801b0002002400280151052003c40f82e1107600341128a6f000e20ac19a8819033e002c41385b70f2a260411987b110e21ecc27f889f0fee1f4c0fa400b8026000400182e1001605c40b6815d0cea2a8411583ad046206d2005c01300060ab400585c105c21a9413c84c7008a13bc427804f07fa20ca00ac0030026000400d8009000a003c40f82e11076089453780071056107428c88270b6e03f425c8795122e20043d884f106ed003e001801b000a00240008a6f001a206441d8225143e0bfc40082b910462c1c3f887c7081a322c374888705b21b8c0e98a1c801b000c0008009000a) (q (ReplayFast.packedGroup 2 0x2400d8005001a206441d822514de003c40f8007104a0be42158823160e200c400840d0f6a1fc43e38c591916221c16882dd03961bac11d87330426075402e815109261612003c0030002006c0048005001e207c537883b066a001c4078461046605dc0b3800b0fee1fbc3e5889f04e9002e00480030002) (ReplayFast.packedGroup 0 0x880030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h42 h45 h50 h58 h59 h60 h61 h62 h64 h90 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u109 := (R (R (R Z4137 u45 45) u60 60) u124 124)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1086 70),(R u109 Z1892 109),Z2782⟩,⟨Z516,(R Z1345 u59 59),(R Z2060 u72 72),Z2909⟩,⟨(R u7 Z695 7),Z1549,(R u109 Z2357 109),Z3417⟩,⟨(R Z919 u3 3),(R u42 Z1704 42),(R (R u50 Z2563 50) u58 58),Z3665⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4094,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1127 7),(R u70 Z1944 70),Z2820⟩,⟨Z560,(R u90 Z1402 90),(R (R u42 Z2143 42) u58 58),Z3257⟩,⟨Z739,Z1575,Z2413,Z3496⟩,⟨Z952,Z1760,(R (R Z2642 u113 113) u123 123),Z3721⟩⟩,⟨⟨Z391,Z1172,(R u7 Z1977 7),Z2845⟩,⟨Z609,(R Z1452 u61 61),(R u42 Z2224 42),Z3318⟩,⟨Z781,(R Z1611 u64 64),(R Z2458 u64 64),Z3572⟩,⟨Z999,Z1799,Z2683,Z3787⟩⟩,⟨⟨Z478,(R Z1212 u72 72),Z2019,(R Z2884 u64 64)⟩,⟨(R u6 Z648 6),(R u90 Z1508 90),(R u109 Z2306 109),Z3352⟩,⟨(R (R Z840 u89 89) u113 113),Z1639,Z2485,Z3620⟩,⟨Z1041,Z1847,(R (R Z2748 u113 113) u125 125),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),(R u6 Z1909 6),(R (R Z2804 u114 114) u126 126)⟩,⟨(R Z526 u67 67),Z1365,(R u57 (R u42 Z2072 42) 57),(R u57 Z2928 57)⟩,⟨(R u7 Z706 7),Z1561,Z2387,Z3434⟩,⟨Z928,Z1720,Z2594,Z3690⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4129 u60 60) u124 124),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1142 71),(R u70 Z1950 70),Z2829⟩,⟨Z566,Z1407,Z2181,(R Z3261 u125 125)⟩,⟨Z749,Z1581,(R u109 Z2419 109),Z3512⟩,⟨Z962,Z1773,(R (R Z2646 u113 113) u123 123),Z3759⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1184 u8 8),(R u71 Z1993 71),Z2850⟩,⟨(R u109 Z616 109),(R (R Z1476 u89 89) u125 125),(R u42 Z2234 42),Z3323⟩,⟨(R Z790 u72 72),Z1621,Z2464,Z3579⟩,⟨Z1003,Z1820,(R (R Z2697 u114 114) u124 124),Z3805⟩⟩,⟨⟨Z490,(R u57 Z1231 57),Z2028,Z2888⟩,⟨(R u70 Z664 70),(R u90 Z1513 90),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3376⟩,⟨(R (R Z866 u2 2) u26 26),(R u1 Z1649 1),(R u57 (R u50 Z2493 50) 57),Z3629⟩,⟨(R Z1051 u69 69),Z1851,Z2753,Z3861⟩⟩⟩,⟨⟨⟨⟨Z141,Z4063,Z141,Z141⟩,Z1105,(R u6 Z1918 6),Z2808⟩,⟨Z533,(R Z1373 u123 123),(R u42 Z2118 42),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨(R u71 Z721 71),Z1565,Z2392,Z3445⟩,⟨Z935,(R (R (R Z1745 u66 66) u106 106) u114 114),(R Z2616 u59 59),Z3708⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4155 u60 60) u124 124),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R u7 Z1962 7),Z2836⟩,⟨Z577,(R u90 Z1415 90),(R Z2194 u59 59),Z3299⟩,⟨(R Z760 u8 8),Z1585,(R u109 Z2424 109),Z3521⟩,⟨Z977,Z1778,(R u50 Z2651 50),Z3775⟩⟩,⟨⟨(R u42 Z434 42),Z1194,(R u71 Z2000 71),Z2856⟩,⟨(R u109 Z625 109),Z1481,Z2254,Z3328⟩,⟨(R u1 Z798 1),Z1629,Z2471,Z3593⟩,⟨Z1019,Z1828,(R Z2722 u61 61),Z3826⟩⟩,⟨⟨Z501,(R Z1237 u26 26),Z2038,Z2898⟩,⟨(R u70 Z674 70),Z1534,Z2329,Z3384⟩,⟨(R u90 Z882 90),Z1661,(R u57 Z2502 57),Z3652⟩,⟨(R u6 Z1063 6),Z1879,(R u50 Z2759 50),Z3874⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z4074 u60 60) u124 124),Z187,Z187⟩,(R u7 Z1118 7),(R u70 Z1935 70),Z2814⟩,⟨Z552,Z1381,(R (R u42 Z2138 42) u58 58),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z729 71),Z1570,(R u109 Z2409 109),Z3472⟩,⟨(R Z945 u67 67),Z1751,Z2627,Z3715⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4162 u60 60) u124 124),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,(R u7 Z1971 7),Z2840⟩,⟨Z586,Z1433,(R (R Z2220 u105 105) u123 123),(R (R Z3312 u124 124) u126 126)⟩,⟨Z772,Z1599,Z2435,Z3546⟩,⟨Z989,Z1789,(R u50 Z2660 50),Z3782⟩⟩,⟨⟨(R u90 Z453 90),Z1202,Z2005,Z2862⟩,⟨(R u6 Z638 6),(R u62 Z1491 62),(R (R Z2272 u106 106) u124 124),Z3337⟩,⟨(R u1 Z809 1),Z1635,Z2476,Z3614⟩,⟨Z1032,Z1839,Z2730,Z3830⟩⟩,⟨⟨Z507,(R u90 (R Z1316 u89 89) 90),Z2049,Z2904⟩,⟨Z686,Z1541,(R u62 Z2343 62),Z3390⟩,⟨Z905,(R (R Z1687 u105 105) u113 113),(R u50 Z2547 50),Z3658⟩,⟨(R u6 Z1074 6),Z1884,(R u62 Z2767 62),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1089 70),(R u109 Z1895 109),Z2783⟩,⟨Z519,(R Z1347 u59 59),(R Z2061 u72 72),Z2910⟩,⟨(R u7 Z701 7),Z1550,(R u109 Z2359 109),Z3425⟩,⟨(R Z921 u3 3),(R u50 Z1705 50),(R (R u50 Z2565 50) u58 58),Z3668⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4097,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R u70 Z1946 70),Z2821⟩,⟨Z562,(R u90 Z1403 90),Z2170,(R (R Z3258 u123 123) u125 125)⟩,⟨Z742,Z1576,Z2414,Z3501⟩,⟨Z953,Z1763,(R Z2643 u113 113),Z3722⟩⟩,⟨⟨(R u65 Z396 65),Z1174,(R u7 Z1978 7),Z2846⟩,⟨(R u109 Z610 109),(R Z1454 u61 61),(R u42 Z2225 42),Z3319⟩,⟨Z784,(R Z1612 u64 64),(R Z2459 u64 64),Z3574⟩,⟨Z1000,Z1800,Z2692,Z3789⟩⟩,⟨⟨Z480,(R Z1213 u72 72),Z2022,(R Z2885 u64 64)⟩,⟨(R u6 Z650 6),Z1509,(R u109 Z2311 109),Z3372⟩,⟨Z845,Z1640,Z2486,Z3623⟩,⟨Z1043,Z1848,(R Z2750 u125 125),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),(R u6 Z1912 6),(R (R Z2805 u114 114) u126 126)⟩,⟨Z527,(R (R Z1370 u89 89) u123 123),(R u57 (R u42 Z2074 42) 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u71 Z714 71),Z1562,Z2388,Z3437⟩,⟨Z929,(R (R Z1742 u66 66) u114 114),Z2600,Z3691⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4144 u60 60) u124 124),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1144 71),(R u70 Z1951 70),Z2833⟩,⟨Z574,Z1409,(R Z2191 u59 59),(R Z3262 u123 123)⟩,⟨Z751,Z1582,(R u109 Z2420 109),Z3515⟩,⟨Z964,Z1774,Z2647,Z3760⟩⟩,⟨⟨Z421,(R Z1186 u8 8),(R u71 Z1994 71),Z2853⟩,⟨Z618,(R (R Z1477 u89 89) u125 125),(R u42 Z2236 42),Z3324⟩,⟨(R Z791 u72 72),Z1623,Z2465,Z3581⟩,⟨Z1004,Z1823,(R (R Z2699 u114 114) u124 124),Z3806⟩⟩,⟨⟨Z493,(R u57 Z1232 57),(R Z2033 u8 8),Z2890⟩,⟨(R u70 Z667 70),(R u90 Z1518 90),(R (R u109 Z2326 109) u125 125),Z3378⟩,⟨Z872,(R u1 Z1653 1),(R u57 (R u50 Z2496 50) 57),Z3642⟩,⟨(R Z1053 u69 69),Z1852,(R u50 Z2754 50),Z3866⟩⟩⟩,⟨⟨⟨⟨Z161,Z4064,Z161,Z161⟩,Z1110,(R u6 Z1920 6),Z2810⟩,⟨Z539,(R (R Z1374 u89 89) u123 123),(R u42 Z2122 42),Z3231⟩,⟨(R u71 Z723 71),Z1566,Z2399,Z3446⟩,⟨Z937,Z1746,(R Z2618 u59 59),Z3710⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4158,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1153 71),(R u7 Z1965 7),Z2837⟩,⟨Z578,Z1418,Z2205,Z3300⟩,⟨(R Z761 u8 8),Z1586,Z2425,Z3524⟩,⟨Z978,Z1780,Z2653,Z3776⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),Z1196,(R u71 Z2002 71),Z2857⟩,⟨(R Z627 u69 69),Z1483,Z2256,Z3331⟩,⟨(R u1 Z800 1),Z1630,Z2472,Z3596⟩,⟨Z1022,Z1830,(R Z2725 u61 61),Z3827⟩⟩,⟨⟨Z503,(R u90 Z1312 90),Z2042,Z2899⟩,⟨(R u70 Z677 70),Z1535,(R u42 Z2340 42),Z3385⟩,⟨(R (R Z894 u66 66) u114 114),(R u65 Z1670 65),(R u57 Z2503 57),Z3653⟩,⟨(R u6 Z1069 6),(R u109 Z1880 109),(R u50 Z2760 50),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4077,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1120 7),(R u70 Z1938 70),Z2815⟩,⟨Z553,Z1383,(R (R u42 Z2140 42) u58 58),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z730 71),Z1571,(R u109 Z2410 109),Z3488⟩,⟨(R Z947 u67 67),Z1752,Z2630,Z3716⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4166 u60 60) u124 124),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,(R u7 Z1973 7),Z2841⟩,⟨Z592,Z1439,(R Z2221 u123 123),(R (R Z3313 u124 124) u126 126)⟩,⟨Z775,Z1601,Z2437,Z3550⟩,⟨Z990,(R Z1794 u67 67),(R u50 Z2663 50),Z3783⟩⟩,⟨⟨(R u90 Z459 90),Z1204,Z2011,Z2865⟩,⟨(R u6 Z641 6),(R u62 Z1496 62),(R (R Z2273 u106 106) u124 124),Z3339⟩,⟨(R u65 Z821 65),Z1636,Z2482,Z3615⟩,⟨Z1034,Z1841,Z2736,Z3833⟩⟩,⟨⟨Z510,Z1322,Z2051,Z2906⟩,⟨(R u7 Z688 7),Z1543,(R u62 Z2345 62),Z3410⟩,⟨Z907,Z1693,(R u50 Z2553 50),Z3660⟩,⟨(R u6 Z1076 6),(R u109 Z1886 109),(R u62 Z2768 62),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1091 70),(R Z1901 u69 69),(R (R Z2800 u114 114) u126 126)⟩,⟨(R Z521 u67 67),(R Z1348 u59 59),(R Z2062 u72 72),Z2911⟩,⟨(R u7 Z703 7),Z1552,(R (R Z2381 u106 106) u126 126),Z3427⟩,⟨Z925,(R u50 (R u42 Z1707 42) 50),(R (R u50 Z2566 50) u58 58),Z3670⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4099 u60 60) u124 124),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R u70 Z1947 70),Z2823⟩,⟨Z563,(R u90 Z1404 90),Z2175,(R (R Z3259 u123 123) u125 125)⟩,⟨Z745,Z1578,Z2415,Z3505⟩,⟨Z955,(R Z1768 u3 3),(R (R Z2644 u113 113) u123 123),Z3754⟩⟩,⟨⟨(R u65 Z399 65),Z1178,(R u71 Z1988 71),Z2847⟩,⟨Z612,Z1462,(R u42 Z2227 42),Z3320⟩,⟨(R Z786 u72 72),Z1616,(R Z2461 u64 64),Z3575⟩,⟨Z1001,Z1812,(R (R Z2694 u114 114) u124 124),Z3801⟩⟩,⟨⟨Z481,(R Z1214 u72 72),Z2023,Z2886⟩,⟨(R u6 Z653 6),Z1510,(R (R u109 (R Z2323 u105 105) 109) u125 125),Z3373⟩,⟨(R u50 Z849 50),(R u1 Z1644 1),Z2487,Z3625⟩,⟨Z1045,Z1849,(R (R Z2751 u113 113) u125 125),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4029 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1102 70),(R u6 Z1914 6),Z2806⟩,⟨Z528,(R (R Z1371 u89 89) u123 123),(R u57 Z2078 57),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨(R u71 Z717 71),Z1563,Z2389,Z3439⟩,⟨Z931,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2601,Z3696⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4153,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),Z1952,Z2834⟩,⟨Z575,(R u90 Z1412 90),Z2192,(R (R Z3263 u123 123) u125 125)⟩,⟨Z755,Z1583,(R u109 Z2421 109),Z3517⟩,⟨Z973,Z1775,(R u50 Z2648 50),Z3762⟩⟩,⟨⟨(R u42 Z425 42),Z1191,(R u71 Z1997 71),Z2854⟩,⟨(R u109 Z619 109),(R (R Z1479 u89 89) u125 125),(R u42 Z2238 42),Z3325⟩,⟨Z792,Z1626,Z2469,Z3589⟩,⟨Z1008,Z1824,Z2700,Z3823⟩⟩,⟨⟨(R Z495 u3 3),(R u57 Z1234 57),(R Z2034 u8 8),Z2896⟩,⟨(R u70 Z668 70),(R u90 Z1519 90),(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3380⟩,⟨(R u90 Z873 90),(R u1 Z1655 1),(R u57 (R u50 Z2497 50) 57),Z3645⟩,⟨Z1057,(R (R Z1874 u5 5) u45 45),(R u62 Z2755 62),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4069,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1113 7),(R u6 Z1921 6),Z2811⟩,⟨Z550,Z1375,(R u42 Z2128 42),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z726 71),Z1567,Z2401,Z3469⟩,⟨Z939,Z1748,(R Z2620 u59 59),Z3712⟩⟩,⟨⟨⟨Z368,(R (R Z4159 u60 60) u124 124),Z368,Z368⟩,(R u71 Z1155 71),(R u7 Z1967 7),Z2838⟩,⟨Z579,Z1428,(R (R Z2217 u105 105) u123 123),Z3310⟩,⟨Z766,Z1587,Z2427,Z3531⟩,⟨Z981,Z1784,Z2654,Z3778⟩⟩,⟨⟨Z448,Z1198,(R u71 Z2003 71),Z2858⟩,⟨Z633,(R u62 Z1485 62),Z2258,Z3333⟩,⟨(R u1 Z802 1),Z1633,Z2473,Z3602⟩,⟨(R Z1025 u5 5),Z1833,(R Z2726 u61 61),Z3828⟩⟩,⟨⟨Z504,(R u122 (R u90 Z1313 90) 122),Z2043,Z2902⟩,⟨(R u70 Z679 70),Z1537,(R u62 (R u42 Z2341 42) 62),Z3386⟩,⟨Z898,(R u65 Z1673 65),(R u57 Z2505 57),Z3654⟩,⟨(R u6 Z1071 6),Z1881,(R u62 Z2761 62),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4085,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1122 7),(R u70 Z1940 70),Z2817⟩,⟨Z554,Z1392,(R (R u42 Z2141 42) u58 58),Z3245⟩,⟨(R u71 Z732 71),Z1572,(R u109 Z2411 109),Z3489⟩,⟨(R Z950 u67 67),Z1754,Z2639,Z3718⟩⟩,⟨⟨(R u1 Z382 1),Z1168,(R u7 Z1974 7),Z2843⟩,⟨(R (R Z602 u5 5) u45 45),(R Z1450 u61 61),(R (R Z2222 u105 105) u123 123),(R (R Z3316 u124 124) u126 126)⟩,⟨Z777,(R Z1609 u64 64),Z2442,Z3553⟩,⟨Z994,(R Z1795 u67 67),Z2679,Z3784⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),Z1207,Z2016,(R Z2880 u64 64)⟩,⟨(R u6 Z644 6),(R u62 Z1497 62),(R (R Z2275 u106 106) u124 124),Z3341⟩,⟨(R u65 Z824 65),Z1637,Z2483,Z3616⟩,⟨Z1037,Z1842,Z2742,Z3835⟩⟩,⟨⟨Z512,Z1325,Z2054,Z2907⟩,⟨(R u7 Z691 7),Z1544,(R u62 (R u42 Z2346 42) 62),Z3412⟩,⟨Z913,(R u42 Z1698 42),(R u50 Z2560 50),Z3661⟩,⟨(R u6 Z1077 6),(R u109 Z1889 109),(R u62 (R u50 Z2770 50) 62),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3885,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1093 70),Z1905,(R (R Z2801 u114 114) u126 126)⟩,⟨(R Z522 u67 67),Z1354,(R u57 (R u42 Z2067 42) 57),(R u57 Z2926 57)⟩,⟨(R u7 Z704 7),Z1553,Z2382,Z3433⟩,⟨Z926,(R u50 (R u42 Z1710 42) 50),(R (R u50 Z2567 50) u58 58),Z3689⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4110 u60 60) u124 124),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),(R u70 Z1949 70),Z2824⟩,⟨Z564,Z1406,Z2177,(R (R Z3260 u123 123) u125 125)⟩,⟨Z746,Z1579,Z2418,Z3510⟩,⟨Z956,(R Z1769 u3 3),(R Z2645 u123 123),Z3756⟩⟩,⟨⟨(R u65 Z405 65),Z1181,(R u71 Z1991 71),Z2849⟩,⟨(R u109 Z613 109),Z1468,Z2228,Z3321⟩,⟨(R Z789 u72 72),Z1617,Z2463,Z3577⟩,⟨Z1002,Z1818,(R (R Z2695 u114 114) u124 124),Z3803⟩⟩,⟨⟨Z484,(R u57 Z1229 57),Z2025,Z2887⟩,⟨(R u70 Z661 70),(R u90 Z1512 90),(R u109 (R Z2324 u105 105) 109),Z3375⟩,⟨(R u50 Z858 50),(R u1 Z1647 1),(R u57 (R u50 Z2490 50) 57),Z3627⟩,⟨Z1048,Z1850,(R (R Z2752 u113 113) u125 125),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4045 u60 60) u124 124),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1103 70),(R u6 Z1915 6),Z2807⟩,⟨Z530,(R (R Z1372 u89 89) u123 123),(R u57 Z2080 57),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨(R u71 Z720 71),Z1564,Z2390,Z3443⟩,⟨Z933,(R (R (R Z1744 u66 66) u106 106) u114 114),(R Z2615 u59 59),Z3707⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4154,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),Z1958,Z2835⟩,⟨Z576,(R u90 Z1413 90),(R Z2193 u59 59),Z3298⟩,⟨Z758,Z1584,(R u109 Z2422 109),Z3519⟩,⟨Z976,Z1777,(R u50 Z2650 50),Z3763⟩⟩,⟨⟨(R u42 Z428 42),Z1193,(R u71 Z1999 71),Z2855⟩,⟨(R u109 Z622 109),(R (R Z1480 u89 89) u125 125),Z2241,Z3327⟩,⟨(R u1 Z795 1),Z1627,Z2470,Z3591⟩,⟨Z1013,Z1825,(R Z2721 u61 61),Z3825⟩⟩,⟨⟨(R Z496 u3 3),(R u57 Z1235 57),(R Z2035 u8 8),Z2897⟩,⟨(R u70 Z670 70),(R Z1531 u126 126),(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3382⟩,⟨(R u90 Z876 90),(R u1 Z1656 1),(R u57 Z2499 57),Z3651⟩,⟨(R u6 Z1060 6),(R (R Z1876 u5 5) u45 45),(R u62 (R u50 Z2758 50) 62),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4072,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1116 7),(R u6 Z1923 6),Z2813⟩,⟨Z551,Z1380,(R u42 Z2135 42),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z727 71),Z1569,(R Z2404 u45 45),Z3470⟩,⟨Z942,Z1749,Z2626,Z3713⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4161,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),(R u7 Z1968 7),Z2839⟩,⟨Z580,Z1429,(R (R Z2219 u105 105) u123 123),(R (R Z3311 u124 124) u126 126)⟩,⟨Z771,Z1590,Z2433,Z3545⟩,⟨Z986,Z1786,(R u50 Z2659 50),Z3780⟩⟩,⟨⟨(R u90 Z450 90),Z1200,(R u71 Z2004 71),Z2859⟩,⟨(R u6 Z635 6),(R u62 Z1490 62),Z2267,Z3335⟩,⟨(R u1 Z804 1),Z1634,Z2474,Z3613⟩,⟨(R Z1027 u5 5),Z1837,Z2729,Z3829⟩⟩,⟨⟨Z506,(R u122 (R u90 Z1315 90) 122),Z2045,Z2903⟩,⟨Z682,Z1538,(R u42 Z2342 42),Z3388⟩,⟨Z902,(R u65 Z1679 65),(R u57 Z2506 57),Z3656⟩,⟨(R u6 Z1073 6),(R u109 Z1883 109),(R u62 (R u50 Z2764 50) 62),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4087 u60 60) u124 124),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),(R u70 Z1941 70),Z2819⟩,⟨Z557,(R (R Z1401 u26 26) u60 60),(R (R u42 Z2142 42) u58 58),Z3247⟩,⟨Z735,Z1573,(R u109 Z2412 109),Z3495⟩,⟨Z951,Z1758,(R (R Z2641 u113 113) u123 123),Z3719⟩⟩,⟨⟨(R u1 Z386 1),Z1170,(R u7 Z1976 7),Z2844⟩,⟨Z607,(R Z1451 u61 61),Z2223,Z3317⟩,⟨Z778,(R Z1610 u64 64),(R Z2456 u64 64),Z3555⟩,⟨Z998,(R Z1798 u67 67),Z2680,Z3786⟩⟩,⟨⟨Z474,(R Z1210 u72 72),Z2017,(R Z2881 u64 64)⟩,⟨(R u6 Z647 6),(R Z1502 u26 26),(R u109 Z2304 109),Z3351⟩,⟨(R u65 Z830 65),Z1638,Z2484,Z3619⟩,⟨Z1039,Z1846,(R (R Z2747 u113 113) u125 125),Z3837⟩⟩,⟨⟨Z513,(R Z1344 u59 59),(R Z2059 u72 72),Z2908⟩,⟨(R u7 Z694 7),Z1547,(R u62 (R u42 Z2348 42) 62),Z3415⟩,⟨Z916,(R u50 (R u42 Z1701 42) 50),(R (R u50 Z2562 50) u58 58),Z3663⟩,⟨Z1079,Z1890,(R u62 (R u50 Z2771 50) 62),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
