import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2464015 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 140754468831420) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 11275272232) (lf 11476967587) (lf 11476967587)) (lf 68723839311925) (lf 50583239802900)) (node (node (lf 1433745) (lf 3326241) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 16912449622) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691323553) (lf 436900847076114464)) (node (node (lf 10268893331) (lf 3211615) (lf 10268893331) (lf 10268893331)) (lf 11745452199) (lf 47834057990211) (lf 59930565173291)) (node (node (lf 12684894365) (lf 983047) (lf 12684894365) (lf 12684894365)) (lf 1564857) (lf 15906480331) (lf 7584211023))) (node (node (node (lf 1220741) (lf 141304157569248) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 105565599039546) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 51682885550102)) (node (node (lf 1450129) (lf 3309873) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 131956697071716) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 1153045214162190496)) (node (node (lf 119307280507029) (lf 1089553) (lf 119307280507029) (lf 119307280507029)) (lf 91882494582086001678942224) (lf 43985364631560) (lf 62129722712165)) (node (node (lf 10805829783) (lf 13422362641) (lf 10805829783) (lf 10805829783)) (lf 66524816023593) (lf 14027448523) (lf 131957436039342))) (node (node (node (lf 9740205152083120300038) (lf 3211529) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 2751782947) (lf 123158187999296) (lf 2751782947) (lf 2751782947)) (lf 35738356244511) (lf 53332555767885)) (node (node (lf 1220629) (lf 3211583) (lf 1220629) (lf 1220629)) (lf 7315267629) (lf 46734412128323) (lf 59380406698020)) (node (node (lf 32437673631771) (lf 16912523388) (lf 32437673631771) (lf 32437673631771)) (lf 8855301943827497287824) (lf 8560262142083443753096) (lf 110016824881924623630630956)) (node (node (lf 53328528777241) (lf 983057) (lf 53328528777241) (lf 53328528777241)) (lf 1531963) (lf 53331750395977) (lf 132507192074449))) (node (node (node (lf 1417349) (lf 3195157) (lf 1417349) (lf 1417349)) (node (lf 26940786647049) (lf 13422805064) (lf 26940786647049) (lf 26940786647049)) (lf 1581121) (lf 69825498701855)) (node (node (lf 99516339626131) (lf 3195211) (lf 99516339626131) (lf 99516339626131)) (lf 1433647) (lf 125908377182403) (lf 7382777894)) (node (node (lf 1286173) (lf 13422362631) (lf 1286173) (lf 1286173)) (lf 33538661720085) (lf 1053955576194228418) (lf 139104396091597)) (node (node (lf 7084274890716363292816) (lf 128653061865496) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466222637210) (lf 132506252353737) (lf 9445818464107209818288)))) (node (node (node (node (lf 1161964990027153414) (lf 140754468831420) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 29139809902627) (lf 105565196386356) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 14497259716)) (node (node (lf 1695879) (lf 3309861) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 15705260138) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 141302345490649)) (node (node (lf 1253401) (lf 3178861) (lf 1253401) (lf 1253401)) (lf 16040452263) (lf 98530627489893313900199942) (lf 495455339819909162)) (node (node (lf 2214846491) (lf 1032199) (lf 2214846491) (lf 2214846491)) (lf 1564839) (lf 1062963875027697860) (lf 8523735147))) (node (node (node (lf 73735) (lf 3162371) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 14631256122) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472877) (lf 119311307448473)) (node (node (lf 1812111379) (lf 3277107) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 131957099724906) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 6778806307)) (node (node (lf 88520954912905) (lf 12080685108) (lf 88520954912905) (lf 88520954912905)) (lf 106114751783085) (lf 128107668906183) (lf 68726792478821)) (node (node (lf 12819095707) (lf 704529) (lf 12819095707) (lf 12819095707)) (lf 11511308769138242289688) (lf 13893198023) (lf 62129856946225))) (node (node (node (lf 7379454313395251101828) (lf 3195149) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 12885884992) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705583) (lf 68725987057693)) (node (node (lf 46731190509587) (lf 3350935) (lf 46731190509587) (lf 46731190509587)) (lf 3984766962290204688420) (lf 55530505183301) (lf 130307766132933)) (node (node (lf 87421711769747) (lf 1105937) (lf 87421711769747) (lf 87421711769747)) (lf 3557187603) (lf 1486246156383641666) (lf 132507057873125)) (node (node (lf 87046200935750735069642768) (lf 1032209) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638576115755) (lf 101553310987325458780586000) (lf 132507057856721))) (node (node (node (lf 1679533) (lf 3211543) (lf 1679533) (lf 1679533)) (node (lf 252227970163589128) (lf 125358553464916) (lf 252227970163589128) (lf 252227970163589128)) (lf 35738356162593) (lf 12913288357932668928030)) (node (node (lf 117108525703317) (lf 3178833) (lf 117108525703317) (lf 117108525703317)) (lf 7449485359) (lf 125908377247941) (lf 132506789388489)) (node (node (lf 6241361947) (lf 704519) (lf 6241361947) (lf 6241361947)) (lf 270245118056103956) (lf 5167996997) (lf 9298240007368016167116)) (node (node (lf 1335331) (lf 10201579544) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 5839167571) (lf 811059)))) (node (node (node (node (lf 1204359) (lf 8523595838) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 14631206964) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 14295793812)) (node (node (lf 927837191354318982) (lf 3309863) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 1785982) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197695649) (lf 141302345490593)) (node (node (lf 18143619768329) (lf 3342701) (lf 18143619768329) (lf 18143619768329)) (lf 35737416622121) (lf 113263053914246) (lf 130307900137643)) (node (node (lf 2080595991) (lf 11274616849) (lf 2080595991) (lf 2080595991)) (lf 1515577) (lf 6376005711) (lf 69826438324271))) (node (node (node (lf 1122439) (lf 3227907) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 131953878499386) (lf 125906229469349) (lf 125906229469349)) (lf 7084401006900703232156) (lf 119311240331416)) (node (node (lf 3422740499) (lf 3227961) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064422562) (lf 16107110512) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 3615931174303144902723) (lf 7181459523)) (node (node (lf 119309428007061) (lf 14228168788) (lf 119309428007061) (lf 119309428007061)) (lf 132504104607919) (lf 128107668906181) (lf 68726792478765)) (node (node (lf 14966841503) (lf 15033171985) (lf 14966841503) (lf 14966841503)) (lf 12953526441) (lf 16040714439) (lf 62129789829168))) (node (node (node (lf 368669) (lf 3326221) (lf 368669) (lf 368669)) (node (lf 783718705347707014) (lf 13422477384) (lf 783718705347707014) (lf 783718705347707014)) (lf 12953575611) (lf 12839492374438441811996)) (node (node (lf 46732801155093) (lf 3260741) (lf 46732801155093) (lf 46732801155093)) (lf 15906218155) (lf 11953940561512800755778) (lf 129757943210180)) (node (node (lf 120407060603027) (lf 11274616839) (lf 120407060603027) (lf 120407060603027)) (lf 1482805) (lf 120410282221763) (lf 139104127639781)) (node (node (lf 123705863954589) (lf 102264782405656) (lf 123705863954589) (lf 123705863954589)) (lf 279256166205571098) (lf 114912858317001) (lf 132507057660081))) (node (node (node (lf 647185) (lf 3195163) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 138552693194836) (lf 128104447402149) (lf 128104447402149)) (lf 292768064666533920) (lf 122610177917086)) (node (node (lf 7822122132367603810436) (lf 3342673) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228243495) (lf 8412670172895966150788) (lf 131957033566408)) (node (node (lf 4093878293) (lf 15033171975) (lf 4093878293) (lf 4093878293)) (lf 103915996881045) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 6644080675) (lf 109962437656616) (lf 6644080675) (lf 6644080675)) (lf 68723839311931) (lf 5839151123) (lf 68726792364093)))) (node (node (node (node (lf 1597587) (lf 141304224686305) (lf 1597587) (lf 1597587)) (node (lf 10773132750418941878306) (lf 131953475846196) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 103916399665325) (lf 52232641372183)) (node (node (lf 401425) (lf 3260715) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 15033368672) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545760) (lf 1013431976446263456)) (node (node (lf 252215324504653832) (lf 3187075) (lf 252215324504653832) (lf 252215324504653832)) (lf 62125695672361) (lf 44535120453641) (lf 1071986469458493610)) (node (node (lf 6375596055) (lf 12482723857) (lf 6375596055) (lf 6375596055)) (lf 31339638497305) (lf 7449731147) (lf 132507192090831))) (node (node (node (lf 1122313) (lf 3293443) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 109964048269376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 14899962010)) (node (node (lf 10134659219) (lf 3244349) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 1032312) (lf 4094009387) (lf 4094009387)) (lf 111063963566275) (lf 59930162520101)) (node (node (lf 7969822186296669536392) (lf 15301910628) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132504104607913) (lf 7969930299079227113608) (lf 68727060930637)) (node (node (lf 35736342749209) (lf 15704342545) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703129) (lf 53331750412365) (lf 141303419363565))) (node (node (node (lf 1286289) (lf 3260687) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 128656283091016) (lf 22542605918217) (lf 22542605918217)) (lf 12953575583) (lf 53332690001999)) (node (node (lf 10182981059645553156114) (lf 3211591) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12684992677) (lf 117111478853827) (lf 1062977070777794724)) (node (node (lf 120409073901723) (lf 12482723847) (lf 120409073901723) (lf 120409073901723)) (lf 33538661834773) (lf 129206509461699) (lf 139104127639725)) (node (node (lf 106113677893785) (lf 10201251864) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559963) (lf 132506252353743) (lf 141303419117745))) (node (node (node (lf 647199) (lf 3211553) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 15301640278) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421873) (lf 53332689952801)) (node (node (lf 47830836387863) (lf 3244381) (lf 47830836387863) (lf 47830836387863)) (lf 11879702699) (lf 4899528771) (lf 1925227)) (node (node (lf 10805813403) (lf 15704342535) (lf 10805813403) (lf 10805813403)) (lf 101167217803412) (lf 7315628109) (lf 69826572574827)) (node (node (lf 3422904355) (lf 123156577386536) (lf 3422904355) (lf 3422904355)) (lf 68723570860077) (lf 51132995624981) (lf 68726725247036))))) (node (node (node (node (node (lf 286739) (lf 17181941948) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 138549740404776) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 46734747664404)) (node (node (lf 1695889) (lf 3178789) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 1032278) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744817) (lf 53332622835744)) (node (node (lf 10671562903) (lf 3277151) (lf 10671562903) (lf 10671562903)) (lf 12819226795) (lf 5302181955) (lf 61030076801099)) (node (node (lf 12684861589) (lf 1106040) (lf 12684861589) (lf 12684861589)) (lf 1515687) (lf 14027432133) (lf 7584210991))) (node (node (node (lf 1351813) (lf 141304157569216) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 109963645616186) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138605) (lf 423386199232135190)) (node (node (lf 1712273) (lf 3162419) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 15301804132) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 827491)) (node (node (lf 88520954929289) (lf 1187973) (lf 88520954929289) (lf 88520954929289)) (lf 91882494649641645491191824) (lf 43985364615176) (lf 68727060930667)) (node (node (lf 12819112095) (lf 13422960712) (lf 12819112095) (lf 12819112095)) (lf 66524816023577) (lf 14027448519) (lf 131407344681134))) (node (node (node (lf 110512261243017) (lf 3227913) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154452519) (lf 125357211287616) (lf 3154452519) (lf 3154452519)) (lf 69823350956091) (lf 68725987057749)) (node (node (lf 29138736029715) (lf 3244351) (lf 29138736029715) (lf 29138736029715)) (lf 4094009381) (lf 55530505150531) (lf 55531914428452)) (node (node (lf 1270031589472165906) (lf 1089662) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 8855301943827363070096) (lf 1663051) (lf 110016382146554406048989228)) (node (node (lf 53330676293661) (lf 1187960) (lf 53330676293661) (lf 53330676293661)) (lf 34638710399027) (lf 62127843418185) (lf 132507192074417))) (node (node (node (lf 1679493) (lf 3227925) (lf 1679493) (lf 1679493)) (node (lf 2066251531580122365960) (lf 14227783764) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738356260913) (lf 69825364418639)) (node (node (lf 117108525670547) (lf 3244363) (lf 117108525670547) (lf 117108525670547)) (lf 3288719403) (lf 117111747322053) (lf 6577242150)) (node (node (lf 2214830107) (lf 13422878792) (lf 2214830107) (lf 2214830107)) (lf 270246767524986916) (lf 1053962173398221003) (lf 139104396091565)) (node (node (lf 8264866511433774596240) (lf 131951596797976) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844155546) (lf 8265082710607389065360) (lf 9445818464106941382832)))) (node (node (node (node (lf 1204357) (lf 69826438225983) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 109963242962996) (lf 55528088969251) (lf 55528088969251)) (lf 95507501207548606221221916) (lf 118761551593620)) (node (node (lf 1433759) (lf 3162407) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 16107913328) (lf 58827831877675) (lf 58827831877675)) (lf 106115557105825) (lf 123710025179297)) (node (node (lf 18143619768341) (lf 3195245) (lf 18143619768341) (lf 18143619768341)) (lf 16040583343) (lf 113812943986883) (lf 486447590205374506)) (node (node (lf 2214846487) (lf 1106046) (lf 2214846487) (lf 2214846487)) (lf 1564823) (lf 1695823) (lf 7449960527))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 123157785346106) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472861) (lf 123709622395033)) (node (node (lf 3422724115) (lf 3309875) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 15704457322) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 876643)) (node (node (lf 101715631349909) (lf 12483338298) (lf 101715631349909) (lf 101715631349909)) (lf 132503030849709) (lf 119310502125705) (lf 59930565189709)) (node (node (lf 14966579355) (lf 1187926) (lf 14966579355) (lf 14966579355)) (lf 12953526453) (lf 14966972619) (lf 62129856716849))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (node (lf 11342766243) (lf 138551351017536) (lf 11342766243) (lf 11342766243)) (lf 69823216705567) (lf 68725718556749)) (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (lf 11879686315) (lf 55531042054213) (lf 130307766132901)) (node (node (lf 102815008792731) (lf 1187975) (lf 102815008792731) (lf 102815008792731)) (lf 3959840803) (lf 113813212455107) (lf 139104396091627)) (node (node (lf 87046201075363972919820304) (lf 1187966) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 34638576050203) (lf 101553901283135817486237712) (lf 132507057856689))) (node (node (node (lf 918828892453732484) (lf 3227927) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 252227970163572744) (lf 128657088397396) (lf 252227970163572744) (lf 252227970163572744)) (lf 35738222010417) (lf 123710025195727)) (node (node (lf 117110136316053) (lf 3211601) (lf 117110136316053) (lf 117110136316053)) (lf 3154468903) (lf 7822338331541218279556) (lf 132506789388457)) (node (node (lf 2214830101) (lf 1106006) (lf 2214830101) (lf 2214830101)) (lf 270246767524872212) (lf 6241755211) (lf 9298240007368016167084)) (node (node (lf 2617548835) (lf 98967321215016) (lf 2617548835) (lf 2617548835)) (lf 35738222026805) (lf 5704933443) (lf 679987)))) (node (node (node (node (lf 1335431) (lf 69826371108926) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 123157382692916) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187757) (lf 118761551593620)) (node (node (lf 1187857) (lf 3162411) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 125359358771296) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197630113) (lf 123709622460577)) (node (node (lf 31337759301641) (lf 3211631) (lf 31337759301641) (lf 31337759301641)) (lf 62125695688745) (lf 1646665) (lf 131407411765419)) (node (node (lf 4228112411) (lf 11275477032) (lf 4228112411) (lf 4228112411)) (lf 35737953542185) (lf 7449747535) (lf 8523735119))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 12483231802) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697964) (lf 123159866572952)) (node (node (lf 5570224147) (lf 3277113) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 138554572243056) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 7181459491)) (node (node (lf 6789122479188201341064) (lf 1089622) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106114751766697) (lf 128106595131529) (lf 68727060930661)) (node (node (lf 8191210140627843104918) (lf 15033573472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953526425) (lf 16040845519) (lf 508967238280806448))) (node (node (node (lf 630813) (lf 3162383) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 14631370824) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 12839492374438441746460)) (node (node (lf 46732801187861) (lf 3293509) (lf 46732801187861) (lf 46732801187861)) (lf 11879686309) (lf 11953940565910847266882) (lf 129757943210148)) (node (node (lf 120409073885339) (lf 11275395112) (lf 120409073885339) (lf 120409073885339)) (lf 31339638579237) (lf 129206375243971) (lf 130307900350669)) (node (node (lf 106113677910169) (lf 105563317338136) (lf 106113677910169) (lf 106113677910169)) (lf 270248416591036442) (lf 123709085573325) (lf 141303419314385))) (node (node (node (lf 253959) (lf 3244315) (lf 253959) (lf 253959)) (node (lf 128104984289447) (lf 14228111444) (lf 128104984289447) (lf 128104984289447)) (lf 292768064666468384) (lf 1843297)) (node (node (lf 7822230220957683957892) (lf 3277139) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449468967) (lf 8412670172896167501956) (lf 131957033566376)) (node (node (lf 6241361941) (lf 15033491552) (lf 6241361941) (lf 6241361941)) (lf 846777897163456660) (lf 7315529805) (lf 9298240007367613317292)) (node (node (lf 2886000675) (lf 116559507521576) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 12470386349580669698066) (lf 8389492828)))) (node (node (node (node (lf 1597603) (lf 141304224686273) (lf 1597603) (lf 1597603)) (node (lf 10773348923201055662114) (lf 12080578612) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103916399665309) (lf 51682885648454)) (node (node (lf 663569) (lf 3309867) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 138553498501216) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 1153045214564909216)) (node (node (lf 252219172996694024) (lf 3219847) (lf 252219172996694024) (lf 252219172996694024)) (lf 62126769446957) (lf 44535120437257) (lf 129758144315562)) (node (node (lf 6375858207) (lf 12483436602) (lf 6375858207) (lf 6375858207)) (lf 66524279119913) (lf 6375989319) (lf 132507192090799))) (node (node (node (lf 40134926082057) (lf 3326211) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 116561118134336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808193998979228) (lf 122060489179290)) (node (node (lf 10403094675) (lf 3277117) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 16912466044) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 55531981545509)) (node (node (lf 7969822190145161576584) (lf 15704563818) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7084346957107568115856) (lf 8560226109437932765320) (lf 68727060930605)) (node (node (lf 53328528793625) (lf 15704662122) (lf 53328528793625) (lf 53328528793625)) (lf 101716973658265) (lf 53331750412361) (lf 132507192107217))) (node (node (node (lf 1417361) (lf 3293455) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 131954818023496) (lf 26940786663433) (lf 26940786663433)) (lf 12819325103) (lf 69825498701911)) (node (node (lf 86321931657363) (lf 3227975) (lf 86321931657363) (lf 86321931657363)) (lf 15906218149) (lf 125907571876035) (lf 7449894983)) (node (node (lf 120409073868947) (lf 12483354682) (lf 120409073868947) (lf 120409073868947)) (lf 29140480991253) (lf 129207314800843) (lf 139104396091621)) (node (node (lf 123705863938201) (lf 14630977560) (lf 123705863938201) (lf 123705863938201)) (lf 103916399583387) (lf 123709085556937) (lf 9445818464107210014928))) (node (node (node (lf 647215) (lf 3244321) (lf 647215) (lf 647215)) (node (lf 128105521225897) (lf 15704342614) (lf 128105521225897) (lf 128105521225897)) (lf 106115691421857) (lf 53332555735073)) (node (node (lf 47830836371475) (lf 3277149) (lf 47830836371475) (lf 47830836371475)) (lf 11879702695) (lf 47834058006599) (lf 61030211084387)) (node (node (lf 10537361557) (lf 15704580202) (lf 10537361557) (lf 10537361557)) (lf 103366241058964) (lf 3984911095072614334532) (lf 62129856929871)) (node (node (lf 6644129827) (lf 125355600674856) (lf 6644129827) (lf 6644129827)) (lf 68723570860061) (lf 46734814781461) (lf 68726725247036))))) (node (node (node (node (node (lf 548883) (lf 140754468831420) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 11275321384) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311901) (lf 50583239688212)) (node (node (lf 1302663) (lf 3195173) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 15034171488) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744801) (lf 53332488618016)) (node (node (lf 10671546515) (lf 3318163) (lf 10671546515) (lf 10671546515)) (lf 16040452267) (lf 5839052867) (lf 495455339820105802)) (node (node (lf 846764701413228692) (lf 16912449543) (lf 846764701413228692) (lf 846764701413228692)) (lf 1515671) (lf 15906513101) (lf 69826572574799))) (node (node (node (lf 1613957) (lf 141304157438144) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 116560715481146) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138589) (lf 123709622493385)) (node (node (lf 1204243) (lf 3195187) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 138553766936676) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 7181475939)) (node (node (lf 119307817394327) (lf 10201636888) (lf 119307817394327) (lf 119307817394327)) (lf 91882494649641645356941328) (lf 119310502125765) (lf 62129722712141)) (node (node (lf 14966595743) (lf 14227767313) (lf 14966595743) (lf 14966595743)) (lf 66524279021593) (lf 14966989007) (lf 1974385))) (node (node (node (lf 6198790635083801870468) (lf 3326217) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154436131) (lf 128655746220096) (lf 3154436131) (lf 3154436131)) (lf 69823350956079) (lf 53332555767837)) (node (node (lf 46730922074131) (lf 3277119) (lf 46730922074131) (lf 46730922074131)) (lf 7315234853) (lf 55531042021443) (lf 486444291670442020)) (node (node (lf 1270046982769180699) (lf 139271) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 3959857203) (lf 1486230763086635074) (lf 110016824881924623630434348)) (node (node (lf 53330676293657) (lf 16912449553) (lf 53330676293657) (lf 53330676293657)) (lf 34638710399019) (lf 62128917192781) (lf 132507191877809))) (node (node (node (lf 1417373) (lf 3277077) (lf 1417373) (lf 1417373)) (node (lf 252227970163589156) (lf 14631469140) (lf 252227970163589156) (lf 252227970163589156)) (lf 35738356260897) (lf 69825364418591)) (node (node (lf 117110136283283) (lf 3293515) (lf 117110136283283) (lf 117110136283283)) (lf 3288719399) (lf 125907840344261) (lf 7382548518)) (node (node (lf 1946378261) (lf 14227767303) (lf 1946378261) (lf 1946378261)) (lf 270246767524986900) (lf 1679437) (lf 139104127590605)) (node (node (lf 8265006124671624773776) (lf 10201530392) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103366643761306) (lf 8855378520966094717072) (lf 9445818463007429755056)))) (node (node (node (node (lf 1335429) (lf 8523726942) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 116560312827956) (lf 55528357404707) (lf 55528357404707)) (lf 95509714830349899919622172) (lf 14497259668)) (node (node (lf 1695903) (lf 3211559) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 1785976) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728433) (lf 141302345490641)) (node (node (lf 13745439023113) (lf 3244397) (lf 13745439023113) (lf 13745439023113)) (lf 8781505959783715651750) (lf 109964519030918) (lf 495454789460115498)) (node (node (lf 4228128799) (lf 10200743953) (lf 4228128799) (lf 4228128799)) (lf 1368215) (lf 5436465227) (lf 7449960495))) (node (node (node (lf 319495) (lf 3195139) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 125356808634426) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 123159866671304)) (node (node (lf 5570207763) (lf 3178809) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 138554169589866) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570617411) (lf 811075)) (node (node (lf 119307817394325) (lf 12885991488) (lf 119307817394325) (lf 119307817394325)) (lf 106114751783081) (lf 119311039013061) (lf 59930565189677)) (node (node (lf 12819095703) (lf 1785873) (lf 12819095703) (lf 12819095703)) (lf 12416622761) (lf 16040714443) (lf 62129722499121))) (node (node (node (lf 368657) (lf 3260685) (lf 368657) (lf 368657)) (node (lf 11745435815) (lf 12885934144) (lf 11745435815) (lf 11745435815)) (lf 11732417495893935505438) (lf 68725718556701)) (node (node (lf 29139004497941) (lf 3195205) (lf 29139004497941) (lf 29139004497941)) (lf 11611234469) (lf 55531042086981) (lf 128108474179749)) (node (node (lf 120407194837147) (lf 10200743943) (lf 120407194837147) (lf 120407194837147)) (lf 3959840787) (lf 120410416455883) (lf 132507057873101)) (node (node (lf 88521357631641) (lf 92369177608216) (lf 88521357631641) (lf 88521357631641)) (lf 279256166205636650) (lf 101553901350691461298487312) (lf 141303419347153))) (node (node (node (lf 253969) (lf 3277079) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 131955623329876) (lf 97318121824421) (lf 97318121824421)) (lf 35738221944865) (lf 123710025195679)) (node (node (lf 117110136348821) (lf 3244369) (lf 117110136348821) (lf 117110136348821)) (lf 4228243499) (lf 8412634141899923931268) (lf 128108474212521)) (node (node (lf 4093911069) (lf 1785863) (lf 4093911069) (lf 4093911069)) (lf 103916265447589) (lf 7315497035) (lf 8855504637150434525356)) (node (node (lf 2885984291) (lf 102265856147496) (lf 2885984291) (lf 2885984291)) (lf 35738222026797) (lf 5704933395) (lf 6577340466)))) (node (node (node (node (lf 1597575) (lf 69826371108926) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 125356405981236) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 52232641470535)) (node (node (lf 139273) (lf 3195179) (lf 139273) (lf 139273)) (node (lf 10994736881380318609451) (lf 128657893703776) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7121298999747529801888) (lf 141302345441441)) (node (node (lf 18143619751945) (lf 3285391) (lf 18143619751945) (lf 18143619751945)) (lf 62126769446959) (lf 44535120453701) (lf 130857723322570)) (node (node (lf 6375596059) (lf 12080021521) (lf 6375596059) (lf 6375596059)) (lf 35737953542169) (lf 5302214727) (lf 8523735087))) (node (node (node (lf 1368199) (lf 3260675) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 138550948364346) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697948) (lf 122610245001371)) (node (node (lf 5570256915) (lf 3309881) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 16107159664) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 1876069)) (node (node (lf 7969714099905612644488) (lf 1785989) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132503030833321) (lf 128107668971721) (lf 62129722662989)) (node (node (lf 1318945) (lf 15301640209) (lf 1318945) (lf 1318945)) (lf 12416524441) (lf 8781650092566125297862) (lf 62129789599792))) (node (node (node (lf 630829) (lf 3211535) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 123158724870216) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 12839492372788570325020)) (node (node (lf 10182836931263069331474) (lf 3342661) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12685025453) (lf 11953940565911115702338) (lf 127558718357668)) (node (node (lf 102815008776339) (lf 12080021511) (lf 102815008776339) (lf 102815008776339)) (lf 31339638579221) (lf 129207314784459) (lf 130307900350637)) (node (node (lf 123705863954585) (lf 109961363914776) (lf 123705863954585) (lf 123705863954585)) (lf 279255615845777434) (lf 123709085573321) (lf 141303419314353))) (node (node (node (lf 385031) (lf 3277083) (lf 385031) (lf 385031)) (node (lf 128105521160359) (lf 1785942) (lf 128105521160359) (lf 128105521160359)) (lf 292768064398032928) (lf 53332690051153)) (node (node (lf 1237015) (lf 3178845) (lf 1237015) (lf 1237015)) (lf 7449600047) (lf 1630279) (lf 128108407095464)) (node (node (lf 6241624093) (lf 15301640199) (lf 6241624093) (lf 6241624093)) (lf 103366442524836) (lf 6241755205) (lf 1957999)) (node (node (lf 3422871587) (lf 11274993704) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 1744981) (lf 8389492796)))) (node (node (node (node (lf 873787397950718084) (lf 141304224555201) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348927599370608674) (lf 138550545711156) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 139100906021045) (lf 51682885648406)) (node (node (lf 1187977) (lf 3178801) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 15033417824) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933327044768) (lf 1153045214564843680)) (node (node (lf 252219172996677640) (lf 1089543) (lf 252219172996677640) (lf 252219172996677640)) (lf 62126769446953) (lf 43985364631620) (lf 130857655943338)) (node (node (lf 3468267126628559306774) (lf 12885426193) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 66524279119897) (lf 7449731143) (lf 131957436268750))) (node (node (node (lf 9740061028098951421958) (lf 3350935) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8412526040113757855876) (lf 12885606464) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1564735) (lf 14698496154)) (node (node (lf 10403111059) (lf 3309885) (lf 10403111059) (lf 10403111059)) (lf 3288703013) (lf 46734143692867) (lf 59930162274341)) (node (node (lf 7969822190145161560200) (lf 16107217008) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8855234388183685070992) (lf 8560262138234951729288) (lf 68726792429645)) (node (node (lf 53330676293663) (lf 16107044881) (lf 53330676293663) (lf 53330676293663)) (lf 106115288604825) (lf 62127843434569) (lf 132507192107185))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 31338833174537) (lf 13422755912) (lf 31338833174537) (lf 31338833174537)) (lf 12819325087) (lf 53332690001951)) (node (node (lf 99516071190675) (lf 3342663) (lf 99516071190675) (lf 99516071190675)) (lf 15906349229) (lf 117111747289283) (lf 7449665575)) (node (node (lf 837756402579759250) (lf 12885426183) (lf 837756402579759250) (lf 837756402579759250)) (lf 33538930286629) (lf 129207314768067) (lf 132507057823949)) (node (node (lf 123708011454621) (lf 123155503644696) (lf 123708011454621) (lf 123708011454621)) (lf 105015911211163) (lf 132505178579145) (lf 9445818464107210014896))) (node (node (node (lf 9961593105864873607174) (lf 3277089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 16107044950) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744829) (lf 53332622934096)) (node (node (lf 10256524826167014998022) (lf 3342685) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819243183) (lf 5302198343) (lf 61030211084363)) (node (node (lf 12684861595) (lf 16107044871) (lf 12684861595) (lf 12684861595)) (lf 846777897163456660) (lf 14027432139) (lf 62129856929839)) (node (node (lf 3615787041520735256611) (lf 128654135607336) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738221977645) (lf 51132995510293) (lf 141304224653501))))) (node (node (node (node (node (lf 548899) (lf 16980476092) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 119311307415701)) (node (node (lf 1433735) (lf 3227941) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 15302606948) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171361) (lf 123710025179345)) (node (node (lf 711652314142883974) (lf 3342687) (lf 711652314142883974) (lf 711652314142883974)) (lf 12819226791) (lf 5839118407) (lf 495455339820105770)) (node (node (lf 1302559) (lf 16912539772) (lf 1302559) (lf 1302559)) (lf 12819161239) (lf 15906480325) (lf 69826572574767))) (node (node (node (lf 1105927) (lf 141303352131776) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 12482953274) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472885) (lf 123709622493337)) (node (node (lf 1543675923) (lf 3227955) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 15301853284) (lf 129205167022243) (lf 129205167022243)) (lf 5570601027) (lf 6778806339)) (node (node (lf 119307280507017) (lf 11275378728) (lf 119307280507017) (lf 119307280507017)) (lf 97318524526761) (lf 128106595147973) (lf 62129722712109)) (node (node (lf 10671579287) (lf 14228267092) (lf 10671579287) (lf 10671579287)) (lf 11511056563710483300376) (lf 16040730831) (lf 62129856946257))) (node (node (node (lf 7379382255801213173892) (lf 3178765) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10846892702916925472774) (lf 131954281152576) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69823350956063) (lf 68725987057741)) (node (node (lf 29139004465171) (lf 3309887) (lf 29139004465171) (lf 29139004465171)) (lf 7315365933) (lf 46734412161093) (lf 59380406452260)) (node (node (lf 1270046982634954770) (lf 1187847) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 3557187619) (lf 1486246156383649867) (lf 110016824868412175078228012)) (node (node (lf 87045020344130017658339344) (lf 16912621692) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064487979) (lf 62128917192777) (lf 141303419347177))) (node (node (node (lf 1679517) (lf 3162391) (lf 1679517) (lf 1679517)) (node (lf 252224121671548936) (lf 123159530176596) (lf 252224121671548936) (lf 252224121671548936)) (lf 35738356228129) (lf 12913153249393488019486)) (node (node (lf 99516339658901) (lf 3342667) (lf 99516339658901) (lf 99516339658901)) (lf 4228259887) (lf 125908377215173) (lf 60479716769830)) (node (node (lf 4093878299) (lf 14228185172) (lf 4093878299) (lf 4093878299)) (lf 252230719546621972) (lf 5436448843) (lf 139104127590573)) (node (node (lf 8265006124671624741008) (lf 138548666662936) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 104466155389082) (lf 8855446076609906966672) (lf 811091)))) (node (node (node (node (lf 1597573) (lf 8523726910) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 12080300084) (lf 55528894275619) (lf 55528894275619)) (lf 95509714816837451367415836) (lf 118761551593620)) (node (node (lf 1695919) (lf 3227943) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 16913219708) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728417) (lf 123710025113761)) (node (node (lf 31337759301653) (lf 3309933) (lf 31337759301653) (lf 31337759301653)) (lf 1450033) (lf 113263121064070) (lf 131407546245323)) (node (node (lf 6375612447) (lf 10201735192) (lf 6375612447) (lf 6375612447)) (lf 104465954029718) (lf 5436465223) (lf 69826438324303))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 128655343566906) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 123159866671256)) (node (node (lf 1812127763) (lf 3211577) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 15704506474) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644359235) (lf 811043)) (node (node (lf 119307280490633) (lf 13422862408) (lf 119307280490633) (lf 119307280490633)) (lf 132503030849705) (lf 128107132035269) (lf 68726792478797)) (node (node (lf 14966579351) (lf 1786001) (lf 14966579351) (lf 14966579351)) (lf 12416622745) (lf 14966972615) (lf 62129789829200))) (node (node (node (lf 630801) (lf 3293453) (lf 630801) (lf 630801)) (node (lf 11745419427) (lf 116561655005256) (lf 11745419427) (lf 11745419427)) (lf 11732696719070832476190) (lf 12839366271999003951132)) (node (node (lf 46731190542357) (lf 3227973) (lf 46731190542357) (lf 46731190542357)) (lf 12684992683) (lf 11953868503918762827842) (lf 130307497435301)) (node (node (lf 102814874558611) (lf 10201653272) (lf 102814874558611) (lf 102814874558611)) (lf 11289668610479358230546) (lf 129206509478091) (lf 132507057873069)) (node (node (lf 106113677910173) (lf 98966247473176) (lf 106113677910173) (lf 106113677910173)) (lf 279256166205636634) (lf 101553901350691461298454544) (lf 141303419347121))) (node (node (node (lf 385041) (lf 3162395) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 14228062292) (lf 92919941079177) (lf 92919941079177)) (lf 292768064666533936) (lf 123160269275294)) (node (node (lf 6641530511650192507012) (lf 3293521) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468971) (lf 8412670170696942895236) (lf 132506789159081)) (node (node (lf 6241394717) (lf 1785991) (lf 6241394717) (lf 6241394717)) (lf 103916265447573) (lf 5436448837) (lf 9298240007368015970476)) (node (node (lf 3422855203) (lf 105564391079976) (lf 3422855203) (lf 3422855203)) (lf 35738222026781) (lf 5839151171) (lf 2072701)))) (node (node (node (node (lf 1335443) (lf 69826371108926) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 128654940913716) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 47834326425623)) (node (node (lf 270353) (lf 3244331) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 131956428636256) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545776) (lf 1153045214564909264)) (node (node (lf 252219172996694036) (lf 3252619) (lf 252219172996694036) (lf 252219172996694036)) (lf 35737416605737) (lf 40136939708425) (lf 130857723322538)) (node (node (lf 4228112407) (lf 12080783412) (lf 4228112407) (lf 4228112407)) (lf 66524816023605) (lf 6375989323) (lf 110621361578709332567638062))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 12483280954) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401632412) (lf 14899962058)) (node (node (lf 3025491222364862709779) (lf 3178813) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3020251173) (lf 16912449656) (lf 3020251173) (lf 3020251173)) (lf 13624729795) (lf 59930162520133)) (node (node (lf 7969822190145161576596) (lf 15033475168) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132504104607917) (lf 8560262142083443769540) (lf 62129722662957)) (node (node (lf 53328528793629) (lf 15302008932) (lf 53328528793629) (lf 53328528793629)) (lf 106115288703145) (lf 1712209) (lf 62129655382064))) (node (node (node (lf 1207006484530167824) (lf 3244303) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 31338833174565) (lf 125357748158536) (lf 31338833174565) (lf 31338833174565)) (lf 12953575599) (lf 1826911)) (node (node (lf 10182981046451145187346) (lf 3162439) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 15906250925) (lf 112713432342723) (lf 129757741613220)) (node (node (lf 120407194820755) (lf 12080701492) (lf 120407194820755) (lf 120407194820755)) (lf 33538661834789) (lf 120410416439491) (lf 139104127639757)) (node (node (lf 123708011454623) (lf 116558433779736) (lf 123708011454623) (lf 123708011454623)) (lf 105016045559979) (lf 132505178595529) (lf 132506789224625))) (node (node (node (lf 385055) (lf 3178785) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 15033172054) (lf 128104984289445) (lf 128104984289445)) (lf 292766964886405152) (lf 53332690051105)) (node (node (lf 47830433718291) (lf 3195229) (lf 47830433718291) (lf 47830433718291)) (lf 4058562945784431853606) (lf 47833655337027) (lf 131957033337000)) (node (node (lf 3394471143134332141588) (lf 15301927012) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 103366442524820) (lf 7315497029) (lf 7584211051)) (node (node (lf 6644097059) (lf 14631108648) (lf 6644097059) (lf 6644097059)) (lf 68723570860085) (lf 51132995625029) (lf 8389361724)))) (node (node (node (node (lf 1122437) (lf 141303419248833) (lf 1122437) (lf 1122437)) (node (lf 10773348927599370633253) (lf 12080627764) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 139100906021037) (lf 47834259308566)) (node (node (lf 1319057) (lf 3211569) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 128658162139236) (lf 129205167038635) (lf 129205167038635)) (lf 9445602263833815416992) (lf 9445746397715736690848)) (node (node (lf 88520954929301) (lf 1106053) (lf 88520954929301) (lf 88520954929301)) (lf 91880723694654925561987088) (lf 40136872591368) (lf 1941613)) (node (node (lf 10805829787) (lf 12886089792) (lf 10805829787) (lf 10805829787)) (lf 35737953443865) (lf 7449862223) (lf 131957436268718))) (node (node (node (lf 9740205143287027277830) (lf 3178761) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368103) (lf 14631305280) (lf 1368103) (lf 1368103)) (lf 35738356244527) (lf 122060489179290)) (node (node (lf 84672462880915) (lf 3162431) (lf 84672462880915) (lf 84672462880915)) (lf 4094042157) (lf 55530236715075) (lf 59380406698052)) (node (node (lf 1269787) (lf 1089656) (lf 1269787) (lf 1269787)) (lf 8855301943827497320592) (lf 8560262142083443769480) (lf 68726792429613)) (node (node (lf 35736342732825) (lf 16107315312) (lf 35736342732825) (lf 35736342732825)) (lf 864792845361676440) (lf 62128917192783) (lf 141303419363561))) (node (node (node (lf 1286277) (lf 3178773) (lf 1286277) (lf 1286277)) (node (lf 31339370061861) (lf 138551887888456) (lf 31339370061861) (lf 31339370061861)) (lf 864796144299262110) (lf 69825498701903)) (node (node (lf 117108257235091) (lf 3162443) (lf 117108257235091) (lf 117108257235091)) (lf 8707709976289488486564) (lf 125907840311491) (lf 7382777926)) (node (node (lf 981871590655615122) (lf 12886007872) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538930286613) (lf 981897982156300482) (lf 132507057823917)) (node (node (lf 123708011454617) (lf 125354526933016) (lf 123708011454617) (lf 123708011454617)) (lf 104466222637226) (lf 132506252353741) (lf 8892402629997261095088))) (node (node (node (lf 1302673) (lf 3293473) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 983126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744825) (lf 53332622934048)) (node (node (lf 10256777031044682629126) (lf 3162463) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16040468655) (lf 5839069255) (lf 61030211084331)) (node (node (lf 10805813397) (lf 16107233392) (lf 10805813397) (lf 10805813397)) (lf 12819308711) (lf 13758980293) (lf 8523751535)) (node (node (lf 11208532131) (lf 131952670539816) (lf 11208532131) (lf 11208532131)) (lf 35738221977629) (lf 50583239802948) (lf 17181941996))))))
set_option maxRecDepth 524288 in
private def p2464015 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x10744cd8c0d181e300435f89bf0e3e30b460c89b2982303ac1bc4c0f842a265c103857506f203040758ad9131d30362f88c24981330244dd4ad9874a08544cb820b0426251c0498427182e267c4d98625134600ec25f811d001206fc56c4c05938626ac1408993042a265c1058213040e26ec02c8923134e17a460a8c2713663014606837906ea132c06083e913461804315898f01e20e940528c2b138e109c608899e980b26ec14089930426082c10a89971356269c2f482070106017402c8923075e263c6028c3106f603c400c80bb0ac218f44d74c05982a303c30084c5180930c64dd82070502264c109820b042a265c4d586a5134e17a460a8c27072230ac4e3841d13361fb41a68427133e0fa41d7898f1366304460086bf137e30be38f8c2d90321ffa608c20b0426251c04984c50bfa0024414882b108e015c0df8c10985726cc4d38c150bd21a944a3809300b2248c39486bf17ba13144d1862b131e3014300864d00ae211c415882900120294078837b07d2301a613c9a70bd2081c339862f184e18040608c29875e0de2613c6a50bd2251c04986430c8a271c02b8847105620a41d78c0d06ea131420e8009133630961a687ec984720644044c218976184260fc71f100d30763228c1b8bd617b456d4c199816305e1f484271826267a60ac6a50e56133435f4c13874a0714608c47704c20472607c6a50d7e18142ff872b0bd63012606c5e90c06302e06083789813271c603c7290fe930164a38093018a033c56d4c038ffa0f7a600c6a517ff1c8435f4bfd837e033408b4bf780122234416c91b10592bae0e18ad795d601f2447c05715ae222a417c2c3057a11da140c9bb0d4a0a044df87210eee081c050809d0d7e1b843d8823f03d60af413e882f075a265a417c253128e028404e80930dc21b7c3d787b1047e128c2b7851504fa0e44447882f105a2124466800900ae133c1a480c90bda0d940ba8600911f0b944a3888d048d0a0610389bb0d4a2fdc4cb820f13961e2412989470142027404986e10dbe08fc14086ef134613f4406880f05e2066c419c07d10ae20cc447824697f71c34383856d0a892fde4dd83ad0d4a028404e827d047e2fda5fcc0cd06c92d460688b5097ef1b843c489ca97eb0e5c1a283eb06c52fce423805697e3195c34e4bef88a212525f6c5e917c92fae1a48ae190562b825f4c43d07d2126a5f3c4ff0c352f96068860097c710043fb4be181a20d925efc7230fe52f7626586be9027110c40948df9232237a21ac4b50afe13c2219c43500ca10ca5e9c81b17a52e1e2ef8b86967b10ac59e4bdb8b0a160c3684bd797ae2f663b287fe97af2d243ff4bd583ba1a6a5e8c7ff0eca1d9c5e84bd38ffe1d8c3b08bd180d62f3e2158802979b0e645e5c03b02392f261de81df02752f1e315869e978b109c1bb4bc38672125a5e0c71f0da12efe3ba880c977b139c3094bbb836a04ea5dcc07d089a216448a88c4976f08fc3724bb58b6e1a725d9c2310dd61b4a576caed11ed2ec63558baf89fe1b7a5d6c2310dd61d243694b738b222dca5d5c3b716b52d0e1db8b4291ff246447f4ba9865a12525d3c41106e921761db8339092920f603e883d10b92e9642c88371747240c3334ba187ee0f3a5cfc5c70d052e760ad863e97371fac3014b99883a201a5cbc15b07cd2e563ae806a9727109c4014b918f2620325c7c42706e92e3636b8b8b8e3e1fd25c4c4e70da12e1e3ae87e496df1d845b74b8589fe2e0e3bf8b818d461b7a5bfc4ff16fb1a8c3714b7b8d461dfc3704b79860e02425bbc4f50dbd2dd632f868316e7164c4064b718cae20325b7c76300d51b9e3c486e696db138c304486f923221ba5b5c8110b3e203a5b4c3e9100521c648d887096cf1ccc58d4b658cb620425b1c4e116c3152c25c4b5f8c3616744064b5d8f0a20325adc33909392d6620e83e096af0dc436b4b5588020daa5a9c6ab0dc12d462f48602969f0fc43fb4b4d882e0f825a5c4dd0c112d263b3806a968f195c4084b4584620dd25a1c339093d2d061d6838e967f10844034b3d885201aa59dc8190eb6200259cc77f101d2cde26d801c966b13f436f4b338d461b0a598c917111d2cbe37484e70a812cb603e8b2710a92cae3a888009653141c30d859f0dbd2c9e41788710285236e48b88da964b141c30d4b238756109c24f4b218a0e1aac3c586de9133245444c4b1f868a0fdc1b14b1d89961b0a58dc6a30d812c66274860706f6109458bc42300d50b8e1718290962b12942b4854509a2237c48c88ca96271b5436985870ebe01aa588c6d50da6161c2754b0f854e1c72586c6a50e421c1a585c6a50e521c12584c55d054e0072583c6a50e192c162c082d100d52c0e2c087fe95932b240044b018182180257fc2070dad2bf61f081b10c712bee0ad863895f311541f04af7898a1afa57ac4cb0bfd2bce004821715b12bc62108ad295df1c5c38e82dd0b0201aa576c91b10f12bae42a8ae980ae2b9e417884895cb1ddc3704ae39056032c570c82900112b7e2ae871a95bb034c56dc00915b3015c4148ad79232211a56ac853123223a2569c7590eae01aa568c41107c12b3e3998acd88021fd2565c50b0aae12e2564c07d105a246c42a4ac790aa01f2562c4b50e292b0e1da813a958303ac3074abf84621b5255ec021017605ec0ae807f00d5) (ReplayFast.packedGroup 6 0xa7c2db8cd7036a1a0a59bc38f047e259c4d386e1101a1b9432b865b09ea299c5328b370122075c0ac81b2966f1aac5358967126233ac2ad8b9d00392c261d88123071e08fc53186a316122b645274b098d460ec4091838f047e29cc53189a712622dec3708a6d0eea1e2419c86ef19ca29ac5338cd50cb60a7c66b81b50d0616dc3f187df091e1d341f0817900d5048e1c683b1134e24c459b8b0919c629b419c86eb093a125c14281a10302104c091806b170e078a671c0f514e6298c3bf8ced19c6293c67dc4ff19cd33b63bf880d0cae33f45324b09966e0e3407a83b114e6298c4b389a7126229a45848a6d0672127424b81a103021044209806b19da293c66486570cb6299c2ef8cf783be18c434b4ced8dde0a1413f80430476005c0834b098d4629cc531877f1612338c5d78a4e96131dfc4b38931101a195c5328cfb034e2c241f38a6b05122c32671cb37076229cc53189310202010c406865b14ce077c315849919da04f259bc38d01ea0ec45398a63134e2cdc5368339103e299c32d880d19921dd452786ef050a338c02181a1091e078c0bc83e0966f0e3407a83b114e6298c4b389310efe33dc534880d0cae196c5338a6519ce13d427f8a4f166e33f667d81a70c7133ee4b3810719f302f431c4b378c561bb40808043050614f41128b3699cf339c36f4cf794e61dfc1d88a630d46203432d8a67103a2e0c53886150e661fb436087f5040e0d5c5d38a0c99eb12ec679c5b70a7133c63d88207061e09f2677c3e90fe933b6208841501e533ae35186ab14d229ac26d8ce98ab212e2673c7e70c3d339640f85e10fc5338e4d38931093a125440d83e9082a104c53887f500d61c7c2ee87de99c3269c498865b19c2299c0ee881f0bc21dac3f24b0982b204141f38b090c7d33864d389310cae196c533881f09321054209806b19bf177c34e4cdd89ca1b4266dc23f19b303d41c74cd7934e24c424a841500d61d3438a855514c933561f383df02fa2bba5cac41109291dae3af8b948ed31da4034876a99a70c7c03e88531139235e48c88d699a31b0436386a7099d333e03380650ed933364018ccb8c7218dc16e817d160601aa664c4ff0c41325e3248c970fed331e3328810998b27e454b8a9d14560c74221846e9987163c30d4cc180ce01a42184cbf8362117a65ec5c70eee1c8c3d74cbb86f20dd40c180f0997328bc1f88a4496232c4401286d4996f1a8c5ee4cb5844a1b4a5bcc03516f132ce4b7809099630b5421848539232214a657c4b50ac132b6010818316dd32ae01080250c2132a603e80fd10b224544364ca7868a0d8a652c2071635328e39b86c099431ca43f94c9f847e1b8a64ec31d0f6d31c6051809d09ea13fc6384c9b8d4631b264cc6190a41325e0b6867e992b0ec424f4c9389961812648c3bd0929323e3bb89ba991b07143424c8b814602744a580830a7e150426c851099131dfc36f4c878eea203a626c43d08863132642c4ff0b8e1472641c443101d320627f8b8098ff1c846084c7d868a0d9263dc6e90fc931e64dd87210502304242bc85700f931de27f861e96470e8c1ce899f1646265a63ac0f5026531ce375899298e314e44d14c6f89761afa636c7330d7d31ae07a862098d30fdc3fb4c678dd21a8c4db4c658e661fca631c7a10e2931861f4849498bf03ac09e4c5d8efe203262dc7770d561b7a61cc4f518711196232867e98b3085458d4c57842a1b0a62ac7e118a71c7c35f4c5181a20d9a627c5c70cf92c8e050809f164531361f0899a989717a45f34c49818230ca623c3e90fed311610a836a9887071433f4c418bd2195c30e4c3f8bd2187261ec31d0f6130ee2f485fe98731dd436f4c378ef2203261ac3e9100d30ce2f48600986306ec3414c198bd21fb2608c6a50d81303e3c486de981b196c4064c098b8e1eba602c5c70f6d2b6627f86e29153105c4cd48478f121b82415c3ab093d0a061408993042a265c56c8c0913760a044c989ab180a2b6442388a9131e08544cb83e90722082c10986a5180e271c20e899b181a303c3528947012607140df89b30c4a268c01d882a981f11c422189ca915308541d78996908f0a044c98ad9042a265c42383af131d211e1408993042a265c103837b13560a044c98ad90722301410a89970416084c4dd86a5128e024c0608c0f01ee0eac4cf88a9023a07140df89b30c4a268c415cc11001220a4415884700ae1cac609c4c90d7d304625f84f70a3d22a61408993042a265c56c89ab1376270c60283910182303c1d5899f01ee039410582130d4a251c049803b04c204444d186251366304c23a88a91832271c60887ed108e30ae2f78ae0983317d404987ef183219fc3418175184f15c441bc057109a20dc47d86549833196c4e548a9887a26ec4a38093010601fc02e80590786266c1a788a3115220ac41b8847116e20d400484a10ac23044207817507c219fc0af8c178cae18da608c6a50e52101435f87f30aea015a607c3910232045c01d89a30c4a26cc0e28c098756267a56cc281132608544cb820706ea30144d589c30502264c4dd83e918122b644e387290ff12b661038215132e30444c786a5083a266c6068c0f136618944d18379018213fc01d851f0a4215bc56c4c0f840e3062604c3e9040e0a044c98215132e26ac6028c11131e270c4dd86a51812)) (q (ReplayFast.packedGroup 6 0x196c53a4d9b85321c626ccc5a50b5e14fa6cbc2a719a9365654c898113822ac44f2867f0cfa07040dd8d938b8a16fc56b4d918a5a14c43ef4d8f81da10941bb4d8d874a00ec1354d8b8ed601ac6c4c4e90dad361e1828309040936161538d350e2d25ce69a87148e3b023c2d5871d12e60aa26c1c5af0b5612e26c0c5af006d211e35588469aef35dc6bfcaaf0e522a9a6becaaf156a35ee3bb87049af306ac0ae4d77955e35cc5534d758d461ca435f4d738d4a1afa6afcd5f15521ca45504d718b661e846b7c08b0cdd35b6011802106f135ae04480850cdd35a63df87c70e29359e0d781069acb138c29c4d638eee2a526b0c09d0091357e3918733153d3576270855d0c221c544b9863d0ea62af26adca290fea0fdc5084d0785961c5a3b9c4b509ba1dca4c1c0171305338e0198035071d2f5e033815c8ee71c544b98772969b1c5c4c5c6d712d708044b54987842a2c7a4c1c0e512ff0de41bb82d9046d25ee0c5885292ef0d141c9821506c525ce38a82d10e3925be0e2839f08ed25ae166823492cf084c58d4963903a2f5a00ec93d0039256e499895a92af24c44ab4953925a254a4a7c941129d252e49b894a929324fc4a4491b9286246a48cc93b1231245e4978916922b24a448a490b924a242a482c939120923de49388f691e724ac47948ef926a23ba491c45116990246491809091cb248c47248c992422322018c01f0061009e48e802692bf008c683491f85f2338a024c01f0091011600f8044808f007c023403f812a00fa01ec0950079010604a8040807f00a401f403d805200f2020c0290081024648f8090802b0054048401380260242008c011012100764bf801c92b725ac00e495792ce00724a9c95f0039253e4c3801c929725cc00e49499306007248dc98b003924664bd801c922f258c00e491592ae0072485c94f003924164bb801c91ef254c00e48f392b60072477c96f003923964a5801c9193252400e4087810e0072042c085003900d601a801c806300c400e4027804e0072044c089003900ce019801c80af232402b400991920022440c8c911012116464884480fb241403e4839920a20e2470c90511dd234648288e490ff241443f484d922a213241dc915107520d648a8834917f24544684859922e2162418c917106122c648b88b0910f245c443486b922e21aa431c91710c5210e48b8842869f246c1a748ab9236242a453c91b11ed229648d88e0912b246c44a488592362212430c91b10c1216e48c885a9147246445f48939232224a445c9191115219e48c88668be723cc2f9434f914a0d3a42dc8a3069d2166453834e90a322ac1a7407d90b601f2426c85900f9015e42880569097212c02b483b909a015a004c83b001120e641c8008906b20d400448319062002258cc02516312ff61ca8bfc9ab31ddc5d846e78d561b9a5eac81d17a90c8e04c832286430264190432581320c920e3c097038d072e04b81ca8393025c0e4431f81320c7a07fc02b01fd03f601580fc848f00b41234509805e14222e4c09b0b91173604d85cc8b97026c2e545cf8136173a683c2cd1a0d338e0508d588a230edc6714037806e1442286c0370a19143e01b850e89df00942774049806201222f1c0a30bc5179e05185e68bcb028c2f240ef804203ba078c02101e103ce01080f2867b028419e433b81420cea1a0c0a106810d0e050834283c3027c0f041e7813e079a022c0310089011e018804685c70ad417141e3813e078a083c033020d13ae01284ea867f028419f423d804608f20f2c09f03c9094601a825089e3009427844ed804a13b2279c02509e508ee011823a846f008c11b4239804608e211ac02304692c2604f8b089a1300846844caf8afe32ba21ac025086920a635186ad0d5e002410d88291232220a6acc2cb067d355e0e2839508e13556021813a9aa7156c31b4cf799ee1a726a8c1dd093d353e3a588009a9b16cc2d287e29a971f742d387e49a9315c43d7412388a2048a6a3c0430a7d351632b86989a87010c09e4d41845e0a1a69fc8df0a893496388863c90ab05e424c48499a4e1e3c03e88551236212469287310e5e015a69ec4e50db134ee3a987150afe1b4269cc1ab07c134de06181169a6b1d343a7806a9a671c7c3d84d31853e0f7a697c1730fed214e429807c9a5b0b441554d2b858a0d8a694c5210a46128c26a4d278c9210243fb4d258fea1fcc20484070c8e015a691c66110213486066840906c9347e0b98364974b2e9403e484f80ae24144274d1d8fce1afa68dc71f0dad346639187f49a2f1f742c287e29a2b12ec28e4d1383ba126a688c6a314d120b6416800891a724144694ae7863e015c573889e9a1f015c267884b119f245c46748cd92362332686c2071739342e3908a6a9a1302ec0bd80f29a0f080411d4d05808604ca681c20307bd340616683de99ff1e244064cfd8b962b5656a807c99e70a9c1ef4ced840e0d8a675c4db0da1338e1188ba699c31dfc35186c10f621b841038cd7861e2e7611f827c966f13d46794b09833e05e40f141238762048c1c7823f14e6298c5848a69166e293c27f86e30dca1f9c35587750efe186c5358a6d0cb61d2419c86eb14ce207c3ee4b37961229a41d88123071e092c1268a7314c6269c49886ed166e1dd43bf878914da29ac19c8ce119ca1d2466a8a670fbe) (q (ReplayFast.packedGroup 6 0x11246d1865f10a62b1c41f8877113a2fcc70f81c70d0a17042e2803f1c0d368e73581c71b453a7e1a2836701a2032c6fb8e4d101e2044330865f1d1e399c4298ac7107e21dc44e8bf310e2387c0e381430d0a0f542e085c503e600fc19182629d3b210c01f4e9b9d3239dc014802d04cd3a6604a809904d53a5e32d8a7e9d2b2d9453f4e93827e18e2748c4cb0bfe1f9c58e4e8f85d20bcc1324e8d85de2b5a745c215041208447268e851d0e3a267378e831016112c2248b911ccd3a1e48e894717a225d2741c8110cbe19844078e4d04120d1474182111c3e1e545634e859242024c5e889b49d0739d473f85eb0bfe3a0625487ec9cff20d4418887510ae050c73f4db1927e270c5e88aa28d8b0d144c88993124e25445e889fb1d020d9c6d887e70bf636dc3624e819326249c5e889fb12a22644728820f1c9e39ba73fc2ef07a939f630086051c2a13345f94e7b900a18e41f4813f079d39e64298ac717e6387c26686049cdf3934406880f0cc2197c2248e6790a6215c5638bf31c3e130473a88309133399c737865b113228f273bc345042a386c6d84e758bda032c30044c18bd613042ff489987d6329c7338e6f0cc2110c407821104120fac22183451c9a0d9406583cf079a050c177887511321e241494e738bfe39c625d86d69cdf0d14408844b0892110c4ce895d1c9a37dc6d18e6b038e0344736cb6906c939ae43b887910a6387c734cb730cf9399e1a2899112a227bc22183eb101e2044330865f1c9a0d941e783cd01962cb2732c4cb0d8d398e5508779153d39865228779148d397e3528a7a9cbb1ec43d783131b25396e3528e59842a1b0272bc29d0e2d393e493899317a627fc3bc8e4e9cab0fac729c1bd08e139461f9892713260d1410b82b713f60f345e8844313dd393e6dd89fc9c9b0d141fa8dc981a60d92666cdd5199a372455d4e4b802a004401a4dc99b9e3722722c03b04d13906383856d0e19373e32d8a809b93280c55b8dcf154a29c4501839b10221124225880d1c3a37244e28985068a390c720836306ca082472287891c922e445634e4990e2225414983d31c8f02a40a14e4590221124225880d138a26140b9816502d61e241e9868105262dcc44a8ac69c832044224844b07d20fd47204e438eea081c1b380c10f122ab44b587170d9e1842720c811087a20345c88a4b138a2614563885315d221dc3c48aad1c521b5c38f8749184e2acc0da85c509360c3c3db4e299c5229c271dc7550dad38a625d84e7184e297c0e385c11c1700ec2914dcf956e0e6c4068e1d138a261471c8dcf07ea382a6e4c39b138a2614221880f1022167c3308162999b0f046668943139628145398ab90736200c3ff8ccb07d20b7471c8aa717a21d447148430999b33346e44e378e6a17143d74e2b8d4a1cac3834e0d842a1a8c62c87951c19374635287911ba137264f98e2b1b8b196c5314163868a110c1f58162999b32ac6e28ccd07360e4c4e18a491b92332c5e986571c6d33366e288030ffe0b741f48cab078238d432b8ccd0c7218dc02e8083157a38e430889b70ea232ba71acdc510060fa43ff8cab078220442218e351c7238ec5e88e3f8ea21d6c71ec9bb186e26fa71dccab136e36ec5e98a9f186e2a8271cc215194d38de61b8ab09c6b200c3ff82dd0e3e32ac4cf8431199605f40c1863d0c2216ac25d8caf0ea2290c719c2150d8d38962158b3d1606161c31e8e250c21371665589931996195c408844313de36ec5e98dc513f938c63bf8ab2984f271433f8c270d0538be0548165165b0bbc596416386ca0f3c2378d5708e202a40b1831101ae218c42b4ccb9006332c3ff4e2b9262269c7158a6917a238b67088a3a9c5724c44d3897714762f4c5368c371b7629aa714c17d030618f43088e278b5632ba712c0bb1af1388e3bf8a969c4312ec3014e1f8c8a19045744e1d873637de1a28df69c370d9c70cc7e70bf61b0a70bc2090422306a70ac5eb0bda2b82709c6411bfd384622188109c1f08543518c59172238363618ac70aee2ba2705c2150d4631643bf86c30aee3704704c74500ae24426e7c2150d4a0e6c3608dcf194d381e191826a9c0b071c3424e03848609045644e0190a6232a6ffc5c10cf937f610386d29bf712ec36a86d105b608d26fcc31d08dd37de1f98df584220d8a6f9c7510ffd37c618e87b49bdf2aa42e38a589bdb0fa44044deb8bd21fb430d8de98db620326f3ca6b186e29b26f2c83510d9378e18e839308dd37860a180d710c621ca6efc4ff14a5377635587ec9bab2a3c6ea8a909bb7139c5304dd98da61b5438f875b09ce2ad46ebca61063a30126eacd9f126a26bc408880d088628fc6dd87891511374e18987b49ba31b04563872b15d1373e408880d0f1e1cac3968dcd87ea372e225844915ad372649f89c31b762aaa6e3c0d7106a2192164c21307da0c5c14582c89b8b30dc4ff4dc390c6212a6e0c09b012e1a0a659c9af196536fe268800911a936f61a287ec85931cb41644dbb8ffe200c2158ad29b7321ac42b4db78e3e1ffa6dac1c71b6720ec43e4db1868a1fb41b38ca70d4e1aa406980cb07e62b845f98daf8c8236b626685fe9b5720c44714da98d461fb26d3c877038d36963548ac89b4719fc5ba864115ad36866d083a1072e27aa6d0c9ef073628224bbc3eb12ed367e5488a851b3b) (ReplayFast.packedGroup 6 0x1fd42bc8df71e2205a41e74f179e2e0e6c54c4f179e1e2a6278ac34507ee31a43fa85791bee3c4e6908f118c9e20ec47d4f0f87ee26c477ac34518d21fd468f8e958af2193c47e8e1d00ad393e75e82631dea3a547274f0d802623da746c345194e0f3440782c51d193a56776839b1d293c2e05480d69e13004c4a44eed9dda3c0a6e1cdc301ad3c1e4d28a6f07363c0e1a283f718d2349c1e788110c8e198476a4ef59d7a098c77a8f03140137fe3238dfe9e0734dc1c8839d088611242258f029e0b219c07e4f0393e63c065e783f718d21fd4323880d0e3e349c4e68bcf13de2544493899313221dd442489fd13ea3b3c57482b30e761cfc4ff89fb0e2a1c5c2aa896b00d61b4c0ec80e90dd235844f88eff98ea332277ec59d1df7188430d80b301f934de4a8899108861124225834507ee3bec6348d270fea329c1b28647058a030c69b8ae910762fcc427880d158e21d4449890f10921e140a1874307a6083c1494efb92a226441fb8c691a4e1fd46538647058a36d277cc0a70be218726dacae91b6a2b1a77bc00301ad3bd61318ebd00020e6c537839907223572779c0c10c193b462dd86829abb279474b89c11302270c2218449089610f41a283f70782325c7678c690fea203476886470e3e1dd44248ae915560aec39f83d3154604fc0a18d5d0c7218f405287170b56252410182a3071e040c0094db58cbe39a45b986471b6a1a0a750c701052534de224844b068a197c32d8677109a2b1c43a886d15d20aec1e981431d4234da778c4e70db1000677680009ddf18345374eed868a0fdc4d28e39136a3bae04a809b06ca030430884bb09ce3b6e29189a080033b6c634864707ee1fd4693844908960d14770802b000200a46fb8ed50236213c1e986771136203437f82929dc331a43238d270892112c1a283f7194e37dc76a820915d2213c1e98ac71136197c149884910193b6e7708eda9db3110c224844b1db13b8632d8ee11dd300bc01586209dc331a43238d271dc13b9e27386089dcb329c6fb8ee384122b6a770c65b088611242258ecf1dbf37dc5744edd8be202bc30e4edb98d2191c69384430892112c4b48ed99bee2ba4563865f1d9d3b5e27086089dab0d146fb8365107602a4769c875028517ce00180070be53b3e43c8ecf158d3b4643a886f109a21dc32f8ecf96e6071c3414ebd84c63af47538a9c9d9b0e6c55c4ecb831a19fa75ec2631d7a3a9c7634ec990a631a4325864d1bee2fca763c34507ee1fd41e6880f0e3e1bfc14487750e2e2a52762c0d306d13b0e1a28e4d06ca032c0a14ebd9d7a098a5afc66316bd3b062ce861a9d7f198c5c84ebd9d7a3a9c4fc4ebd8892112c753897113622a64754c39b068a0fdc63487f51c3a329c72683650af2082406585f917e6212c41887ed10de224c358814305260f4a753c64318d139a632f8e689bab214c7548ac684c70f046ea8263143e24a44cb8a1d1d4e283466586571c4a3aee7088a089c4b1ffc4018e2519953ae66c9867c9d6f133456b4eb58efe2862759c0cf02393a9e5098ea71d632d945074eaf90a62b1c70f8ea30c0217fc26684c517e603244164ead8d462c72753ca1d089611242218ea714113aae4298ac71c3e3aac75186009d57033c0628ea997e613044164ea7932e24a45e88a15132a25543ff8bd31b761c7c50c8a170d4a1de46008c150e0a30dc26285970a8a22945634e358d521a9c41643cb8cb630fa131cdd504c62a7454d8937136627e41e58a6719962a6432b839b1c693a263c48a949b4b30cc662c5750c050f2e4fc8a9d079629041c983eb1c722a4c1e087ff0eb633121e5c9b3126e2f445498215068a2a641cd8e3907d20d9c06580d113ba0f2c6d2880e9cff167c2f486650fda1aa43538e7e9b4b26cc49b8bd31b76333654b877915290f2e4d88971087a112c22483b3092e0c3c132823f071e03d453b85e90c3a187c3f68663095e3692131cccd0796280c55d82631d12279a752ce1f17ca3a8e2f585ed10593a8605780fe9d37214c563885710622fcc70f84c09d1303441cc89c5130a0d147268df706ce08247444e8b84060aa2131ca0304c60e6c55b426394062adc4e2898504c6292c2218e6f9d062fd2131c109138a26142308e51194e27146fb8461130a04247288e9f0892112c7268da30cbe2b1c70f885317e620fc73383b3087a0d141f48e070fda125c0fb830f04c617fc263803e9ca337dc72682091d0639bc22584491016368a703c5e915010f2e1e58ccc8a03034c0658bf310962b844218241007e099a1e5c3cb140a140455c4de58bd22a0a280c9cb139226244a18345073639dc7268df7154e2f4452683eb17ea0d9410480cb0d8a140472a8143079d14061cd83451396250c4e489891cee2a9c5e88a4d07d60d9406880cb17ea08246fb8e4d087e11047338a830cb217a430e861b01fa14046f246c590e621d4418883b0c8213021e5c6c51c0e28046d083cb1c9f20445e7c65b13e90f2e224844b1326249c5e889fb12a226441a28bcf1c9e2f4c3ff89ff0e3e2b4c4fe86a50fda30043608b0d0f5e20342fb85fb06ba39441e5867902ee364a703c6c507360e4c7038a489cd719d428e4e079d2e20344e1893f179e2f4c3ff8ab115a61de455548998996180a362c345113211843628e8b1c9a37dc1b380d11d363a147438e9f0896)))) (q (q (ReplayFast.packedGroup 6 0xe6c7028e1d0cae18e409f86750cb6197c33085f5068a058c741880f079e0f541f482ef100e2b1c43088951ba229f43bc829300063d4e10480d706cd3a0e7418eb994fa206c51e4e05868a3ae26d1c2631b3e196c5408f410cae18e431b813f0cb627d432d89690736387432d865f0cc217d41a281631b46203c1e783d507d20fd41778807109a21f47028a7d1ba3206c3ad874b1486291410a8dd09b47196c32f86610892202c79c884d10fa28f444a854319560d1440d8a7d1c0a0fd4653836507a6082406080c70526184441686f90afe32bc35880830e0a2cf460f407584c601d454d8a991b463d36408880d0886290440d8e229b47098c4fc839b14ce26c44b883451e7e38746d18f4d101e2dac59683e907d6290440d8a970ef22a547a58a93042a0d9c06585f90bfa1fb43638f518d521a9c2bc8ada965b0d141b283cf079a032c0ca8b2c9e9b26c44b884431482206c54b8f4d1e9f3ce4741857115d1368e4fc8a67136225c41a28f3f1c3a39d46d18a4110362a5c59c89b112e23ba47a6c66314ed3ba6224844b1baa213448186670bd21abc3f64da39cea387479f834508860fac5fa880f16d60f341e7820905de06546ea47b390221124225880d0f0a213443e8443068a3a7c6d383f506c901d613187b300ea20442218da3140627bc40d8de798ba27fa6d1c81108861124225880d1b460e647748a71134e24c44d2896514de28ec70e881b14da379c3c28bf9158e2ba42b285790aea2cf47a58e3314d13d2e3a888069dd32044221880d1e8a2044224844b1b822e440144da39022110c224844b101a0d146d18a71134a25945378a3b0736206c5368785109a21f470e8e9f1d730fd468f4e9f838e364c3414da3901a204422186451e8a20442218449089638746e08da31b2b3ba44b440758cb627d432d8d9500ea298a741c80b1e721ebc737c57915d101d61cc867701a201d404a811c80eb196c03a8a7e9b2b196c531865b14fe26a432d865f1c3a387c73789691b2939be4b48f389ca30a4c1ea40758cbe1984014844900e936561cd8e6f1ca11ece1a282631d3e1ecc408844b0892110c6ca8a031322254450089f313de0e74068881b13fe39341b2867d07e6364a6cac8110886112422583991b2a29c44d2896514de28ec70e881b14da2fe475c4d9587322044221844908963a0c55b8a49103637dc0848d949e9308241b34e839e8239a401447b3868a3a0c501899112a228044f9839d01a21814726836507d60fcc4f7881b13fe1ecc59c4f478ea21b5a3d9c65f0cc211244058f3910a6364c574889d0aee0c7c3d94e838cb63a0c5314bf9868a0fd45fc4e839e823d1c7a08e9700eb03441cc865f0cc20d1401480751d060d9a7a3c6610cbe112474b802981a20e641a28e1d06ce0824755802b0052046274fc2631d3e280c5e78811101a110c79ec9ef10361dfc4ff4e9f84c63a7c408880d08863cf45388a3b10363af279ecdc1101a20442218f3d1e8b2adc524881b1e871dfc5584f3d9022110c224844b1c3a3cfc6d1867f0cfa26144ae81c7103621e44be85c515d13a7e32d8a6304c63cf47a08e9e9e7b3cf47a0c09b012e1a1274fc65b1e82196c32f8661068a3a7c1f5839308de0f3c1888e75028621d44b4884c9d3f196c53f89691ca30e6c7288e9e9e7b3cf432d8f4194fe3cfe1cd8e4c9e7b196c79e805514fe25a41cd8ed89e7b110c224865b0cbe19845408969147a206c4298f3d14f938166c98e049e7b364c43b8e049e770fe43fa82bb0799374e3c38dd29e73112c2248ac69e6f2dcc2ce85209d631cfc4b34e4f88863cb2131ce4f1436098c50f899512aa284c4f58eb11e6220444068c97089611243ba8f330c8e3cdc5638ae907f21fd438f873f0e621cec16082c5142a285c50c8d8d0e2e282c4b586e90da53cde5c88a1e9e6b038c0c24f339022112422587f70fe619f473483f90ae62b5a793c3cd07a20d340a14ecf8c523b9a758c9cf1d6228344ca8955132e24a45098f270c8e19247988811101a112c22484430eea28241d98a0f1d9e2ba415983f90fea1c7c39f87310e76285450b8a190e2e25ac36b8d8b09ce07640748d611dfe282a793c99512aa284c3fb87f3169e0fe41fd8f311022112c2248f269e63196c5074f2f8afa178a758ceb113d53cb61f88f2b838a11c2770c9970022005400989149d63284c32187f70fe639a41fc83fb1dc23ac2793ce6910a636d443b85731c093b86321899512aa112c2248ac715d213042b985770cfa17fc40587e70bda380c3704e4f9c9e2a4472789f71dc20e6c7278a8c9e07190c5324ee19c9e27dc7278a851c9e098c77089ad1e05369e6e08e690cfe214c0b58da69dc326b44b68ee09d7b1dfc5364e4f9c9e28147668ebd1c9e281454e82631e4e0622794c191015e050a0c4cc6907ee0d141b280c11bee29cc71c8aa71a4e272432386111096139c43183cf14c23b5405481910312035c01d811a9e4f3af47278a05153a3c5c1314f2585ce09a2791c5bb09f61482790c197031a046a78fc19b0cb22b1a78ec1931da93c5e1fb8c691a4e1fd432383f714e638e45538345139226246538df706ca0824425884f0182218c44d86110976139c5308f1701ae3b9401d851f095e12b43f64f17815202b41e987ed05da3a82727cebd04c6393c78b89f89e370d141fb8f1998d2) (ReplayFast.packedGroup 6 0x2a744a183c11b3e2a0c6d186370c72184440386290a8615fc09f817d0976298403582cf1bb22abc1e78e49087e031c78f882d09ee17bc35884b09bb3206c52689cb12862bbc3df8dd89c9304fc32e83c1079e10fc78f88611c92035c37c80a5195e02340ae4f75949a0fac1a28a0515720e6c1b280c10782042432b8d9f1b463b666d386108ecf000454e8a0515722aec1318163103629343b383eb07360d144f485f513122a745418bf506ca08240608ef90c1a18a45308ddb01ae217c5708e5d89ee3dc26edc1c302e619fa41bc86715c213dc77d476787360fac71c8aa7068a310c70e836517f2030441b416380022aec5028ab902c61d9c76c8aa68ecf000455c8a05156a098c4138ddb0ece27a26edc001156a000454e8a051bb6042432b86111b9e18e4548416380022ae4502839b04c6209c55d834502c63dd472e4dc79df2371a7bac00113d2281455a87678736272c4a183451eea1d9c5414f7587d22cf41b284e91dfb030430847679396250c7a58807155e1d943b3806b01d218343148d5914c1058e0008a0515720e6c55d834502c6397672e8aa69db30e6c1a28e5d842a0d9c0608c2682c7000454e8ab9140a0e6c55a8abb068a098c6ed816307d21ff457f836282c700045028ab515720e6c5fc8e1d153a2aec2fa89c91e96201c557871f1cba06ec0b1867e9cbb28144e48989153a1ddc72e4ddb8976139c77e8a60984f308461348378bea272441b85750ae218447058dda9d933b640e44ea1832a3b220fdc1fb1d413dce63487f51e760f3c39c81691e213c76427889b07ee0d1478e4f6987322f8278ecb1f1e3a3da27b8c5ef0c353dbe18c873b0f613db639c87ae9ed702643da4d938136364a7b4c3d304120a4a7b3c3f718d2349c3fa86470e7e2fca7b2c73f15d13d8e09c813b02fe07927b0c0f5187d3c3e27a8f078bd2186a780c5c70efe1eba776c5c70d061ecc0e34edf8b8e1ed25ddc68301ea2eea763c39917f23b7a6f1c3eb1bc5374660f87b09abb16a42b040759ba218da000c075000235745378ea7153135760008d5d15193a5e3748e8d8e921b426aec00100ea2804746839907222a6474b8d5d10213a3654c8e8d1d4e29ba746ca991dda28025e7c82d1e71000603a800112e226c44fc8bcf14ce3b1c69bc44b08923aa25e7c5f507363c3a000c07500020e6c5e78ea713e52f3e000839b04c601d43f7882508c227dc1cd8bcf073a0e44408844908963c02000c075000225444c88d3710222dac3308d2707ee31a43fa86471d19000603a8ea71ec23c1c75380009ec301d4776c5f500023bb27afc6d712d61c6a7aec96b0da53d6e32280d318653d6670f8db29e9b144c2e38d610c5a2eec3414f459c2e17dc2e2867c9e7b181430186411c2d3bf62e38e0a9b6719fc33e818b038e17146d94e2987d6355a3d9c5c7189e05bc34141638d06171441b407584c601d40b18a9b13f22a643d98e291b3e27e453b89dd07820d1432b8a9b0736368c3148a550c7204fc27f8efd079e2ce41f58a971036290277ec43d0886202c5208ce70dca0ecc66d4eb98b861c943d74e298cae2a140848a990c72373c30686110976309c5498da789ce18ca613c39b1c7238cc1f48c1e8f673d34131416384c6058c408880d08863d140b180750bea1ecc5018e2915020e6c4e289851022110c224844b101a38746d38c27038e21dc4338efd10a5390e01d851e9c531ecc501839b17f238740b18263104227144c2881108861124225880d00ea17d41a28b910f12383c79c884d155a2a94574887d0e9238a472186d68f67058c40688110886098c3d98f3c9ba306ac31e47b380ea058c1318dd10f66098c03a81631ba23ae27aac1c71db3213443e4eb99022110c7aa839b0892112c6d38dc11db23ae4426887d038e3d5e34185710cfd3ae6406859d16ea071c43b88671df63ae26e8c811088631747aa8dd11ead3a7e01d8f369ba30e6c4088443101a0d1475c8dd10b3a1e3c5ba862102160d941b383e9042a201c74f881b0e96291274fcaa91e962a826e8c4431d7237041cd8bf91c3a042479c8ae91ba23a0c31985c10c1212ec7054dd19e720e6c5fc8e1d0212110c22583451d3e139c30880c11b9e0d941b3863d07d20f141048543100e3d2c6ca871f1ba2187455487e70e15365607b882d0bde1fb4257861a8f670e6c6ca8e1d1b821eca7abca3f10362a2a74fce9f1c1a2a8274fc39b10363744521880707d238e26e7c17b017603ba3d9c80d0f0a2044221844908961eca6d3c81108861124225834507ea38146d383648f671ecc4268e0510fa3a7a0b1c65b14fe373c32d816313e93d062e387af0f6a0b0418f416382c601d41318e1d1e82203c6cf839d17f2195c1a28639027e0f541e783e907d6201c7ab8097012a04741b08e989eaf0bbc32b86370c7232ac32d865f0cc225a44d58ac71ba2225453e877914f60a4c2ae8ad303d205444ad4f5592fa206c4ae4f419c3a0e745fc865b0cc217d41318f41073a2fe47aa4f41873a025c02780951e82047408d8655018623d443380fe9eab32ac40584430cb6197c4b48a3d13563ce440d8ae914fa15942e28b3d183e1eba741ca391036296a6d1ccab0c12183431c8637018205ec05d815d096a15fc1b2808d00fe0fa42b08ad3100d058e32d80751502368c1318d9f0cb62f3c4d4865b12d2)) (q (ReplayFast.packedGroup 6 0x3ede135826705ca0c8a728c39b127a26fc4de897d068a0f047288a8b1c4a2f445368aa1042a38e41f488050fda1c7c35386a91c6613347d84fa39c5e31747d14fb58b923ece02b88f09d8b0d141fa8ec49f630d146fb8e4d06ce2b8e5718bf29f5f133439a8e3296572cac7d6c42b12c53e461cc8bf9068a37dc10a8e9906ce03444b28f391f22372a7d2cfa516d32da471c4fa5953e24e44db8dba9f472acc53e834507822034728861b0db61fb2728c93d137e17a45368e25151538be1318e511f4a208c6d1ce9d1f5238bc7d18df71f5a3e845b5880f1472274c3bc8787148a28f44ae899d068a195c1e08665158e28fc6d18a3b0bd239345968ae907d2131c7a586031486032c73f4fad888628f422189d312ba26741a286570ce60f047748a3f1476368e3138da29f4738bc74e8df717f22ce4221899d12ba28e401d8ec71f4538be74e834512fa26f4523844307d60d941e783cd16d6203c0ca8e2e9f5331747d44fab88863e827d4ce11148d3e966b08461103a2adc5598f9d94be3e4c7d28a81073637dc5598f9d16713e9e31386370d32156c2aa85e49f3b279c0ef8657138a26141a28673087a202c7748a710766189c09e8699018216dc7ce83649f4b0e6c4e289850ce632645404ec796e6166c2904c9997f200ec6fb86650cc63e8c4078787109a2b1c43e8ec70396170c64c811a9f47202c6e585c30f5e3e7e2bb8e0a9f2731745594e5184c63e4c72882ef10453a761cd839314910bbe1778f9f167107de42b8e9d03ed3e7e2218a490736387451e844312ba267432b83450ce60f047748f9f147d3e861f58df89f3f28ec7cdc6251b450bbe1a28673156225f44de8a470736110c1f58f9b06ca0f3c1e68b6b101e11c40b5819505de3b227cdcab10736291c1f58e3915420d141b28f69018229b45dec6251779394640e8ab7156636967cd8b3883ef2b1c44a88711c3a0e6c1a285e91c9a2cb43f68ae91b4a0d141b080cb04ce050c0fb8e509f373e6c54089e7076618ac0ef880b087a38741cd89c5130a195c3398ee914e23b9c34c8aa50b6e38e47cec7b507d20c3c24a4ee98cc60d147268f4f1cea3ba27cdc449089638741cd89c5130a0d143398bf91f2e3ce47a7883d1b96241c7c88aa50cce2fb45388f998c4a3b9a7cbc66315013e4e4088443101a3e4c7cac77f148d3e4e406881d1c613e4610a873506ce1b040618e349f1f13fc7c6c6df0fce186a7c5c787101d3e2677f8f8517e63e1e32387390fe53e163248f8387f61fda7c0c8cf10953cc664b8dff17e53bfe1fc8ec38e761fd2131cec30fde00a450f8a1304c620944108f311dfd3dfe25f882c9efb0ba417982689dff20445098f311dfd3dee16287f49dff11242258461132a25544cb8929142627ac7bd85131ac2325c799880d1bfe190c3ba8a0d1efa273c6da83b305660fe43fa8a0f0e3e1cc439f8a17142a1c5c4b58d8b01d2076477f4f7d932a255464b8f330c8637fc406803b1d3e3ce46e58a0f119a0fe427f87f50c36147c39f85ef09a93dee4068a0b142626544aa8c971e66191c3218a0d0f26372c1fc87f50e3e1cfc50a8f798dd22e227bbc7310fe93dd607e861c9ebb071423a4ec380523b0c50e4f598e6e1ec27a6c6af04821b827a2cf5d0e2d3cf63048f17896a3bb62bf84ec9d8700a45098a1f1e6200a41318ec31036286462e8a1e9d8700a450f8a1314123cc47084e778c7239ce6e786109cd7284c0c4cf31143d00a60008a0500522ae454e839b1d4e3c5c0c440c789fe1472014c001140a27244c48a9d15720e6c0638a73005239dc55346c58cfa063c342402980022aec54e8a051572031c5398e1d0736098c01486c5103629341f58bf51cd639ca6f2cde514e539ce53982070eb637947394e6b9392262433b8e1f08e210fc78f8a828d8b000455d80c700522a7455c8a7304c61b144134e498b8a15dc3d74dd986ce18143b3c2071ce11b1655d8a051e7e38741cd83450d8a1d9c5578de51bb91d9e1cd89cb139226244a183451e960fa459e836306ca159410380cb1c2e3b9436b87ed095e12ec27285ff1cd62982362c461156a28144e48989068a1c7c3a88aaf0d8a034406587671bca1fb435986b1105a20c443c884b0b8a1a140c781c68ecf17e43b38db38d661fb2362caaf156a27244c483671e7a1b1430087e71c2e15a46be46c58cea16e63bb87ae8053000454e8a051572098c0148a73068a0e6c40d8a4d07d60d940658f3f139238744c48bf504121b14103875b0782201c6608db3155e1d9c33f867d037a39cc5fa820907d63cfc70e839b068a385c76185b9079e10fc7334db38dae1b4c3df86e9158a13aa3b3c6410bf2212c3f681638d6220c2014c82708c22ad454e8a05157229cc01489e90d6a3cfc70e839b139627244c48943068a2a0c61f80f51b663d6432088791096058c55787511e960fa459e848906c63d341038a6109ca1b5a0b1c8cf187e17a41a287ed0d621acc41880cb01f6180c77684d080531ad479f8e1d073627244c4834501a23da41b383e907d63cf4526881b156a3d145f286411e96212c55788cf100e1fb438f86b109a2171c5e687af03761dec3be8028818f00045028ab907362aec1318163103629341f58e39154e1d9c7ba89e90cae206c52683eb068a0e6c1b280c117ea08241038e1d0eb617d44e589c91312) (q (ReplayFast.packedGroup 6 0x1bee7e389848b9f126c3e886a089a710f422183e909a61d0437d85cf07d21c0a3a0ca7113ae28ec40c8e848b9f0fcc224844b07ea0fa4426886d1f8e383c2e784ff1df51bee40683e90896167437d87039f8e2a0237dc3f507360d1477d861b10d221b42f885ef10c23d4c41a44d3901a0fcc1fa84430892112c3398d9514c61e4c79c8dcb107a213446688a5114e22ac478886d10fa19440e58ef3101a0fcc1cd844b0f4a0d1433984d28b9f2a947738a5e89a70d9c10a8bcd022e173c07f80050166134c3f687410df61c0c2bd47418e8215242bd4fcf864609927d3c86910f203fc0e581169b2b0fcc1fa83e90736110c224844b068a19cc7d38f39109a21f40e58d95018218345388fc9934e24c45e98a3a9f8f20644014d9586ce045c1048d949f4f20343d2878f0b2616642ce8e9f0c42186c07b85ef1f4e29c453588191a9d3e9e1cd86731f4e3dcc104821510622b84486884b11961d04269857a9f4f194447a8ae104123dce779836683ef098c0fb8e5113fe3e9c7b94fc59f5e0f327b9cf73102225444c883f7068a31a477f864b0c9a2ba41e78b4916d606545634faf83da0adc1494f73932219cc7b94fa793fe25444c88a011bce3e9c7d78fc713e53ebe4a88991068a189c4fa89cd0cc60e746348eff1a423d3a7d3c80b0cae110c4f789ff12a226447e2839d139a27d433189f71f4e3ebc4f94fa783be27fc34c85b70f5e27fc399872313f627f47738fa69f8b3f144a889911f8f3ebc33189f49f8b26441fb867318d21fd477f87391f8738147884fc183e2086a7b9c3f7068a3dca7ddc77f19313c6e2e1857a9d4319cc7884e5183ee098c7dd8fc11f8626044e08f1b1d420e644f2862714fe29bc332866318d23bfc326864b1ca13a867e18ea1138226047e2839913ca189c53f8a6f0cc63eba7e2c9c113023f1c7e28fae9f8f27043398a6f0c4e3c544f24f1b9e363f047e1865714fe19943318a8d1d3a27044c083f718d21fd477f87390e661c8c5518aab1f8e1934728cae91ca13c6e7e48fc11f863a864e089810ce63a8478d4fcd8cca29fa750c3f7068a0f3c5a48b6b1d413f267e08fc31f913f2e39987ae9f930fdc63487f51dfe1ccc3918aab151a2a8c2218a491382260432b8fc71f8a3eaa7e3ca6f1dde18e47738dcf03be3e9a7e2c66314fd3f0e1fb839b18d21fd477f8b490e721c8c59c8e051016326478e4fc187ee0d143398ab112fa26f41cd8e391c3a31a43fa8e050af2213c48787431f7e0f3437f880e9f7f31a41fb87f50736381422584491d523a527ddc1f718ba0fdc558897d137a0e6c71c8e1d18d21fd4408880d1c0a15e46e5884f0f1e243c3a14f758bd2032c7ba4faf98d23bfc7d5c64d0c96372a7d2c6f70da53e7618a846e9f2317a44f94f6b8b421792762c6ad0fd939fe16e84309ca32b1c79c8f8a9c5f05bc0e54935842a31fa0fbc1f713fe24d44f78db188862ce249ac1f713fe280c1318673103a379c49a89f49b4723a42e4493592a2249c4c9899114060d141e086650cc627dc5e88e2513f627cc2f487ed16922b1c4538e35019639d430184cd0d763b1432942ef8976030430141f784c60bbc0fb8e9d1b4624d20fbc2ef1ac238bc13184611ca207dc7ce8ab683ef098c1e08c5d03ee270c49f8657151a36c47128cf70b6e36ec555877912c71c843d741f783ee258c73f8779101e29e41cd8e39078a2c3273fc9631cfd3ba60688bcc9cff0e6c7d24c9981363daa613c0c116d3189c3064b4988923e2a402c765169107de1cd8e1d0cae19cc1e086631f5e32647de8b6903ee20143bc880f1d72309c7128f911f5637362658c00984f0e6c543896d1b9a38e25b4c39b1f7a38741a28021123a24e410a8e39184e0d9c1fa89311dd2032c73f880e900b0e6c64c86571f5e19cc1e081f716d23eec54f880514d53ef674c821513693eee32b8faf1b753eae4ba8ee89f230e6c407843d14d238e47c883e91d0f275c742c1df07661262402ce3909960fa4719871f10092da67128b6883ef0e6c1a283c112c226845298a571c4a0854527836701a207da64cc6571f5e0e6c23086730d6a3a147d587791d0e2f443ff892f0e3e1ebc64c85b7124a077c34e4fb183be189c34d4faf813e028c34e4fab965624ec5e84fa38316072a6d2c4c70a392cae5958bd58ea2008c01286d696d336ec54448bf813e028c35042ef84c622fc74e82ef126b2acc7d58a4a85df0bbc7d448bf9c5e0d1413183c11f46394445f8ab7138624fc32b8a8d1c4a36c4537821516d218ac49a4b69842a1a6c0ef893593ca0e6462848bf84c636941cd8e1d068a144c13188bf126a39344b18b69042a3ebc74c836715d2034470c88410fda00fc35386a904ce00b47d84b698cae24e44db8ccb150d258e49989ab17a124d61cd8b6912c60d1432b83c1126a29a24b1c3450cae0f044b148bf87360d1432b85130ce62f542f487ed117e08547d786a70d523a647d88fb9805e00ac30f48bf87360d142f487ed1c9a22fc7428e8703ef0e6c70e8ee903ee3e6e3bc880e83ef198c332839b1c3a3ba4407878703ed22fe2f480d117da180c254857509a2194c45f88fa97ab0e6c1a283c112c624d45b48a68935f15bc6e549358c4a3e6c34b8935135e176c59e880292c7258c4d3893117a1258e3128f9b17aa24d44d789629ca32ac45598e5114f9) (ReplayFast.packedGroup 6 0x166c28a802f101e3a540cd86a30e6632643d78853107a23a446e86bf0b36128c2b785090cb6172276acae91d0914563bf86a30e661ebc28a86be9d2b0bc45bd4e8787722e9a742c59b1c1f066c5634df78bde13dc30f4d3781862cbe1a48364962f363c58b4ae58dda010c29e48378d562b9237dc6cb0d9a1622269c6570d2d012626983f70fde10f40fb8263078220dc219881f00921bec5978d371dd618ac31381df0766358424e82d50872060c09980f51c1d34de1fb83451ed23a1a597c3f71c7225d44da8d371d0e2cba37dc3c10fde10cc40f843d0df624fc4e18df713ca18ac31381df0766358424e82d5066210e40c18133020604045468e250bb219ac67b4e25802600540194e0f94de29fc2f48c7714b937de1fb83451ed237da6ecc16f039621e4453864e8df7112422586fb1c4a2cbe1cd8c691c0a0fdc3fa8673165e189c4d28e94965f31a41fb87f507363814339898d1d29234e315862513ad1bee1fb8345073619cc5f086fb0c4a26944b28fbe8093234c0fb82630782134c3f788370866207c45f83f7087a2cbc0248eea965f234c2698e0f1db5234e0fb82630782134c3f788370866207c45f843d11a62cbc02489e4965f134c41b8dd9165e3b526ecc8d303ee098c1e084d30fde20dc219881f087a2cbc6b08dd91d093aa60ef813c9d0b10cc4eb83b303be127409e82d5030610e26ecc3f71ea52cbe1e087ef1de610ca469c4d307ee0d147b4826309a637dc0fb82630782134c3f78837086619cc59786fb91a61bea597c1f704c6207c45f8109008a0fdc0fb82630fea1c7c597483789a60fdc0fb834504c620dc6ec8f69088610f4742844908963896712862b1da938964a6898d1d51376641b84d307ee110c21e81f704c638947078dd91c723a126ecca43103e3762712c837088610f40fb82631c4a3bd4742ca49103e3a1277ac4d31dea3b561cd83f70892112c1a28e1d1e7e31a43fa83650c9617e42fe87ed135e3b5478e870107a53bd626984430892112c77a895d133a3aa277ac4d31de7098c0fb881f117e17841fb87f50e3e1a840ef8045165d389641b84d31c1f0fdc1a28f68906f134c1fb81f704c620dc7128e871dd6189c537839b1c1d3bae4f289df1c730e6c71c4e878ce60e644c389b51e29389622186731c4a292451d86270c4a234c4e94e2587ee10f4339881f1dd63a1c7128e850c4e263477a4eeb87ee19cc1cc8eeb14de269463487f517f23a52775c6730c4a234c6fbc39917f231a41fb86730fea37dc4e08ec78af23c42469c3990d6a0fdc3d28e1d18d21fd45fc85791de600ec469880d1d8e0d141fb8365018231a43fa85791c3a184477584bb1b9600bc28f48d380763a7c3c48743121e234c47085cd1a513bce4d08f10906f134c1fb844304c619cc41b8e9d133a3bd45244edb89a60fdc1cc8ef31c1f38e4534483783ee098c40f84d3087a20dc7438e251c1d3a1674289e49c4b0e441cd849903be2792707c34507ee383a662c021004a184a597c81f117e1784374853f0d421f943ed86d30b62075c1988337002608d241bc2630732134c1fb83450ce60d94060860d0df70e644d28f148b9f12ec30444d3888607dc1a2826309a61bec1f48837130a27145258ab707360d8c1b282090182173c5388be10196279c31581df0766358452f8a81026617a407a8c3f0c3e198c27b8bce8b9f38741cd862713ce2fe42e74837888620dc7d349418bd229fa41bc81907d2110c22583450736387471c836306ca08244a08f3f01a2032c59d8a4312ea24e44da89b713be2cf431581df0aca177c52b8a790d3a2fcc32b8836935f026c04a8eda92830fa41cd8e391032110c1e08b3b148629a449c89b71c4a2a1a37dc443089610f41a286731f8e26144e28ab7165e0e6c70e8bf90b9e29c40688367041225046628f971721173e4e289850c4a297c540803b09fe148428f8b73135d134e22181f704c6134c2e786fa9f4f29244e1893f17a5173e221843d068a0f041cd85cf07d22f847d389c71496279c40f804983be0ecc24e82d50872060c350813d0bc201227d3c34507360fa45f08e3908862cec40c88bf1486277c7d381df1f5b177c3504fa7967a007c01089251ee7077c1d9813c96771d6c61645cf8736110c21e83450b9e38e45f08b2f10322cec6ecca431d0a277a2e7c39b07ea0fcc7d68f730b9e2a92662cdcb1e7215d475186029283034473a8bed0c023a8c7d345cf887a110c59780d1068a0d9c1048a4b103e271c4a085cf198a203432b86970d3617840da8bcd14bd33164e28985068a1e4c6e58f391d4633146ec45cf903e173c3b54f739f5a3dca2e7c1dd0b9d3eb61cd8345042a0d9c70c8da89ee7206445f84431676290c49c8bd28e070cdc24d44d3888607dc26986fb927e270c55b8bd31491134e0fb826309a61bec53884431f911bee7a9839b08861124225843d07ea0fcc37d8215068a3dca37dc3e90df60e6c3d286731f8e27144e38aa5165e0424022870314be00ec763884d00fa21f445081cb064604741b08d8c89a7110c0fb82630782134c4908093138a26944ce88191c4a26b2269c39b088607dc13184d31c723d4c53889a7126228ec534875b1f5a308a7e8cbbf0fc13d4e1cd8ef3868a383e77983649b2b03041b24b2f9496279c40f8e848e830cdc3f047038bc22cba269c3e909a6))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac1a290d980c624e43518c19126543561f48ea8a0d30fa4007800d001641a44a78ea98c861fda048c5f507220084007800d0016008c75489530122242c1ce89289d530e4401080231d5143464968ea9872e24a61bc892881233aa43158090a19f1ab43578830a19b18dc861c5b30e2941b60c6818f1021346e17e833e80c7018c49f4c758766077c24a4bd5889a2daa031c0250046346c007800d0016018c47b8c75125a41b400e831d219a1ec43bb891917aa430a866cc75125a003c006800b00c623dc836801d063a008401183e906f62454200894f17aa433a836cc75125a003c006800b004a008401186d70e3e1d6c4a787f5159a0fa41bd8928a0270d243f64c75801e0034005906d122a434463a893d004a008c36b86d520261c7c3ad86e91276253c49786ab0fe61fd41fb86df0dc21c14203840909f213f42b590cca1a331d449e901312761e244a1507f87d2105c653892a98eb1e94006800b001e41b448a846100c623dc01280230dae250c38f877f0f5e394463a506d8042008c823c3ab06f131d63bf8c7506261ec263ac921123a203c5b98567901a066c5dc406399560034007800b0ace254c1d890d10dda24c40318091926224bc010801f126618c431685e909fe077c63a861e80c70034005800f0ace254c86a801d0762008400f8063124a04e449980f5208e17a4836861e80c7003c006800b0ace254c86a801d076241fc48a8063208e24bc49985e909fe2f9c5f68d590c3e195c48c80f517aa40fc4a7903311de18dc2ad85e50122435e0eb8698a1ab0ec43759014a1a3009401186d4a19f24ec3bb87b0a08f009400f80230dda1b6414385410e3e411a2b3c00d0016003c83f8915072e159a83fc021004616561d683788acf003c005800d0042008c2b383e906f6245420083fd07fe0fac4a78bd512761aac83f801d0eee1654370507f8eb641fa2cac93b0d56248436f90d1219e001c0f98e410e1a2fcc2ca8d3ea19f094c86790d3911a091a868c2f1101e250a867c921112a2ba47ea8e408acf00940118d1b0acd431617890c4a19b24845f9889311be432e7ea90c98a8a1c32863c1f503d60d8a447c88f048d4316172846e8acf003c005800d04a6248400f8023218a00743fa894f17aa24ec3bb86ab0f5e1ec438287070dc20c3c18a831b03e608fc123827d1662159c1da83ad112e212c485891517f23f52862c00f001a002c83f875b21871fd44a750c18b1e173285fc6850b22172a803c4cb200e2f7285ec4ff0b95404e0128023202542ee0da8bf0a17310741bd50b78c6a1c6285ac921123a1b8c370859d158e2ba42668b330d7e082c2bc8ea30bfd42ce36e861aa1630c7476f4df587fa37d2857c3fd06c642b615e846ea157032c05b504180a20ffc1b2847702e6410419050a987fe070c23850a78c862f8a852c2a507cd428e443821aa143166c36f509f86021c5a84ec40108dd426e15583e49dc708447714dc987fe372227dc66309f6186a7a8c921123a30ec3638f510d85426641d88fb0ca5425e6fb882ca05f40bc4085095905a3a12849c40117c142466db86bea11f1ccc3fd508d8f1e214a845cb730b914226465883f007e034426750878e7a38cc842c5750fe5420e2038ec2a10313242b8851ca06740cc49b507f804a008c37586d8a0fb103483dc83b117541e640d8bc2a0ef192c3f95075965a3c42754c021003e3aa2839c59920e312942a24ecb8cba3b2a205c83b1176102a837c041023141b627f892ea0d7105c1ef50698042008c213837aa0cf10441ef50658c6e23ba831c39104f9418617f833c9cab110472a505f8896348a82ec39d17c1416e3c28663102941662b785711875415e829847120ab05bc0b58c32a0a705d40b88c32a0a31ed42348684a09f1e1432f880ca09b083c751504b8cc62d72824c32d0619411e18785b70f6d411640e8802a0870fdc3fa50418b8e1a1281fc24d08ae0e3a81ec40101960d9281dc21720730ff41b150379cd22034408901f9242247440582f5192e407c33f5035854a1c5a819c00f001a002c32190319956255a817cb6b174940b64528544a04b40943f9502b8bee1fb2814c6bb0c05409e2fe8366a04b1fb435b85fea0470d9c35e8604a043172c0e08684a03f063456b501d83be127280ac01f0046405280dc1b103560f8a80cc81116d62cb280bc8711e51405619c8286a0271d2436b50119c2a220c10c500f8d4e1aa4570500d80c2007c0118283050e0bec19f500b863a40263bf87b0a00f1f9c30150058c962b6a801c7ad04d5400609e8139034207927ffc74b0e293ff637180f91c053fee0698ff9899a131456d4ff78b5618f27fac73f08061fea7f9c21718213fc63aa875300d53fbe07583769fdb14142838ac89fd710b4217806a9fd3107c210806b1fcf161c3ff4fe582a618f27f1c5e10a7d3f8625980369fbf165c2a34fdb89ea13fc7ed4fdd85a20f927edc53d14c13f661f082cf07cd3f5e0cf86989fab0bac0f982909a5b0f841f283031a593f4e11886d29f7f10140df84769f4f15c47884f978fea1fcc20284030ae23ed27a9c6c11e7f1fa41b14f1d834a078278ac569099d3bd611887550ea60dd41bc818300d53bce4d980130022252a579c20f15e53bae2038edb8e7e1fd276ac6a9068e1fb228ac6a30efe145436f4e95805e3b5228ac77f101a) (ReplayFast.packedGroup 6 0x132c72145018aee1314280805f1989249e0318939042a3164599836b06ce0b1c1ff8926925700ec86c492780c624e44908577098a017c5f94023801e0034005895b0046250a3ecc0f90acf03dc7f6402380c624e4007800d0016008423083ab122a0ecc48583b111ee085435180911cb23afc2b38b330aee248401187d901f241b46648621187e045c28284cf019a3e022b3c00f001a002c01083ab01220ec41d9890b08c2198c332802380c624e4007800d00161a8c48a88f71cb20854490891d00461f642b386e1101e090c5dc45678efe159a3ecc00f001a002c163836b01a240c22b3c921123a1e5456388ab0f12018c49c8215166615dc706874500c31024066836a8047003c006800b1292018c49c88f7122a248448e804917f23874706880e8043018c49c800f001a002c0108d6d12662454351802308a224ac1a287ed0bd240c2011c00f0016003403189391ada245449989430042008c2b3893d1036207c030894f126e40cc47b865b1dd6421c81b45678046003c005800d00c624e449989430042145486f894f01ea43b2011c00f0016003403189391ada245449989430042024400f80230ace253c3ec892700c200745bd877f047e09f41878db70f611f660318939042a316438f907f1001159e3ec800f0016003403189391ada245449989430042145449e806111ee31642b3871f01ea24ec1c7406180c624e400f8023202a0ce4497827d09fe01822b3c9431266003c005800d00c624e475f8d6d122a0084230809104a631642b386f50e3e018c49c82150a2a24f435186e104ca439c3ba830f21d224da2b3c00d0016003c6b6891500c624e40488987128600842308921123a090c80f86dd0ace203a80fc9331286248448e861f0c4217bc84447d9801e002c0068063127235b448a8933128600840488921123a439447b821518b22ccc38f857712760e3c07a87d921de1ffc4a7901f125e13fc66483730c3e198c844c6650be2380a80fc71f00c624e449989430a2a1cfc49e9089203d43be005800f001a24cc4a1806312720084876894f0a2a1cfc49e881f203f24dc8198c0d16ca39a480f50ed9956207449883cb126d1f660318939042a1a8c230800f001a002c5bd86e104ca1f6449e8775061e245c67287dd126e206c873894e9277003411f909f108e24ea80ac6ef202943ae28a801ca1d317843f0509fa13e0942873c0631272248410a90871dd6349c132884f11420c8c17482e7101d43960318939003e003c006800b00460a0c80a823f16f6007284fc309213d403624c84950faa2082571c789101d1f665be851704cd130618787de86e712fc35386c280bf24741a4834715c10086007800d001624b42608021003a403402f88f680c308fc5be405f80c624e4012801f001e0034005894312661dfc5c184ff1be213d448b85b70a750086030805f06e635b421880208f9b0c3c23743738fb20086006800b001e008c0108373122a13046558931004a007c49987cd126e437457189170a76419601b8d810b524192571c063127232ac498809112661304496801f00462b8c27f892716fa08fc14150dd80c624e42db85e1125e132c06347cd995624c4007800d001624cc2f48943004600841b98915098224b4012801f214e196c4a7861b17ce13d448b8803100e1f3429d47d98982003c006800b195624c4030805f004a007c0118d6d128624cc21d85e921ba1dd43c489190e961c5c1eb82a50ffe206449b865b0796186c5f380f509ea245c1c7853b04a21f6414350dd80c624e4007800d00161a8c2608025003e1b7c27a84ff122e14ec2f08c0d126d4226012801f001e178429d87db0b6200da494cb730b9913060108023098224a249fc5f90fda02ac0f7885a898302440318939195624c4496891d127e24f484489270dde24bc26586a30d7e2c74162820f21a2032c06880d321ba15cc2bc84c10a462b84871c83f00794376490891d15d22fcc4208ae1007a436627c851ea1a3248448e86030c0a1fac70a85791b922fca844c0631272248448e821515c6316459984cd098a33141a4834715c220c4280836b07fa0ffc425450180c624e426284cd042a248448e80d121121404160826a998b018c49c8215124224741b38df501a21402571c06312720854490891d09962c747488e330fce1fa435486a70af2180c6e48df515c524fe03187a50de61e94007800b195624c40318061004a007c01186f1127e437c07a838d04fa0c3c19f89431266023c045877f079600dc08387b5126e16dc3158538927f1e94031893900c2007c0118d1b21ba09f2492c44715ad0246007800d00160e444a48d6d122a02441cb892c8123003c006800b0122255c4a483911ada24541ce89250736249c0318939003e008c3518cc50c5224fc49789330672327e27f8c9f04f93316005800f001a02446628956927f018c49c86a3003e008c314892f0de224cc27f8c9f05050246048893ea0d3190c61d40918722008401190d1012224dc83490d8a1c3196c4a150df80c624e41c790dd847e2dec4a150d987220034005800f004600841b989150736249c03189391242247486e90d90fd21fac1a4834706a60d5458d86c30c0215e426286430c8a20c44a7884b20f21cdc00e50dd801e0034005843d1286436e5b2895aa0d3003c006800b20d2245486a894f082e)) (q (ReplayFast.packedGroup 6 0x33243718efb1ffa03d411f8b411325159e051809d0106159c7f0c53f1fc215022b3c6a30d6a251c051809d0126020c02e86ef0f8e264c1d08eb12242448c29c84bb158a1b0c35f84f10e7a18345f980c101d6263c2b38fbea24700dc25b8714a2431a8c10582410d862df425d8c70a23b447c4cf86a30146027440c89bf16f62e0c27a84ff18e2268c25d853f0d8607ac88e4c4da23e267c35180a3013a31344e38819137e2e0c27a84ff18e2268c25d853f0d86083c88e4c4d86a2267c051809f00fe016c02c80830fde10045668c0708761c7c4dd86990cae19c440688110eea313431a8714a23f207440f89c70a2a26fa88ec6b5128e028c04f809310321a644df86f30cae1dfc5bd8b8304a620545798507088a20ca88dc891048d44665be84ff13462dec37789be972b028404f8b94a22f1d4c26f87150b6212e288ac451222605ec568511387560dda888c3390fb9443e2158ad2a21b10741ef510b8e421c12776cac51dd9442600c80f0a20f0a9c38d50ff86f20dd40c190fea20b0dd4881c419083601aa880c37906ea1b4c36a81830b0e43fe16e806aa1fb0a941ef830b0e2d43ee1738f8aa1f31fcc3fb873907f62fca7fecf8d0c3618843c987e70bde17c47fe50f790061ffc2108b6ea1eb2b4c2178802a1e71844367837aa1e31784312869698271cf460950ef87ee101c876c44d11462fca874cdff0cfa19fc2dd816d15ad439e3fb90e58cee11c2870c80f16d641b41748ac6a1bf178440f86a0a1bb263442750db80ae24443a150d98d723cfa7fbcff70c7143464c78013002a004448550bb8b8a19044a150b58386191433f5089830603ba83fc777142d40de18d8ad69ee3128c7b84fe9900e0fa423b400b80163fa258bc00b162d3fae0058fea9c4b002c7124805801620127f8c00b1fe13bd60058ef49997002c6654dbb801636ea725c00b1c95362e0058d8a9b0b002c6c24d978016365a043c00b010d35ae0058d6a92e7002c4b9408580160212019c00b0065338e0058ce28113002c0444035801600d23b5c00b0ed533560058cd49a6b002c69a4cbb801632ea5b7c00b16dd2f460058bd0967b002c59e4bd380162f4a582c00b16092c4e0058b1280d7002c0354aef80162bba569c00b15a52bc60058af09d4b03440e28063004a04747528841008140ce3f687f31a4e129c32386431a1d40c62c384eca03f13b430850158b0215827c0c62901dd3d9631481349ea315fc2af4eb785aa0cfa73ec3a31e55383e0be815c966f002c01a80331726207448d8b37129535b616682a8998b05fc24d4cab8b22383a59bc3ab071e10f486d46fd80161bf2579c665088e20524a1c65b0cf924f620087fa927713342628af292730bc484a4937965224ce28289318a8e12c2493c6a30a020c444908926925b187c2cd861c86232c6c4b38310924f380c563826505822ba2490c2431d1e1b8248ec0f90c3a063c08b47d98c3a42ec08b456784aa098437186e1023a0464174818b0acd1bf640e8dba80431b04109820b00421edc130811d023205bc07b8ada80431bf40b78117023a03dc13088310f6223b401046fd80ae212c47888310b9203dc2c7861e8a03084c188c20b15b502462f48603042a018c262836706d61fa41a490530d8220c4163884a80c7083c1a3836680bf0ec41c740238d1e14e2010c5930b91007e18b896e801f069c083400d8f761a72005c0210122018c49c800f001a002c011892d003e094c1da83ad12162454655893101a2009402f83670016003c0068021003e0eb448a8023125a0ed44858cab1262018c49c809104a60344012805f1b92424c3518921123a083c73e831121a21afa188c0631272248426684cb15d220ec42088fb008204740e2865280bf0344031893912421fac30184cd0996131402f883f17e601040df811c804b0ff410b836a803f24cc007800d001623dc011892d00c624e4012801f062224dc37e85f50bd21404485862f038a24bc48b87d90c362cdc34147d992660c4487089368dfb002c007800d206114060318939001e003400588f7004624b4351802101221402188c0631272003c006800b11ee008c49686a3004202446558931062214061d789151cb208544938b33163a1402188c9330bd2018c49c8673001e003400588f7004624b4351809112162ca437e893b0dc21dd466280f901ee250c3ec820b1636099c132871f021a0c3c18e8311186624f432690dd0fc220644a74cc580c624e40488023125a003c006800b11ee19cc485893b1b6e24cc35186e10dfa17a45948c3f198a35b40df90b512871e544a14db7862e084c1324d6d9266018c49c800f001a002c47b8023125a0244490891d022e046c06780c5062211d413282f504163fb2188c0631272248448e83170622098475b8f50998b19944a1493b8dfa24cc2f480631272003c006800b11ee1a8c5948023125a024412182410fb230fc49d81b90336046c12d84749277090c12087d90bd2018c49c8921123a2b1c7f688a7018a30cc301893b022e133412c81bf0ca63d9458d47d9924224743ec46fd926617a40318939001e003400588f70d462ca4490891d0c3e2df436f80f901ee090c7018ac7098a12c445286bf0ada1bf42a3493b80c624e42f48603098a1a8c490891d0232047407c80f7037e380c133826904260c4485a492f89fe) (q (ReplayFast.packedGroup 6 0x400c4df881f133e272c30080c5019e17fc3fb87f3169e15dc163883b15d221d40a3819d2053251c0498ebf158e407e2228795101d067607c866520da111c0ce5003935617a44c78021138e024c30085ff17da1fdc3f980cf097615dc4cb82c70e3e1ccc02b89b711aa1b5c10382311326272c80f84ff0076187c290810f2005407e26884a90946322278dc4bb17813b262ae91409c7f1c7c01087f5138d31e61f887f4980703c41bd4abd880611ba140c5910b3e1eba02ec779190500864d5809f01460a044e18819228e195c34c89bf010201fc02d808300ba32cc60189b718f200844d386270c72189431b855d09da407c308871f0ffa1c446e78abd221a0e045fecca506e90086140809f0146270c40c91470cae1a6403f80810106272c6598c03136e26fc3318665103a267c3398947012617a401088070efe0fa4641899b083a3b841cb8bfd021218ac76489a3088a132c76a8ac710ae180c43580cb01fa425a5fec281103a267c4e18083010201fc40c9147139632cc6018021100e027c05186570d3226dc4df877f1906266c20e8ee1072e0fa42fa89470126263c3188d3701a22e6c2898bfd06d5008614089c3103201fc04080831966300c4db86a300420a044e1881d133e027c0518819228e195c34c807f0102020c6598c03136e1c7c3fe8e3f0c56263c1d18513128e024c35f86c1040e0dd478d4bfd97fa24ea5aed02918a1008614089c3103201fc04080831966300c4db871f16360a044e1881d133e027c0518819228e195c34c8673137e01fc04080831966300c4db871f0ffa38fc315898f0746144c2f489470126081c5ae86030c02133426286bb0042264c1d68f1b9dc230641a4893b06ae2ff68a28bfc96bb03040688b5c9c7f32dc4d14b5d86f6265a591c55d0c6d0a06051809f117e1a7432b87ff1386272c14083911646263c31586271356268c4d3871f013e027461f80f5026603048038e3f136d0a065ae828113552d764e587ff0146027c34e86571c7d0a06051809f0d3a200c4e586570502265c213841d133e38444cd4281936e028c04f869d10060fa44e587ff0e3e195c45f867322a6269c3138625131e268c7a98d371cba1c7c3f7894701260a0410782170df21d2c4168831137e238c5ae85491e360d943f5880d123a1e1c5634f1b91f2269c04980c1019a1844425865109763c6a8a9c5e90146027c34e8657117e187440183e90ffe1c7c65b91458bd2251c04989a30c56263c07b80d117da180c1b58063098a24ec10a882d02de2104020811ca2431aa410c501f813e028c34c805d0c4a448480f4c03813e028c8a386570d3220744cf89cb137e45144d386270c7204fc60187511e960fa48a9877510161c5c14483db07a2266a8a9c9cb0102020c641899b07b6452e3d08716980718dc31c808100b6020c02e89bb195e15843bc86110036203c8908abd055610f46015145a28e195c40e899f139626fc8a589bb0ef2451438f87fd22a326ec4078c83087a266c1ef914f851245363558706a28b26ec3bc809f01461a64040807f0106201c1f48c83133610747708397228a263c31589ab1ab2268a8a5c99f1396452c6d8899aa2973d2c1f487510df21ad404f80a30cae1a643f78673128e024c040807f010610747708397228a263c31589ab13461994331914b1d921114563885310ae22ac43b8b31229a11dc18e84ff0dbe1b943578246a29b11a40e487b100a2014c3a34ec9928e024c237847120ae0c54764514b8cc619944a3809310161e1c23890571d91452643b81c8a28f322c4e5514581a22e6c3b3836aa287107460f5141854e23925f0c56713552e6e1ce8be101a22e6a89fc81b172544f6160846ea2770eb413e51398e3e1ea440383e908dd44de0ad83e4a26b1ca4360513390c60352898c0931096251c8988241106134be2048d2f06d544c64a3809310962fcc4188893068e0a540fe512f8c2202ec31c512d8c861fca895cfb30b9544a647585caa24b0fa41b5511f82b618f288ec65717cd3d261a38f4898e312ec36845678146027488e856718e6268c63889a70bd2186c27a853f0dd2322e62e89be98e7251c05180a1012613fc5f386211f1a1f9c2f885ef0eea1dfc3c4879310221b8c4df89bb032e1d247018c730fbd31c664586e909ce26fc638877f1f19447632d89b3013e195c051869898ab1e545cec6e505e2203a2b3c9b70ace26cc32d89b70ace26cc041807f0cde1a8c04f809d010244944c7911f173a183406080eb1dc2315407a813b0722018c8948c7109761b0c10a83b51325315635180a3014218844068c710eea1dfc25d8c55137d2e7635185cf0d86447410389b30d46028404e820f042a264c89484ff1346322c37789bf104e2dec1de8b9ca253251c049861b0c421b8c7c685f10bde0bcc3c98b651062449e0cb88568acf159c45f5125936e01fc04189b30cde447c30685cf02121a8c4a38093010201fc04186bf0d861c7c1628cb32242271c6068515192e1cf475f8b650f2a015c57488f1158e065c8368cc92247172c341512180b601744038639157a10746e7511f810201fc04189a70bd2186c63884350c6e32ca88ec997189b03ac3064567a23a271c75f911f104631344cb899f0d46251c051809f01261a6432b8811101a10f422384450eea1e244268853137621b42b389a309fe) (ReplayFast.packedGroup 6 0x172c474918110a542f601089b31356196c4e191710f261e543bf89bf08c21dd43c489bb028e159c8bf8db70d0642f48c0c44716c942f64a3809310ae20f443588f1217a3bea6dbc0211366251c04981c3038a06f442b885310d62fcc77d86dd09fe268c3778993074236da8bfc0211366251c0498f57038a06f44c7885710d63bec27f89a30c52269c2f48daea2fb0b041638476a2f715e42b98684a2f30afc1905177875e0dd2768c65f1da145c601089b322df30344d551698d461b828b3c65b1355425e39486a5180e3b2636083e9040e0dd271fc73717e5265e3a58806917f0a1c14281ff0475051e01080a301421f8c3ef874b104901663a587fe8043270c0a389a70042268c3128e3e8043272c4e18059132e00844e388bf13360fc40a389a70ce6024c2218ec9135542060b784709d93159c31384710fea263c0df8b4f08de15e41608f10917f22fc4e54997828e269c04f809d07220e8c1cb898f132e322e3138c5e917f270c4d588bf0042016423088230f4a271c6458147134e19cc4a38093010201fc04185670c4e1a244c783a3101a203c5798663087a111484b88531966229c44e863715f6420476487f70af2193c0288fbf02e605bc8a8cbcb06413b2604983e9080a100c1ef8ae90e5e3b244dd5081917e1a2457d86370042271c407843d0fea0fa48a88ec907bd38fe4d585671395322e4e58c8b0f1226ea645c9ab19161dd445f89c31396159c344808100fe020c659863715f6157447284ff0042271c02c81470ce6024c15387170e3e38fc3a487f3080a100c4db90811e21322e02c8461117e0084411405980b226aa3b9c4e10ee5016645f899f103e26fc4e58b3900fe020404188bf133e272c6458cb30cca198c4e185670d12207c4058059133618dc31c815b133622fc4cf89cb0042271c40f89bf0102020c7a790fb0f621c7c39189bb0aba2394153914a9e9f251c0498bb880b300844e389cb137e251c049808100fe016c02c80830782112477f885321f23d3c0ba87f50e3e1c8c4dd863902ba005c8b2c2a92295322e4cf88bf1396207c6455159802e057245fc021138e028c050809f0d3a195c4e59159137e22fc4cf880d10221dd421e87e10936456e38f8cee917f45644df8021138e028c04f869d1396051c4d388bf135618944d186570ce60284049880d0eea1f8438f87f30fea10142018f110ae215d406351598146027c34e89cb2283195c62e4147828e17a44d54147a282272c0a3915b135600844e39159133e18ac4d18b5f22ca17d404991670c9a45a44df83b322de2fcc433917113362e5463b8109013e027402c80f501fa04cc05280f2a283272c4d5914122eb20448b9c1970c3945c60498ae9128e372c5a488110cca2b1a8b7d0831dfe265c4cd8b9588a22e528b4d159133e051c8ad862b134626ac2fa80a3223b207c88e8cf6a2cf272c4d59159133e00844e391670cc619948b489bf103e028c050809f0fe61fdc38f83e90fc2126c8b6c77522d710f440751699396051c4d5916522b2267c01089c7128e028404987f30fee0b1c1f4905317e6214c5a4899b08a231d28b3c021138e26ac4e59165128e024c8b389bf20961fcc3fb880d1022187416390530f0e065c56b5167939645644cf8021138e207c050809f0fee2fa440851658042271c32587f30042271c3258577187626aa8acc021138e051c8ad862b1356268c2f4916322ba45628b1c40522c319343fb5159935617a44e5915922c2251c0498b5f203e214a8b0c14722b618ac4d189ab1396270c8ac8021138e04243398093107e21dc4748bf30392100c8af83a1007a13fc3fa85210e7624a28afc4030fea0b0423b515d8c96131c2ff515b93962f865f089c2a2b3272c22391411021455604f809d00b2451609e813b017203ca8a0c9cb0cca26aa81bc315206d319e39d831b0f612fc636886d704f21bda0a3c9cb028e22fc4d585e9131e00844e385f5128e028c050809f01262fc44df869d0cae2044406877505ea1f843f1871f0c62319c37786e9132626dc3f68b5f0d823ac462c87f322a618741058fab00fa03dc4284bf1828e028c04f8bf118b9051e4e1898f028e0e8c8a2899ea05343842385003907a241c3344147935617a48a081469d87100c76141479356263c8a2899f0bd2272c8a990290bea26ac4e585670c62144c4c785e90042271c8a991451046267c80181470c9619344a380a30142024c4668ae908061fd471f82c10e7e11bc4db84450dd2215c3ef877522a9455e068836aa2ab1fa42f489470dbe1b8428281f509a220c40558602a28b00844e381470c9619344d585e9131e17d433989470126207c4df89cb0ace2d7c3188513228a1e1c8a98ac710a62ba4474873b21161fd415f87b6a2a703e4332861ca28b00844e38673101a19948a291478e761fd415f87b0a28b251c049805715d223c4563908b21f61ed2801c9ab0bd2400c8a0cb5f13953b062cf8ec0a00726ac4c78021138e424c4cb84610bd21fb40a3864b0c9a024c4e588232006100c5749097102219948145097928e024c2228447158d400e2fa89ab0ace18c46338021138e263c0a3864b0c9a17a44a380a30142024c3fa8e3f0fbe1dd44078af3088a215c5638ae90e7e26dc7e986d1132612ec7a686ad0c060314418419d84560dea0a3c9ab0bd2263c01089c70126)))) (q (q (ReplayFast.packedGroup 6 0x26fc4e5877f22dd266e01089b30c86020c040807f05de3b84634899b188e2e524ddce3d1376271c400c80113553d1663989a300522e244db49bb9c7a094c4cf8e97137e26ec4cd82ef0042098a74bc0a30142466c40d87e493770f043d289cb1c7a094c1778029136e020404187a11d2e26ec8cb8f449d2f1dfc01089b3186e203c423904f0cc2090c7a74e3d810602041298c73134600a44db86e91396159e3d089ab005226dc63989a3004226cc37489bf05de467c2b389bb0a62465c5a64c8f89ce1842638c9ab004226cc472d19b232e26fc4dd919f13950bbe1778029136e31cc4d186e9137e272c3bf917085df270c177899f18e6268c01489b7004226ac4e58567191e139c26d89a718e218bc2f488e5077208ac8da4c8f804226cc4d5865b005226dc368919b232e38f2638c9c3134e26ac177899f004226cc04f809d0ace18bc1dc80dd232204ca409c0c106ed20068ca871f18e6268c01489b70da231c427389a685df3a5c23080211366028c05082ef138e465438f89cb104a26ac60687750efe1f844df42ef805226dc63989a305de1bb43748993137e0c7464789bf08c200844d989cb100226ac32d877f083a204c4cd4c8f8e3e465c64787b085df26ac4e189a7004226cc63989a30146027c04e85e91396159c32d83cb0c5e186c07a83af09ea14ec1778132a36b00a44db86d505de0de2638c029136e00844d991950c861c7c6388c3aa367005c1158cbaa36322ac56351af986a0d8a8d6c8270ffd2006010882710012bae0de8aeaa3570d8c1b591a98692035a8d3c0c306cd46966578636a34700ec1cf826aa34325ac1ef519f8cb630da8cbc029136e1c7c3a8919698e700844d989ab005226dc4e5865b18e5467600b80eea33700a44db871f0eb6465a8ccc7e70c01465e8ca89c6a2ab00640ae4943897617d401489b7004226cc4a3805b128642ec32d85c7186e3dc44dd84d10ea2232c36b915515c207a411a5155805226dc01086d10dae1bb413c862d22a9465674b89a7004244b44d9519395d232aa8c8c0f50795369e3088da70c19463e125827ca31b147433a8be6a31703ac8c4c3bb06f146161f49167875a0dd2898c3b706e93a5e01089b3005226dc4d589cb0cb631cc60689a30efe1e2427389bf1d2e26ea014c0291395449e1008236a0f741ec2074b7796ee14e288cc6290c1943b626582071ecf1814060837c993f03ac3084bf7854e1c5a454c47108ee0b9c190447f899e232c0ddc88b048d051e20187f481271aa40f586c080f32fdc12340298106020403f847f1dc2008403c80291336264c0a3899f18b21c7c04989c7082e201a049cc9f0106020403f847f1dc201e44c98c59042a2ccc2bb86a31152263c01089b3128e024c6938eeb0a2a3b543f68bf300ae0d2457088f109460dcc36f87931c1a172c0dd86610d05327e041808100fe11fc77080791326316410a89c3166615dc454898f073a1a8c490802100521fac253836306ce0fa416380cd018644c460f8729138d01e6041808100fe11fc77080211366051c4cf8947012601e482f8c9f21da271c7b38f2310a543b61d880a1013e43b4408880d087a1dfc24e881b137d43b601091671365327e01089b318c3197c5c840798106020403f847f1dc200844d981470126266c63089c71a4e3bac64f807900f62dac734864721d9371e463844c993f270c041808100fe11fc7708021136622a44c7839d18c2271c7758d2704a6051c4cf89470126371c64f873d00ae213c57488f111222e541f490d91e462b1c0dd86610d0620442e58f210a36146436186e3041e091a791c795101e0bc48b44dc7938e051c4cf8733193f1fd41f48b9498c3051c4cf841717292fbe2df87850f5d2e56050809f07622fba454c8a91356269c041808100fe11fc77080211366051c32d85e9187e2d944068b5f172a065c17a83451e9d2f86404871f1cb12e562f48da89153020c040807f08fe3b844e1802113661ad4050809d00b62f8431489ab1346196c5ca83910736264c63088a903d21aa411d8c9e98c317c45f348a99386020c040807f08fe3b845ca839b072200844d98be11356196c31489a31cba04240a3899f128e2b84416883f007a3c8c63089c716ca251c050809f012610f479c88a909293186041808100fe11fc77080211366024c7758f30972b00844d98083010201fc23f8ee117c226ac32d8629134639746e385f502122e546304dc7804226cc32d894701261fac1a4834716ca20345af861d10620bd48934c61804226cc32d8083010201fc23f8ee1028e267c35a80a1013e371c88c8993005208544cd836308a231826e3c083010201fc770894700b6081c11d836306ce07a40b88dc6a233028404e828704fa08fc88c4b95828e0ecc4cf447f828e267c23f89c7004226cc4a38093230a191c32483ab172a266c4d58ebf16ca372c76dc3f91db546160a3899f08fe271c3fb83e90756051c4cf80a1013e461424a518782ba18e28c2c021136610f45b289aa88ff027c0a3899f084e028423f83ab092911fe0a3899f084e461438f8b9308fe2ff28c2c147133e460e2138806a303081c360517f87560df285ec6a30d7d36de00c80ee9a3b34742ff4147804226cc4e1846122e21dd43c489bb0efe26fc0a387950f26251c04989ab0cb6159c8bf8db70d0642f408486330a26) (ReplayFast.packedGroup 6 0xecc1c7524f87ee3462926c04704f9492e45088a8a49307142008acf1151491e126838ea48b18440908608a4871a243045241865a09f291fc103071d48f62ae8714a47710042385239838a2a7291bc45107c148d659e8808a3eb1ffc8fa8fc6a467004400a891a9d6706fc759523186660ab2917c7e30fb60b5c19d522d910e212a915c55d237548a600a80110026256a860c51f2182148a913c28505060b4c19f522580d613a43045223997603c40328236a4430e9401d8118a43f0e9401d8266a43b0b4c19e521b84560de290ccd610275485e6b0813902661a54316521588a229328d7c66d235d484e3cd832f0fbd484617d833ca11b1e448464da5a0b23692907c5e90c3d483607383768ed310745cc837701ce2dba232c65b0c861fdc2328b648683023c046806b02be156c90583410ed20b7a905c7d50f8e0b7a904c425084601aa903c6390c6e054c84ec55500d539be200909d08e22b345f182c121c205bc7375205883e34c2901c3ad21fd48064f083a314893c763508f1d0d2d47fe1ea83d106960d341fd83f915b547f611286d4a3f71dfc53e51f984460dd28fbc8030ffe47d63b08feaa3e71fa41e651f18546004a8f7c6ab1b7947b612586f6a3d71f4c34d51e9882a104c03551e790fa07228f2c80723c710848f0c41f00d5477e40187ff084220126c4c8051b11477640c90f6a3b727d48ecc3a1147944f6163913ca15b0b0c85651d785360f7a8eac7990f360042887c7150e360c143cc8f0c8043008488750ff804243fa882c021220943de01090f6a203008488046fd80421bf2005c02100152c5e0108b169fd700847f54805804220127f8c0211fe12cae0108b2a9deb008477a4ccb8042332a6ddc0211b75362e0108d8a9b0b00846c24d978042365a4b9c02112e5004e0108012802300840084015804200523b5c0210ed533560108cd49a6b008469a4cad804232b25b7c02116dd2f460108bd0967b008459e4bd380422f4a58cc02116312c160108b0496270084589404580420112023c021008d01ae010806a95df00845774ad380422b4a578c02115e1474e163840aa3a315dc42551cf842e2c6c1638362a26b1a9489a51cd85b208ea8e5c3951a6d3c2601080151e11472601082311fa61b542c390fea207008488151c790c221e2476c65b0bd2190c6068d270cfe2f94734881120da0bd44c740c991d223ac476885315d209140648830a38b190c65051c380422b4c38b51c1804201ac8dfc5510c6d1ee60108421083e0f6403585550c7500363dc800c9e1b008400a8f0c9a7306c469c45bb89fa16ec29051bd8c1a184431284eca3771c6c38a830505513d6618d8f58a37300840098011002a23ca8dbc303055143d601090f50ffd158e04782a50ac546d600d8559055546be010855500d6466e0a68638a32f00640834d6d834e35b28cac17f03c146463918a16a2e306c4849516f82e22ba288bc15307c9442e14f8716a1df1e2450b49bb8dde26ea849c1a90c7138960d88e24a0ff1e0c4cf504988060c6c237503f8b86132428e469f83be1a7a7f9cfd511262fca7f6c0e3017d3dd637787e49eab08fc8b44f4f8d4a1fb27a2c0210fb6177c59e88089e5f16847974f1583ae3b8274bc51514313a2e010868f03ba34d43f04e858b5e0202728c1ff209208f2725c2d907bd07e60fc82929c7b2fcc44982908c47199440881970c4538963358ee09c0728b410a89ec9beb28c43998a2c9adb02f40ae4cab804200447124c73a0fe2862607cf0315092b762f5820f15b92e5632e899a96f310d431b49cb830610ea4e3c02100260054008894e938714f429f858309e126fe02182869377010c14249b7861201fe010807e934710044d1404986a201224d9c2531ca100061a8800093571cb47f9479f804205ec035479d8f3a023c3cf49a3881243ba024c2530091267e0178fec83ef0d440fb499b805a380a2a5c54b222d264e1d19092931f025c7aa49478d4a442a4a1c3931be91c762d9871c91cb1aac6074801813632aa2d1c02f1d09159e1d8903e85df129478a41fb857607ea051c3011d1502861008d6c813f14f42d18540813b00840098011002a254a007c0bd001d020e06f80be810300845bc407f8026392a02dca7115760f2c54040218042272a014c2350dad008601489b718e6268c01089c30dd21bb404180810acd00864cd8083010201fc1778ee100420e5c4e14021804226cc4cf80211366266c041808100fe0bbc77088e51002271c639809f013a016c5ca89bb0fd60d141a480a1137e38f41b580c101a2263c4d580a302660ed44c98235063a09ac132847708de00fc86281bd128e20fc2ff88a31286113a051c021136603d41e589ca814300844d980a30142466c3ef877522de272a4ddcb951002271c01489b71d2e26fc8cd89bb0da13a5e041808100fe0bbc77088e506c638f63d28801138e266c1f4802108c231c64138802972b00a44db8c710da523964d58029136e081c01089b311ca1b4a4a3c1e90bf2020c040807f05de3b84065899b004226cc4a381bd0cee186c7ba88690a0a20b24ddc083010201fc1778ee1005226dc10386cf235d266e4cd89c2934f105c401499b98e6268c01489b7004226cc4dd89930dda266c4cfc9a71e8a23944d5499b805226dc63989a31376264c376899f004226cc4cd89c71d2e)) (q (ReplayFast.packedGroup 6 0x195c17e830b011e4c5421e84bb26464c9e4089325954e2abc6008ab4a6471f8440c866ea64310d498e8636a63f02ec1c4531d897610f498dc6571eb92ffe5528aad17fe2aca98ccd5f0fe94c5e28a8ab0a62b14bc2c184f2a627160c3f0531180ce01a421b43078a4e12cc27742ad860e0ab48b892fea61f290c2008a14a61b089c16f4307855a45c4009830301020c1c3668204a6130c7452153059abe4c245524307a602022c183801b002e49ac0ae838900ce0d0697184ec860f0ab400d8341260a1b34183801302b206c431d8caf0aaa0a9c27587170dd21e82183c30726170a84102530586820ab421a930503624bfa984caad0e422aca983c80707b218f2982c63b02b24bfe22d801286830ab497f86cd068232bc980801303624c048498012a6072044407877f25854c0618583030e2d0d061a0930303624c02981c63b029a4c0600980810606081297fc01b09e210d40338340a5c3207c3f052cfa59e2ae21a0c34125bf06c40d4863a8683005c96f42ad86824b841568531011a005c7fb83890c194b560008a3513da28b496a8a2ea5f74bb4076822700d50e260bd815c855b02341a0808f002e4bec36683890b5616cc38a82ac8713354c046808f002e0ab67fb815d00ca0ab41c452fd84c628d2918c6f723da0ec4102923104f94bee04683410036005c276806702ba3fda56cca8315b22982971c5310c192e861a28ba0a5c30d04047808d003610f425d92e30d9a4b842a6855b0b4216ac27585310dda1ba422f92ed25de4be66b18697090a1a6297bc37506f60ebc8ca52f58e461ec2979c139027605fc07952f194da17a453e52e78d5629aa970c34125c60234047845f0d9a10f425d92e10c6e19ac2d9871525ce1bb427292ed1ac64bbe59e88069ac7358c13192e8a5db4824975c3ab06e94ba651385e914494b9e00d84eb23da081403482aca5c302341a092e30036005c37492e109d54b9655d884715594a969528a68a5c70d040468435002e006c27892e180ce4b7e0ae863ca5bb201c23e87fea5b710d431e43419fee0f741a086cd07114b6636192d7953e29e452b929789fe239290ac6c31aea285c10a89fc86833fdc1ec8807087a12ec1a086570b56441c7aec81125290dfe1dc8fee86834a5c1bf8ff707b2201c0a983dd0036005c21e84bb0c6e15342ad85ad0b4213b403585310dde3d7434b881f0682081c11392b7242a4b2296ac7291cb13d7603584bb100e10f43068451104a1f8418782d3252a3d74968d2cf1b424b445718aaca5a3203c1eb8d75137225e45228e6f142d3d76075910507223d72967cae315553d765718a45152a3d744f052959aee2aea90ad2b7101e1b0c1eb4f2b8f122aaa1ebc789153d0dfe94b801b002e10f496886e90d9a1bac275806700d2160c90a86570cd616cc94a8b9917a6201c3ff80f307d20f5c102838706fe485c4088ab9149a2a744f48da11e554a5604792cea51f2aec53992bb1539485694b92d100361ba4275857f220e160c03386eb0d9a005c21e92950c764a3c1ee83d90eea1efc10292c708a2485434e81b5101e4b0655c8abb149a287c6d0923aa42b08fc9608abb242a29ca968d297003613c421a84ef00d2160c37792d098af315c50f52c9a5922aea968c63d0c6e0f6433585b325a14b4e3618aa698af281462b8aa6a5a3023c40392cf88a24b3619d92cb904a1f82476c46511d94b265028aa71afe396450f52c786ea0dec1d780f0a57b297c95e8ab2a58b2aec540865b15354aa69548a78a5872ad453e865b152d4b0642386e514b24afe27f8a7aa57b2a046ac8aaca57313fc52d52b78d461aac54f52afa57e2a0a94bd2af0d9a4a5c2d592b70c794a5e95786cd2571358e6b18ab315762a04556919f1535358e94b92bd257e203c5b28d62a57f2a748348a72a57b29b454b92bb8c8617fa95cc639256f0f741c4c38904094abe7fb83dd07b24abc2a6815300d61bcc11082df04e6081295aca7f0cb62a62959caa913fe2a8472d8a18a55f3fdc1ec88070976441c31b92af253d4ac662e8d76a55f195c21e88111aed4ab640387ff082e209a955caad18fe2a92954c65b15254a9e1258204a54b190c54952a386ea0dec1dd80f0a5431a94361529f95662ab46008aa4a53b29a45358c0114d94a6e49a89f2a53329e453e8c0114f54a5e53b8a6314fa4a4453d5295a52a15348f252958c760f644035293941e286450b8d5914154a463218bdea51f006c275857f0b0614342da528d959a1fcc51d928b8c862902944c42100d514b6296858309d54a1e0a9818307c94a1687886250bc2207c30691950d314a0e38f87f2a1d743ac482528180d649fe2aa8972a4fb1c5c3a68d35222f440c88b527b80ce01a421c469f903e1a7a90aca1f153a092c1318a371d520fa420092151a0549e61db837ca4ef090c93ac78d0dc13f3e1208fcea467004c9194fad903e3eb2939c7330d8149c6196926f88ae1272936c4cb182a2b7658e8e750c0a2b742ff526b9fee32bc31e4d959b2a1842934c8030ffe1d44402817d0306499e7fb863d195e1842932c7e10fb60be416586eb0675498e61d8a74a4c3135c29d857d09714836035920924192f1e2f08bc6a4bf1bac8e44f1b8f5e3c6c28e525d845a0df292dc8410079496644e831ea4af231c2275255874237e2929c1ab07ce34e416782aaa4a3) (q (ReplayFast.packedGroup 6 0x32e29d7c77f275d4ec652d8a7d17622aa29d7c78915514eb633585b4a137116c84d53aba53a30ec94c53a994e64e9e61d8a8298db2a9c55a8c6d15754e9637586ef09d94e8e53d865b15294e865578ab517be2aea72fce5f14f14e7e3618904a73b1c6c38b855b0eea203c919539b8e2e1c6c2ad87a0a7334e5455b539787ba18fa9cacaab14022ac4524872327271ddc61e53918b6619ba9c7d35315054e365158a37271730345135389946631a450d4e079c0e29c29c3ca6b15c629ca9c2c263144a4ba42ff5383840a021a9c0ca2514e607dc506537f835a06a405f8084a6f70fdc1f88a08a6e328b45a78a42a69b48241bb52dfa412444a1a0d30506812b1661d8a68890b4c143f9447d94e230ec54043418fe62ffa156c43d055a0d0423e84850d9a4c0456284e122e24b7c9ba9372a5bf4c0457d92070c72022414f83d90e2e0b7c3e187a0a12715fc38d4ac586821214980847d055a10f456281b126ea424c26d9372a1272b140d8834126020ab421e93670e2a16cc00a9344958b0d04242847d055a10f45918afb0c6e246c9b386e926e11c76881837a890b12148b8847d0e3a4dec9ba8341055a10f456284d926e52b1678b863d07ba1c6a38ec47d06820ab45918afb240e0a7c38b916d1235121623e8341055a10f421a92df223e18dc24287150b6600549b9448586162b14043447d88fa121427082ad22e20d0498086cd09d2424c38e843d268b00449b9419183222b5a849d301087a18e431b8d53027e05742ad88f302fa201c4a7845f162e2e84770448586824c0415684850e3a06c400880150cae10f49a24485868211f498082ad087a12ec59192dd0a6214bc37684e50dd2424c6a988f7129200742428f4b25de0fa492a89529aa7354c0084485887a255c4a7808911e623dc4a4895b0bd217fc3218ef30d321a5c0da848512a60fc41d08470a5bb4d9c96e84ea9ddb2c8c4ab8089245217a425d86370c724d9c0ae85310a5e05e434c934c88fb4dec156834108fa45c49be937f00223fdc2d9931f25c63bb29bfc657055a0d0423e9171087a4dfc26c9344a6ff3c5c31e815d00ca46ea776ceed0e294df631b86391e2e4c7c971537ba6020d029bcce1114914dde51b8c7d143d4c5e5518ab9262e2ada23ec43525be11f45eb871d0c6d2f5e21a8bd70c794b7603491ba88fb0c2c38a434188fa0d0440383d924d50d06156834108fa10f496e84e124d6358c0ad9373968e246a96ec2ad06824b7423e53459022246a96ecd63268a10f422d92dd0dd2136c9b99375802216ac88f537392364dc659c801ca5bb195c25d92dd002a19ac408936fa55e2aea96ed367223e46964ab895b1896245a6b1cafb08f218da23ed1a525ba0d046b191a508fa4dba927ca3315562adc558924f14354dbe36684e9162e139c21e936d26ca4d74571877f15514db65578a61156a3564541447d86821bac6b184e9234a4d14366843d08ae11f432b8b17102228dc919866b04c52c5e1d58b1706e911f615691a508ae0ac41a08d6309d21b3431b926b195e16b42d0847902a201ac3a0833708fa0b7a9b5caab14ba4da694b8a7ea69729845028a83269627a29acd35915c64d8652c89fd14f64d2c4f05359946e2abc55d8a61143e2a0c1a283f70fea1aac27f86df0dfe0f329a8d2f10bd24d4297cc7f70c8629ac68c8a6ca52328dc9ac8aba9c4b2aec5578a73156a4a4454e4d63a34a4d141a086cd087a12ec22b83811c4a4be437684e50dd24bb46b152f9a6ce18f409f931f06f2195c4088a3715762e8450f4e25a68a1b3431b936126ce1ba497c4d63887a358c3358e25246607dc8dc52f9887a12ec65785a126ce14c437692f8a6cf15fc25a84eaa6cb2aec59c8ab2a6c71dfc5185361a5da0eac2bf8379263e18ea9afca33157207dc50d535d901e4d6e51b9359955e2ad49278a1ea6af48241bd534da5763bca8d2d34506821b3421e845f011e32bc8d2865726ae1ffc31e931f0cde0e0434483790c1a4d329abd34508be023c65782ad05fa0c0c1a086cd26ae1384274808726b60e0431e837902a24d629adc0e501c64d6621982df00d54d5e8d28657268a117c0478caf06821b3421e83810c7a4c7c1bc934ca6ab28d455d81f714394d4e51381f7141d4d463918a7aa69f29846258a82a69b20449a0534b89fe390a8d2d345234a117a9a4caaf0e462ad29a3ca3d147235645235345811a32bc96f5343868a0fac1e7534194e628dc5578a83143e0d143558c18a67f098c51b533d95c6291298ec65726790d061a082ad24d6056c23c863707b2201c98e533b904a1f843784479995e12d4044434188f245c41a0880724d61ffc98f847d0c1a14c478b86370d124cec22f533d89763d72701ce03140d4cde99b863aa6372a9c5418c8114c10d0623c843d09764c6c1a0533b811e19ba99cd26b266f4c7c30653358d0e1a243f05333a63e49aa8d2c08f23494cc605e8106a65f098c5178a2d146a27b45038e5b8e52396a996c78915594c9e98392caa6430eec1bb53078a5e160c2f14341a4d606a498f86370afe12d41a0447988f210d49839320a6472a9c55786a518ad4b6e008801c88f310d496f931509764c8c990845f25b62f5c31b86570b6611e421e932688f3206c995847910112f5e00a801117ae13c2995c81b0fc14ca67078806a647022c21a93210c6e) (ReplayFast.packedGroup 6 0x4aec4ab542f96a62ab2a16c837152933160c18cc4a85701940a89429810e0aa2a0fc0d10c054fa66e089b0a7cb29dc3218a62a6fb125c24d83bd16114c2691682189faf180c0b985fe97af4c244fd4b7996f22f5c9be808d00ea32bc2aa8f17100e2cf4298852f0ffe209c3368fd70c714df65bc8bd7283e4fa49f288070ffe4df41f486890cae19ac30680c127d6060c2aa8f1700d63fac29982d505b20b3c37991c30eea26dc13e8391101a4dda9f2d41f09e210d403380690c7a4f940ae53e9a83e2de45eb86f127d2138ca13c7ff25de209aa12c0b90065508e1d69246a7bf4f7c34487fea83f4f3c32b8bd709765016992929da75e20326fac15d23e216cc31d4b7996f237d433693cd0c7214c42978fd69beb2f5c94e8b791bea195c33586f10a6243ac25d93bb086a43ac30693e70eea507a9f3d3bb0aaa4ff438b829927e14eee38a83050e3537d631b937d08692de694e8bd7055a12ec9dd86f10a622de49f39423011a022c0d781a50f4250146b59425282a208432b8717059e0b2c24d860d01ca37d2a12c08b05521c5aa02c4e30cae12ec72b871700d6028ca0a860d01da017c6facc6d102250147088a071bea2b32a11cbd7253a2de46b8866f2843156c38a541f901a31b2875c01121d531b655386a318d943ae4e3801321d648caa0ec2992836021a8b2c01322c94f9e278843500ce01a49f3541b84920812a0cc24d0619505e00889c70026241464d801ca7c32a045388a1d16a2279a5bccbd7253a1bc45bc84e30a624f82a0acab315022a6c55d94138efe3032a08c22104093d967b28139077a0792a07c08b0f424fba9f0c6370ab618349be93e1281b022c3d0532782ae02125ffd30517fd4a765eb82ad27764a7499385310de1502e1168374a80f208c34e819f03c150169dc8a4b27ef145452352b186ee09e41bd529d897613c42779315086a019c29886370c7a01d46b683410cd64ef42b3824d10463c741da838e8683195c94e929f256e0d0432192b1152d2ffe1a08bff0d7e4a929ddcbd70de54c9e9ef93ba9acf16b4657448786f20dec9888489090e1a825ebc2ad17ae359c9d286ef00ce15fc9e6863d27d6201c5e98d79017a4c6c6604d679ace1bd42988bd700b22f4c40387bf27ee138c3068feb030610c416791c297af4c9c6b384bb17ae01d42aa84351e2e4e9429894050f861c4ca0493f5280e1832a04c1d721bd501e07680e5241201ac9868084a80b359c5eb80751e2e14c42aa93a5086a12ec9f786390c1a19b49fa80ed01ca4f8a5ebcd6717ae4e94377806700d215fc9f393cca80728dc55d8a1f27ff0fdc1e94bd79ace4ffc3ba879b0f3248cc5eb8b7126f950061c8838ea7ff359c37a852f0a624c9c9fb84e30e2e18349f5855b27fa4fc414c82cb059a46e497092ed04c54ff68f88716a7ef10d438a538d835e02fa993cd67271a4e94377806700d215fc27793cd0c7a4fac03a8d79002e475438c82a90c1a023c1979335264d4f6603a855501164fbc31c81af0cda02fc9ec92cca7df05340ab93e3a7b201aa9c6cd670dea14c49f484e30c1a4fac9f193ef0eea1c4c3df938d0cae19b49fe80e527ee35aa9fec263101a28da9fbc0ed27ee01aa9c6c4e30c724f443cf80bb010a4fdc131938ca7ef089c102823f27f64fdc8b48a2ca7f729349fcca3d181a29029fbcc831eaa2a9a9f7c4bb27c2195c33693ef27eb098c5168e0316654f8e6b386f50a624fa430693eb0ab6138c9be865727c61e6c9f9d2332372384404e53e38e2e4fbc8f893f105324f8c4e353f180d60aa40718086a7df03b4072806b1cae246c9f6c9531c2223ca9f5c63727ba18f29f4c4f1086a019c034863727cf18f46bc93e5802e46ea9f1c0111e1a46e47848ee1120a4dec71c53e18c724df43cf80bb27b3395c04253d395c23cc289fca7b152a4f0c5b24d679ace30b46b393cf27a61bbc9ec913ea6f34de451953dfa4d618349eec1ab263d4f6632b93d7902220345e993daa27f2a9c5028a9d146e26244e492b70cae12ec131913f100e29347f5842f0aca15fc271863d14e64b4c6bc90b5014a140454185ef0a0a186a9e9cd67279e0ab478b84ed0c7a019c4038bd31af235b466080bb26371bd41d6859525ab09c41c74d67a79e359c96a85310a5e19b499c84bb0cda19ac94a8caf09e218f40338657277a4c6c997c81f06623f4298dcf5d19fe4f0a96ad3cf1ace0ab4276806700d219ac657866d0cae1bd431e8d79277a005c197824d055e0c343ba880d2635359e9e782ad27a614c429786ef0cae12ec9eb93d925aa359c626932ea5ab4adc96a93dc9acf4cbc4c18d6b1ace0e3c0ff837901da35e493553dd9eba203487783ab27b71e249e153d989764a529ebc4f1086a18f403380691af235b40d580170cde023c2d98251259a0e3c1d5932ea7a7195c25d84ed252a15949e953d58c0617a453c8a811aea29ea9e9d2b7135e204440683d70d861afc162932d1aea25e45178a7b152a3afc64b8dcaa7a314c42978696a66f18ec34c819f266d4ee6516844314854a16626863727724a129e7d3bb16f14f3678b8636a79728d42218a4aa7931e2464153c7946629249e2c443259d4f0e517844314894f0610a8a1ca77f0cc43f053bd802205729ddc63726fa4ee60468caea76f29a453c92a518754ed65358ea915294ece9b887f71942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac4999860d249e208431981250202049c93892312865493e313933124d50ac65bc82ad0d9a043c6dc84912322515c2748f61162e4db49d784bb0ace017c935823f04e647b401a931f05620544306806b05660b7c1f4924f101a51649618847257e50b2a2cc5f50ce6189c4d792bd25261fdc3fa85791ed63f0c1ce89e30e4627827b5c847145d3d869b693af27f6203432b8f611ed618daa2bd36728ab4db4a29d3af28832dc431b5431946207dc50c535b945e07dc50b519189221bda293c0bd0065124e8c88a18892336e40878b790d9a12ec298852f09ce1bb4272879d28824bb49c09355271e30ec321935b275e203432b849104c628aa248c52f0a4e14c4156945327a218ec34c85b5286205e4248848f0926004405e806b071e0c0416f54538a5e14c4657808f0b564f4434c81dd03be1244247849300d60b7c15880170406041c1c754419046510434b8657253a28dc55d8a4d269231e2a28caaf0d562b62a26ca351456190c5124db9821e36e2926c1af24994fc670589e8a7cf4ad455c524d834e18ea6dcc08d195e01d2087cb79249a3bb4274810f0dd61b341568db927ce4c1c8a592ed28a21c5c9fe94530cde18e28a5d14b104a51329f3ceed27ce207c97694510e2e4ff4a29863927e21d0416783370d1e126a9f8c2a927e20cc499a860ca8a31dd43cd91d5237248cc7868ee10092203a9f3ceed22961c5c9fe945128a618e4343860d27ce02748dc844326891a1e34486872899514ea158d8b05324ef2a28ceed27fa1c5c919891b27ce0be414c860d266a362ca27c1510c71452e3ba879b013a46e464192329b732de49268eed09d2043c37586e90d9a061c96e930722964bb413189591332288c4f68a2b146e289c32d84ff101a3ff43ca87931b723bea8a5d2dd0dd220948a5944da4ca1c5a8a5c0750eea1c4ca2686390cae452aa26c157010a081411f93e327f74fec641940fa71628aa9f1ca61286e2a0a96ec66d0c724fbc0cf87bf0f821a72926cb79021e1ba49b392dd0e2a1c6c3cc807523e14596806827b0935435e074860ca19b03a45b44f619046435c31386969ddb156c8664c7d85320ca416f410f9ec22de436682ad021e1bdc6fa8c7d076213a47768821201a125c196833300d621540e78ff722c93bb637b943f288a4934a1991ed23e2081263eceed021e3d845bc86cd055a12ec37b8df522ce13a463e8607281e4f8c33790c38ab6430a9f1c08d011606940d781ab0f4202fc0c293e2a81f18e431b855b281e18cc1da944b22ca01949de544b849a0e3c05e80331b0e4ff2a24ca2b25ef196c5134c7d8c1a03049f5855b25ee18e432b8c7d14ba2a64a23cab1190a29fa63ecc7d146a292c7088aba98fb31f4a219303101a3e542218397140d510e50f8397149931f68a58c7d26063e54221936298fb28dc50f937b18f94bdea07931e9ddb208c0878f6116f21b3415686f71bea13a4a1f94450bca459c77686070c4e435c34592f7013a004c4e3801123723b849198443119225240139385872e39ba97bd3bb0c6a06140358299064e0b7a86bc8230c721a740bc94069ddb183435091950256037c08f838f23da00d2087cf6116f21b3425d85310a5e139c37684e525ee4bb49c09355021e098c51586432709043e37684e50d9a4bb427393810a5e14cc29882ad0976435c77686570cd64e3c2f48c3b0c063f5c32580c11df23ee430d861d01ea510c1c8810f02720e3c868824f213d510ea238a37143e0fdca2154478cae20343ba871527fa18d405f93ed8efe0072776c52f0a62435c27284e70d9a4f4434c81dd092601ac16f8299053a354c77652f7a882208c35086970cda19ac97b938126aa4e3c9af8c3b0c9636842f48657187e3ee430d86031fae03d405380c127da28dc9bd9442a7db195c40687750e2a4ff431a80bf27d9510e4e48a37143e28142828ee4a83b0b5421c514b901a2a0c7c78a609beb4d9c27592dd0e2a1c6c9dd8067002e37d404687a09ec3452c5bc86cd055a3d84a2386f70762510c93d9449283a156c38a8d710c6d5126046808b281e1e8431c8717035e0b3c051838ea88f0fa427386ed09ca48249c0826326aa3aa45154f61a2962de43668f610dee510c93d943f288a5076a0e924d876200441268567065a04049265445a87e19b4a078638a88748242ca857f27d53d868a58b7909ce1bb4272920927021bb4272920909764e3ca1f85e90c0603047b0543f8ab619ac31b4f618bd214c429790d709ca482437686cd283a005c008909f277650fc0a88639017e195c7b0543f855a10e416787170eea50a431a8d6d27a212241c754298c7202fc32b80f5101a1874541541da70647c41679428a7071c5c4db93830f41435e33690d6a29710cc9888b790d9a50fca2184eb0dee16549f5818301ca156c21b82cf283a452aa21c4bb09ce51069b793032882110c51a8a2b144a119451354419476292c5209069147950fe219931110462de4366943f09d61bdc2ca860727d6060c075855b0bca3c72a1fc4330d9a0ab4298852f27a21a84336866b030210dc78e82cf18520ebc38b811f136e0e3a95fca591bde4afc28e543d879a50ee0c98142a8731ed416087ae85270f4c1e782ed052550de27f86e4a86b100451054338762338a42ac17d10a950c60ae806702f213ac298852f0d314aee0098ef3138e) (ReplayFast.packedGroup 6 0x4aee4ab88f7010e241401388c9129e0224042894b0d46190c95d86c30bd617b4280860502e21fdaa0bc3071c4a043c5cc82ad08f2447c25d893f220e2ffe95b8bfe927f021c0448085282d0c1e71284f10aca043c5cc84ef055a11e488f8351097651ac18386ef127e51bc887d2b7223e081c361910ea8df12ec0878351055a11e45cc911f1c4a13c42b2946b060e13bc377893f28d6447c88786370cd6493ca36c9191aea253aa34cf2315ad443e95b89b514d227ec553890514f22a7c9ea83d703d2203460c8665015649dc4cf88e4927f0f04883910f12ae2414464894f12b61a8c61d85e90d8619343018213127e2fca183c10f055a11e4a358e2517320c1c98a911f0de6515488382230f3a4eb4a34546b82b219b431d5469a616092487553d5a7aa29a2a32cabb156a28145268aaf26924e4a985d30b0025515e38a93bb276b1dd48d2c80d2465389608782ad08f22e6425d8e250dd213ac0338069234a4ed488f9281220e1dd4a20891aa34b043c15684791c4a447c36686e90c6e195c335866d234a493e00982a1049e0812601c4111d0e300a712c10f17321b341568479223e12eca2b86f709d61444033858325460fa4a3294671c4a4af499992c31a32493aa33d1070112516aa32c8230d2e3c7432b866b23120304248929d28b71c549dd87a0a8af1b34272910307c2054c96344798afe10d488186cd07be0f8438e815b0f3e0a7c14d8478a49b49340834d6f811e35baa2ac0870112021487554478a2a28b29a7d34f14e549ae9f5926b195e50d6046931e98c74eec7768c62a7bf4f94540537b9566190c54b5359969e2922874c4f511c93b2e76590e89b73196c7084ce794aa29dc5d88a9496f31fdc9bd8a0717c62882243d37b286a281a087cdb916f2043c3ff8807090e339c9ac8a99157212ec9ef93c797a64f1a9efd44714b94d6655c881d278d339e6dc8b79021e1ffc403848719ce4d642748feb167a209c3759456a79328bc51187890d562ebc5135359890e12ec9b3945517a646348e1d13f23864ba49e48a3d0bd228ea8e1c12523864f245119359144d470e51e9359147146365308a9d1beb29cc5418de5187613fc8c64ce79b722de408787ff100e121c1f486cd097619cc40c881d0dee37d427493df1fd618dc2a18caf19ce4ebc4d7880f101a516c9e14df58d9a4d9c2758cc127d616526dccb79021e1ffc40384870d9a0ab425d8db90dd637d42748b3d2386518e5198ab9156236c452451c38ffe201c59e8827288a3bb47f5825307d2339c8e1946192b226645118a31144e46e43bf84ff05c23e343318665175e1b9488dc07d0d5e446a8e1c7ff100e2cf441394452385512e1448c870e2d470e59e8feb1dda094c1f48fa90cae18e4707817d277a512c052806b05320e4415991c30eea320c51e895d147228245d78829194d378e7ca880c99cf28dc55a8a611506287ca218a4d09fe0d141b280c10c1a147c28e862713d2045408684770f56339a6dcc7ff100e121c36684bb0dee1efc40c8d690e2e15fc2ad9367059e3fac6c5817d0c7226bc1318a2313da28dc32b866f144e061c5f38f8f1cba13fc3f385f10f262bb64cd86e2890f0fa43f784bb0a6214bc27386ed09ca1ba47f58b3d104e4d7c3399381090e50c43bf94311b42309c4f68a2725d2281c5108c3b16a23f5c18e8af31be211dc82c81c915da194a613c1f71747320c50444879b424e044e48a37156a28145418de5143e29346f18603194e0c74220843f0196082423b899f036a351430d412594564f24520410f96f2049437586e91b72043c36684bb090e13a45d18c2725da515e1318a2f144628ac51b8a2709fe196c3c48f8c984f309c7e1d3c71571309e7e18c26a6b3196c5f34fc3a27e1e249fd4c27946e2aec5028a6115062a74a288a4d09fe0fc41d087f70a3a147c33d825b08ed2e8e25d86cd0dd21bac2749457184e4cbc25d86e90dd61b342749457184e2e8c40f84610ce617d44d78fc326724d64408945f8c4e077c32b869aa6731e2435588e5108e203401782f10b36066c4268903118a199c2268baf13e201245054fc3935e28bc5568a7b13fa296450b8e1d073613fc8218c690a3a15cc7e14ba38ce61bac37484bb1746189c99c4c27946e2ae455d8a05143e0fdc1a2839b06ca309c9a554578ce617d4976945728b22e8e4d7936111ca211c3c48ae3005e0bc4a2e84fd101a066c42684ff1745517651184431471516e2c588e5108e1e243558ae3005e08fc386819b05e20a240f9884d040a240c0448667014a267aa2cc6271899515e4e48a3715722abc55d8a0514c22a0c52684ff07e20e84a2887f50e5e1cc43fb851f1e22096c9edc16f08ed121e5bc81250dd2043c25d9367090e4ed69b78c17266720343c4924f955a29ec54a906914d548c69da8aac890f2de409286e909d6160c9b386eb1b72043c36682ad0976121c918881f19ee195c335924f26814cbe5198a01259e012450d524fa65e493a95fcbbf25c1493e0098011234948c69a093670c6e465632b8f61901a4f6c4084487890e030498f863b0cd612447b083ab23220cc497089b71b0e50941c7519180fe32ac1c74f618cae4c441ba83af101a1e249b0449194e637943014487985218c424342b1a41244c2093d1950d3504966dc810f16f21b3415684912322515c2748f610762)) (q (ReplayFast.packedGroup 6 0xa8603c810f055a18dc31c92070afe156c14f82a1274a0f7c14f815915f60b649c142a185420c1c03c810f240e0a7c31c81590c6e156c15684bb07be2bec16c84791b2e361c0094479922a241447b821516650a8603c810f0d9a0a8437586370ab618e40ac9207053e2bec9c142a1821e01e4903829f055a0f7c03c810f0c6e156c31c8159240e0a7c38b89b70d9a4f041598afb08264dec4a9894f05421ba49c142a1810e23240138307122a1c5c3ba86b50df21bdc3d2891b273a11145f18acd101a066c2bc87431212214c75f895a80f349343d2847903d2358c95b810f060e0ab425d929f0cae389c31e807505421fbc97982530dde4e942b2880717a6002c1f483db0f7e1f54a3780130b1601e4a3bd2b7102226bc96b86c30d7e0b1440691b185ea1e244bc8a450e8a111c8d8407995722934a218078a8df0924186407994c2262432b8a8315b2332472e8be7218a02cc03c52f3a53e358c183865709764c8c95b880d257643bc36182151ebb1e244fe42a1821e4a7c71380750cae493423c81e91ac60ab425d92f30dde51dc1ef82a1002619ac94a8f5d275a51bc765d2b7135e4b5c40686bf1aea0bd439f87f112f229ec52c8ecb152951de92692f3274a160c0348d630dde0c1c087929f1c4e18f40a9865708f207a425d83e908760ce495fd295257e4eb4a37c7f5135e4b5c394873f12f229ec52c8a95199239745f38f3101662b82979cd63060e4a7c95b92c90cae12ec968529fa49a043c23c8d63256e0c1c15684bb279a51bc377829b07be107c16c841325924b4494f823f26f54b4695b92bb242a4c54361529fa56e4b24968880b0dc149366b186f1021e11e415692f31c4e18f403a8153253e201c156810f1ac611e437892f31c4e01d431e8153253e1e7437983db255a19ac0098249249a493a94fc4bb253e4c641f483df05360a84035801309c619ac5ff52f38de651bc14d92cb849650426b1c10f060e12ec3668479002e358c37586e91ac24b2c8ee8807083e10846c593670c7a0f6c102823f0c5a0e0c1c692f326974d2c985c84726c14b2e36684791ac61bac374810f060e0ab4a3b8e270c7a01d4985829b07be0b54209924f0b4a16cc33592caa617054c25d8d8b26de4c2ca3e8d02a6df195c335933326dd51f632b83db040a08fc927945128f319ac9995477a8de0a6c9bd83df047e104ca3c945128ee211c53d8a5928f713fc5f387e70dc551e65558847157151de6d09451108e285c4dc897914f62ab452c8a4509fe39bc918c80b0dc9358e08784790d9a0ab46b192ad100e107ca37866b0cda493a6b1c6cd0976358c376923128de195c713863d00ea054c03584e923da4c2c335933326d951be31b86390afe51960a9806aa46347b49bd4d638d9a1bdc27384e51ac6195c713863d02a601ac14d83df08264a74a324d638dee18e40a9806b05364dec1ef823f07d2104c411946527a24ebc5a9923088f3043c6b186571c4e447c23c8918a80300cc01a9400a8db4e7c035546b82b20f9a9e0c10f240e4e7e20f8806a6f70a6c102531b84e20c3298ad3c11405493613b830ca3af0ed413e416382c6215a680c81f19ed300e9bd8a6c927f100468c490b853601aa296c2a707cd14368818d010e390c1e08783070976143429886070a5a3c5c88f890b127d25ee208837e927f1bd449f92b712f6081c111939e92f7165437a493fa20e241435186c3040e4624319490b860e1434298810f0c0e14b478b911f055a5164926931a8b77290c3948a448a5b1b34274871c8a1b1434183860d01ca03b40608c4d021e2e6415684bb0b76242c2bf86371ad6043c18384bb055a2e64626860d01da039428680c10b76242c2bf86370c7a2c2427180470dea01d42c1852d04464c542d9924d127e21741ba827b267524fe37a841106de4cec139838e9217440c03583df05360a7ca3689048b7714b436684e709d21bac6c5910522060acc1c883df05360a7c4a48917004e23244a7894b1ac6242c47b89190cae1aac01d92211e6216ec93b897b023914b625d852d0de2138c49f910323ae01aa296c4e709d2440c03583df053e0a6c48b894f1296007465e89188a1b0c1c0878b99055a183429680e5189a300c2868f170dea011c9e680750cd64c5404383ad23214c5611180130542092419783df06de09f2286c60d01ca03b4271850c980714b407280ed0de2138c881806b07be0a6ca2a452d81ca03b4274850da20601ac1ef829f053624646b1865708f333fc48d4307860e14c431682ad021e11e488f83070a6213bc27580670d9a01a429684bb0a1a300c98a9457922e256c48c929712354c56a3593150c6d505e1bd813106e94eb655d8a81155a4a5c52f53158cd61a24a3c4c03a8d6447c883871b12ae02244ad94570bd2195c301863b01820f6c1bd450d8c62143488f8c030dee0eec8c4812f262a4eb448b801d12b6356448c53ada8d61e749d68013276f09249855315a20e4eec01a833f04f9443e3218a6a9c4b0d0c127830c860f3894087931509de0ab423c8307282e1bbc88752bb87ae2032887cb990976447c27885652576441c0348067221e300c5cc910728de209425d93b7223e51e4a3b92c6a8f3004c9858d8705f61f82a3bc08f259a1dd42d9863b07b651d67aa8204a8e72a54a38cc0d14f551be046808b0f464b329dbd3b71549) (q (ReplayFast.packedGroup 6 0x2f9407a925113d13f469e08a7b152a196c7e853c18f1223944238ce7269e20342cd93df135227d45318a51141e198473a84f913354ed6104939d868e4e3612081fca6df196c4a5535994e62a7450f90a714994d3e6068ce6a6533684994534ba1360f828d0c6e90dd601e49998d010bbe47a48d094650c714ce699c8ae2a68f077c1a053418e8201aa999c6e90dd601e457d86d70c6e18e40a99333046608ac035855128ad4cce103896b263a0f7c21e92cf1b424e1c99489c913122abc5028a6115762a0c50f8de5149a4b043558b291a5e24845f38acd09fe36940c7873115ad4ca699e880f21de2b8c4dc89791cde2ab298ec2d908754c6e0ad8ad0a3431b5c228823323414c4e90482dea61700540ac863ea60f298454e8edf15694bce524840114351c0e381806aa5cb1fdc23e52d1a6b228ca864c84f00ae226c48788e71faa43243a352bf94ce171c527529f942e2f8c522521796a61b9427f8a58a3d71aac3714239a3d20a7c679823922fd478662383dea2ff0cdc8f482dea2cb196c67f510f94da29ac5278d5914c5383e61e8a029af34d1c5224383a21e2a5213ac3df05f2125a03cc079096a09d431b4341a3d61a62150c847278509d603c84b500320a8413a863d00ea4ca2193c5790fe90c1e7b0934e855f37945f342ad865e506213ac079096a18f415080191af205e408793eb00ea0ab425d8275064e0abc41186f10a6214bc26c86a106810abe00c8d7902f201947078657003612ec1578237264a45fc18342af855e20848b242af8cd6005419682ae864f12ec1568079054212d403a810f0c7a00647078d7902f209d4193865709763d8494a43278706403419386ef07564fd21c1c81f0cd6126c1988014864f1bd4158c339055f0ec424a42758036006425a863d1af20194157817900ea383c25d84db09c20ac413a4307a86230dc9ad42758f3a1bdc9b7801504ea195c7b0936c84eb0cb424a827506190ac627086cd0036006425a863d1af20194157817900ea383c9f584bb26de005415886571ec20dec9a042b18662126c24a87bf07060c32150c2a100f212d4183863d02a60ac426b83270de14636506821513e50cae40384dd23c10c9e3d28079096a18f40a982a105621fbc087807509760c1c2b284d709ba0c9c20b832b23ba19ba47bcb31048d0cae32b858b0cd651dc8c64327900e0a82183c079096a18f40a9946d05410ac626f946c85430a8403c84b5021e195c25d940500f212d408782a10f3a18f40a98075055a12ec26d84e109be1bdc9b7806b002a0c9c14b9418854301e425a810f00ea18f415087d50f7e054c32b82ad09760ac41ed83070656440c26b84dd26de00547e8830d08f208fc6ba92e4865712ec94a87d50f7e0ab419591e909ae1374905432ba52a195c41292d10cd6506400a43078faa1efc00c84bb09b6138437584df26de440c00a80f3061a08fc1c1838d242e4d2a158c2ad09760c1c195929507be0c1c32b82b109ae1374802447994ae29e46258a688563195c25d806b052e0b3400a866b104a0ac426c933285630ac437a432b860e1f543df87d3055a12ec19586ef08f2005447b806b09ba4a54905c657200b33fc7e8ca5914d6312c53d4ecb8fe2181247bc29726360b7a23cd2b70cae12ec3359295263a4cec9d68ecb257e4b5c40686c3041e43ba195c307256e195c00d84bb0dea08e496484d709b201ac905829728f20052183c4bb0d9a138426f936f00d6005414b920a854301e425a863d00ea043c1508153055a0cac18384d700d6440c1ef829705961a1c00a43078cae0ab425d86f511ee0054197830707be440c94a85831fa10cae03c84b50c7a01d408782a10cae12ec23c832a9ac70b2c1ef432b865601e425a863d00ea043c15081530cae12ec37a929511ee0054983832f1fa123de25d936f0d0e137419a806a8d0f16942d987e0865701e425a863d00ea043c1508657097619ac00a832b08f31bbc9689322865701e425a810f0c7a054c15684bb0dea0cbc1839295065e09345df830c860f0a5c182931300d50a860a984a1055a12ec36684db09c21bac26f806b26de0acc00a829706560b7c881866f054227244c48a1f28a22aec541849114e628141208c3b01a6032c80242a19ac2195c40687750fc20c3499a868f047e0e0c1c6813b2615043e03a8eed2776005203cc079021e0ab4150830725e623da183c2ad021e01e41508d630cae23dc18393a50afe447c31e83db253e1c62183c8f7055a043c03c82a11ac61a1c18386f50a5e11e26b1d1070c6a14b223cc4bb1ac615fc8f18d630c6a0f9c14f82a50e2601ac20a818308f24f649ba48f780f2043c1568cf311ed4e0e9da928091ef0a8403c810f055a23da343c2a100f2043c1568eed0d0e1bac92692f39ac615fc681cd630c6a14b432b83e7053e0a9403581831a064e349ba4d03803a317448d46878d9a0a8403c810f055a1a1c47b82a71a06081247bc65711ee447c38a929f977e246a926d45b11ef18d41f04687854201e408782ad11ee1ba46b1857f0c6a4d9c2968d630c6a0f9c343829f035e02140358183017d1a1e6b1863507ce0a7c152871300d64dd420a81831ad61a1c3064d638c7a0f6c38d48f7854201e408782ad0dee14c429784e523c63bb4a2d86350a5a3bb41f3829f00d610540c0818310461a846b5938d0cdd) (ReplayFast.packedGroup 6 0x3fca802d0050c75514e3b79103220a0b441c083dea8831bdc9b694412405501e20982d107bd2d563af834316aa1bb49b694070ede51062c09452a80f0b4416e83df26da4be621e924fa75e203a5aac3c11fe64ebc5aa876f0b025102802c8230d2e18aca034b5587823fcc5aa82d105ba0f7a7f9cff315751d7e1a186cb0d921d24374875f200a1daa84dd1e9246d401697c865702a640141f08d3921363fdc92750058e3e0fa40c18611200a4bfe3fa8abaa5f3054c31c524d94be293c3218a54a1934dd457d436d94be13fc540434380f20db41a186d717321ffc8618acb21923d2c210806b0aaa447ca3350c985b23d2a861c6eb0f7e25ac38b43438686493486186ed26d9430e1a18ab906da01e436b8aaf249a2ad43bb86ab0dee281454188370dbe141c28292ad1732287c1cd820713921fbc1e086b51f321ffc4038a73103a0fa4210841f149a0dac035831d01a615943d8872721911bee22e92fe86870db403c86d7249a4ebc1a18225045e09e43ff92ad100e108403586fb218610f41ec86390cae2052861cce316e22bea37dd3990aa21a3437d434386da01e436b8b99249a4ebc3ce86f712d6430c11481ff0ffe4ab4403881d08420d0c03585db0b1215348b592f8a90f2034a3bc65b24514936375807906da1b5c5cc896b23ba493411481ff0ffe201c3e987bf0faa108403585890a9a4be41ec8639036219ba9a2c81115c64e8a97cc3e7061a0564009524d8dd60db403c90c38dae2e6411a82d9100d340e88183e093174c040d8947886db0db44c592f92186516c2ae8d03087a4c040d880132689340e861945b0aba1554681924ca5f301e44c5836d0dae2bec97c8229240d4be603c8acb0112021c3d08717053e481a565c55d09721c542d8945a86db262c1b68abb07822b2c50f80790dae08c47f9ca05155e2ad43bb86ab269227245ef8d191afa1c1c7b786e102ea15ac7f94acb955e2ad43bb86ab269227245ef8d19210635f438381750ad6213c44d8fd5106d0db64c5947725f201e436b898b275e45ac11886f704562bec56582330c7218dc0a9815900d6154404382ab07be0db48c852f993164ebca3b916b25f152166ac8a7ea8ef195c94e53998c7218dc0a9855100d54be697c939928ee0894a4283e707be056c0a9931d00d646fca19548595f618e40a9806b055646fc043546b955a316c5595399a5f201e411786d6a72b150c31b52f993162d5437b807925f21b5c4b5946b0dae25ac5aa9395046a0f9c1ef81530c6a4c748f485890b4a176c6b78012a5f3262c5aa807925f2056436b896b07cd2d565aa845127314be6a3b807913161bdc9ca8235002e25ac1ef83e702fa4c740358f8125f14dce44a85a2a5f30fa411a81ff12d61bdc3ce937300260c34246848b1c964be27c0c6111f02182297cd3af25f251f6962880ca5f31fdc97c8c031a322a529b9c07926e54e564b582d928fa2adc9ca948388a20f7aa3ecb5507bd2b2e5658088a8ef01e436b53838d2e123c34c53738ba215342c44e4b8d3a14d434d4b55887a1144994498b80f21bac3748b55266640d44c5923314c205647258657036219b42968a8309fe3e345f387751bca1c5c14f86d7280a08d2725d477266640d4a3e92329317392c5aa90350dd601e44c586d7046608ac1289373036206bc69c836d071d4dce32b9035266600540089373087a4e0c0a9841b07c152061dc920c9317262c38b947f8eea2dc2a3ec6d702b225aca3e823508ba14b2a3ec2d907c951e60088f089c972d5403c8e4b28ef1b5c1199206a8db17a463b4e4b96aa40d499986eb00f2392c36b54658eea395a725c96b0e2e1dd4407843d1c964da60ac86389c9725ac0098e4aa06b1e6c81a4e4b9c9608d2999c55b0f321c52960cdcf07cd2d5699986e914c21bac5028ab9155e27245aa8657055e2a0ca2884ff199208fc07a8f8d1cba2f9c3c585f11336062c07c819713d2494452692c1074211c41d783e91fdd49462289250855f195c1578a82a6672d5437486eb26654d869b48aaaa667195c8d0c80d10222e443c489b914b229ec4fe8e5d09fe33249b08be69fa3101c7bb4b558dd21bac03c8fd123424ccc55d9451047e2d54a2bd405143d2d565028ab9073618243088633018204c4922838f08a21b5c526820716a94cce8d08fd10dd21bac03c94052665506611986d6a80b182430880eb0c654fd655593d994fe459454c5333a75a18dc2a193331372296453d89fd152a2d9432d84ff1d7e33245f38e5d26c3065c3f385f115d94cce35587890e0a1cc4999534f8f2a214a999c78911ca211c571872f19ce4d3c40682f11352283c6938e94a3433f442fa86e90dd61e9403c86730c722bec31b86090c2205642a186270182041c6e79333234227244c48aaf140a298454189e90d5613fc1d2803b0a42147c36f92770232164c2b780f915aa1732999c6d7046608ac3cf85511291468637486eb0d6a19cc3d280c1234226e44bc8a5914f627f49b089e11d7e13fc01d8ffd0a4215bc49488e911d6233426a83a50232066442984a90f2a1b7a8d0c6ab0f12211c571870d047e10f4144838f06de0f7a7e8c6e90dd646849998fd1082211441d5911515a20f7c5d38377201a056c119822b01e2047c15593c186020e3a7e8d3ad1fa229cc54e945114c22a0c50f8de50c86114411f84ff0c3e)))) (q (q (ReplayFast.packedGroup 6 0x3daea27806a9c631dfc4cc8f6b145e090c355872311ca2f7c38285a3050212ac2b5902c99c71b2c3a990fe918b1ab436f43858ebe06441c28ce30dda4d5446282631f324e040fb8955132a4d54a1893531c6217a4224844b16be3bfc4298fab21f1231637694311a4a1dfc406880f03362312101d09f0406093c9cd48c5a8621dfc4f68a070736203c4cc895926a6303475f8a2b1f324e04462871f0fea1fcc3d8864b0626268a462d0830dae081c4b58d2f0e2e1c6c2ad87a105c22b1c4268ae9118a1ce4566844c99c71d7c0c883850dee4d741298e3119c626144e28a5f15662a043bf8ebf223538c64078e31068a3ad2671cd250ebe06441c286f726ba10f48a5880d1f523ad41d8834507ee410c57f871f073a2b2c36b8207044a09c41b48ce3071e030408080f50c22276461f89d6a29710f4129865710162c8c997904315fe1c7c1c886d70c6e18e4112822f0aaa452c671532f932a2554505932f141d4d761298a2314621dfc4cc8959101e20340cd8a2709fe2ebc33186e50d5e0bc4419532f8cc6446a8a5c15100d538c64078eb51c6233b61fb90430e3e405a1c2c75f03221e741c286ed169a33b41c886ed275e203c21e844325264af494e8d79068a0fdc82186570e3e349431b8639027e0f4c14486d7044a09c413b805f061a069c05e91910aae338a676c6ed1a4a4a4c95e8affa0862c7c38f8afe969b288c5188a2f1ab2289a1c2d3af0dee50c49aa935b070a098c7cc938126aa4e3c2f4935d1bba0f0c68c4385a6b650c439193af133227b450386ab0f5e20349ae819b1a322f7c93b8571134506463af8d250dd206443a4838514c22d3436b8233045646ec2aa855d00d6246c8d0815101c229cc05f80f528da2a0a5a6cabb146e1bac3a48d25143e0d141fb86d71572281450f839b19d90e166928b4d03221d2436b82330ebe08ac8dd855500d646842ae86e9265e08cc3a4822b23761554035855d070a203c40887750cae1c5ca158638870b1d248dd855500d61574999843d088651040a880e1017e452c1c2934d28b9452e3a491bb0aaa01ac999855d288203840a8944b0bc602fc1c2810506ee10948a55441810a5102a25c55500d615748d7944102a2038405f863901ea0e1432b83771992109451e544192a6021c1d59190a65f288c4798a25144e054407084ff288202fa8d0c0ed0c212d363af81910e921bac5a691a1156d205e41e88f1102d468650d8a33068a0fdc5008049202f512c1e64b4d8ebe06443a486e90dd634945a64b5583322d525a6d1a1169a25444c88a0313e227ac4fa83f718d20d1475f911b0eea1c5c144933907a6202c79c8169202e332288dc4ff101e2ebc37284490896446a5a6cb4d265d510607a920e8407080c84f533987ee0d141e6532f901e10f42258443009226545058a09141e13fc5d78ebf19f61b9435680f5047e266c1c780f725ff0ecc4e751a192b2266451a8a2313da281c5138b4d07363afc27f8baf19f6203c40686e50fd21ab40cc8243133601f405388c706ca1004226507587360e944e74f2584863c925a6c7751699336e1d2803b01f218845aac18f0235205e28f85210ade173237fc665102d06465aa875f0dd21bac3d28cdb1392262455c8a3715762abc5028a6128a22a0c1218bb10f1641d48d087f70fea15e439886ff079a0f443f58169032231da8d0ca8309fe0fa41fc83f107f629341d5837506ee081c11980c123424bfc4f48fef14e63794907819917cd4bfe07c9220a34329344c489c9158e01f457488a10aca0c8c9068d8d13d141d65418243047e28dc4c489c9087a41d43fb87f50af21cc48d080f5032e0e3c5638391075e2ba44f4817302de2f2a8d0c4ff0c3e37dc66485f10336266a83ac43d047e2a0c4e483e907e20f0c5268ddd075637942f785f1071e0ddc7f7899b0172061c0834cdb8dd24eb45aa875f0dd2336c9b5500b87f20fec1e28e411b95336e37486eb19b63b1e4fe89f10f122ec44fa4cdb8dd21bac3d293c90d6a3b1c4dc897914b229ec27f8ebf2342196c332900b0fee1fd42bc8cdb0f2a202c41e88f111fa244449487430a3a014479d864f0fd20d3425e8aec99b729646418cdb07562912805ca5912f226e41f483f907e20fec65c83ab06ea081c1198cdb0f2a01f456388a115d20c8c2b28d8d241a278266dc80f242e33ec21e8cda9d8f1e2435588e5108e2b8c93b880d005e166c2258ec70fee1fd42bc873120162ec430a8505134237741a6899aa017112c4d4883d1b96241c32486669d8f166c01786ab0f120f0c1e28ddd0e1a390430a84ad0a8a26a44528f389a4b1b2403c4b558ebe1bac3748b5513922ae451b933f15762abc5028a1f068a0fdc339839b06ca377463490431c3a17e47028ec696ab2d544e28a35155a4bf43c48d2496ab4cbc5aa8995140e285c87782631a4b19cc6924b55a792098c63490430ce615e45aa899113fa1e24692cc8326712d561fb80491c3a0e6c571880f10222dac70289b912f241d23afc3430e3e1d7c5aa87531fe21d540a9909b28821bb469283e925fe1fd45018a4b20162acaa20c1532136510438f945315762934a44cacd143d514ea298a5f15662a043bf84ff1f1a519e32b9206a8a7054c38f8cef1a4951060a98ff3a206349669283e496ab1d7c1a186cb16aa510437694530b020f0431b8657253a) (ReplayFast.packedGroup 6 0x12b41b284410b92032453942a1832202f469286eb0eb62cec1a1933f17e20a82183cee51e950a863758a050dd2298459d8a9d267e1d6c4e48d25155e1aac3ff88070fa63fac2c485510dae2a0c56c822b06e22ec448d86110f1602945398df5060e12f45ca4191817a34940c88c4105421d4436b8c27156228cc3bf91c3044a08bc8dd855525de446a8e1ca3325be1bf48e18262a5bf446c5194c279a4a02f415087510dae081c0c88c41184e094c3768231044a08bc8dd85551e964bbc035817d2376156c59287751d6a3e5438b82a901162fd4a304b25964a2032613cd25017a0a843a886d70322310437b8c27238625ac38d92918aaa4bba8e1c4271e95309e1038751100e0fa416c87ff104e3e647728da112d608d4a1893810e2e1c6c0f487750ab61e841708c99184e281c5108a2706d63cfc57980cb133e1b7a772c2d90ea208ac7f5855523750a860c880bd05423b945e8881d27ce4a72772c2a1188228cc0c893af22350a8605e8d250542452c772823122ce10bc40286d6a2970eac21383750d96201a772c2a103224ebc62080bd1ec2493c32b93c30d563b9438f88050d9610bc1bd817b0c76150c3824ee59882064492793c31ec21bdc15093af017a34944038feb0ffe209c33985db0b12150c77250c3944a40b66418a3a9dcb1aac0cd87050e1a239442382bb05da07cc2cd8f6b0c2a1fb41e4899926e60a42150c191188202f41508ee517a2207437693af249e4a7421e8657205a1c7c31b854321861aac38250c395522a546f787aea05b3494403842b205a09c436b502d80be35b431c4ee59dca0a825d1cba3140d3b966208191249e4f0c35586ed28ba3d849d780bd1dca209c93491c29dcb19cc0cd8baf0dbe1b8401784fd05e22e9464c89bc8543064462080bd0dee0a8438f8ee5275e50c43d88c2713da0c7451042a18a260a84772cbd1103a4d6ca1882631d8b28ac8cf8a2685434ebc6d0880726b650c440683e91932493c613819b05420bc44ac89ed14421aac36f831d1be2166c3d884770ae6214c33c8da29c632ebc53d4ce3964a4a72620c0bd06862014210815303221d449d7916b07c12c9632b8638832302f4692875b068606445928bf18dae08cc11591bb1e9615547f542039ec2320c1018124964b02f43ad834316762f4c37493c9227e1e246418acb9ec21d7e52082038cb628f20c8c0bd16761d6c1a186eb1a4a06441318a2f14561e249c541918eb61b5c86187fe817b34940c880bd15762ad4101875f04620eb48b38ef507d23464557475f817a080c3768abb0ebe28dc0c88ab5131227246928a1f25220d1477f904318d21c7c39c8bf115961dd43c187810e2e0a24a019339032605a456b4acb94c22a0c27f93e31f1a33ec11f865701ea0e3c21e8e931741080e05e8abb0ebe28dc0c88ab51312272437b8a051c623b1456587750f061e04101839107560ebc52689e907e20c743fa8fbf08de3b0c39c844115ad080e5418d2519c61b5c10187170e2a08cc11580a1236e1554045902d071e01ac99880f5234229cc620863895972a0c5028a37156a26244e48acb07220eac1d78a4d13d20fc418e8c3d1f7e11bc4b787b50e723d3421f84411dfe2d3c5f98ae91e22214c70a880116492b2e6928ce315961b5c119822b2376246c2aa806b234203840a88de528513b165028abb146e2ad455c89891392287c131834507360fdc1b28f992702034c06587f518d21ce42fc8ec51dc938c65028abb156a2abc9a492910eee30f452683ab1a320fa41bb86ab0e0a150c9f54cf98c9a192c5f940bd9a4a38c467c80bd075a3bd205ec0bd19f234940c88ab70ebe28cc558877f1c62286c53f89c11302203c75f8f3920861c7c39d87390dae2ba4112822f02c242748dd511b9906292267cce31017a06443af8a3303ee286c558877f1a4a203c641880d087a292432b83ab19c62b2c36b820304560e3c67c89489c63064405e8ab70ebe38c2845c0f7133d38c65198a7f15622aac355877f138226044078ebf1583402c68c43858c522b0205ec3850322349405e83ad1c623bd61188ef50dad38c6118916707d21bb46928b8d257902f671883850ebe064405e86f6a05b2b2c36b820304560e3c7d5c10100653dae4d48969174902f62898d251f563dac5598a810efe203c406843d27964b141d58f9914e217a46718acb04061b5c1c7822b284a00cc05e94289ed73494816877521162b2c36b87170e2a08cc11580a10aaa01ac7b580871f52038496f4f6b8eea195c3bf8f6aa1171c7c365875318f24bb47ca4f6b95961b5c38a8233045615547b5801ca05b34944078c83101a10f432b902d21161c7c56586d7046608ac8dd85550ab601aca279440a05b195c6928a470756338c56582030dae0e3c1158cf900393eae9d7924f253a11242258fab138a280c5568f4d0d5623945408615184a267a7d5d29d089611249d785131f563264816908b9dfe32643fa87f30f5e0fec2b886751f673ecc845502d9dfe112c22487390e4625e453d865b1d7e2a544298dcb1f3243e43268a6a9f574ebc4de89ff15523d344728a7d0c2a267c1a68ddc9c631d7c0c88e310dda4d72718c75f146a0e140c886f713da144c518877f13323494407880d0cae38c45138c0d1d7e3eac38f86cb0ea61ebc9768f9714413eae56586d7046608ac8dd88f30aaa)) (q (ReplayFast.packedGroup 6 0x4dd632690530fed4dce00382410a121b8a9aec4cd0e7a1afa8fac1c30d093b9640c91f48787165c838434f868602f437a8789069e0f0c4068ee517a627bc3c48c8313da4774998c9f50cb627e286ec78922d22394571859b088a066c03e88571122236c12384ad03ea1fb2772c991140638ae89a8d751942301c4728f2315c60b0c2ba81751d290f0e3c492b70a260f0c1d08ee517a620344ce83511c553b961c88cff1dca425c4e24ee586a24adc2898e2b908e38ac47243c38f120d448b4880d11ca0f0c3f78bd31c5601340258097009e025404c899d1d3211dc641820707d2103c4cc90b906ea22f406083af023a4372715cae30336166c1208243005a1e242d188571dca225446d8c83095a38ac3f643c395c623943c491690482090c4068351078611849ae8ee58336166c121802d00fa215c46388db089a12b499887ec8787195c1e18bf113890f0e0cd859b005a168c42b889511b612b43f683c31c573b9402a82911c5512b62cd8615095a14229aec9c526a70eac84b5331869a0f244cd84ab160d0f0e1e083c3180e4f2a772c8a5112a3b921a7c789068602f495b89b513f60d3c5e992bb11ca49dc571859b087a168c9dc88a5221a0a24997c70d1c8212ac2a2434f817a27ec3c483430dea0d3c406865725524a1631292850c110d3e1a88513069d449640f8bc783be2f1a1a7ca69154a25d44da8789256e203447292771e9a2b8c2cd85a30336233475188570fda236c892834f133e0f0c7548ba4a24b29a455280050156142461993d5184f192c2684343817a4adc3d283430fde309c4dc8979153e285c4fe8e59042a0e6c38f80790d8644942bb8a6b098a4a44522881b17d638745179329882e20225f5c39b0e8a2424487884f01a63d245f58366a52308541cd86c3098a39642bb8921242a1e4c96f844725214b7e1cd885312121d1402891cf0692249a948d13d0e8a24244878853109e41b41ff8470a42b08541cd86c3098a24848e1cf4d0dbe1b84406880f0b36066c2d1899b1d46404a892c611100e0304892514b81a60ffc1b54dc7833e05e40f04c2786862f4c6134c4191ca166c42389ab182a2b8c0cd82f11d2a01f47268dc6984f1e241a180bd0dea203432b8c27199618e43e380790c1218443148dce984f211c57182f10f122034472859b005a368495b8c41184e26544f58a09141a168c7a68443182a22544528ea30fda3b961a780050a8a1c14386872d1fa9309e178819b0b3600b44d58c27132227cc429807d182a2fcc44880d300c6091a613c9ab05e2166c7de80491cb208546134c41a56e31021a1c0bd068611847728985138a2a945568a03265a287440691690486452c4724ee58686118405e92b70dea144c77285f5238626e454f8a1713fa396410a839b0e3e1cfc39e8079242a261c4908a2f14f649543ba929125be2a5469380571ee24c1e46a84cea5bf207c2f086252812437c97090f10c1607740ef833126ea03ba948c6570cb62a5440f90f0a4ab203436f880f0b46128c46684cea24723c489151c38bea4adc28987892386485489a8ca1180e2c2c2ba82c302ea0bbc46588d511be015c0389070a3871e244da897513f6285440688e524ee452e571859b033601245dc4ee5a56e3b944dc8979153e285c4fe8a6b0736396410a873f0e7a48542628a7b18320d1c1a48d2f15b53e863218d271cea213c425889b10620a549ce4e0d8f263832772c789256e31043949215226a3284603918d07d21c1c2fb82890fda0d5c1e39483140d31063c489b513f628545348a79183217a4406834916be199442388e50a0a266a1a1c0bd256e4ca41a189c5154a2ab49e58a4b140633fc9968a1d108e239498a83c1088a26ac72c859b184f168c361872b112a22942518fd50a8a2c1a1a1c0bd265236841a189b912f22a7c5228a1713fa4a7c79184471dd6421c200821506d605cc5748ac71d7e29ea1a1c343017a1bd43c488e5101a13d432b8bd125522fc69ca8b0a97a318e42f0862521e20d043e3819f02f201e40f085390252182a1a1c0bd1b422f4499492b717e21e244068343255230348e28a6297e302f46d08bd126524adc339834297a34adc54f8a45142e27f4535929f242a100410a8b958bfa0daa1a1c789108e239440682f10b36195c0cd8f6b0c2a1fb40fa86370a862c2c4da8a150692267a183c84715510646901931122cd05061d083a3139903263c48a2e817b064405e8d2501922f4440e81410ea20d0c36b8307267e08bc11292912375050605e80c92296064405e80c917a62ad4557877717a2207454e84611312272450f8b95146e4cfc1a282530dda29842e38eb9260e50e462d883709fa0b9418f889d113e214c57483f5028206dc1e7819b0d052e5605e80c90686201456ac153124503260c88ab9017a349452680c90ea20d0c36b8a37040e0c1c5fa8a1e8543039430840c98322032437682a126d903260c882a1156a2abc3bb8a4d140a0c740648d3303220a8455a8777149a281418e8b95146e1bdc28986ab157226244e480bd100e0fa47f585650ffe209c3398df124ee316c92a858f0b92110456a4b9583220a8455a8d33068503260c88a4d05422ad4502831d15720e8437b8513155e1aac3bb8989139202f450f8df10f62316c41b85730b1e1c7c3938343100e28dc99f83e91b7a0d147d086731f32) (q (ReplayFast.packedGroup 6 0x476453b4e8f9d1e203c17382f104c9529610586bd0c0a17fc0b88c1aa0431d3403c921488fb0d3c05e83430dea144c3d2847d12a226444f98a03295627e432f86610c8642148968f230e7e2b1c429949f294a2ba44749020a95727cc2f0867313221a8c32b8c53242a52ac79190850ce626444a8869f27462dac9cd89f4a95727bc40f9497292a1dd415993a3101d52a6791908522c61a7c9d1884f15d22dac4508ac70642063c23a469f8e7e051a23ec47d069e02f434f86f4a94f371453354a58cbe198432188531b6a1fdc474816d2943172c342469f8f4a4b14a508eb1210a526435194910a261a7c53394a38cbe1984563885315d223a432485cb0fee4e2e0b686848d3f3ac484294990d465244289869f2387526435194910cb6197c330938b2386215aa50c09b012e26944d886430d09527e32f8661158e2ba4a4ec64922df10143fb469fa7462dac9cd8a7688fb02f437a85e1069e1a8c32b834318a645bc1a8921523a21a7ca4c949d1496514c1d0847ca93b207c90494970f861e643cd89c72937075c415549984861e548b45453887a4f2c88183df19e60f8414f82370f3e0dea23ec6a32922500c540866314e22a0423e91d98cca415c56b447d94e2133423e91918af21afa34fc5e1242a464434f51d18bc242ac1d083a5133a47444c650ab9d32081c85592ed133942ae04c8097215611d28c8d0851e463ac435194910ce6195c9d1880f16d61dd49cd919120da525c8ec8657292e514c51e54978bc2207ca4a874f0e81525603581dd1c95524e14f806aa8a73ac435194910a26458c23a847115d22fcc1f888d926e638543f6885b0156001428486e304aa1b043f88600a5cb0a7c72b8adf12b548563a68dd4a157026404b843d088611dc4cc83e919e60f840ad8b2311911a7e8428f231d62178433986a30cae144c90a90ab07420e9451d89d711a61a7a855c80f0eea2dac4d294910bc2298c3328ac715d2058469a92df1476207c3a090aaa5bf101484087f6a42b269435194911016066c8b48f4d0dbe166c2d18ba500fa2334282899f0c2a231c26787ed16660d3412b92150899421639e9085217948564d28eb11d2a133c2028b3325ca09549ed516f8d46524437c87a523ee45bc50e8a71262a0e6c90a8e5912421b0c3c98577098a4b7c3328a80a2df1a8ca48945322dd5246017802d0dc5514e3398eb127462dac351935d1e46144c9cd8a0f20271a8c9ae8eb1042a45843618ae917e6212c26288d926e638548098830a7471a8c9ae8f231016066c8b486df005a166c8c851f7932a0e6c7de5191a7362e928b7cf230bc21a8c32b8513141a25948c689a5073639644c390870d861c7c51292550eea202c7378a3b103e1d04903434f817a0d0c37a89fb069e40f69548b95903201621a7caa5069e29a44ba89b5172a1f9c8c8903d15264a9432f8661225a1fdc2ff8601158e0b1c2bb916ea07b464435786ad0fce4e8c81e91f6a3230b843ca880f087a11242228a2d1486104456891150756056469a933323214e8e3328a78a3ef17843398a6912ea26d432b8513174a215c4268ac5119e20c443e805100aa134430180c513be0724315869f14860e848af4b95a552195c2f08b9507420e9452189df23a318ac34f4b958a2626d44ba8a690ce62e54407879516d6178432b8a79158a0acc55e8a43103e392c9e881dd1a6a42ae0358dd58aaa162255ec31715792b165348975136a4e6c3258ac5184f15dc3f94b959016066c7a686e10dbe090c2cd85a3174a2334751899f0a0a1fb40558c33184e180a1a7caa514d225d44da8a15069e1f9c35686af22c22e5454992a5225a39d43fb85ff1062101c8e84b95a2c21abc35687e90fce0e6c4ba89b50cae144c6ea880b0092066c81e8b9504860b9c79286e504ca084453c8619215620fc5f9803f0c962fb2855c86f15c2051485551618812458281ecebf14f137561cd8975136a39bc4078ced14861dd4516881f08a2335414f8e4b03ba4a025cac6af0d5a1fa4024819b00fa215c4638831207a11321a7ca6912ea26d4289834f15264a94693865b0cbe198473a87f7080e2e543ca88571baa470e46d9372972b3d3437082431ba90d3e1cd8975136a1be4339834f101e2dac3ca8a790cca17a460c8857107a0d1c1a488e7238620c402a8407042224dc5ca87f6a38719949cd80530c9637521a7c80b03361b8436f82432386166c2828ba4868702f437a87a5256e0d0c1a78a9f13fa4e8ca29949117a647dc52287c71c222e645175491955a20343ca8b9112f226e42898eb118a6522c54a8c97291a523e323873d0fe5523602b8ae911e22b1c2e5906d0d05522e312860898a712ec6298078a8c32ba42e5864903861a02a29c9fd153e4adca298bd3148a38445178811083a10f48868b5902a6056c9639127859a449aa29ca6b155a26e44bc8b91102220343ca8eb126ba4f5453d9451987e30642f481970162186ca25c07d133e231c1a5844ca85344b43218c971e66474c3fb53d5a2c624929d1c34f017a2a7c1a192b70dea4f5477293a2a80744f44b353e38742198432f880b088a3d349c5885712ce084c16082c7108609ac4b7803ea7ab2ab432b89fd27aa4a149d153d59e463ac44bc89b914d64d749ce89791372202c36f8a7b0b364e6a9cecb6b14f64e6e3328ac726ea2ba29c5c6611d5d) (ReplayFast.packedGroup 6 0x1774271858897a30d0c109865717a21d3c31c879f0d46314c3084bd1817a1bd41a182130cae0d3c5e893309c1b421434f8f23293d2f4603c86a3017a1bd41a182130cae0d3c289949129322f4423094a31c1a202c7a686df258a3ac4842936f1362196c4d4536f8b36066c03e8857118e236c22684ad21561fb45d2834d133d38363519491101e4dbc13192fd23ee281c5158eb11a4e1984706536f901e1dd49b754a3a3d21d7c3ba9255101d2f46a4c86a3292202f437a83430426195c1a785130f4a2f445258a41133a3ac484294a297a301e405e86f50686084c32b834f17a252dc40593faa96f0e843519491101e1dd4972936f04c64bf47378a06a6df195c1c452e5812e026423a43898c722c8c150861127de0e225e8c3a1068602f45e88097013247dc23a910324ab10f4a594bd1a9321a8ca4880bd0dea0d0c1098657069e17d42898b3f087a202ca599103258a3ac48429255293e2ccc10a8a12967f02f437a83430426195c1a7880f0eea1d7e32b8b2315f6481c72b936f25c90d3e312863921e20d04a1f8b230f8e1efc40f8179033e01e45e881e127fa182c06f906484270d3c05e83430dea1d7c3a5807928a2084c59f4997a3c6265a59fc81117a62cfaa56c26314592cfe21e927f2771084e3a5807928a2144c3d28b9504262cfc4f94f0d80223c3259fc9f913222544351880d17221e5494886410c8a234ca468263056627b459f806a84272e543a5807904254a263518e5907420d8c4a18b3307fe15dc7044fc98b1e1b7a109d45104263f247088a25102210f493f4213a8a2144c94493e90d4620343ca949104254a26351949127d24a22a28c74b28a1084e5c886a30e961e94a5692910c821914469948d12ce084c1638b330bfa52dca5cc81b246952de6d0836b14114a4633f867d20da214c47485cb099a15cc35f5289902210f4351874b0fde1be43d28e1125224a24a28c5550bba1622944c8d3140e49fea5992052511234e7f588068ebf0d3c05e83430dea144c3d2875f136a25d45348aa511a62a4c9528c97225a1fdc4068b910cfa0b1c3ca85732919234e4fd87a50ce6178481088d312ea26d44068b9110221e5453c85e928a21b6c30d48d392ea26d437c83a11c22203451687930f2a458c408843d088e2b1c42988ab10ee52cc1f491030fea1fdc50a864b0e8608448be836b01a207223afc34f0ebe280c4f986a311a626444a8880d0f261e54408945113e9234e4f9899112a227d42f48b5f0d3e3c8c23e88108ebf0d3c46993e911a60d3c05e86f50a261e943af896514e2299c8428c971d6252645c8948ca3a32e446e58810a1573e146e5501391d2172a3afc34f101a1dd41a1875f00ce49fa3afc0bd0dea144c1a788d30ebe42ac3519491101a1e543c9881128a20d0c5408811087a1a8ca4890851d62404ca148a13295e42de51590b39b963e0e3268f82a1571a8ca48880d0f2a1e4c408945114962904842901328511d7e46986a3069e02f41a186f50a261e94a48949927d21d7c5388a670d3e42145c88811088e2b1c42988e928c11d7e23088250f4a20343af877500d21d342aa85dd1fd34b343f082f90e31234e351834f017a0d0c37a85e120423fa41c883a107360e9446990b30cda19ac85590b7133942ce2f09021216647444ca48d39476275c46981df21bd42ae85590b7903e178440688110eea10f4a5881dd21be1274315833121a142ae4ae8a3d013a17a45af82e1187e1fb44088197215542ce2f090210d465244a4c880d21661dd4a4b8a3aa1671784810880d172220443ba9497147a30fc2f481970fda42ae42b80b110d603f27f4c343017a1bd42f090210d460d3c2899491215619b433590b31fd220345c88811216e1dd45388a3b210a3ac440f94b102c2372c5128153213552c669a9340a95f4824a588ad0a16f52643519491101a2e444088775087a514451e9229103e0cc4745849b1502404c9048a0ea167025404c89a5135209a42f490b310193fa670894990d4652443d2875f14e2298c51290851d623afc40688110eea10f42238ac715d2058469a806b053e42dc7ec475f88c21a8ca4886f910223fa4758875ea15702f41a186f50bc240841a790ab295e52dc51d8bbf292d52dea4c86a329221784810880d172220443ba949728a228f2a5ad10329670f84a58c3df02a6524a855c5e1204242ac8fb54af9c22526435194910bc24084a578a71144a4214758880d172220443ba843d088e2b1c57481611a6a01ac72b8fd9053e056c56f8956a95f118435194910bc2408437c87a5295e3ac43af9402a95f178481087a51fd31184a4c86a329221be45c8881108fa1d7ea299291143911f684293d4869f02f41a186f5069e11f45ca9331172a3fa41d08bd30ebd3fa65ca8fe9294d52ae1598744a7c710f42218a2523b3481490351c3838a45ec342856f21793fa63a591c3012e02645e98fe91339470ea4c86a329222e543a585130f4a470c028805512ce084c1608b3304d613148ec94ad0cbe198449388530bda20fc01f80c50c0219dc3f680b1022d47664b386a329221fbc37c9291227a4f8ca558a12a3872e543a585130f4a470c8ec94ad97a629028ecc51323861a8ca4887ef0df24a4450991d9099a1afc2bc8c3b14ed476628991c329562dac8ec54ab88862e6451551d98a26470ca4c86a32922))))) (q (q (q (ReplayFast.packedGroup 6 0x2f45518a0128ce054c7f994bd2019084e05c82130d022cfc9e351f7a56a203259fc0b90d022aac3c48b3f101946a685a867d15d2163c4758950967f02e410991dd27cd1a061098bd30172084c3408a49167e02f437a80b9042601e4a2891a924fe06c422d933328f146a605c8213017a1bd403c9451235249fa340cb9527cd084e05c8213069f0d3c67f8aaa869f02f45518ab715561ca4500834f14921a04784cc5914351a069a98aaa869f2aac3c48c83146602f41e08a7f15462aac3c48ab71d621a8c4e089810cc619949678445158e22541a78f4d05210d3e3948706842702e405e8a010dea084c50d8681069e3c249668a3323ee098a966cf09017a1bd43409289a6de52ea784c0bd0dea02e41098a011546286c3408079149225dc5198f0924aa35bc944866f0362056469c8fd90876060c3085289904a156c3cc85d70d0e1c6416592cca4ab46a457d923d0f321e6c9b49478a47b365c91e8948a353117422d94790ab61e649cb87189e1301e4a45434f8cae0d3c9f346818172084c50d8ab7017a2a8c3518a011382260437a85130f4a29bc78491a91532190c9ae8eb11a4e2e44406805715d21e544788ac70b9641b434051a9842602f437a80b91e1246a450d8a0123ef20448fb8049146547de2f0902123d2495440851a9817a02e45008aa3201b286c55b8a491d3a3ac45378ab70d4627044c0935d17221d7a784cf0927cd3fa68838cf30aaa47a2784c65714022a8c2f090211e12207ca4b87990f3651e40eb8e4a9e1329bc50d8ab70d4627044c08a491d3a29fc331935d1d621d7e7378239888a4f52109c0b9017a01e437a821326de0e14a45823914661d7c7844c3180ae2ba44788c309f9b1e4c28386de98632b1c2e58c309e1338445249209102210f41d58d8f201a0ddc0f181a125f6022c5e8475fa9164f9a11cd36f296a10f411c881086873dc42674239a6de52d4a45875f0f321e6c22e9478842702e455b80bd1546280437a8a6f042608e41a18a331e123ac45c886a315324d744e0898121562042784c0b9017a2a8c37a821304724f9a1a1c4111e1252d456883df0aaa0d0c0ac82a526660052784d33308a61154a3c42398bc2207c11c866d0cd651e43cd93be847317848109209103e5254a4b83370f321e6ca4d947884272804524823904262cfe7088a328427084c58b94b500d215542ee8bbf104a3fa258bc43d1021262e22e845b28f1254656385cb037a1a02109c5e1204252d4109866b131508e611c85dd20410d0e883815b129108e655b8a6f0cae3ac44e08213146608e4326864b15d2110c4e0898116d6203c3ca8fcd158d08e65a78a328427440c57d8b230c6e25242ad82a7206a0f940ac8f08817302f437a8343042602e411c871f0e9634d455292e3142a2b348218a43297a28b211cc0b9017a1bd41a1821326de08e45ca88d3132e52b211cc0bd017227ec4ba89b5042617d41a186f90dea1e9455294a31526254450a8263073628b46938239101a52bc5c888110f2a290c2238ac7159a10045f188611156191c3a18211062e250c1b5896f235108e605e80b912a20d0c10994a304c628b437a936f0cae2c5c3af8775101e10f411c9206962f02f405c89fb12a228541cd82132946098c5168a93154a25d44da8a43167e2b345f184450cee191c8be949e92a302e405e83430426528c5498aa500f225d44da86f526de25449548c971722204421e94b5145a3ccc323861121562c5c97d82b3046d393e14e930c92a302f405c83430426528c03c86f5070a27ec4ef83a515262a949b78a431c9e28b4a5a843d167e204205cc0bd0dea0d0c109936f12a22f4c3a5805900f2201c46986090c2220643148dcf077e422431c8ff7002e02e43378d6f22e22f46128838e92a302f437a834304264dbc3d28bd112a21f1c3e48d3523ee02f437a92e304c61c7c35194c1297a314c94454c1940e39644f654bd82a6105491b52e3a34203b497151f78c4a1a840bf860c92a302f43d286f50686084c9b78bd100f2528c94491f7140627e44a8826313da52ee8f48451296552be408843d297925464c889510a26325c8428f23172252341599461a34201aa8fbc0bd0f4a1bd41a1821326de2f4403c94a328c2098c3d2936f2512144c8fb8811087a52bca5e92fd29321a8ca4894baa97f00fc13554bda6de52aaa57ca2b295747a4a59546180f24a2428992090d461be4a4894991722204421e94af28c2271454d8a351e720eac58b88ab201a363c10381b500d62c6c7ab94aaa8c320445c890851d6251849f494bb9d6242145c88c972919518621e94af136228ac6e5816107562c5c0358983059a089c56f894aa513144c94489511322280c4fc89ef296e27341c28da1101a27ac3c987951cde4214223869f28a7349c56b52898d4617d4289945304c6368440687930f2a47dca489289148228245258d27210e3baca465289902210f435186f9088e2b1c4298861115623a4a308a9b146a287498a8e5916664a242bb834929661d141f48051062e00944b780d6a8c342147588ae928c2101450987f7042a05cc1b554538a260e1435194911722204421e9453296a421475894bb148226748558a20a9773844515899913a252de621880d0c92191c3c987950d3e5232a51c079017a522c37a4bd1817a1bd41a1821317a24dbe3a685552663) (ReplayFast.packedGroup 6 0x195c05c86ef017a055c38f87c70f9234d40b3895b154a29a4844912d1525059e0ab874d1a6a1d3c3e487c70e3e2b7c32b80bd01721bbc129816712b718e431b84f382f6074678b861082cf058432b84f32112059c8bf87f3208651320b3c16725961fd43f983f9249a074465b8a6683a3197c33086430c8e25944d2946882af074456f81572456195c05e92a900f21a04035919b289e24120e8c15700f22b7c37c865701721bbc12987a5129607444c28a5f14e228d43518b1d22fe0b140b3835107ab0d14107890d0fda38542bc89090e89059e5388a5f0d462c748bf82c5099628d44e289850df21e944ad8a9b0cbe19840b38daf1fae38220b3c7eb0bda40440f581ed22d2202c3ca83d5079a21340b38ed292b729c452f86a3163a0b144e286f90f4a19cc34093bf00d615e40b08e08929718e431b85550f3e18420e8cadf02ae48ac32b80b90dde094c0e8895b20c6513484e92cf26a6061c4a5865f1f0a190c3238965134a2834791885319db3bac5f9494b94ce26c44a583451dd64e8c67650638fee1fcc163906292b748ac03c86570d0201aca2786572336256a0e8c15715be195c05c81d125ba427631c863702a2427296ec6ef06a24b2c915865704a6252c32d865f0cc24f7c12986ef24560d444a58f850fee1fcc1f482c70e7a4b74989919ba3364d4e9998b439686004a4a5ca5514ce26c44b8894b0d46421426581e917ba2c7439f82192022222499dcfd7109d4b2e5118a25289a32dc96587f6a457006c915531384464a8a96ec027119251a2965c73d1446289451589591332132c706860523ab05c48e941d180f2195c340806b289e195c59180790d0201ac377895b03a21efc3e090898d2e1a740ed863083a34ccc11186ef27fa07441a0863101ce46224adc957004e245c464895b09961a8c8428f230cc61b0c85e82c527352d0e3cd93fc8533207c5a1415780f22b7c37c8657017a02e43d282b302ae26d45528a2d21122a4c32f8f850532475450a8c692086191c86d51d5945a25d44da80690566475432383892156321a8eac22d12a50a6605e8a2d154a4a9414c8c691429422651689b505661be43d287cb14d2422450a8c692086458432590daa1131f2c5168b2318fa290c7848c8328ca241261cc55d097230e44b94157817a195c56f81570f9601e405c86ef0c7250147aa80bb0c213d5631c8b23066a0194034807902ba3d549f781a9033e08843df8433093a0ef48448610a0c71fdc3f9873d20c6197c3308d5318d20fec4ca895528d1418e5158c691425354e503895913324d4a4a9cc4722cd1f2e034863916464b7498f91bc82af2b7c32b87cb017a02e43778b23066a019403490631eaa18e431b8d6d02ae156c8ea8d530bc6159c99d4299964602e419a8069017a1bbc11689530c7218dc0ab855b23aa354c2f1829926264cea4a9c953259e418e14e92ca92a708b46238221010e4da23e5cadf0cae02e43e582b30df21bbc12987a5130a297c5388a350d462c748bf8953121a28742bc8345041e1d143f68e151211254e51a8b2318fa292c7848c8328ca253a3e5cadf0172254c03286570f9618e4a1f8157277a475414c87168f97195c5918673066a01943d287cb103e3d5472b93330f821e6c34e81d700253d5604291868f97094c21987cb0443088414e82de92a7195c4a98c7d845a0cd40328069076e207c9049397278e31f41be8d5301e1254e1168657164619cc19a87a51e12254c14e8f549e1308b431c80bb0b29254e129803112a6255c01388c9006a418ca54490d930a297c5388a1d0d46132c58e85ff041e17b42f588311c2a3474486883f0c0a1d140688f08a8cf00f429153c7877a077c24f53bf930a271452f8a71146a1a8c2658b1d187617fc3f5901103d607b48b4880b0b3e1e541ea819517494e5e40f81d716854da64798085011200c401a8b4f04fa0edc04e4adf8cae2b7c3a79206a2ff297c65b8a7095bf02f456f865722fe4aa290ac555220d45fe9668afb0c7250fc482815924292b7e05e80b915be45fc32b9207053e4b2c32b9207069e0acc9668afb1296245401388c9129e197c330908526a7349ca34517f8bea195c96686ef0ce618e4a1f8afb240e054c0ac82b3069e48540138915122e23244a7917f25c6254a8bfc34f066a0a7c03c8681103e104c8bf8279093e077c07791bca5c71a8c566839717c61cf478892df1016066c22286df175e166c5d252cf92ae190c4a5500d887a0f9a56fc0b90dde195c56f900d240d4b362ae9333206a4c2a95ac0672501445e88b806aa01b0cd41a78b2315f60a7c03486a3201a4ad47aace5728221dd47aa52b5929624544a78957214e254a56fc0790cae02e4377827b240e1a8c34086730cae094c3d2829f066a2b7c8068afb25961f2a90ad035002540368f48b3f02453c2601e85730a452cfe16f9137040e088458e891684f701e413d86818bbe485213dc68104ee09ec882434f88320cd41a747cb922a009c464894f12a6255c1cb94a88d03440c903834f853e08b416f42139fd6200a05cc34f04261d2c3e380b921ee4f1a1a7c0b9069e02e43408a33156e02f410987cb0f8e1c7c55186f51a6a2cfc54c8263225a4b8c5374b3f946631e45248a0103ba3c24212882a8d0302e41a780b904261c7c50080bd15461bd43a78d350e9a1a049718f088d03)) (q (ReplayFast.packedGroup 6 0x2584775847d295628e24acc6f902ae02f405c86ef0f4a31f44ac8985138a2a9452f8a7122fe28d43518b91163a0b14408843d27963ce465b88ab1536384c3a2495998fa055c05e80b912b20d4437789b512ea295c5348a2d1022384421e93b9196e2a4c7099428996f3b2c769495998fa0d440ab86a31c562e444ac90851e46524440893e9196e299c5128e2d9db642aa65bc811210a1a8c5ee873f08fa50a485b49599c5631f40ab80b90dde3b2c65b806b02c22e4440688110f2a10f476989591c5a28924acc6a3099642145ee89af29221cfc6e58958996f0acc5c8880d10221e5421e8cb712b2384451d895d133a42148594959944a25644cc847d144132de19a8cb69c571a8c63e835102ae02e43778a231c563b2c7088811147210f4769c339076e207c90484969d97177c8104e2b949e26844b0924d14aa2d3c9ae9428996f0edc211881f092d31f605c834f02ae20344088775087a4ad4a5a47c9882244c213dd24d252229520abc0bd02ae2a8c13d8aab20222ada13dc157156e195c13d8c7d143632dc51987c90c722c8c31b855500d605340a8894926a61c7c82147c9817a195c3e44cb78cae481c3a7925498fb09ec32b80b90dde02f463e8637279a1554a304c7d82ae02e432b827b0d0202f43e4c74f0f964f9a340c34f240d09ee0ab8ab7017a2a8c05c86ef14ba29bc13d868114363bac51983f709961a8c3fb864b0d86270437c89811c551a060ab827b146629bc55b80b90dde297405e8aa31382260432b8cb715321f240ab80b9017a26044e08aa30dde297455b8a6f04f628cc65b8a990cae31f49158680996f1a8c9ae8cb70e7e3b2a340c0790d0131f60ab827b27ce02e432b8a33164631f45248f091292395c718c775190509ee0ab8a6f156e02e43778a5d017a2a8c4e089810cae09ec50d8ed3153238c43e4c7c70f92422469a4e319c62481a769c6a326ba190c3518eeb15bb132c56e4e31a59a286c05c83351c62104c5248ed317c5306e30285ff01a6306a769d2cd0c862bec54c89491cae4d4c3df87c102b21a740d18fd884f7055c53780b90dde297405e8aa304f61c7c65b427b8172055c13d434f8e9e0d3a765c65f0cc23e148558bf3269e203a718c29f226e08844a446818d0201ac8cd944f129138ae26586a322c2083c5f98e1511be1fb41a48ae109f23f7c258427b8cae09ec9f3416781e20df20abc0bd01721bbc1298157256e059c4da897507ae295c65c8a9e82cf055c05e92b701721bbc1298167130a27145568a5f265a32e642388e515c60bc42cd85a309f2066c42b88a516622fec16fc1f3048d059e0b38157017a0b7c05c47718832502a16fd2b70cae1bbc16f8cb90ee2160431b4cb98e3e1fd43608207197240447698a1707ee28ba65cc06924050b7e62986ef1d960b7c65c8e310e52301c3c48e2b15c61c1c1e289989c6317d437789b912f229645178a171db638c419c8a451c1a4b8a65cd1a100d6404430880eb145e3b6c7b3830f067229149e19201197211ba80ec3f90fe93d9e15086570dde418c11191bf12310b7e3778c531d960acc19a909d1c621ca489a8c07040e0fa416f82890e0e202c5714e31937225e452c8a2f142e42147918f6718d20d141fb908512f226e42fa86731c624b8c78887d3148a38140b48391073a0f3c4f0843d20394276159822d2022418e4dc8979145e421479190632626197c3308f8515ad418e52c9459008e29ec27f8b7d047e44ea765c657202226e44bc8a59210a3c8c765863915f618dc9cc815302b22464035857d0a9a004c197824920c6285c7758f671c6325e44dc85f50ce64b8c52292e10eea38c2831c2230c2203ac023913a9d9740447658ed2a023195c3c48bf09da70acc4dc897914b2285c8428f231da63d9e989865f0cc2514a769ca1712f226e419a82b30bea094c33992e3148a104c40f93c713c20e7453d86630cca13fc42b885316fa2cc45f98409218e091a765c41915bf08b48b3416782ae02f495b80b90dde059c4da897507ae295c54f8aa514d2211c4728bb115c60bc42cd84f90336168c5d28895114a190c89687f70e621cbc80590ca82cf02f40ab92b701721bbc56f8167130a27145568a5f14e228d48bf884711ca2b8c58e84cb182a1cb47694167a56e094c3d2909d02ce4adc84e935d06a23b2c96593130cbe19847c291c5225a26e44bc873f28d13b2e1a8909d256e094c3398ecb226a301c65082c320c53b2e339909d256e296458e8bdd040e0b147b34adf82ae02f495b80b90dde094c3d28adf130a27145568a5f14e245fc42388e515c62c742658c150e5a404256fd09d1d96059e0b392dd0c86296450b8bdd1dd62b7a765d09d26ba0f041a892cf26264714321912d137225e452c87f71c1a132c8ea8ecaa6272a544d88e2aa59f4b3c96ec72917ba268471552cfa6ba19cc4dc897914b23c8c58e8bdd058a4e8c9ce4ed385e207ac2cd8e951da63ce27b3c351256e094c7b39063213b29ac4d28e2aa0c7418c5ee89a11c562962831c64d26ba1ca43f889b914b228bc5f9884b27463c8c58e8893110e3ebc10c834b07993d9e6508c472766296453583b709963d9a808c2f103d63a542d18ed39d463f5a56fc7290e7a1fc44dc8a5914d6132c3268b9b15d2256e42088eb007a43020b3cca10fee29645358a17163a132c1b0860482af) (q (ReplayFast.packedGroup 6 0x4d0c7414221967a0ec483c41578e964b34903841f066a0a7c1108b3f226e255a041c0bd0f4a02e4377815701064eb41ee92d6922b17c43f643dda56e094c1ea8b9107ba13fc66480f5005642147c6827b1ece3c8c4728b7d102208fc21e8197071e017c03e8ac707220eb452288a115d243bc94f840108f305bc45443dd99fe29ea1eaccff14b109ee39f86c101670b0c3fa408382ae02f405c86ef01662a8c52e8ab707aa2a640418a330d462e444e089811022304c716408387aa02cc13d815701721bbc05e880d10221dd421e83dd02b62bec6b790c908f206bc04186330c110f766cb923d129234d42ae8fe487ab02e4059815707aa0f745194693887a0e3a1eec80d102238443ba843d18fa29221eac0b90dde02cc52e80bd04f63b2c0ab8aa308f20f5450d86a3172227044c0880d10221dd43ca843d0c121a4c5248447109a23ec3398ab70bea304c5f18acd0c9e1c7c0b09255122a01aa059c27b02ae02f405c86ef0f4a02cc4da897514ae2a941ee8a93192e20445c88dff196e28b479c8dcb10e20fe43fa871f057601e453c940517ce332450a87eb1e524ffa65bc0bd01662a940ab80b90dde295c3d2827b07ba2a4c408843d101a1e543ba8975136a37fc5c885f504a611e465b8a1514f23fcc5f38a4320221fac20083971a562b321eeca5712ea26d43398a7909fe332407a8f8d10222e445f38e5d0f2a10f40cb88170fce1fac2f8884d10ae1b8c418886d047e07ac77d810d02260e3c1b383ad142902ce05983dd04f61be40ab80b90dde3f7c9f48811087a1a8c62994051aa640849e54d5397221a8ca488811210a3c247168a07144e3bac66481971aa5408654084ff19922df47f6c0f5047e017a784ca2b1e12284a7efc0b302ae204421e880d0eea0f7413d80b91fbe31f49e54fdf9d9619cc408843d101a1dd42fa86f904a61e9435194911ece314c7f68c7d210a2e44406881105ea3aec7848eeb1fbe288275dcebb140d3fb6304861101da34d40358389122b0cd499a40b3816632dc13d8157017224543518c531da620344088775087a365c4a7815b15f63f641f08d6f21923fcc0d78fed087524560598cb707ba09ec0ab80bd01721bbc129880d10221dd421e84791fe620343ba8811087a4fa46cb82f50bea1e9435194911722421448a8eeb20213fce37783391fe6182431983bd23d212540968610a02340447988853088e065c6648a3ca0233f7c5204915887a2454507815b223e33247ec855501ea3fb40354ff38e9a155431e85890e320f6c3e9937c922b2454769c55d1fca30e265bc27b01721bbc05e8479280902ce1ee827b02ae02f405c8ecb07aa1bbc23c8ecb196e28744e289850ce61e94406881117221dd43ca843d0c12189c3498a8113ce292c27f8cc9073a111c30d88170166215c72e810d00c620c265bc6ef08f21824313880d10220bd43ba8ecb0ce61e945c890851ece32dc7758ed29ecf026c04a89a909fe1482769c43d1d9619cc2fa94b307d21fd43fb871f1e220584885806a996f1a8ca48843d04a6265450789cf09fe33245be80f5032e08fc03e881700be22840898111141252cc34f83e9115111e603c8f171fca34d21eac34f07a90f760ab80b90dde297c1ee84791416288c4d089610df22e4478444798dde288c4d089611db62e44408843d28ba32dc52a8f852156191c79943dd81721bbc52f827b02ae1e941ee8a0b08f229548428eeb1a4e268452a8961172220343ca948c88f31bbc5058a5f0d463b2c8428c531dd619cc5058a5f134225842fa82530f4a2e4440688110eea1e5421e86090c4e27541ce847914721a4e19c881f23d2126c34981dd296111e62008f6687bb1bbc1a783d50e9a3b2c03c940487ab52d488b806b07ba46847f9807884f71be40ab80bd01721bbc13d898113822a8c52e8ab714de2e441ea8479143531f61d883390dde3b2c40f849d092e07740eb81df00d652c402382d90bb2256613e824d00fd11e626586a3163a4d747759161041e2fcc42588df1c2a151c3f68349106213e425843d5956e29bc1ea8a6f0d4628cc5c8935d1db627044c088111c2210f48558a49196e2a621eacab70dde29743518b9109962c749ae86bf058a1c7c4e08981101a20443ba8795087a4f5491e931b149109ee0ab80bd01721bbc12987a512b209ec23c86f90d4631f44c28a5f14e245fc51a8a1d163a0b141ea4c7d8df231f45c88ed312ca26945128a0d1e130d141fb908518d23b6c4088f391b9622540b9816906d2083c1494ed38d462e442658b1d210a2f744d7949110221cfc76990b3140d31f64b089a11446293c50590851db645848e8490d98261f9c8ae427b8dde11e437c86ef04a61e94351827b130a271452f8a7122fe28742658b1d042e083c48685790e8a24244878e15267509ee35186ef0f4a31f48428f2329222e4440893e904f63c240918a67141a28ec64b8eeb12493c264088b91210a1a8c2658b1d17ba0b1423e8ed32852284a13dc27b149d31f635186ef04a61e943398ecb210a3c8c5c8880d102231f4a4887751e1226940918a0d14763bac7efc401072e3d9e5f184471e223c5603e816f24953c2621e90850d46132c58e8bdd135e0b1438f847d1da6282419c91e9103e4b841ef849b0bb20a9478a4ed3a2c2083c5f98e150fda38ae1ad860298fb293c505843d1342) (ReplayFast.packedGroup 6 0x2a745398aa70d4626244e486ef140a0e8416492770866191470f8bf31096218c73d92d30416385430187ed069a140406a84b1038a140c2388ef788822b1a73dc4c50bee1fb41a6834b15c133f681e8389010602f467e8389207a108420f91c101062bec48d91e30ec201e420e80bd0c723e0431b8ccb07b60f640ac86f50a9a1efc3ea946f246533f68f187610842107c8e08afb1236485455c841d2886293477b91dd153910ce4c489c90f4a144c3778a05074249dc2198e7b03860fbc3428cfd08e139ee5f98ae910a623ac0de94a08b832a745398a37149a26244e48a1f28864cfc1f583451cea25dc5fa8e4d0dde417449d820f14c239ec2e08c1a99fb110467e503d8712404640187c7100d3bde50f8aa7155e26ac4e48a73182a1c4c322884b12a21bbc6faca61099637d24a8ca1f154e26245029323042a13142fe8f4906ce0d244184713955e2a9c60a8a1f13561a8c4c489c90f4a1c4a3e5cb990f8e43da389ce7524da29843778a052646085493b84c50866452c3518bf315d2249c46b8ae111d6254432e937288671e2c36f859b23510e2604180bd154e2aec3e583e9180e2abc77b9311207a10cc3fa871f164618dc03c83890c220a843ba871306e251d448d4ef795760fa46038aaf1dee0b749034ef795760fa46038aaf16462bec48d82a726a6056422e83e68f97020c55d8a4d017a2a9c55c89c9202228dc1f88c79180e1c7c6bf873d0e7e40f42fa8639027e1f2c54e8f8517e6212c574889310c6227c3e18a1f288638e41a2836524923bdc14947c38c6e155431c8b2300f20e243e187130c220a843cf930d12351f2e03c87cb129540f605e8083154e2aec5268a3718f21cfc39e83f1180e2724539916317e6237c53986a313122a0c6f28c1916520d341a5854715c2131428284b0a023020c81080bd0106404455d8d7f0fea05d45268403159a287c55783c1154e1a8c4e4903d0c6e418c2a18a9d16161c2c36086470f1a07b471e50638bea02f40418aa70d46272433992851e22304c530503da0222aec1e08aa70d462724539864b17e6224c46f9063155e2a9c3518a0524ee40f2831ca73157635fc553904d8dde2f74530503d9576192c5578d7f154e1a8c94a84c50bee377436081ef05221c1c385878b0a89408657d8b2312360a9c67983e50352054c69a9352a0232aec6bf87f29fe70c0c1f04fdf86621e6c7454f7f80b21ffc5b78cad02fa499a784c627268d3bce2db80c69d0700547794d9b9a6a1e6c6cd4e1ba3d2114c24d4cb99c361fb21eac01701e1055e1db822d04f9020e0ab8083155632e405cc65719fd020e05e8157010602e465c86572576195c9eb8657256e1fbc37787a524162f4c87b91dd0f8e01e45cc88070c220fa48f180c10aca0f549f48cff2922291450b83971b2a018c0128349102220345c88447088a46c45638f7f217932e60ab80b90dde02f465c92d6983b0d141078add183a1fb265cc1571e1202f405c86ef01064adc1298fdf1fe61e247418bd30c724f3c66586110f8e05ec98f88071ada45c41f49491108e33fc11f8cb9071e025c04c899d072211da741c78929223a0c67f4ff382ae3c240418bd31996206489f4fdf82ae02e4377808314b233fc1ee881919953c2604180b902ae2bec78486390c6e332c0ac87c70f7e1f54403841f23c60f6c1ec93990a9a33fc48c946f00253c2604180bd01721bbc0ab92b704a647741ee934510163d9ca488c81197229ea741ccb9134a384e26589ae9aa703042ca4d2b912a22944cbcfd517f517062e087c19082519a110c74b00f2234c87a87d31ba9055e0ab8083017202f411087c11a5628b23e0c74b00f2265c03380691baa1f0494042218e9601e411088070ffe18443e987bf0306375403582cf0e2d08863778f090e9601e45ca8e130e9608845128e11297228ea110c74b11a620343ba86f9284208822f1c2cf100d088640687950eea4fa45c888110d4652443f787a50442178c0c38ac710c222ac7418d5328ba0ce49954f098e9601e4408843d24fe384e2aa85890fa61ffa695ce111a5508862f18811087a20343ca877517224fa435194910fde1e947098e111e7221844558e831aa6088451c4e8394aa284c59f84cb1cf5384e51191b917ba2c7419782c526564fa45158a251442384c85a89249cf71fb482686c282af02f404180b902ae40f26ffc13f268534ae5e98a42996f0fac1cb846e82af195c0ab874b00f218e431b880716461ffc30885550f7e1e7c9f7841f263d055e5ca86ef02ad31f65138345141d2cfe515834514250f76528865b14a9055e35186570e961be43f787a50c6e055c1ee8555101e1b7c8b48f671902234c63e82f1141e29dc58e85a3042e21844558d2a82af195c31b85550ab6178c3a588d30c7204fc59183dd0d46055ca4886f90fde1e943ba880b0b3e1e549f78cb70cc237fc2658b1d17ba26bc162884d107a2b1c70f886512222cfa6ffc639027e28945068345268639ec40d8a3a9aa71a8c58e8bdd058a34ae70f8b3e996f28ac5098ef326860cbc9958a4098fb10f49f1822114752cfe351949109962c745ee85ff0c0a1d142f68ea300a617048bd820f0a46045406a43dd8cae1a8c0ab94910e961e944d08a551446197c33086370aaa234c50583450fda0f7440584490dbe20f446e84ac87bb0d1431c813f1cf6)))) (q (q (ReplayFast.packedGroup 6 0x170451b8c97280a287c1a28eeb0fda3cc44378a8315b2332472e85f11e522b840f993fe8b832a9c3518a610cae2a0c56c8cc9047e03d4281c3b108a20e3a219c64309962c743fb8605040e0fa4060836124f2287a1e3c0ad01ad0bbe04180bd154e0e2432b80910dde298413a8ab9153a2aec3518a4d18a626244e482ef143e510c2008eeb15062b645f38e5d218e17c49e942ef954e195c3778a6115761a8c6098a4d280a2a7455d89c914e6190c85a84cb17c6310c7fa884b251e181443182a18bda035213ac08301220e2413a866b0cda48cc3778a61150613fc32b862101ea159a13ac09101060e24335866d24660cbc3778a61150613fc55c8abb0cae02f455386a3149a3e346298be70eea1fac6f28275143e510c2008d9484eb51643048047266a1c7c1d68c688123020c55d8389017a2a9c35186f5140a144c0488a3704ea0a8413183c70bea314c75889830c220bbc076936f1a6a30e4904806b1ad60cdc72743c7953a28dc539864317e21fda150caa70d4619ac33685e12466140c150831198a6522a150ca83131227245398de50d461fb4758935d217a0d3460e84c50ff20fec18842758106024451b8abb017a1bd42898a050712195c55386a3157227243d28a4d07e238e43fb87f5143e1cfc6298275153a10cc1e3838513d109d6a458a83146e26244e48a731bca3072048c0bd0dea144c0418a0515760e2432b8aa70d462ae44e4809104ea2a742e085f50542287c10a839b1cb21cf439f86c315063dc46978d0e85432a7423083c10cae2a9c35189c906a2104469c8c531d620a8433785ab0b661f0c6bf8c970fea1fcc323840a8f873b4c587891a8b830f041c480bd01062a9c3518ab914e6190c6298ca1155e1f0c50f839b0b811f0e2088d390f86054c0ad8d3518724d4c48d47c3882248da13ac091010602f437a8abb071219ac336881f0bc248cc2818a05154e09d462c8a1e8a070cc438f8d7f0f364b8213ac66b0cda48cc2298411075609d2048c0bd0dea144c0418a0515760e2432b8aa70d462ae44e487a5149a0e846298eb101222a7421983c713d20e143148a1f080208541b580c10c150f1e62181c50c8e19241e386828867195c35189c914e64d7432190b50cfa0f1e57488eb0b96164c7e44091949a2aeca45866b0cda48cc5418a050cae2a9c3518a731bca30fc30d850508663b2c0489103078d0246553935d140a2ae41d089891392287c62b8be30bfa0242219caa70d464d744c489c91afe458c3f680b106210f1e76582a507ca445c31a81531b350e261c48bd3017a020c55386a31576140c51b8433078e314c3e18a1f20861c7c6bf894b225e3d523e1c0bd01062a9c3518c25078e1bbc629940508650f1e0418c25086617d42818a3715760e2405e8aa70d461bd450282630a26314c758861101da0bbc9b792090f850bbe54e8abb1f0a27246bf8aaf252a1fd43f986471096233c17784cf0e16129c1e387ec8f8734d43e14d0d8c5231324c1c3ab1305309621980830a0628dc55d8389017a2a9c55c881f21e21bd45308c25143e343478489e89a1b0d141fb86a3131227241ce87ed1826473c69b8bf9163e2fcc1078ae10bde2a0a612c81f21e2309490484250bbe1a740eb9187279a0a82634c6a30d82343456c4c25903e0edc19c93970532125c0ee845728160ddc919806b263e153431d44338106140c51b8abb071202f455386a314e6309454e864318d21fdc2198a1e984b020c5398503146e2aec1c480bd154e30943778a6109962a0c7798d0099fb01ac11692ec984b207c5398aa70d4626244e486f5140a392c0ef89e9150637943f6935d1d620d2c60e93a91866131406787d317e5307635187ed06960d349ae864d17e6237c73d8ae11aea24da219c3e917e21bbc1db843297e32a745398f85154e1a8c9ae89c907f22fcc46b87f313121bd45028513294a4b4c26287d304820d2c7a68b7d204a16742f485088fa738546128ae08a07020c55d8389017a2a9c3518503143e30746bf8aaf25921f4c37786370a8633f45f84df5873a27a25f8ca61154e2aec55789ab1afe0f0435189c9153a4a5426486c1041e2fc4693870b0f1a38f267eca61154e26ac35189c90ce61fd42048c131e22328260ecafb20422c8c8f4891b15bb1d3490a47d395762a9c6bf904d259117065538ca10d464d7450f898913923bac56e8a610dde281462b8215098a24847d045038782020c55d838908c202f455386a313920d442088503204235fc55785c1250a2a743fa86c105864a5465085750c92102a2e0caa70d461bd41db918106e9140e1c4841106a20f040418abb08c202f455386a3139229cc8108d7f155e4d743608ca1180e0b0c326840a886729848768b1c8713020c05e8aa70d460e2481e8cfd146e0fa455c8433143e510c1a28e3906ca28140608c53239e184451b8a4d143e2fd43778a61131227245398503172a2a742e086411839140e51b83451312272455787ed0bf249b2219c083017a2a9c1c4903d19fa0fa45268ab913923b947f5842d085e2a743b091c100f210cc31c8611054235b406080eb263e0dbc48d89e9030e45c40f483a3038a045c23b847105ce0e3c11f8b7d21162a0a219d03d07123fac04180bd154e33f43b080790ffe1f4c2c485430aca08845578ee5153a0d4451b83e9149a2ae45398df50593) (q (ReplayFast.packedGroup 6 0x46143fa40238ce6020c0ab8ab5017a2a9c55d87330d4627246368b670046287c10b85c08047055c55d80bd154e020c55a8b6718da19cc39986a3131227241a8802308c21fd43f982c302ea15d41578f108047055c5418abb017a2a9c0418ab516ce081c3518c530ce61ccc4c489c9262e1bc428986f304a629344118c790a5e28dc5398de526ba2ca401189e90746458c13a8c3f0c3603e407b892518ce083483f492597e62ba442988eb0f0620ce2e487ae84eb19cc289865704ea20bc0da8e4a84eb2fcc57488ff108219a40208b5480470eec315804304ea195c61f861b01ea13d4011813a84eb18ac1dd8275220917063fa87f308120d5c2ba902b1e210abe3fa87f3058619342058e7b17e5055e04180bd02ae0abc23ecaa106231dfc954880c855f02f404186f10a26055c15785150b810abe4de897d15662a5c9618a7d0d46421464b827b1f9a3c8ca46427386b61b0a0f0c515152d055e04180bd06222a843bf880d062202f404186f30de2078453c8aa515421dfc4ba89b50ce6144c32b8157142a09cc4ef82af0c4a18e46e7860b00f21c7c3f9847d0fe90abe8418663136a29a4562916117da43ec3258fb30f6909ce552877f14f2203c21e83bd0c56010c0ef813d0276195c13987c301d201ac19984950c7247a40d3931e84e7285484186630cae2b1487d869902cf16dc3da4157862202f404186f30de2078453c8aa10efe055c0b386250f86522c30692fb09b20394482416795422a9453c86630cae059c5168b491dfe2b120b3c3b7082244541578afb02cd055e1db945903be18ac0218a69027a04ec2f480c101ea180c90784bb09ea203c29c8157087a176c1399209092911f60ba87b10f5e203c15f90fb0ae2464a188c1e1010602f437886f308fa20cc559877f16f620540488925187e0c445384925887a3fb2419c083017a1bc418888328493092492048338106088423e8ab30efe27144c286a3017a1bcc1298b8316f6166c04885e90cca1f1a3e5c8fd0ca5055e31581568f8f203c3f682f103ea20ca0abc3b703be010c09e853901ce16dc2ed87b500d60c3c0ab447d810602f4378831108f91f0e271948a88fb0784041847d08c23c8c4088b91044214544be89bd0d4602449788c3f0c361fb40cb80b1289511f604182210a2a26f433990851e4611f4351880f04f64e8a23ec51512fa26f43518793012209ec9cd4389854e08120f0c083017a4c5c37881e1071211f45508a430efe20343bf8a93154a25d44da8c67101e11147c3949e8e27191c3f9447d8d2614544de897d148e2a5c23e8a19072e38348428e6f17221a7c6938f23124911f628a897d137a1a8c2898e0d296e314c1c289e28713078404180bd0de611f41c48aa51526290c53490a714290e2604181e104420e24349cab30b831dfca3e447d88fa26d44ba8aa1154a2a4c52192a50efe1fcc633880f101a1ce4222949e88fb08841c48ab315361dfc5bd823f00b64b1407a8815075a1a4a1c4c515137a25f45238a971c1a2e4423e41e18106208c05e86f103c20e2432b831118ba2a82188c6a3062114be31294590c1a1824076852f1e390e269e8948a83c3020c05e81e10cae0e243518221012252447e6847d8d4620344088f950efe1e544de8ab304f611f20f0c083017a0e240f08083104602f498b86f10442392c0da80910d463f34a4885e90fda170455989c5149628743bf8b831daa0d24407880d0a0a20b422285a28b831a8ca488515210a3c8c13d89bd148e28649ea839724750b261cb89ce83c3020c05e838901061a8c1648823017a1bc437983ad1c9605fc0f093110bb60dd480282070aaa4c1436041e182fe17040f0806a82ff05fc0c0837683c3019411681e121fe32ec046819f003218eca2285608b8318ac02181db03aa1a5c03585d5045a0dd416a8958886727444e98db113c50b2604180bd05920e265508aa514861dfc53c8a690bd22d7c633880d101e111456242c98d4602f404186f30de20b241f491030836176c80285430aaa4c149d793190e0a2ab2164cafb05924c1492786c1087a081c1f0815325450b2657d8b2328aa088c15392a3250e0dea157c22d04464e6457d945484eb176c34b422194da1454538409194fa1454540408381222f4c04182210dde298404883890cae2ae413a901107d23dfc3e38079055e287ca218d950fd62f9c54142af812209d48088f7f0f8e01e440c82210dde501213ac08304421bbc53082af071108860488bd3010602f455c838901221bd413a8a9d0a26281432b8aa70d4626244e48a4d0742314c11085f50c22404430480c107d22a0c31489e9038a39f44b78f570d06047408b819705ce098412d86c30dc23dc42c98e01099d088605e8083154e1a8c55c8a05149a024437a827518a629cc2198a37267e25dc1109011155e0fa47f58c1505921d842ee85430b1110ce0418a4d017a2ae41c480910dea09d454e8a050742195c53990b5154e1a8c62987ef131227243d28433143e315c10a8e590aee131438986f90b822fac21e94028e272ae45538a050d46287c72c8c570aee0e844e48aaf0e2626ac4a8884a8b83514493f44338f96024213aca05154e09d45e98a4c85df32b43ff42759dca287c40c897721ee28da048c3890cae02f40418aa70d4626244e48abb01221bbc5308275153a314c177843314e6) (ReplayFast.packedGroup 6 0x1ec471b8b7b057a024c9844533932a144c3398977141a1894a45853317e125de35186c1217a1ec43d78b83099a0af4219c58f1f690bae9d782530866310465282eb14ce275c4b289a514d6048c1ce8a2518022fbc59c8f391c922fe45744433a75e28644ca8a13142e283468e8c15128e1ec45c1929d15c6413c83890fb114a168a0abcad9024a008c05e80830de6094c378807908664adc9d7851312ee319c62181570c22373c8a0863882af055c9d78ce10e42251c3d785430b6e16249774ce196f652449d789e1152a29ac1ce82eb01a2018c9d78c9918ba493c82786750cc20bc4a1c8eaa82af209c6f6815698874ebc6214977a75e144ca458c67100e0fa40ab8939903a1ffa0abcc41275e3264a488b8316f625dc1ce90c71a6e055c5cd84c518ba24e49274c41a75e083453684611881319e50c8b77142d0bae64c949117062dec63389e10e4230045868cff15c639d404984c505d64252620c9bd12fa278c554839d18822032652d3af041a3264a488b8312ee319c0abca3b02ae29aa633c39d01a22f940318ea318ba2364256497793a6055c4f0443380f202f404186f1086615546338dd4886702f404186f10de6094c011812515b201e49778433124a46b2219d1ad0d46522ca48880707d2478c21989770efe2dec64c8ba3194a288451392e915e63f343e34ca5868a32924bbc977143132ee4de897d1432278c54b8a6d14620e7406883450fda32e41b285eb0bda083c10b83f5106224ec42586410c09329682e902c983b281c1ce89d097fb06bc3374bbb9b7a28ca5bbc947186e150c60b4ad9817a020c3798ad9077a1bc40218bfd16ee1c7c6704b77983a2ff43bf80bd01061bcc378802315b22fac1de804316ee18a45bd8ca5047e32ec3908a9514f6196c1e5881501ea10f402f4b77810602f437986f100462b645fe8c1d00f22fac1de80430c12335c5f8872116ee2a5453d85b70cb62eec1e54cd794d6529c67f4c1d97fa02f404186f30de2008c56c83bd0086307429a853116f608fc65d871f100e375459e4cbb8efe33c458d4ca594ce31a66068a62983b02f404186f100462b646348bfd017a020c37986f10086307438f8bf097fb020c05e86f30de2008c0928ad917fa2aa45f592c319fd2ff65fe8c69967a00842aa80790b12319e2e8945a97fb2fac5fe8c43a58620325fecbeb152e28644be89bd0d461e4c3ca8bfd0c5229b453e92f11b5e0f2c403871f15a61b0485e8161042e24ec57480fb158d2ff65f58a97077a010c4038ad303b204f409d80e901ea29b41e58a7c97d70ef4021881d03be18ac5e48e4b0cd619b49388caa95b32ff45f58ad927e92fae0418bfd104e2fac1f480bd0de6094c3788513024a2b6495b820d275e008c621871f05ba333c218806b1606161c88f8c6716363e041078217194a29046348a44994b144c1cb91690f5e00b4862809b1706055c53d858f152a29ac5798eae9887020c5fe8c4298db18a43044bfd817a020c378862b17d61bcc129851315b24adc10693af0086008c5fe8721148a2ddc64185db23c628ba5f5c08300462fac6384c69a33e28f2633ca13142e467c5074c398fd618025f5cc1d0e3e02f404186f10de6094c2898ad9256e2ff41064ad9804602f404186f30de22b645588a4917d630e44138c5715e21ffa62bc77f12b130e6021862b18ae30e45694c578efe01e449291e312b13076403802295b32b6460e871f017a020c37886f3194a1dfc02187b116f60ed466b4c1d81063074621c8270ffe008a612c2d905aa09f260ecad9183a02f404186f10c562b645f586f3008604940118079124a478c61284311873076c0c183b50279309616a82d916f608fc8eb4ad997d6049401180bd01061bc450c86a318a6309441387ff15a62bc40c1861115b1309631589770ffa2b4c57881db14621a6c32b8fa892ef291c49291e312ee28c25f5c02301062fac6384ad9948e286456c83eb14612fae092802301062fac4038c1d8e3e2ff605e80830de218ac379804317e31dfc3d785b716ef1a8c3bf8c5316ed2fae3f78a4714321a8c5aa88070e3e1b0485e821717d628c422183eb068a3ea41e786571d252fae0ed8161137a19cc0a98185018203a453e8a6d099a42646194b5595a6201a56cc9bd12fa291c50c8a6d14621a8c1cb8443068a32e43f6820f1d4640a465b497788860fac1a2901692b3320c519494b840e25da101c42712b104960118125084e02f404186f3076e201c38f8bfc824b008c041894b104e43d49d790f51006107489f8f6104064bdc092494b804602f404186f10a261bcc129894b256e4ebc1068ad9083a203c7b093c3161f195c9ca894695b34adc4ac4ac5840e459a4c1d2a3002e056c696494b817a020c37986f10046252c03388d30e3e32944bbc42f22cd2566403871f2302459a4a5cad300f2252c40349518c560eec07381db1a85252e87a8feb0ffa24962ed8dd484eb201c99080e715a508369d789bd12fa291c55490dd1019055e86e8cfe804702f404186f10a261bcc0ab89c9154e2ad455d86a30e66008c54e820d04ea287c36082170a5e31b22e0c2a7254d14be3fa835720650abe3218c6484eb2ad45538abb0e661a8c1db9273040e1fd41f48374841b055c0418ab5017a2a9c55d8733149a52240ab8083156a02f45538abb0d461bcc93982070e66))) (q (ReplayFast.packedGroup 6 0xe6c4c3494b9ece2682482c013002a24123e5c72d12cd08366508d75180e1ca489a857507d205d416183df17e60a2446f870720e61c2a101c383155906ee5138a2325d22f9a092ca57175e29e2087c3451b2903be0ee869c817b18e498f86108107157408740238106049455a80bd154e1bcc12986f1041a2a740dd84610f962abc4a58a730406008c6678983180212ec3088dcf01de3fdc31e80192029260e31491190c12161c935876d08a2501a011c1250406287c01180bd01061bcc129820d153a06ec23087cb129629cc55c86f100f2201c95686090c220fa431480c11bea4dda4a5cab5155e1ddc55387211312272463f8949264a1ec441b84c5057a0c7c0f5889d113e2b844428e1f1cea08623e5c1bb08c204941068a9d017a2a9c3518083156a26244e480230de21bcc1298203143e1f2c38f8ad302c2252c53989830d82085c4a48c530c22373c31c8ff70cde061c6c987af0f6e1e04669498381d244624a5c6a3179d25263c1916905ca1ec23e5c1bb041a008c04180790f9604941018a1f041a020c55c802314e6252c4f480d1073a4ab44a446c58e6a1b145f9494b840606ec05e802301061bc43798dbb077a010c03c92ef100e019c6ea848f0a6a45124a4cc3526ed1b1603183671c2a1af4301447f8f061e9c3628ac6840706ec09280bd154e1a8c011808304061bca0ddc125041a2a7405e8aa70d46020c55a8ab900461bc428986f304a629344138949155e1c843bb81bb143e510c60086c122d21ebc103820f047e17143d88c5b061e0c54251847f1312272428982531d4a27a402191d683772ad45578777154e1c841a88c7f0f6220dc18a831b03d608640dd88829293293455386a31312272487a8a1f2886314c3ff871f15a6223c36090bd02c228dc1f59377018224943088a72924b032c49d48bd8e6a306a106c0bd024a2a9c3518083156a2ae44c489c900461fbc37886f30ce622f45f5881d172627a450f8a83073a314ca458a731bca03445f6891d00c6249455787210eee316c41b820d0f6205d41728d37133d249633987ef16ba1c7c5698161041922f633980bd024a2a9c3518083156a008c37885130de6094c5268925155e1c843bb89491296287c3608c0122d21ebc107856f1179252e5578ab5154e252ca4584bb1801252e55386a3129628dc5398aa7156a2abc39086a313122a0c6f29325099a131463f87ed1afa07bc1a68b291b5615124a5cccf154e2ad45578721083a1b04103898292932abc3bb8721149a19cc351851300f2522c5398949143e1b0460091690f5e083c26688bd8f62316c18a88bc92932abc3bb894911a5249609280bd154e1a8c0418ab91312272401186f1124a1c7c56981611296287c629948b14e62f3e21983490bda1fb24a5c023017a020c378812515722494569871f154e1a8c379894b0d812b6651b83eb26ed249655a8a4d00f224944698a1f2886522c5398673154e26244e487ef15b228dc1a283eb17ea39348e79377019610cc49d873500ae23f432993a6961f200c3ff841d1fd6161c2c087c7a7d6184223ec3f3057a329a092c0bd01061bcc3788023024a11f4550877f12ea26d41298673161e4adc54f880d11ca20dc571859b03360bc43e3861517492dde2ed8538961f2a843bf8b0f148620745ae871f15a600843d881dd061e32525aec81d00f2249491a4b0f95421dfc6418a2d15b21d645b8920695b301e449291e482af2344450412582ae020c0928ab115562b6461b4af18fd637224a4c5db1292162256ccaab0efe2c3a4a4c543128d04960ab808315621dfc09291f688671a8c219488f95e2200a3e5c611255a4bbc299c55527d510ce58d893b0d7d04960ab808315621dfc0928a1b15b2008c05e86f108662b4c29986250c1a522c37e8dcf01c6136452486391292195c6418815146610f4296453394fe2b4c0b0871f0ce627944e087ef14de14cc37e8a488a671a8c35f84cd072a03445f68025213110ce011815701062ac405e86f100f2249440386fd23c60bae62b8a48841b0e74068820d0fce1fa45ae420d8d821afc10b87ca82af02f404186f30de2144c0928ad902ae1c7c1298533275e319c1068c4305d617d4447843316ee014c4f090bd17060e740e080cd094604742678041108b211446a42eba75e1a8c129888f086601443d782eb0c8a19d44bbccff14d5083604180bd0de2008c0928ad90de6144c0ab8533275e319c38f82530ce60834219c43300a62c6c3d887af17062dec10782e5117b163c2e481bb11d108363518513041a310440e86250c1a522c4d3926a8a6702f404186f30de2144c011812502ae1c7c1298ad302c214cc45e888f8efe10cc58d90bd19321ec47248b7b041e085c172888e917b25dc04180bd0de21bcc1298023024a2b640ab871f15a6058429986a3137a25f4360820f18a642f445e86111b9e060c9618a7d0c723fdc31e8f711f9a19bc388901b146236f498185f1179d22f638f89e30d82085c1ce897d137a2b4c0b087ef14da32ec266893b07822bc44278d37100622f44138461081925de04180bd0de21bcc1298023024a055c38f8ad302c214cc289867312ee10ce3bf8b1b217a32643d78b83042e15bc21949778ce61a8c3f789bd12fa314c58d90bd2916085c53687cb899a24ec02b87cb1ce914ce3518a191d6a26542998a130d82) (q (ReplayFast.packedGroup 6 0xa2c1f993f782860f4a9f7c2cd05554fa611883bb06e94f4e28393d2a7c70c6c39387b0a7af32643d887af20b240da9eac72706321ec2738c0c101ce180c4028e70a7a7196478353d1805e00ac907896895af131c56b53cf962608bc03553cda5ca40dc57483ed08dd4efe0158ca8a76b190c2f48c9718663c1c61f8fb90cfa19fc2c793b4a77b125c24e91e924120b740c08438a76b062c085898ea7671a946de53ad94b62f7455052bfa57e29b273fc8031cfe1ffa9d4c7cf05f21c5a79ac1511e694e9e1da804324993ef64ca8fbd13214e8e0218fe0a6df01ac9b7815ca73f2e0455251fd8dda47f26aac3bd1aa939de6368e76a73b08ac36b539b956628641fb8a30a73315d42b7867ca72f2ab43528aa4a72b011429d537da5b6481a5bfca5f15022dfc5524e3b846638ea9bbca7719022a4a9b9cc2b0fd94dbe3ac939e9f13214c7c451378d5a44da9b4d43b07a54d4e34e86271b8d35061998d40a6a30cd41168286a69f2014035880705b21b4a9a6c3db160a201a9a3c335050e0b6c3ef533b87764722995c499283a127273fcccf1cfd4c8e0058802a6372a9450e8e5914050ca6209832909294c4e2048f109923074c648530d95562a8c3948ab6a61710041b25301a3d20f7a97bc1c513bd488e911897ea5df1c7c3689304a5c71fdc399930ea37f46fc1f352aba55629b296ecab5187a28128a5ca7322962a0a96dc29f0e9e1c5a95ad13525694b4e52d877914b14b3e7318aa6a59b0a6c1f24df9949a37e450252cb8ef2251a964ca5114aa296c8cf8a58a56b399452c52ab8ef229aa666cccd15394a7e5348a79154e4aa47835295a3d21262948c069240d4a3e17c83dea51749dc4f35287a29a2aa2689cd130ed54a161528cd4a4fb0cec16582d507bd49e65168a371462145451a527793c614544ef5271a0da11c2936c6d505b61b428d6d1ad02b22bec2968084a35b022c04691aca4d72ad43998aa69d2f287c50e8e971429499e068836892f325e44dc8ad6a4ab25d44da8ad6a4a72d9c553524d865e492e12682849d5b3ab45524ff39fe60f92924c7e50fb60bfc19d52478e52285a920c7f70fea080c39492a48bcf14fc29e85830bcd48f6441821aa46b211c522522b8e4230f290ac8070b12478a905cfa11431223e44787fea3eb137c36851d7954e3b4c60651d58ab618f2707ca4b1c1e2aca56ec2a723aa49f43cc801302b20f9456e9102a3ab1e6c152927ca3a31d7466e511f80ca08cc589491ba23e246a8e2c5dd0a754706881910506ee08cc073806a80f31b5c03c86d2a37f3f6415548c58a0a2312422c041108a13428dcc1c10cfd11a6341881508d21ed28dad1f515d146c618a87b0a35b157498550bb8a0a133a7acc5e90c36141c85d903d15e6214c7ac8bf2a3532044406843d0eea365a8cdc92506c5464e0488a78844308845395191a7ee290a8c3c6ed239146163f68c471601460663c928b0fe545fe40f83310e921e6c3ee5171876a491a8a5cbed13d1245e00880150026245a8a2ce75086544ee2c285e6a26f17bc3f65131866608bc4df512f8c56075434d4d478c5617846a3511997e6212c570888701960d941b483930435445e06986450c0143e639b8217163540ce8198a3298a71f9c62948498f2221227b2ceff21f139460218f648477394411d51158ce60002745c1b11d153abe3d28eaea203106c88a4bd9903a41145ec8b3c9e67370479946c58e6e1b12820c1c320812cb62cf8b2c986337046184f9781363e5a7b2c6291ec9438604c90e09ca3257c72850eb802a43aa745c08b24a51a463488e8a93670d444d950798d5e41e27efc6911fbd43fe04494408a1b01a428650ed8bea4d4286ec6ab24ed3d1640f8f44a1970e5c85450c98d5e4ed285bc153285542ce1a293fea1570ec49384f4987363d221e1c569078542761d58bc4a12b023c8da50718ad241c2595c81d16553d4625a8f50937f0ef44df4e538882394a844c097013211da83fc7510da541e63c182450dc141ce4a48e78a0c71e0c86286e0a09b1e04563503d888a1e5440a5033949240b655c9029a7ce3842810c7492665406e0548292a02f1d4436881e783ce1b4a80ac7fd1a7a3faa808c5810ed940161189166985717c46154fed845644027dac5050dcd3ece103837c962308ac58841e7a6ce02869dd80a10e35068e0c281a303cd078654d8a9303c22a72110c22114d103c605d817b01e12c063f58b0106ed3e8650a8721142d3e464018bd91fd53e065358a7b07962a527bfcdcb101d3d5624c849f08ae0cf2784d43115693bce559877f15753b4e550877f154d3b2e046940c9d5f4ebc3bb8aae9d57004c96d4ea58b4215f42f24e938996298273dc5550c6d38f671e8a36920b00444824e4b840e302a71ed447146138360ff80349c033e444fa4df595061e2453d4deda1de287a6eaca590f1229826d5c3d7154d366e535878914e535f62a68636924b034c4924d7b8b5a15825abcb57100d35ae54a81c513c133c6118859499c3291c63f8a4299a710b456f4cbb82fa01aa652c575232132563518a1498cf076c34c4c538d5a1abc416899f1e3e186a620c3b71de92fc63558d7a930f3fc44c34bef95de0b3c21b41ad834606b409d415782ae0c7a5f5c3b726992f3e199849497274aac5594b5d9dc20fdc8dc4987a6021c5c05086d69307) (ReplayFast.packedGroup 6 0x505c770866f10921dfca055465883a4012a30c757100d5156734898f0cfd514e2f086ef0a7d50cea19923299cb0ce43778ce4a86732cc00a8013002200c403f802328663aac19c9450a8671dfc407843d286551461d88284a89f03a40ed81349acb176c6b2544b8bc214e2a23c089010a021ca23801d0efe02140448087181a3e64741544789ce1ba47738e8d0c4a24648b28e82a88b481c6594d4f9036353a885c755221550962f786b10fd943ae0088013002a23240138447088a48a4355880d0cc64f8c37088c51a562b1a592c43d19aa0a7c592928100d6155438a8ff10eae43aa592d23302a62c92a0bc673002a004c00893512626110c47992290cde30343bf87890eea502e755891926fa23ba9a8c0150026004487f843d26272d94914495f8c4e3b5a48fc95f123e09f2963ca730c862aea94fc0cf0c0149863f5839d06c9464e07690f2a2770304075860114e541a61db87709237020c48d4d6b9ad62912728ca770bd2299a6bfcd7f1575392e5438a8f0e522a2271fca5f09962a92706d24b14c9272e7ec89cb07c133d60c0819f03c93246a05806a97ff1cd471f4b61846601aa298c20706d5149627c84fd1591123e58d87b101260af412a9308870f1fb476a836b06922b841ff8bf284ef138c30942499c96180a08fc06b100a337201acc91049218a408f8035084e0e1c298852904ee2b7c0354277877a2f142b380dd091e2cdc0968427077a4b1c13b849508b22d8400a4387806a109c64882490c52047c1de8043070e0ccc196806b0a4a03742478b37071a505c136853d88b20e3a292c3bd17890e1e01a909d192226fc116806b077a010c1428035084e092406e812d1c1a020429e838c806b047c1de8035018234140da8cf1049218a431583870dde008c5ff8a8f181e367c33f438d89ae00542858e50870f00d4060838c806b0924314862b077a00d427a838719e2149419c8cf5137514961108b9303c217a43008f070c864b121c3c249006a149429484f50c560ef402180dd025a0e1c55f906904460dc4832850b002a14f414283391042116424c453d84da14f2834c6290c560ef4021828319eb08fc5be929e806b00d41c5c6ed267500d61248cf5025a037464886290c560ef4021906907160a144df81ff06e200d4410882a99eb0924314862b20d20e32648c11f077a039c0ec8d048a7b1164648438ba0d20c3c19c8221172607842f486030976180429d8c030c8616dc77987b4870f047c02183bd02660cb40408371137d00d61de804326a201ac1de8043067217744dd853b09ae00d2124c11f077a010c09c8bc9070e0304075838b2276092492e80231fc214f42f3858326a201aa124c11f1aaa010c1de813901ba44ec0e9824919ea419289dd13b070e464c93083331afa01aa930c11f00860ef409c802301ba0e1c14289bf03fe00d4116850b24c201aa8c9c38b023e010c1de813901d603045e4925ca2770e2c021913b1b321bb4377802315222a3c5438515151544ee021811f1aaa074c5e4866e8493088c12480128717010c1de811f027203740758387091e2cdc6aa81d30716142c67ac56700290e2e02183bd023e04e406e80eb070e123c59b8427179233f426b853d0a721bbc2e8913b100d0e1e1de80e7024307646a1411f870e008c37786ed077a040c0808d0d19ea0304073811f07164c4c8c98121097608849258602a32717542ed8cab08ae464a090c043077a04841c381011a1a33d4073811f07161bbc37680f50a7213d4951438b884e4b1c13b838b09294c4e67a80c11a1a0e1c834c02324b933d6686838700461bbc376812101ea0ef40218d43213a06d40ef8a6517fe29d490784f5151e303c8348cf50d094a8e110920f172549765329253a496345c300524b8bd229d25ffca9715362a4c6078c64891f088c21392a2870f040c09083bd00860e1c5ff924b1956142c080848ea4970ef4021924a870f04841de804301ba039c08f9253284a0e1c29e850b1956492e196924aa4a7006c2474387a84a135c904806b06660e1a8c9d209179e01aa728c5d10a7504861de812119e218a431580f5232639441be83e9084e08840f08ea900b5464e19c86ef137e394611882070c52048431580f524a6464c7285253824242728c9c6ef071939465c9822103c217a430e805b0796494c9614d17981e2a3a1c3c285070e1252040c08f01160cb4142808109292ffe1de80431a8614fc29e81d90b06482492e806a9727464c541448f806610d6111824b05050e361de804306ee0de45f58223071a0a14196848b0266040c65581010066142c930438d877a010c21a838d026510d61de837904da088c1038377084a108c2088beb178a472402181df03a6123c1c68e51049a028c03f85d1086a14ec2d88aef1a2e07841108b930c86121221ac4bb086a161c8dd87e517fd469e1ce8349234d32864d586a51942301c652931295b702ac0b88adaa88324ec301543b903243c22c6c58d0e093a4e5398e93154d341e3a78d070fb950ae11986d29d5700547555429a0b21ebca10c5770af230eaa06c64b15d1501e44d8290a8071cbc398884a92330054008801312314ffe4f783a513a54ff6189885299870a0466187aea0ef1ce483b4f979f2e32728cdd19b0bfd3d960a181ed07a533e677f8cf91ec9204e1d5881285172b844188bf310e6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aac96d8cd50d0249f41c780312502019c85b94b524fe52cc4e586390c7a0efc0c0866f0e224cd409a4917a73217fa461c0150022004c919906500622ce440793131d563a0c461922911de008c49f86db09fe306448b8f5f12ad24fe0088013002a48cc59c8811101e2dac98988c3245223bc01187951192009c3328ac71d063aac8328031127e245c2f08f5f1fc2255c3158c19241e434435786ad01ee20b249fd23328f21a0478680bd013a0e84407879516d600540098011004e23244088b39262648a4332884d10fa2b8c48c88ef10a63a0c32b803119562414868893f12ae18e4a2c86270c6e3b84a2785551cde4dbc4a7493f8742415c6d281c917e60c5c23a48c3a452004c00a8011127e255c3408f0d017a48cc40788c30dba1fac3f493131d061e543ba8b391d562dac4088ae320ca232401880270cca483c4778ac7109a02c401188a510da266c07e8905122e178429d922f0976206461d84b1138e192c2a3493f8d023c34919880f11861b743f580150022004c9898e830f2a204459c8eab16d641944648031004e48a4332861f11de2134058802310da03f47af8917120b00ec40b48c38fd248cc00a801100264c4c7418b391d56419401886e31186255c91484ff11de245c0118f5e918751e43f486811e1a02f404e83a124661b8c00a801100264c4c741880f0f2a2ce47558b6b102241944648031004e48a482b84ff0a0a1994477891712562b1c01185e11dc214ec77284bb138e30ec55e940c817b0044009801511de241405e894f118623cc20b94612975241600a80110026230c47986811e1a48cc48c878921ba20344828ae291871a047868011002a004c05e894f166e3b8491991151d061bf448c804915c648ca05ec46124661a0400a8013002202f44ab88c315da43fc9a883ab087a3a0c407881115c61dd43bf865712323aac477881f004639ec68394810552488c3a48716918748cc461880f15c61dd43bf89191d56204432b92db2889230e0098015002202f44ab94790d023c349198461119232ac03f843d118620343ca90ff24a23b84868907501a248a47a48c3f0bd224748458f06918748cc40588c3120b066c1e08461002a004c00888c9004e1134463807d0cc648a2461d4790d023c349198f4d087a230c4678013002a004405e895708c2009c655807f2932090c37087e70d5a43fc92888311dc2434483a80cb1cea3c94301864b00761342461c013002a004405e895728f21a04786923308c22324655807f120a3b841cd916115da0f0449f8b5d101a066c461824305ce1b8413287e724a20844868884b0c962f92461c8c308992d769198013002a004405e8957127e232401387930f2a202c42b8197187e48a2576d4791dc245843408f0d0736005400980111192009c4798b5d009240644074905a46611840098015002223240138905002a004c008843d21fd24fe9198015002600444648027120b203c4088b6b0f2a215c33292288f9b10f45a3415d97221e4c2cd86e4817b1f343408f0d2466118400a8013002223240138cab00fe02f49148ebf02ba114492890ff21a23b848a9892b0fda1a8c4829447122e13fc01d88ef0a3e008c6fd492b8fd20d1c1a488311336215c3ca86e082bb005400880130bea48cc479815d1dc20d14495415d88c200540098011075643fc6c7843d02ba204432b863911dd24ae00a8011002623cca3c86811e1a48cc4648ee116ba0e6c88a80491e3102f63e686ad000a0054008801324661a047869065119200c401392291652141446288e50c3e188c30d87750efe1e5448c8ca90cae196c75588ef1d06008c9be8f5f017a245c25d892a8f9b24fc3e685ef245124fe2f892288f9b48cc5768c5d17222044755843d0d023c343e689190fce118491980150026004446490ff24523b8449f804911de245c94488f295db1a047869233002a004c00888c9245219943f38ebf0c2a2bb27afc6251fc524fe27f8cc90dc6065c4cd47cda46633fc472861524511ee63a88f5e8d0348cca19809d04a6005400980111192009c655807f27e61ee44e3893f12321a0421e8443088e1114479838f07220ed41d690d11dc248a45f18401159a3afc429889d21d61e948ec80510f99476647a857917e6193c1629156a1d700540098011003a1e843bf8b2519651a0600980150022203c9f680150026004401388c928f250cc04e87b9138e4e14408865721d6117c659893f12321a0477050eb8f72271ca19809d002a004c00888c9004e32ac03f838f07220eb47378ee0927f2b8c3dc89c7286602741298015002600444648027195601fc21e8447088a0e3c1c883b5075a4344770922908022b3449f8ebf0e5e1cc44298bf3113a1f360df88a88f7350cc04e8015002600443e6801d0f72110c47987a10efe23bc8758b2512311ee60098011002a1f3400e9433013a3e6c48c877f101a320c32b88f311de476422f877f101a195c3dc88070eb2481a3e6d3f31d0650cc04e801500260044a0587cd0eea505aa05c44328151f369f98e8328f250cc04e8ae312321d2c7728ee1072e32cc40c802310121f741f487cca82f027400a80130022320ca05d1dd11e54fcea19947727e6521ca058673102210f4914866f22ca24649029444a817271ca05880b2625502e3ba8673013a005400980111192009c9f98811088e) (ReplayFast.packedGroup 6 0x126c63a8c5d0d1201147ed8f8c95ff4e3c57f90cd27023c249cd845707660c341c7830f01ea483c27f87b70f6230fc2db877f0cae338c5304aff8116041c57f84572737121c3fa4aff861a0e3c18783910fea4e6c3d8877f146e2bfc50f541b844a506aa33c55d09c21f1aa30d0a50021514e8968a6ea50f3fc40a991d502a64294008845d07ce1c446594fe98bd22d7a6f4c64b08021d7c429917d10ee47640e44d098c562a5ca298a7c99c7077c3158698978b342450c8ab5084e0dd41038bc50fd22a2c403871f0d822a847a5880502f6338a684c34514622ad4228906b082e201c684875729762a2a684c71f05124ebc94345f78fce1fcc2fb86be971f19cc9614ad5995218a45368fe901ea514c978867307662b5401a8a19156a4b0c7838cff15522e3c51884171246342468281d916a92e3e6f48dbc95ab0ecc654862914da3fa407a945315aa2e3a7f4c3cb15692e3e5c78673156a4b0c67f8e8315520e3c569909e971f19cc55a92c319fe2a2c5548ad31d060e3c7f481ff171e3c22741c43d16c92b56a298e8328a62a2c56a8f08a8a719cc6548629156629b42308ab525864ed646493b49953296c95c8673021226f44be8ab5258619cc5f386210be22e4498188c9032e32a2a23c0eb185151160049306a867109424a4e899d122a72a0ec1c30d05375e5268a9d1bae2812a0bc067199e234aa00c18305b20dc42184ad786262b5c705528ba322292a90cd28b13d1474639d9008a0c32a4c54a8721152d234650c88d11429379e4238a7a85df200c177860c972f28fc2218a28817f02fc0424105946e0d1450f4033820a00ca17dc30905f61f72468ca0b1b9a28322d2c291113623441e1430183be207c24f420d8dd24742080c9f720c227ac1ce89cd1b420e4413189ed08a2083400b8101172e0e3c1808250841b41844fc8a051b42098c4f6845113ea196c6f385a5246e054c106921913fa33fc502420d88a226445b78d350ed6280c4fe89fb0d4a08322d2d06113f2368413189ed07d247a420b8a0328021fd438f85a50aaa15fc4fe872913f6503601186d08b4b1c7c31b863d00ea19bc2d285b307b6162438c84e9281727f439489faa8033aa44f9528f89c21b5a90cccf3010650026f3d06113f228144fa865b1bcd41864f5839d139a36841c881df20c2207440f8a03281628140fb89ed1ac60fa420a91e913ee28144ff851513f634644fe85551fe2318a6b1c4951ac64a3c19e5061939a077c4f592192816127424c830f05aa0cf48308a05281627fc0fb89ed082e280c942877f25ea27f2a05c451140a07dc4f65219939a077c937940b002211640818499071e486431586271ac204cc079c18301e6005c128521983be437c90c540b83be176434e866b13ed49be198926ea7e7077c31586a0a7db1abc3f681f50dc54dbe4ff89ed00ba27f27c8c8271f214d462139335903a2022989c55d01092c4600d8b10a5bb008c54652d181ce0ebc1bb529181c20212944c0f106ed4a065b08374a47f0ed491f527f90a648ce44e88a89ea33d442d6871681b3046c08e80a701b148be3cc879b002146be8d78074872700941b3806306d60d241ff8ff8870f0e4c10a86a318b21b0c01283670aee13143f583868d8b03441ce8737245e180c5cd87eb0d8948be068839d00c61af48d3836b02ea3fe27e4c7811f921eba914c7a525ba28142c98c9ca44720b42618ae8a36f1c5c2d6871aa2af10048ab50a588b64292858d0b114994696046808f08bd027618e8c9d0e3e0272247d0f90e6e123a87fca5b14be145452b50eb9416312c50750d181c602127c4c6611f112bee5918afb0109078e0bf81e2a16f0a9c1f2508b8f2a112440740ef903e03ba83ec4e723f941969688ab6a0331b4c36882331fc713a40354f5f81da183278cc2db046d3c363f98aba860746dc1818eab88aa0042741c0e7213939ee3bc8ab09bf72a1c5448c7f1515021e3fa8a8e810b02140434089876e363c9048c90810f022404380109b87161c3084d559d264aba685c57d0e2932ce0a6863c96bb47a422a849a96b7077c5ad46c582ea1b125adc62b1aa91a6e34e869b0bc218c237fcf390dfe2b1a59bc81d167a1262592cac7210a2ba2576c5711939215624c849d10aa5072165c2cb0679255e00d80690b0e46ea4a7c0ed00d524fe315804328a524663ad8bb291e7083c001806306c605c46e148ef905a3a8c25186029193203417a881091870ef45ad46818dda2e221dfc7a908ed051e2c38608826b182430685870f3d02f620e8802813b468c3b38e0a8063295c3908a58804f342c534401d8c96005639787f280270d9c1b18171058e41f2008c6811e1a005400980111192009c91980bd013a230c2218447088a23cc914803111de04d4a3b86631d0620f44788147129e502c00e87a11be230f4592857312322ec42e44147a46602f404e88c3088a111c00a8013002223240138443245204d43318ac7114a22543408f0d006223147a683bf12321aac5fd82910576051a1dfc0150022004c461843d017a0274919844311e648a401386811e1a00c47a688c5088a111c46481350cc62b1c41685f11156195c47786f921d6481c94887a5056652d47708be3159a24ac2bc8da90e8504d68d28031996601fc00a80110026230c21e8cab017a0274919844311e61e2448c87750efe)) (q (ReplayFast.packedGroup 6 0x4f466af8339103e4f44a27c3b109394f4621e8d5f0fde35fc40f871f101e1dd47569110835f357c40f93d1292e3ec438f8d5f103e077c32b93d1292e189c3f78d7f291a20343ba86a10c4e207c2ef85e10bb21bd46b087dd066e0cc40358011035e513aa46c71f1abe207c0ef833911861a1ca4a53d1a7a21fbc72586571abe207c38f87ef004619b43358d7f00220cc45df87dca7a3077c6af881f0e3e2f1ca46802327a20cdca5387dd061650a29e8c7ef1afe357c34e85df00d6526c9e892d702c217a47f49175294552f619084748f8b075c40f87c50bbe2d72a5cca2f0e5228b2a5bc409019a1fdc0b78bcca96305bc08e54af8e7a1cbc54f54ad8b5e16a431b54a78fba352c3d1548d8fde392a4e3c9c71525402e8058a9f0e7e25e2805c7310e5249524e3c7291529095e12b949b256e271c1a8948d08c2521c6bf94ad292e4f442f48fe922ea529c3f890531876528c2bb8a9f136a36ac8e9900b15c5529ea4b93d1260a1fdc920864d03be529aa56cd7f290e271ca23820701d64adc686861125ae52a625d86c2a94f528c96b94a58c56437aa51c7290e7e26e49cd51758cca45d2a4dca7b0e5229e24e3c2572816271c923549794d61ca4534547d94b21ca452b42579406095c50e89c787364c3212bcaad291a4c1412b881f1afe2a6c8b28a8084af4c141c89487291a2ab46bf8257292e040c4e3926f265a077ca3e5497a92a0e3c11f8846a92b115c22c801084af095ca43948d1afe4c145569495150216cc5e391651535525698285d70e3e1f6c756c0231c95095ea438aa51406095c538944701d6081c6108b3284af297c5bf82571d595236a4a8a03291a292aa4ad40b292a52345215495a8161ca4522948d87424c32a43d48d28f2521ca055247a48e2852a46ca0313ce521e1d2930ca8f3278439489dea36b207c9048499092e077419b806a8a4f149c0d380168a4f149c0d3801895d719f433f857315d511fe3c087a7236a11fa850cb910f26428278acf231e291f0602a85790ae2488c71987c0a8ef132c3f386c317ba085410b820f1c2a20fc5f985790ae6181429180d1007951d683681caa8df1e4c59a502783be207c46146bb8d76409a7fdcc330bfe39d47fd5469832e2042a33c1b908e950fe34f865b1e62331c4294cb9841e32e476a542983be0ecc24e541b994a36b2a0ac59f05d2214a9f5c64d253d309e3258c2718754ea68b1801d17e608e4846880e9e2b3c549cd523382de48ca9cdd08528d14d8e39b83fd042e3d4a663c447198d4c4e3c38445101d4a1e330906d0cfd494e1a480cb06cd32e63f387eb1971488e71a86c10d7e083c91151f19fe240620b1c7090e161df43bd8162a3273dc426841498066052405f51578c4e183476b80de965b3934596448f80aa123a560c779158125563f789549f9317d492942ff8d463f220afc39522ad039617f93a8810b0394042414f829e02120a4c149010905560aa808481b7036c04240df81be021206ec0dd0109056e0ad8084817702ec04240a5814a021200cc01902bd005e00b815e820f005c08351818ea203845474ac380862b0a79acf3515213e2650881f714513dfe4068fa926c53cd65458a851e02294a64cc0c101ea04e258cc14b0a59038607087510e92505407080e30ea24a1c7f8871f0fea1fcc1f48b19232625564aa944c96331d247f880e101c61c7c3a887f507d21fcc41083ab106605fc981843d0931255663c9181147521569638a9c9067038454e80e31fe21d4496391a101da1b3c58c860c849f190c5f240e38ea21d2407092871fe21c7c410824f10664d5455d8c5d26ca195c21e80e3279520ce4198a3714561dfc3d7880d0cea1fca419d043143e284c4aa89950547317432f8b491f11093e55982a314610546a098a7e81c718e41d8817910a9038607087510e923fc4943946710661c7c127808502a2038c31c860d0cae1a2c79a83e90fea317455d424f9fe21d54a1f8c99235e0044a0d824e99331c4465991f090671c7c5598a3120861fd450c83e923250a8e8218a1881c31d443a48673250e3fc40b0871f01c200b498982a310662a0454189a9144e1dfc406828120ee3bfc7bf48338e3e1d243a88ff102c24a1c070802d262619cc2f48c99146e2aec4e490771dfe33e457488ff11d64e6c14086690332187ca368832a7373c1c625850710671b744194c998bd22d7c016877f1672317464c94290f5e1ec40cd82f110a6215c4748bf31662172418c84ff27da091a070c7510e924a1c7f881610e3e03844be9313937a2acc55a8a6d14621fd43f983f90c962fcc8458a7d1fd2372c6638852930b054404240e18ea219cc9438ff102c21c7c07082a3944a29c453989a50efe1ebc3f98eff1f4d03863a892871fe2058438f80e1133228d451b877f101a1fd483b87b10dca203c15f90fb1d29038638f87490ea23fc494380230ce60a8c4c287f518f2410c1f48a4d01c2287a4c2c77f130a203a070c3ab1fda0ddc070931327d5261638f87490ea219cc1518ff102c226127edcfed15ff4a441bb498588921dfc40687af013641dc77f8e950dc90a8e55d8985138a3bcc3d7880d05021b944078b4908962e94429905909fe368a127c2a3002e008c3a88749250e3fc438f824f040a1b3c1159355271e2bfc3ba870f06160bfc31b863d1e12195c0be81792736) (q (ReplayFast.packedGroup 6 0x5dca5083ff1b92070c2678477062a41020bbce490ad2526a0b1c20f042e1a9439083c106920d6c1ab81632942392426185690efa20e4a03870a82c71a9439083c1038611c423b8177087a0c5409f819307ce113c14488c702c61c1c2cc807c965f0f045268ab9156a27244c491df154e223c3ff8803155e1c7c16e83e923c6107435290110aca161c50f94430d82300410b820f165e29cc6ca83492942070c54886111996182431e8dcf0cae18a45cf8a60a9431a94427884b113620c4252894729371c2c3be8290965f19142fe8b2f127532ce0c18cb30aba02faa4bc16d02e20472a46c72f2919524616c818300d551f6112822f00d6261431c54798bb6514627285409ea341fc3a8896b0da23d4438d460f81d63fbc30784e3220550fe03c8a90a81721ec0e44b5d83ae2d722afc7170e3616b42af4d879b0e1e829e8c3df08ba116c00853b7811e022c33852e5956a302454e527f81f203dc564523b888e06e491d5271a4e22a2a124c2490d8549c63bc8a88a48f4bec0425233898a1b0a57ecafd1fe618e431e85ab00212bf60ac8afca25703046198a829ef7023c9db4f37880e3dec79f4bc994fa2f24654cca9152d2f268958ab514b626f44be86730c4e48cc07a8bc90072203446488111e6e065c95c8816a467332452d512b95620ecc4ff8d6119522a5c0ef862728b204ec09e8f09143203d406084511ac60e6c30e83e90fd60d92879d49500222f3c1268c248f2311143c8880ea09b373c4e5501b8f5e1edc15e82e915cd402e32d8a4c9f73035c001901a9e2b13fc51c4adda96a2b742aa874d0c7a020c0ad4b5796ae3ab640280ed085e43ca5abcf151d5a2d5a78ac6111d5b13a4469402980d21d940144e4b8f0641325edc73318f117965ed85e49abf132c27f8c810a3a1e9c35f49c793b60344532468f83ee28222ddc7ef261a13063f78d7f097f1fbc75684bf28fa357c7dc89c70bc206bc2dd92b70e3e1fbc347940b04ae392c8509451088e41b440784750eea1302725c68f0fde095c25f947d1abe3ee44e385e1035e16ec95b871f080a458c3fb949702de18947258477061e1f7c3ba880d0dbe195c27a86371ace14da347cfb9138e06bc2dd8f1507461a3ca3c4fb9835e16ec80f94af18c2348ca4e900a9a47111c6914f1584a606bc2dd901f256e52bc6af87a5292242847dc84471e2a402ca3c8051009610140df927e9f7306bc2dd901f295e357c3d292e525be44f4574900b113e41b4a5e4f15876a094c78a9247035e16ec95b90a1203e12fca3e94af1abe111c259900b293a271a7b3c6490fed3c560d785bb256e4284a48901f295e357c3d2840117c642249c284472016214c02892328d1f12fca3e81af0b76357c1c88397248e12ce02184350bc218ac6a38541096603747d58138897f1fbc6bf868f0a2606bc2dd92b7295e526c27f8fb90fda3afc7b393ed1a564b5c4728cc718ee2b1c05888a5105a151c25f84b09a571b8c17986de974b111c938468f8fde4c340d785bb256e357c3d2949b09fe17bc2f88f6729222ebc3718d7f05e636aca378cc70e7e50fc4cd939b10ae205c20288430fee00f41d18f148b3f06fc0b98bca89fb0ebc7f741af8fde4c349e884fd0b3e44aca3c868f0fde06bc4e3947d295e35fc6d58f230cc2402c3248d271f0a1fdc92394b902e225ec649949689fb4f4495b868f0fde06bc4e3947d29221184a5786df09fa35fc6958f230cc2203c394900b13722e929e8c68f0fde51f495b8d7f28de1a3c3f781af138e51f464b8d7f1a564adca4894a30d1e51f4a5b8810a2574adc34787ef035e271ca3e949122564f446bf94a1192e2044a5194b7832e3324a4d54a18d1e1fbc0d789c728fa44ac6bf8f230e524f444dc92b7292211846af871f0cc2392ca5180230c9207047c287f70d0a05c42db94a10eea1f7c19c940b04ae2f2aa50d4911772203a9e8d2b70fde51bc6bf512b8d1e1fbc0d789c728fa35fc695ca9f0e6226d495b94af28de0f5c42388e519fe2b8c17884f91d2a168c7c28d2a9eeb037c09c468f8fde35fc0d789c708c24adca57949118c21a3c54f89b50e6233fc4238ae311ca19841788e95174b3e145dc468f835e271c3f78d7f18c2144ca578d5f0f4a1ca439f89b90d1e41b49cd864902da1fda347cf2318c21a3c330939b10a6192447494a08d1f325c8958682835f1c7c6af881f0d1e17843f781af0cae52dc6bf468f9abe51f45d28339035e195ca3e87ef1afe204421e880d0eea2e946af881f0e3e4b84347944e85f7207c19c8f74835f357c17d8ba528fa17843f792b71afe4284a0581af28f2207c38f93d128a25304a5bd4b71019530638f819b101e52de725877500461f6aa46c73119fe2b8c74a88e4a8a34adca4894af2016528c86e8a9ea7a3357c878949727d617a4a4d4ba58fde095c95b8d7f21425244a0581af28f2357c40f8673295e1c7c289803b0dea4f44187833706623634134824328a21f6c3ba880d101e2ebc0cd900b00962e92a28c2c50b6e177c2ec8e0b00d6004435e8161030e49529e8c1af28f24adc3f78d7f2142357c40f94af0e3e1f943ee94a70bbe1dd4170830b101a203c0cd900b296e491c1d591b49eeb17847ba42fba7a2075c6af81af103e52342f085d9008e00443f78d5f1d5a0ce438f82fb28a152366af83390fde207c38f8ead0fc9) (ReplayFast.packedGroup 6 0xc4e1a88a6109762a745398a910c1239dc3148657237227a2181cab50b8e29840b080530976081c4c486750c8a29cc3088609017a18a450f8db7150646741078f71014a51120dbc051156a1b041038461139226243db87af05d206dc0b78683017a287c10a831f1506227432e9414836f1ebc3db82e900a21b04103846113922624342867d038206dc14089e900fa2b1c450831f1cb2082c50f842707720df4075913b1d4629ca07dcab50d82081c35f809d08c22a744e4898901f601542b285750ade38dc9cc86850f6e0a040c782e900fa228418f8e5925da287a07dcab9156a1afc360809d08c22a744e4898906060854107821720362fcc42585c70b7e210c020831314e6249449d8e150c0219d4541861d01f641ca189c5c714c2272442588cf097617d4267861101820c4c63689e886270e7408e86791ee22a0a181c6c1040e01d404e80c7943e02f621392ea80eb2ad455d80750e662cbc55a809d00ea2aec3998461153a272405e8a610b8e031c50f83430d4649cc72c8c132035031e55d8ab500ea1ccc05e80c70d7e12eca0240c78d4601d205ecabb156a01d454e809d157202f43518a830a261ccc2fa84611392262493986bf09760e144f48c650fea192432382c30c222fcc42580c70182233c1d2820b099e30ac7b8891d050219d442983130f6d02f604e8075153a2aec55a8733143e0d0c28985f5139202f410a8a0506062a0a1a1c4090c921fea181c9c90e6617d428980bd042e094c23089890d461afc181856f1c6e4e643db865d282a0ba492c430384a6144c2fa846113922624425901b119e133c7b8865d1292364a063c6471096406c4678675068502f636086c70fe61fd435386490c8e101c6874075954e01d405e80c700ea2aec553871f098505b622993bb0aaa52aa05eca9d14c22ad42e3809d00ea2aec05e84bb0a462a9c39d87390e3e11844e483030fe2313c3428657031e05b441d887d038e00ec08a8a050c0a29cc27084e9152251f403c430380ea2aec553871f152201e418188550fed0c0e55d807526922a7455a8ab914c22a44553809d017a34942e384bb0a461cec39c871f13921384274876f13d217ec1818841143e349c574476f840e00ec5028fd3045e089450f806b073a2c7c4c2909b146d17ee04e89e9007a094c18194bb267d0c0e1dc91f1084a3fba05ecaa70e3e5034548407595222a9c03a80bd06065032096c023171102f607093a080eb2a9c181809d1522008c368883308fe215455383031522182405e8a610c52008c308809d0b02161431e87c70c6e01d46e785af0a224e5203ac0750cde18da05ecaa710aa0c0c54886090c222aec54e86470c92190c410809d08c22ad44e485c7180a4b941748775017a01a43fa83e9057e2b9c4258253119e34a401d89e9026204b47aa40bd956a2a9c2fd8833010602f22fdcaa7004611fe368926d0edd0c0e410809d156a2a747868a9110aa138427484e714c24b943ba8eaf017b2aec602830f106601e438b8eed04020b34181806b198a261431c8657173e06d46778184813b2ad452680bd013a298423f85fb154e2c3c2738b2f90aa3c32587caa715762a440118acd143e1fcc42a91a10daa47c41188aaf272628122fdcab5017a027423f8abb157242f46328a4d15762a7442a85fb159e287a2fdc6470c92190c25d8a6113920e144f486110746071454180c10d3e04744258843119e01042678c9d0cea3dc223fc09d017a2ad455d8733154e1c7c530847f09872a4401186d109764aba23fcabb0e662a9c063c71f1712008c548409d817a2aec5268ab509862a9c2fd871f0e721cec5878a1f287e2aec39d8739153a171c52689c9131208c450290b1013a27a4063885508fd031e07586110976031c5414b0f95722a742898abb13920e5c200943f040e0dac1b18d2f17c603041a4884b10aa190c43180d70c1a22f608486328bf702f455d8a4d2912130c5538ab50a26375c54880232676130c5538a9d156a144c6eb82311522008c602830f008e0eb414344c3817a2ad455d85130d6a29343998c9b1d2612ec5669456817b02f4548444f8d520bde1a587ec817b113c05e8a37149a209c55a8a9d139226247c890f5161e2a9c5578a73264a0bdc2618de51e9d15a62df877b12c5130e26287210d4a1b041a5834d1872002432288e71ff20adc9f1870b0ef641c217bc4c50e421a943608207149a27244c480c10bf63d3c1a5834d06f60de441683e907220eb46fc82f724523bda227c0bd146e29344138ab9153a287c99f9443020a0fac2278a7306ca130c06088031be633045538611284e12ec38f90bc89872abc05e8a9d104e287c99f8ab9288604142278a73146e29341f58ab509862a9c600836509763bf2261d2691521113e1298a37149a0fac55c8ab513122fd41b280cb089e2a9c2618df3155e3abc8f793e31c2a48f2261caa703d620dc6f98aae85ef0c54862843f0efa0a3417b444f949a28dc55c8e4d17ea2ad44e4898926c6083c49d81770c822fcc807909082ef22f468e40bd904e02f44478aae82c71fac1a38ff90bfd02f654e8827165e2ae405e91df154d02f65268ab502c602f450f41638d4a1c844e48989072e30043608163072e1a941e089c913121fb40bb80ad1cd905de1cb8c010d4a1fb425387210d82083c10b8e591072002444d88a111aa)))) (q (q (ReplayFast.packedGroup 6 0x22c494b8aaa91631d2403c48738e3e1b4a056caf9116221cc3f783510782280440f83b101592be645888730ce60fdc3f783c10fee20d457c8b0f9c0a2b2257cc81f06a20e44056810095930d14260803307ee1fdc821857909861fb41628673198a0d9241ac03320860b141fb87f70af2225c260834513060e6c1b28e0521b6331441a48b18ce622c2439c67310e622c696e8023116121ce2ec881f0066081c821871f1a961f6c19b87990b6616ec07788730db201ac2728cf6916300cc82182c507ee1fdc2bc84c1068a276c1ce905d1e2521ce2ec881f06d2352c36c833709d203bc035436981de1daa09bc133026e18ac6b040c383be0032056c339292a127463681d705f60044023924c801b17646a587e31a9a0032019c34507ee0da444b84c120861fdc2bc817301861ad405680331076436c43a87ed0e022be241ad043068a1fb40248701267100ce1a283f706d21fdc0b99043194e0aec79d83d3032602a40199267028621cc4588ac91572110c41a4ac9868a0fdc1b487f702e6410c15d83d301523cec0c98033028621c493386430e620acc0618b0f194e13041a8839b17ea04043758ac913ba27844ed89d3204245fc8d78010959310f45649027149a257479c8ebf14792b2632185f5153a25c479c8ebf27c900ce1a283f706d2410c15d83d301523cec0c987f702e6329c019839d1bc1218640f942880670d141fb836920860aec1e980a91e761fdc0b98ca7157229bc221803301ae2184457883580920ea2019cb0f20861c7c0618f79068a3cec55c8443149211241fb836905760f4c054813f032602b40608ca7072213040848399008e280459786eb044a1b4492684e10fda1abc3568ac9017e162c0198010815b030c1a283f706d21fdc0b990430af21c7c58780c1194e225c26085f9015a20d415d8f3b07a6064c0a1887310de218c47a80d70c9e04241ce867314de2a340118eef171218ca41ac0ad0bf21ad40b985790e3e03041c8883b21b6219437c80d702120e741ca839914de292450083390dd6184430684e7008e4934a53881f0c65030e1a283f706d21fdc0b990430af2329c26080c30bf202b441a80d7073a260455c8aa31dd62c7c1e78dcb18c23c4258fc83b10ea04fc7888143151a19cc0c386391fee19ba41ac3f70fee410c2bc84c1068a217c432886f10763bac15d8f3b154e1dbe1e9844b0285030e1a283f706d21fdc0b990430af2329c26087ed0ede0e7406189811546403c676476f868a1fb482185bb0df20fdc1b487f702e615e444b84c10ede25d455390db05763cec1e980a90d5e1ab441a883910ea226c692476f87ee1fdc0b990430af213041a28eeb1daa20ec427887510ca226c7dc876f05252c3e1a283f706d2329c44b84c1156225f482187f7073a15e40b98c170b762a8458786f91076213c5f9886511363ee42fc80cb163d305e44b83f7194e2ac41ce89e317ea291c1a283690fde1fdc1e083511e1203041c88ccb180629b40ef85f914fa305c6848d42982f225c54590430e3e008c3688a5b26ce305c5f34ccb8c1a18a431388bda5862f2244bcccb0bea0fdc3fb90430af2420c2608351117a225c129839b04c638147504897917a36dc821873307ee1fdc8418d19112d22f61e083510f4a410c38f873307ee1fdc66585f50af2420c68c84c1068a2a34551935f0d02008c36987c7040e3bbc1b481731076213c7888865113619cc45e8fb89997130466587a514de33e4449886f22c22ae41fb87f720860d144d98dd706d217e4065876f0fda34941e74ccb8f4a410c399908307ee34643fb8db71bf229cc4d988979bae05a48598ccb03da428c44b4dd7a0861ccc1fb87f70af2420c68c84c1068a20ec42784c310ea222444d87ed0436332c05a8dd69bf336dc821873307ee1fdc2bc90831a3213041a2916119f2213c43788931112332c3b783650736086c0018dd783da50f23b7d16107ee1fdc82183450bf2032c3f6814303261dba6dbc3f70fee410c2bc90831a3213041a28ca706d20e740b9883b109e212c43a886511363ee42fc80cb0fda1dbc6928989219d3496224844b03f64fda3b7d33917421dbc0fd4d0f9f5e4ce2665c3f7068a0f3c85982ed1f5d33162fc8f1098db125c93d93bc989f1a8c53c4ac993022b22597c6eb06720ec41434b1fa01e1fb2587ceeb0e762a82261c2c5245a130a57cc3cd07a6064c723493b97c6110c5d08169159a15e400086730c9d1dbe03b81428bf7086c261873312fa4dcc53e44c193820fdc1a2893b01820d941ce898d072e2674027804b00de01c4026806d0ede49541b482070722260c4c885fb134a410c38f84c10e6626f419c89ad0106008c06f824b04fd26d601189ac935f1ccc3db493b8bf626944e4860d0c2212ec41989b10c4a26ba3b7c5fb134a0fdc1a289ad20861c7c3e3876f0c2120ce04b809b13521fee32d86828f8f03041b4820700f11dbe25d84e7135d17ee2fd85e9135117ee1a283f720861c7c4d687ed0bf6032c1b482070d7226d40118e210db117ee1a287ed208601bc036804b0bf621cc44b814303f642ca2fdc3450fda251486744c38d723f02253c4a71d010e162bb85750ff10d0e70d80108627011c6a043039d9a28120dbc359187103ee0ac8af8818f2ad403a809d153a1b0435f820701f606dc2e38303018e2a741898f5b1505) (ReplayFast.packedGroup 6 0x26344d6886512961e244dc8253132a3ef406880e1134909a64d489c9118609a44088657012e026423a899d0cb624244d84269813202544e488c3106a2714134811b0dba08fc74c8207087a202c470899d13520ecc635838e823727244618835138a3a64103880d0cae26a460689b102362634470899d1213207c5e3894a91c3422445883e922ee265208dc04d009e27044e488c3106a27144d488c5101a026404a826904823a643d28945012e219408d80a70c322b8436f88e5110624243518743043a0d843fa48c3939221867dd89bc906b230c4ca8835012a3a64103809706ea0dec1d780c110c1230e12983511f7a1d6c461881b133a30d484448c39392094c59d89b1222a477c4cc48b188024222439c4d90c11219604a8097074a0472430c11d131920d61f484270ff342244ce47c78132026c4d7476fa0fe1d4436880a10afe234a380c3e90132026c844899d084e26bc4e245fb812a026c290459d901e20340cd84c112da26b456344c18cc629d21fbd0fb063d0f1e55d932d273d0e163fa8b1b0bee0fec1fc844f26110cce7d580be86071ec466193fc84133d341208b7d0b3a14220c9d0bf0cfd05b691792e0828728dc0198a1e825b04640c5811c81f705b409685550ab647a407d8010825b441c48d40e181c204b205ac33300d5020e5b6806a80f31aac5574049a19a1daa019c3f7068a0d4402480790606098c1b280c100662fe472689e916d229ca019c3f7068a012403c830306ca030455c8a0513062a9c1a88263112e2ad401982071522020c1c280b50ff2192c2b88a73177a1834530862727e102d639788b1155d020e0248ab900f228144c18aa71522008c1fb8033040e020c43987f8810700cc0248ab900f2281470e84c117e60d44131867307ee0d141818365041226247888e1501961fb43568ee280f301e4129803309820fdc1a290430fee0b142bc883b098621d43f68083016a000c0f69368815b189486f4079912e012455a8ab907ee0d141a887f71f0a05a47028a9d079e0e74a21843d204e27a2024c04904a602b48b08142809301e41fb80490fee0d4488a8da1000220d458740ad80f20fdc02487f720861c7c01983450782094c0a1864902d238141e790b3073a0e5c51f81ed13a628ec4ae8a410c4e28f405685fb2771050e82183f70fee15e401982c509820d1441d84c310ea050a041c033267207b405a40798092410c1fb87f70af200cc162889709820d144c08a4908864ce45d081ed02d2213c41d8bf3121e23ec03c87ed1c2a02d4129893a80f30b1435c87010e85012644b80731302020c01984c107ee410c3fb82c50af201e4024933903da064c129821521b61c04019904307ee1fdc2bc82c509822fcc1a283510fda098c70a8ea08327410c1fb87f70af200cc2608345098602d43f640498066410c1fb87f70af20b14260808300e601e441d88b310ca042423083450092130c1d483650fda17e41e34079912e2ac41fb87ef068a0d441e081610c9205a47028a99079e0e4440f81df087a4caa039c0830066081c44b83f7068a0d4482187f70e3e0b142bc807900e619240b48e05106a0f3c8598391020210f40f6833910c225c45428023050e26fc53b803914aa02b4549821b0db2222425d88e1218101ce82183f70fee15e401982c509820d1441d887500e6000412984c302871fb405a800303da1dbc1e640b58066410c16283f70fee15e4260884f1136212c443883b10ea0d1410d8c07052602d40a180770326343a039c03320860fdc3fb8579058a130441d887517e601e4041834506a219cc40f81df106a130c56487ed0202230c21e9339174207b405a8f11028601cc70a4079a0860fdc3fb8579010600cc44b84c1068a26cc03c87c70bea45842618839a5e21fb23e3c897152e2a2c4be904307ee1fdc2bc8033058a1c7c260834514da3c443138169216629f40f680ad154217ee3e3860c815b0b1460386b905261fb444d85f10bde20e203cc8971366410c1fb87f70af200cc16284c1068a349c4258bf3110e01e410785fa80f32a2c38f820700f22a82041c033112e13041fb834501062ac44f189b320861fdc1ce905d1a4234dc16285791076212c4a68f10810702b457c808307ee1fbc3fb8d170bea000412990430af200cc16284c1068a276c542839d1a4234dc41d884b129b2c7c43a8887180e305a041c0ad15f200041fb87f720861c7c01982070046020c35a86d909762e6c4a68ef1008e2cba4a6c00104a6410c1fb87f70af200cc16284c1068a299c4eb894d1a4e0e7469b94031076221c43a8c178436417c7b2408395f20fdc05687f7208600cc2dd86f901064a9435e894d1737190c5cd89dc929b0fdc4eb839d1a6e2c7a041c5f5015a410c38f83f70fee16ec04186f915f2000401183390af200cc162820709820d141d8827f0496029458f894d13ba277c693820f0d72212c41887ed0bde276258fd04307ee1fdc2bc8033058a225c2608345073a348441d884f1e22436c43a889b041e0a4c82f814295f31fbc056904307ee1fdc2bc8033058a1c7c10384c1068a2a3454c80231d4e349c537884f11362be4500833907620a1c13f804704963bc4551930d041e301c0418293014a2c7a57cc35104a6098a056c03307ee0d1457c80ad13ca081c10a8aa31ed229bc1cc836501822ef452e8a8d14fe)) (q (ReplayFast.packedGroup 6 0xac0b14ced8056012ca3b47c18056012c3e04ccb80963e9a662c02b009649fa650c04b291931b6015804b205d2bae015804b15d5314e025802b1ff530c6015804b1c9530ae025802b1bd10a8e015804b05452b5e025802b15ad30a6025802b2445306e025802b28292ee6015804b1771305e025802b27352ffe015804b2751123e025848e91df00ac47746c58056012c3624bf380962ffa5f4c02b00964512479c04b11e51bfe025802b0dfd2f1e025802b1dc50e1e015804b070d1496015804b0a490e4e025802b07252c96015804b16492b6e015804b15b524ae025802b12552ef6025802b27092eae015804b1ff12e86025802b28812e6e02591d89717012c65040138096004a482c02b00962412145c04b00560a2a5c3c04b26112d1601593cc965b00ac0258e9a963f00ac02590029627012c015919a961f00ac9eb4af9809633e2574c04b28052b9e02593be95c300ac6154add8056012c88c4ac9805636fa563c04b15cd2b060258e08939300ac0258f58938b00ac02590368fa700ac3e949c1809600ac7164925809600ac49249bd80964262219c04b005610ca205c04b081514be025852e9377012c0158c528ebf00ac025875e937300ac61842398056012c11c49b5809600aca4f4817809600ac40b49b1809600ac56049af809600ac60d49ad809600ac8ff49a9809600ac73749a58056012c84649a38096474a4d0c04b20f523b601588ec933f012c4d1499d809600ac7fe499b80564382280c02b00961402493c04b0056249a400c02b1001168e02585a29333012c79849958096267a4c8c04b1d29263e0158ea2931b00ac70a49898096387a4c1c02b1c692606025802b165925f6015804b1ccd25d6025802b1cf125c6015804b1e7125b6015804b1c2d25a6025802b1b9525960258f1092c300ac0258db492bb00ac4c749558056364a4a8c02b1e65253e015804b1e3d00260158008905b00ac4164831805620c24a6c02b15c1252e015804b158d215e015804b10ad214e025802b10a520f6015804b10792136015804b109901f6015804b00f920ee025883a909f012c42740578096015a425c04b109525160258ae89277012c5f9491b8096266a414c02b10512126025802b109124264fd851513fd2386520900b147919c62d98670918725543f948b18c564e52432c94f2379031e55386a3018d21865138f07144920d61db8b44906703741bb42cb85f20b2a415c02b1192325ca2a47f9901a2a423e3ca81186629c2380c3df05f2125224fc49f05ae3d522fdc1df294900ae0158968805f08c48b386eb04621094589402d8eba34f2015c02b005e262401689710cb61882016c02b005e00b44b085fb241e2592016c02d005600bc37187e718ed17ee016802f1f322df44ba44d7930a02fa134c2a7053e05540a5855300d505b604693d082734b8c3f9411b8c9636b2025c04b138103863fa8be9101d02662ec8d4d0d2d025e2ec8010812b18442748feb06f5020619c83bd137501ce1f08071829e01aa037c62716d203a4912406d903a269a025c8c30096267408d8995013242241f58999116227148ee8700809f0b4409a404b9352012c13489b08097012c08d89950132025404b804f131a252c08e80c101a22ef44d2404f9352012c0708991009a268427f85fa809b077c1d8862b0dda2d6c0218d432262040ca3c806b0306020400885d51b32338a025c9c909ae26c4025811b132a11444cc8033138a207421e80e113220ec459c89bd067201343b08b6f167a3542026c0e113220bec4a5404b809a013c036806f00e2012c92a80e113220ec408d8995027227143e38073103e26f209ccbd310c101ce026804f00da01bc038804b24aa03844c887c700e626f44cc8339092e12741f491e903ae1fd42ef871f02da12fa08dc0e113220eb409c811b0e0104e609c87019362135e4d482699b82196c4e4413980e201bc036804f00960134134813924a909a64c680e11322026404a809719e2030408e4139931a03844c883ad0132025404b811d01820ddc04c80e113220eb41f48701137a04e43fc40c3875a461a04cc9c9013220cc4d8409b846202f204cc3910132026c061898d073a0e8c4ca899d04d204e43da89bc827309a40708991027227244e284d7035f207c19c880f087a2eac8da849703ae0fa491787f5035e1fee3758b8689af207c0708991139204e44e2833904d2203c21e91b5092e177c1f48b8b0fc109a6070899104d226f43ba8ce5129504e640f8339084e20ac0ee8b6f26a1030e4618391023626541cb899d01c2264419c881f204e52544da80c28237252c070899128b2046c06089a9134a17a430184bb02721bbc46142698efe272209cc04d009e01b40378071009603844c8862b008604e492a8099013612cc2a089bd0bb61edc3e3871f11a6271209cc6ed28f208c490186d8823726940708991135201c4037806d009e012c0268cf124aa04e408d8c288273269470989a0823708b4111862b0086254409c806b01ea3eac2ed84d70a7213d490740e19352272404b809b01c21fec4d840e1938203841d2898d074226744a5862b03be046c86f89bc82373eec4e440e181c226744618835138a272484483f1133222c44ca811b012e026423a843d0f1226e456e89ac81c309a44c689c11d32081c43280c1208e27244e0811b04d2) (q (ReplayFast.packedGroup 6 0x192c1278c510ff21fa4251859889531dfc548424f951a29940688603049e128c254859999122a42127c0d10c021934325839d2106212c4678887128a21e449d824f06ca34dc0f7894c849f03441ce86010c9a192c127860308020d5c3f686bb03e2166426847f9873a034462891a706d60d1c4a684071275145e53280d1151a0e7409686010c0612f4326824f22ba1fe428b87e903e2264c1b28407128a212c43c88870b33086c5e68fa32441145e532864d049e2a341ce87ed03de0d5c1a4894d17361fd2096ca65151a03443fc8a87073a1f9c3f585eb0bda49846908367080e04b45458c93098e145c5e386eb13ed145e10384bb098e1b6442580570e3e1d2441888e7151207b4383870b0b3241c2096ca6501a22a341ce87eb06ce49842038d210bda17ac3f3907719262514425883103d61b8c3708517025a30c2649ca6501a22bb670686028ff3132c3018c930c9a33b22dacd35245e1f6c3a0852900d6153c2da47a7957a0c5c201844515fa11da179c3a11e060c7457690030f4e11bc82484750fe2251461e8c9d10f223ac2c985c905e641b454847a787420c748018aed1e061e9c7b78df1187a25143f8887908ee06340e487f911d620042c882f11c8a17223fcc3a1063a400c3d387f8a00710149ed47a795da1e9c2238a9095db1ce457647a785ea1e044298ec312750bce18e81c90f4e0bcc72247a78f4e164c3fa8853080624ea722c3a51c893ff60ef83af0822114424c881f1ac53fee76d880d0f2625a44084897912e28427fcc07d11413fde2e893a700213f4e8f18f4a9f830eac2ef85d9292a46d27dec339278d1f3e24a87cf09313eee89e90ad1635344e40f86eb0672344c8884fb999fe27f200ac64700293ebe1b9892a9f23285c06889e09eeb20c44714f3586364742780c2a520193bb60ea8103027523464688a169b773bb42684ca987f625a2642c15507c12bf657e81c898c72dcc429901295fb213443e4ac78b9222fe02b88f084a307fc12844b5896a1b4238cd2f51d722f7c68c82bf1bf119e633c84768a6722544a5452782fa149a244c0cb01a634f223ecf2f0e3103ee07d847d15a603b484e447da30603ee5e986fd01f6105c23e92ad0e3e3cd223ecb5502a62bf207dcbd308fa2a2c5e986fd01f611f42308c6288fb03ec29986fd17a6118445f8f4b16aa201c0b0871f08fa2a645588f0114b911f6563847d09122862563ca2314623c04515447d868a11f452d8a9713c62a8482f8c61073a422c85e91cf10a6132449d447d88fa0e744ee8f0113a911f65a489b308fa388c52a8a930f5e1ec487c85c3158d11f65a4905f209e214c44e900908fa0fda631ca8514a6284451485c70efe26cc4068b390cc2197c224885328721ed444e83f6917f008459e8bd318c512265098a0b1d6a302207dc533008e2a446dd86fd17a6008c7ba80c70e3e201c07d8429091a122445f933e8a671bf45e98ca91f222a745308a83190a12ec548861101d22b4c07d8533284d32a66548a7c9f233e4462e86fd1b3e4aa40118f749f231bf47c883dd18b93e9e0cb8bb89f231dfc35a86fd26ee1dfc37e8bd3170a29d4604871f284e318e2aa8c62824303a40904f758ea21b447b4c4e91e213d963f4834706921b0c00493069e730e6c79c4121877a0482191c3231eb3213c4504f3b90d6215a79cc21506cd069e0cf81a70275182e200836b1e7e030436184bb0c153cce02183b50ba200441268d4301053cc60818ac28ba3010c1da85d100d6027c26c8d4304963eac7ba4d4385060b4c14245d189c617442a041a59b322ff433781a5027533de1da8d429857458c5f18c2b15992d7666391630bd22d7c5f18bbd159a111461544b38dde12ca0b6ca3f077228fc0ef8a6524de05b452984cb14ea383430180c1026e03d4081861d0022195c2ec8cf682db17ec51f4019a5c217642ef8b5d0021005e1bb8375224e0f940b680f102f6005c00c80dc9e3f1e144a54d53963630cc1038d529e272d2447bc8f710ad3c4659e8f4a9e13310427480889dfb05cca584ef7967a4cd2777d19701093bb602b88d49d0b06c47424ee391be24ea22fcecb08bd3b36427890f0e8d3aee3908a428b2b088c2ca4ea3810a1832750cb4512953a6e86b8ad29d33109c8224e958ec24cc2743c0eb077608c41bc4e1589d23852740c6eb075a47225b0cb6125d939ee07b891a9cf3092c6124e6f81da50640354da390a6368a736d4010dad399e75d8a1e9c9713a42c44e478c52184a71ac5870d9e4bb2716ca11221a28a25f8cbf11c3f1dfc140880c97e330dc70f8b390336252c3bf8bf1229a1fd43f98175057215ac4a24e1f8efe1ec417288469c371dfc70bd0fb0f612ea604783b1292a2ea2016c231075a00b48824e158eba1b62709c2230f9138262ba8df89c0b0b0c6fcc17512c937a62dd87f2996705640458fd907c246fc659843a9bc345a45534dd79cf62aaa6e5c15907c23f642aa852d196601aa6e0c783236136fe0ad863c90670b6411383af106536de398872f127536d61158e869b5b1a7c8b1893a9b27449c38b4d519062215a6a6cbe714a5352e1b8836f050d34f64a6893a9a4b132c58e86bf058a2e1a687cc81150d3426429893a870b051c0354303a3d2125a025c04b070900ae015804b0605130e02584c299f3012c86d4177809600ac0bb41638096) (ReplayFast.packedGroup 6 0x294c38f890d009506be3ba81ae85e70d443998c650c96012a0b6c59d056228a42fa819f0a5e276c1798a9102da2a2c3998b4915f217dc53a8fe922ea214a0b6c461103e05b2179c9db0b3a11841588a290bea14bc1a88253006a0e9c53a8e0d14a622bc2658c3b1fae3b6c179459d8fde0ac451485f5033e14bc1a88391151a28fc1d083a313ee276c53a8e0d0b3a2a1c80d8a8b0966294c2658c3b1fae192c22786a31a4916761188cf10322030471086d6856317d40cf852f07220ac42ce8a8704620de406080c314ea383452991c90dd6180c54584bb1ab23bd4544459d8a5e067c15883c106a20e44546859d13b60e8c51f841108a2183c545881f1785183e351935d0e6631945b387f50c9a0b0c205459d821214bc0cf82b104a617d4339839114ea38342ce8a3f20362a2c2598a53099630ec7eb864b0d3e25144ad459d8a5e067c158803503be104452982990996326c54542b1951a27dc1d283a113b63ff451f419f8a5e2a34542819f13ee0e941d082b1063e29945488d9f276a29d218fca87147e276c542897b06fe28a490485651522367c64b8edb20be23244b042b1951a067c4fb83a1147e0e944ed8a850a5e0ac41f492091d522bb453242b18a5e2a340cf89f7074a276c1c887ef06ee13f4060925c833f14bc1588a870462067c3f78d1712a50ac60cf87ef1a2e1fcc399873d0e7e2a140cf8a650fde345c29783910fee0fa415886b709962a4479190a1250e318c9c58c16856317fc30280c11f6638620cfc60f14a614bc1298a85151a067c54582b113b60e8c2ce8a3f145202247c28eff0aca213c450831f150e3c2465e8a88863f171c3998fcb180a0ba418f42b18a5e0e447438fef150e0fa439987f4833f14bc5468e81150e1a8c0cf8a3f0746276c075918b040e3084361419f833e11842978e81150e183c5298a8507221a8c609825306a204244bd8fef074e28a41f488b31f0a1fd439f883a833f0e442978e81150e2a446d98a29082211441588ad1033e078a307c52f151a34344ed83a3147e030c543860f15162a446d98a29082211441f08ff796120ac26d9ca8519a33e1476d8c75a0be20a635190a1182d183e546852f1a1a276c1d18a3f011215940618a87150a144c2fa860f14521ccc63286491dfe1fd442583e9119e459c1038cd08c1f14bc1c8859d13b618a4307459d8a5e0e4454683a3147e14445d38a87040e2d9a297ca8d14220e5c1cd839d13ee276c2ce8c75150a28fc5088db30a2618a40908f311fee2a2c79986ed150e20a439990bd24e6085c2974f338c5204847988f329fef18a43778ff69e63074c7984db3950a294c0198a751522367c5b28c61199223247d34c75951a0e744ed839b13ee0e5c51f8a75006628a42289027151631d452984ff1522412c3bf8c5d101e2ebc37286650d5e0bc447b4c75951a0e5c51f839b13ee0e744ed859d006628a422890271516189c0268829150e2e86399835d8d820d743fa4b9d8cae2a444068811087a409c593c77f151516765328ba1151a0e5c51f839b13ee0e744ed8a751b662a2c0199375210641dc5938a29128a114463a87f50e662a44543877f0b3a01346ef8b9c9e170bc43724c7587d21fc463a830f20122a426d9d02708a234de0198a2886030ce41804ba194ca1fbc68b8a75164f1fdc1af8c32926f447c9244903994a37e2414c6a30db33b9c54346b9918a20a437081eb105a434a2ccca65019629d43bf88290dc23f342cc46b3972e2a422ccc1eb11ed02a61f5834507822a341cb846115222e5c6418e1116d611c4237906d18360ba442f884d120602a4333836513024d0c0e181c51e1502a6054859882d7227419040a9951a0e5c514834507d60d942308a91172e19942378471268605ac4cd80a9164d16665148e11152108763fa82c51276237c2f4821d0b321ca435c86030fda07bc055893712990876162884f111233e410e81ef0d6630622ccc7f5058a1af44278cf91112087428bc1ef1b6512be532864d040e12bc4e389db049e180c69b8a8b09762e8428b8a870fea294c38f86e90db112be0848a650c9a192c3fa9037058a180c179835b019621a42cc8c19178e12bc8178f06a06f193432585f50bfa0d941a383490fea0b14179893b10d225342518f71205f187c0cc80fc86b3458453a924b24c6309c619884b06b21fb425386af106124f63258c3b0aee24f280dca752036492c08d869f12762a449898cc71fd2214a80dc64d20a6423a661cec11985404e5ec8a8ea01f180c7eb80d4a01b2d7c6138d08a0170ef406d81329f4729c45f18a3a9cef195c73b8d9e9edf1c6c38b8ecb0b5a26da781c6090c1a138c868806a9b774a1c7348bb890574a1c4154c9f812a181c36b4c9380fa495a644c113102d2f363518b7d1a5623da1c3c4cd098a0e1c87c8488976b183430480e909d24d3a4a8cc970cfa1fcc3fb89510ae6268a576c4e9193d05060a093fe8bf300146dd42f394ca192c4a2421f951a0bcc4fb8a650c9a192c38f87f10e761ccc10f8945150e22344c985f9142208c436b84bb110f33c40608aec8bf30d8c79f834720c6091c370421f94ca1934325873b1096221c3998a8d05e6087c261821b068e4c2c2fc87ec93271ea4618818d88de063423b4879976a1eba2ccca650c9a192c3f684c30fe9093e5468a6501a2180c1ce86010c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a243918a9124e2420c68c8bdf1f3630dc204845505da35242acc94510021eba22ac7070e121ac42b585971dc6151211dc19f04762a3c44b8455145113062c28d0a825b04b41274455952216dc3bf87af0e3e1c8c54487150e2e16842be829f0ac647a4196c06b0022052c91b423b903a16dc3d281cb033e284411d89f715223e2420b8bd912a62a1c2ac893509362a240ee920500d508ee22a81cb033e0ec405a85db008e08ec2608a9084770ec405a8069065a09345ec823b04f902d640e8b3d166e125c0ee80b4898320742db87a50396174c2c2857d0022075c38a849d24e20c3c3da445583960ecc0ef8b370bb616142be8a530e2a2a246ac8a748533077c5ce869c8397067c5088455151e0a640e58a8b0bb222cc69b41cb88aa072a14cc45505322a2c0e5ca8f033e225c0e5429988aa2a3c14c819f25c21c7c260445588aa2a445b190449787019c4048ad31f362a225b1c81d087a11ec5a3869c88ab1154a4a49538b0a2022459c4531d551f365ec8a8688ab20742e98b3d10050a6654882990b6e0bf40cf8a110ab217643eb87d100223d1422a8d37151d15661878a8b0efe1ed2260c4511ab5120e44b8a28853310f414c831f8cae204454842998902120c34e41cb88a228a20cfc19f152106be3528a8718262a242dd8de9180e130489a419f833e2a2c40f85591f82072c19c81af25c21f344098299087a07745718d351511072e2ac804b033e2a2c7e0867313ee046418f8a6513b601144598a8714ea38348a98fe926ea2d2c52986e90396254c30184bb0a763a348748a8892a703040869113241e482427a947909ca22c20e5c46112a6214c43b81cb023a0304889820d24112d2e01d84ff12b724144a9c7951e4a203a459c55902320c7c4ed89f71d6252645328a751c1a454c9ba900c90270ce41db8496835f0edc0d747cd87d248243fa85df0e3e4b8238cc73d128913065ee8e04833f156454886730a2a2ce43bf8a87101a066c3e68a29098205b4532819f01863c24529871915111f362ac84110a22444c7fe81190c1f03c491b45599d322a3a297c59b1ed50c8e3f78a851a2e254218fc1191c1a0464532852f064614bc18f811914ca0eac3f78d1703be3ff45488a2914ea3fa48ba816d1516207c7e08d010f9a1262297c11914ca0c7c529841121aa28a45428a9114ea3fa48ba816d15163f043078d00863f0464706831f188e0464532831f0647204c300431f823229943f78d171ffa17ec5488a2914ea2a2c7f4917502d904661d584611b1e067c08c89db063e31345b08629116504660cf8a850756363c4fb852f14a61564103832324122d840359113150e449c16d8227018204640424323951a012c0cf8a8513ee14bc529803b0ab2081c133867b1b1a118419188b389d25012191c56505ca081c5438b1b05821ccc191467ba92e3d9a2acc03b00960eac1ba8ba706f24bb41f48a29018215943fa87f7023a1c7c33d86771c162a4425d8811101a3a7c4e086d7150d14be0cf83ab0a5e0dd497683e909c61fd438f8a8507562e9c5148f8525da15945488d9f0dae3fec543452f8a5e444c90484e30c2114be103819f150a0dc429792fb045615945438a91226a2a242ac843d0b3b2d9453a455995222a146798a291f0a367c7fd452f86e204240cf83ab1b1e02142978b61046608342ac949503424874908808b232e0e3a2acc50b16c514be26c8207033e04245438237226a0b4c54481a10a1633a20d0c3ab292a12540f181a1011609441c7419f8756363c4fb819f1fde444c1ba89db0182081c29792fb16c2021478c8a87224e156408c887314a5046654683ab009600ec90f9135047e04645444559951a0eac0258625226a294c544803b243e08fc08cc11901ea0e3ca4a85590e3514be10389db0ce611840258a8d0aca14bc312859d14a600ec6c68119292e047415f818b039620ec43e452f8756363c443820104562a1c84b8a8900d20e148498608833f0eac4fb819f24120fa44ed852f0182104451488b30f86294a459c5650b3a19cc2fa804b007604740da8fad15163bfc3fb816f12c9167633985f508c2012c3128a7514a600ec08e811901f237643fb452f93b6159433985f50756012c5468379040e18343128a53007636343fa87f705823bf44b2419fa412077c075862718be184c2718d6080972a34297819f009629942ce89f7074a0ac22cec52f033e012c53282f3147e19cc1c880890aca16743f987f507d237e4161837504622c6c543459d8b3a2a2c297819f009629941798a3f0e661c8c5438f0915111676297819f009629941798a3f07222a3440f8a910b3a276c1d289f71f820ce47408089150e06bc84b87e10e9a2a22343c0891f82167440f8fad0d2e075c343847b110e092c083838e910f2d2c751468781120ce424b9495028e1a1a2cec1df0c4e3eb4904837e85e72a341d182b1a8b2276a025c5f50a5e0e44546859d00962a1c15883a513ee08c41ba802f07d22a2c68c8887151212ec62042b193b617d47068a7505e6294c2ce819f03be14bc1588a2915223fa48ba816d1516207c7e0869d0c1f195c62542f3833e16741588a290bea29d47068a911fd245d42fd8a8b02db2d244298af8809716741588a29033e14bc546816d074a0bcc5458fc1152227dc19c819f103e0ac4514852f06a20e440d78ce50fc2) (ReplayFast.packedGroup 6 0x2a443d28657075a12cc4ed8e11145200b4543869f06423efc60b45d38afa120c127804b00da28fc5468a910f4a29d4339840116ba299431286d90b4f1fdc842869f0c9e0c84801457d849e012c0368a3f152229d432b8a53198e232472e857d142210046a684ff17221f9c2f886e31236431c47b457d9522195c0368a3f14ea331c0cf856b94a639746a68cc909fe2e443f385f101ea1b8c11f891b071e0eb44fb424f951e01b451f8a910906195c708824e8907120c548455f875a2842293c2f3142112be1d78b5901e242e2241d141151511563ee868d0fbd0d669e8852707cd0c7e7728a10849f4774514419f887a0c7a0abc06d147e2a341c8804b07420e5c1d18a8f13ee28444ed841d06ea081c11882751bf5021e50880a9145101cea3f8a9080db021c03680730b664edc3d0412da1f224d43908c010e0a1ec417f894902ae41c2039ca91033e021c2e98a8f151611543998a87090619c42b580730e7204b412791e9010e2a2c0368775167220343fb8087033e28440cd81df00da1dd41d98d63133e29d402682f11bbe1b92127c12d0ad6174c547845500e6021c5458733150e1cec1278a65033e28443fb8e7506b1093e03480670c4e4892096c56b0ba62a3c22a8073033e021c5458733150e1c8c54484830e721cec339812d0bea189c4b28ed702c2059c034922482cf524c2af412d8ad6174c547845500e6077c0cf806d010e2a2c3ba84830ce20f0439d8a650c9a203c406819b049e04b48f48495061e059c257424f8ba62a3c22a856b076601ca096ca650c9a01b43ba880f101a066c036808715161cec0cf87231512120c1e084af0b4e15f4a2d4073951a067c50880871516012c3998a8709061ce439d867313b601cc1f491e90fee04b4532905d0fd6093a096c5f509d2259436b820700c101ce546819f1422021c545872315121ccc54384830ce21ce439d89db00e629944e3824f025a45842f5926100ae1fc446a84d10c0901ce0cf80728ce310f459c407399e61ac433884e10abe0a7c03946b189d219c63088dcf07c1120e2418a8a8ba724e42b5c71f08aa2a3c0438a8b00da1dd40cf8a1108c215ac0ee8ad3100a2a245438935186e3e6c4d587b10502066c1738ff907ed15ae38f8455151e20740438a8b00da1dd443c4559887a3e6a22ac087151601b43ba819f14221fcc84187f508121562043c06d033e284433980870e3e1eec2b58a8f08aa174c0778d350ed62a2454392b70fea1b0484289ab217a37e41ab902a8ba7195c5488bbf00d915ae3dd87bd103e1d845b78b3d03ba126c34e830b036216cc0084455a506021e0438a530bc2207c9f98bd3151e0bec4fb806d08aa02b487881d70ce111564ed819f1422271c5468a65033e28441cd806d0eea29d470688c518661f64325864d01ee2f1c3fc4087810e2a1c351806d0eea2ebc53a4269903e337c77b41cb86721fea043c087151201b43ba8bb114e906be0cd80b585e23daa043c81f00da1dd40cf8a11165648bc5478a9103ae203432b803314521f1434e406d833e28440e5806d151602d45478087035e11545448749006628a467983df04d21c522b1c5e10dd21f6a22ac1cb00da2a2c04381af1a2627dc05a8a8f033e2844230803315220cb686e86ab21422b8c67f819b17710a661768454835f02d45478673150e0a64529832d035e2a22196c19f142202d454781cb00da2a2c5438299006628a4043881f0ac60f7c2b582a5053e17642ef832c8ad71f6c3f083390de9158e0cf8a11039601b454580b5151e0a6452980871dd6207c339871f1a6a1fd43f981dd09360ce44fb8215210e39946fc4299810e01b454580b5151e012c0e5819f142219cc67289f7042a00cc72d8a291512421c77582990e3e3d4c3608e330fe61fa435d8df8853333cc1ef9237047701c438a4087816a2a3c0368a8b033e284404385df23d234da043c3e904761c7c05a808684770fa40368a8b016a2a3c025881f033e284433987db0fc20ce424589f715221fdc0198a290d3a47a43fa86570aca29d411d8a87042a3bac86c836b1a5e1b0c2fe8964847720443748a531a9a332472e8b9109fe1f9c2f8819712361b8a05ac7cd016a01b4545881f0396067c50888090e3e1d2c5b78a8903ba1a9424d83391cb227da05ac06d1516207c546819f14220fa420b8b3d1452177c3b087e1067238e44fb406d8ac62a3c03680b50ac62a3c40e823b033e2844546839b073a27dc14c89da816b15ac5448563151e067c50880b513ee2f6449a8a86816b0ec40cf8a1114520d142b58a890ac62a3c40e87a5039602d42b28a9124e2174c54385a112c620341f483f307ea16444b48bc28ba7158c80945a195122a1c352872118020d9436084bb124a3654532456b8ac61bf45474563833e28442b18a91112e28a42d090830ad51686025816108121fdc3fa916102e61c7c3998a6506d62a1c10386d722163f8a2b5c5630476072c0cf88971452365c2b5871f0e2a1c5c2d084af0fee0fa4134c3e100e30a9414f82690022153c84a8070895f1ce449d88ff1146219c4a2804b033e284433987f112ca17d42e9807b1192195c33385e9049e12bc4ed836324a6338c1a3894d01fa37dc52945d388c22f544a545a1854a0a7c0c380110a9e4254038909a8ad71fcc3bf8559901a203c6a48e170ab1158e3d2819f1422)) (q (ReplayFast.packedGroup 6 0x1d2437c80d90096021c51f867322c608745d98a1117c62b343258cf9159a0b042008f37203e06348508c2a843b2a2c06c806d147e021c8b18327150e1d240258a8d0ce627dc80f8a7524962d746138fe9198e40343d38403062e457c5a5821d14a609ac37481151c421b42193c0d900da021c51f916314ea2a4434f8fe9064d0d662dd8c78864f331c60b40d981b22a3a18fc5fd004a26f2179c5ff0d86085c4de42e7986600943018575098a24ec41883491b910366545806d05ce28fa043ca6501b2021c5484155a20613a436b83710c2103660368a3f151a0e5c293408782aa1dfc406880f02aa1dfc179808714a63d340368a3f088e11143d282530dee299406c8a870ce637c461e85bd0b86200438f8f6b119a2ebc27f88c50fce1fa441684d50da631dc0538e43040e276c1b3945914210bce0aa806d147e2ce4223806d147e4c4c0438a5314ea059e3bf904b09fe2ebc37286af11ed055654580d9150e01b451f815513ee3a0450880a914524774547808714a619cc0b38a75198e26a422282b19d7e095627f824f90a6438c40b416780da28fc54580d9150e05544fb8e81142202a451491dd151e10040438a530ce62f8c3fa81670af21114223824f17362594327885322fa0b1447c8b7306d6233c08a8d28849f100402881bf00c234844548347113e221410d4155951601b451f808714a629940aa8a1128b2276c12a8a8f049e10142cf87f684ab01b48ee8b95172e2b8c544424f810e294c5458155142203640368a3f14ca19cc12787f70fe60fa420184fd13b600ec12a884b00ae233c47889291a5109562b98f9e849f2a340438a5300da28fc5328673049e1fd41f484031bf213f466585751c16276a127c7f10af2059c4b2864f088e45f418b82c5049d0556546808714a601b451f8673015228a48ee8a8f17c62b344d48579088a111c0aa89650c9e08448be8317049f23f46c68881039105562008a8d200605cc985836b1e921fa41a482550a4a1b8a06cc2f300da28fc025808714a61a7c1588a290ce61a8c842946f1e46145406c83e90fee059c4b2844702e6252c42988a7113a169c6228a1108322994339806d147e0bcc28a804b010e294c79186a328de03641f487f702ce111c429889d1296229c2d3869f210a25940b087ef087651644ed8b4b14e9036617985151516012c0438a531e461a8ca37908500da28fc34f82b114521ad41278a650ce603643fb87f502ce259438f843d088e05848018cf307c20f7c4a58853061e0a7c03888a7113a01ac2d385df04a6162437a84dd0fbe055491740d98a2a012c79186a328de421434f8a65080a100460b884b109e2844223906d10c6228427e847513b60c8401d80d885e70ac45148a8f010e294c8ee8a8b170a29d2158c08714a601b451f8a650ce602a450882f305620c7c1f483f107da2a3c1ac8327110624ec264838515162fcc2e186bf0d8e3274890438598462e5438f8d7315110d660368a3f198e29d2193c06d147e110c5b58c8310a626945a48a89172a2a2a18fc44316d63844641847108de063c4cd82e910a631b445288a710ee22740e4831f064e24ec856913d056a47cc360432785d20154264832118022f6c3d587a9207e19442bd84f70a910c7e5b5831d16950ac60368a3f0152284453282f308860fbc23881bf05610b9e8ee8a2901520c7a0b3c167227a1fd20b3d2df064e2592043ca6500da28fc339816715160b9c54386a3070a021c1ac8a9109062a345438a890e422a4470f877714522e644038a1124560fa41cb85a1101a45a470d834714ea199447b435988aa2a3a043ca871516174c3128a8b150e0e1404384bf1522201c2418a291732478c21082a7220e138c5778f6f0b5a184c10286fb0f42467411e835922e1120e0368db1147d021e0368a3f00d201942be8a8f16aa234c20f8086870b2a1c545838509061d642e94483870a2a1c54584830ba72a3c2bec5151521120e38f806d147e18943ab8ad3090612fe4398f028907120c30984bb2179120e3cf818301da42dc043438595161894667838500da0b741688a9109062e5c59c44838ce20f7a173cf9914c9059e5328167150e1ba42738e8d15121784312853709ea2394548416780e62994a1d8a8f009601b43d286250a2628fc33986a308aa059c3fa87f70e7e1cf44b292df02de400c1738a912142111c5cb844310ae01f446788a11152120c10a8255142245a4358880b2351120e30586c3099e00140038851094d059e339806d00e62994a1d8a8f0d4611542898a3f07d20fc42028403080228a450889030fe61c7c39e893b00ae23540b386c3099e0014003885b094d059e27e89db00e650ec547806d00961a8c3128a3f040e459c1bd89f7008a03b40b3944b09ea2a443718d2b21420954592844728cd059e26c84e302cd115635a8a891bd244d46038ca51c09093e543806d147e19cc34f8a8d150e2a2425f8de9180e38246b9419f94ea492c8b1900c80e715f4241806d147e2a449db8a75033e01cc32b8e11198e33fc5c88a2911922a242e9825324fa093c54386e90e921152127c657049e01b451f8a91172229d466388c90ba638445148073033e33fc5448d9710a615f402590851b5a299431286b11422085430546b190e63a8a2e9c83d11fa01f445085d3142215f424189f70dde093c025806d147e) (q (ReplayFast.packedGroup 6 0x12c08c8a3f0fe6100c202873d1096218c49d87ef098a157c00180d51f91157e3f9873d131a409456d860083273a440c9803f08da09aa2a4c0eb2641149e40383e91b29148e1628dc912763b34351820f131a1fb228dc349106113de3f7804b023228fc68b8be28993132432f894a89ab0fa438a8717054e01c491b44c990922032203ca890d56101a254c661064d101e548804b150a197c5448789101e390438688e516a60bc42558545114a168a0f1c0711ffd05de37086e50d5a14220a2c4cb0d46171c58e90bd042a085c10781770a461b144c4925a82330464547804b1522367c62e8bd31515046608c8a111a6e012c08c8a11150a078c5488d2718c20514543948f1dd6305c4a2866120da23ac40881970d06172c6648a74864f0bc45dc43238e2a3cbc3ef41458096078c545832314ca0c9c5298a91150a31841e0846114ea05146cf8c0d19920bd47d343279522012c37484e71d1a0c9c54443238992012c54281191422190c19185f50fee101c25444c980962a1432187f30aee498a254ce0d0fda180435786ad09110c8e0db87f6853317147b641e380962a142548a75181a2a420b1c41106f60ddc1db823682330eac0b18a8f06a211840258a8514ea2a446cf81451d7e0c8c62e8951119210f408c8a8b0c8e00bc54389c114522ee42088299030e078c42e416395220e1454481631516012c6cf8c5c8907029c41643859522012c193ca8522ca29d214cc4110fde012c1dc897b06ee299468b8c48843f1cc480e4163884e353a0abc2f505310516025859d150903666068a74816f3b6c60b40a9872e01441ff8dc901a60dac3f583470692180c30084cb097a05bc4a6847711060c7410d40878efe1fa41a383492626149436f4073872e4d8c2658ced283e180c2ff80cb0f8226f2036d167040e450c360404b815228440258a8f00da2a1c54880730aca3fac0b1821f01b101b60548a1100962a3c03985651fd6021c53a806d147e036439a84cd187615c464e86c7158a27da039c0a91422012c5478a8d00da28fc1938a8702ae02dc1d083a313ee276c03986a515121d5c7f5827480e72a34043804b151e02a4508806d147e0c9c05b83a113ee0e8c4ed81570e3e2a1c03986c117ba081c5299167240618ac3fe85850d2d02de0ab871f010e29d40368a3f064e2a1c02580a91422058c3399057028a27dc1c280b70d82081c85689bd181630ca05bc08714ea01b451f80d9064e492c0ab871f1986058c82b8a870ce61fa435486a715224c4c663884d10ae252c4e2887510fa20c45a280b708e905160438a7500da28fc06c83272496055c38f8cc302c6415c5438673063a30f464e847509061fa435486a715221e1c663884d10ae252c43a887d10622d1405bc1c9018a03dc0a280b689071b045ee90ad158d0e16054855e82af055c1c24455869a20c21c2c06d147e021c53a80d902c6415c0258a8f015228445cc8a911452416c5a48cc71d41055e0368a3f01b21e940ab8a291b622a42193c04b151e02a45088a8d010e492c0368a3f064e0e841d189f713b633c41188e70864f012c5478a9102c6021c53a806d147e036482d8f9b20ae2a2466389c508de0fa47a540a980962a3c0b18a8d010e29d4925806d147e03641cb9057064e0e1454380a90eca201c54883e920b611c423789c50cca062c30e4385864e01b451f8a8d072e021c0b180d914ea415c025924b0ce64d8c4de8ed518a50c9e04380d90aca02a45438735063f133485e40a980da28fc06c80a91452012c54791e302c62a4410fcf9b1e962a220cfc199163d012e06c8163009601b451f808714ea41245488cc72626067a0b1c06d01b2087c3d2816310450bce0cb819b187d058e18f8a1100da087c5488b97147e111c22287ef010e036453a82f3249619cc1c283e90ffa478c2b28455150e0c9c9b1816288ab29d435a8565142201b451f80d90f4a01cc3bf88c508aa094c18e8f4d1be211dc2db81b50d32120c2898bb10dee3d445444483810e01b451f8a530c56276c5a891cb1591115606c89f702ce294c272843b8dda1b421c2c06d152228fc223808701b229d43d288070e3e0c9c7a5880524e205847f48b0e864f0c7c508806d152228fc2238445010e036453a82f324962a1c9b18cc30876252c8298463128a41643db431f80da2a445cb8a3f088e111420e88070e3e021c0368a3f01b229d492586730efe330c3d78853161e416447481610b92201468742f380da03643d282f2843f01b406c87a5043e0bce0ab86b2843f2a441938385043e2a3c043806d147e036453a924b0ce611142238b9723be10748f18a87142215949b1843b02c743641c982f3063e30cc73a816316250e4e7eb80d30d7a0e4a21dc08700da28fc06c8a7526c6492c2fa8cc31ea6214c42b820f042a1664173438587d20c9e10f8803151d087e043806d147e036453a85f5064e0fa4202840307e210042318a2914220e1410f864b08761e0411c8a9088771ec406c4385810e036421e8c3b17be30cc54480c119e60f841ef80710fe612ec06c871f0e661ce454389451096233c36886d70e2a4ac4103877513ee09943da826b05e2200428d9192864f1fdc06c808700da28fc2fa821f0fe9036606c8a90843b111c7b540d9843a2a2406c806d010e28fc53a8fe9198e2ffc2018f76843b01b45458327150e) (ReplayFast.packedGroup 6 0x286462e9442834f18fc00b41a5872e0e744e9810311c229040c3808b1b420e44a2184f1147206943148a3b0bd2069c52186a3002e36f451091650f2e2912278c4ff1f1a3bec3c987951e75069e2fa81a6839b092c1c741a78dd629048b28a4520fe3a3411281a709be13942bf9017035b36fc00b41a78dd641fc1128e8d0eb6040c9e781cd034e479480b41a789b6036c68241a58dde4e9c02184f1148228f40d288e10c7616dc2eb8683002206d408181ad034e06ca31dc0430dde1a9c29f808d09ea31ac7b144f18dde4e9c0218eed0bc2351c40c87a70021038e6d086ef274e010c1c880e309e218ec77685e11a8e206477087a78b5e1a5a31dc3911b42038c278944300861bbc5098189141e0694249863b22ca285c3a587a7141a1ea43538541011a1e6426c8f6317ee3eaa3d4c5dd23c91e9e2fa8f07002e13d459189c28c7718ec3d344f1943e18ac73584f10f4f33fc50b44f1941e18a4506862b1cd6368437793a709e2005c61f80f50f2f1d2c999801108ba05646e5863c8c771d2c10691e489e318ac249ce6b1ccd038e50487772886038c31586291426124c50740e381c613c400b449388ca2832071c4932886368402186ef0722038c5098a0f034a30343ba937d002d038e2498da10dde4e9c02183911dda17846a380e31dc24d1c2d79207002d13c62498da10dde4e9c02183911cce195c7358eed0bc2351c77085410a1616a46be9021266e13c2071c7751412124ca21880f101a320c21e8657140e005c8d68ee1245e156c74b80e3220e2bea249c017142e1ddc31d94431432124c5f8463b942e28243bb83a3139e36841c894431bda283c3be863b1762282a31dc0230086351c2f0862b1fc2150433585a90b6212ec9a3863b0d3205e403584e50b7642f450a477d941e45945094777943a2adc1cb8a4a8e2701ac948935717d608da384cb7d14591beea5980168db32a6455b8a6f0c862ae453f93e70d762d3c51980171d52100c36c856512763afc36ecd231192214a36cc46125e62c5ca5a46cf8052323235dc1c30cfd1ace28286b3118913b63088d0d09d91ace69587968d4f1bbc9d146858dde010c3158fe08b6b176434b80ef0b6919c695b870713fa2a7c72c8a168ca3176c29d423b84761c5a30ec3a313d1184e54092c50c350ab6152845b0559182e2ff8601019e2eaa2e9c71f149a2aec5028aaf16de4e4c55a45cb9442281c5f18a34806300c452d45a7a5ee290a2d0c20127dd14ce299829087133f9400b415b82b6005a11ec23d0711167e8d4929c8b3306f4223847089ef1bac36844c98e361c5c2d693d0881f0e5c81d438595821d1485481c3121e111c2228ed100f9046644988df052241c438440d98efa46c204ac2151cb23ce41b1817117e5012e308809509d21b3c4694029928a44a200bc40f151a046451f801714220e5c0148a8f070a2a2406c8a871522012c54286490c8e26a434f8d23088a24ec4da8b9110a5103e00b8a1100522a3c08c8be3147d07f6200839717c61fd432486470e6226a44a28d23088a132206cca9100962a1406c8017142200a454784f71522012c08c88250eea2c9c0f1c7490e2e3de438a8f2f24c900a65468119147e005c50883970b322a440258a851a46318480f894b112a00a435181e30df2103c2cf8347041e07f48e782948b3f2a4408c8a3f002e2844207804b150a348c80f80290d462df453a8585932a0d2448a440f83c61be4546802900962a1408c8a3f1522005c5088d23203e318442b886b0fde16144068c5d0dba103c47b8a750ad7267477d440f8d460e5c1a38063041e024c8e78ddb0d86101e2bb8ac083c700a40258a85023228fc54880171422348c80f8c61129622542cc8a8919fe26ac4238fd5080d00a60258a871b3e00a2038c24703e6001c5fd4029802e16645148a911022203467f8c5d087a1dd45448a8b23521d2c38b8fff00e20f848f1857f1a761bac01440fd81a203f206ac5cb0cfa507432a4017823228fc0258a85002e276c0e28a8d07462a4469180d5088a078c5478b7522be0afe42982bf192e3d5c49d41e39522035421e83510b3228a47168b590b0a20343ba8cff0efe2a2454591a903c503560258a85023228fc5488d23002e276c2cc8811101e2dac20780d5151d103e08c8a3f00962a140e28a8d07462a44873840308ea0ba415fc9b522f61c4a06ac119147e012c54281c5151a0e8c1a887ef08ea11c41748c1b057e227445b88e9081e014c0b881750d0a1eac8a885ca802f166451483af002e470457685a1151e046451f8a9100962a14532846514e9005e2b583af0b3228a406a841d09fa005a06ac56b00962a1454383af0b3228a41a88a91151e03540758d9d212e25fc8d48a888ad70d44548804b150a046451f859f04622a1c2d08d2301aa34346ce8811087a15ac53a40d5951e012c06a45a1809604641d78599145210744018769104d167e1d7918b0b3e0dd206acd1701aa1fda2cfc5991452012c1f4841d151e345c3fb45999522012c08c8599147d11b67f592d119210ad6221899b08da21c44a282b51e4d16761d78feb25a24a022cccd9f1c2116160258d9e8afb110c8728e108af7212c5d58863201d15c60de82f308e1157e124844f098a1f4a06ac1090096299408c8a3f181e100c20287f30e7a212c43180d50bfe0a8430240d58212)))) (q (q (ReplayFast.packedGroup 6 0x48dc1ef8153162601ac19b8297003200442d985ad03492c4e5898aaa96472aac8f48b13841a29fc583cbb114b9072e40f81ca86130cc418487e0860b0cc418287e095f703c41ea934a95cb1764335869c95b705641f04ad78cd61a62562c5e118f512de25b8d5c9587195c31c4a91841a447c9064a8f851e4e32546c4db023e2a2e0ec900a95131bac65a430b8dd6529c3ee830b060a0f7a543c15b100e47d48f14a858dd632d431c815b096a069253ac15300d5091635588471f9a0914038453385da14ca532c4e10da128462b28a111c81294e4fb8638947f08e45714a2995da1672508c28923c60f7a2eec5dd28a127de6e78da693b7150c0d249c987ca3fcc2d049c79a462dac4a549c3883a44345ac80f106ee0dec1d691268957252c45286a5160e2fec25588e49037206c99449c18c8a4a7a4cfc1a527ba005a4cdce27195e50d431c49859c4e15fc78b8d670c72234c6c8817d1961258e8b28aaa92af18a45b64953a7ea2ae2494d1bf1ade18e2492c41d09f9247e0628baa922b0f542ca48f9948e3aec52248f394fa29ec3918a80919b2aac5588721154522de53d872114f122c60138a6c91472aac3918ab08a13142446c88dd105a41e441e48978d56431493a487d8d561e2c59a487988062512439c6d10dae1bb44b5486786a20e74112803313cd21762f4865b18662d7c8ba88c91312252a285c59120b23daa011c7b10ae61ed2004ca3d00fe3684504839d13a6002442e8a390dde010c49f862b0bc23f842858d81149a274c49f85a90b6217843778867147617a401148678c56319c2e8402393a618ac01188e50c3e291407a8ac303b625ca42ec07f14123a741ce80091b42274c011885c85df189c177485d8f4a19cc526885d0fce4284695824f10c71994a348cc890bb2f9c63b84fb03323154127485b8dc634ac47b800315cd008e27a893f1e2a28f2004c0091472008c27f8a3c8047282474e80091472291c51e885b17ce31dc01186631499008e0cc8023175e1b9435788f705e2203c526485b8fce1b7c011c77f14990026504839d13a6368403f83910012008c51e862b00863bb4008885d0976218c42d84e71476483c64c860290c71f9c3f587fb09ce216a42ec5d50a821bb442dca4d14862e0c523400980fe28241ce89d30c56291c51e800910ba216c304485d8c2a3174526485b8012139c52184bb0d46282436183530fd900266d0807f14120e744e984f5147a14143158043148e28ec2f480090d461b6c3578a430dda2b9429f84bb0b6e17fc30187af287215e42444009948e1fec6d0807f14120e744e984f5147a28ec2f485050c560e440218eed0a260d241a2834706a60d540048a210c02180c46a84bb0aea134429c8b6718fe176c2ea8777148a478c0088849854a4f423fdca3d183228ea3dec31915ad0fde32d87bc864b0fdc192448f80a2123a3fcc34711e51aee32486ba8f9b196c9da47bb88a21eea11dcbf7047518f63918bf0802f18f400b46398c72005a3e2d327002d1f064c280168aaf155c00b46358c6a005a0a6c14d002d054e0a9801682b3056400b45518aa2005a336c66d002d19ae33580168ab7156c00b454d8a9a005a2aec55d002d15562aa801685170d1414547bd8efe2722104c007041112163f784848f770ecc6b147b38fde49023d5c3f919511a1e1db86868ba318a42e8445f8616117a3d4c39524751e9e1d890f28f2f0e5c9b142ef90320bba041c62501051d5637593ce8c7f0e945e5402d8dd200b229bc8b10a6d18ee3bf8f8e89670ebc259446d875e11b2090c6290241022e0458f7a886b0eb421a46378afe255a2f3c6ed2261175e3128d6489af1bbc9d3432988a60ca217ec7552855089660e8a3283cb510c55c4101a4022aaa071c1011401008e6d08a09073a274c03f8a3d049a18ac021839100460e3c07a920f14763b9c48f860d248a03a426c808328223eaa011c2fd00460a1203fc0e3072e28f40f280e3072e01fc51c8f8f044a1e4c526422583ca038c1cb807f14720e7427f8cc917ce1f9c2f88d2b288651a457341e581c60e5c47041a58c6e005a0bcca41147a23846648f8f0f662e7c3c187810316257203fc07f0047008c00b407f9b42038c1cb839d13a60e44112824d00fe03d40818cab11c218ec26b407f81c60e5c47084d700fe038c6d085d7072e0e744e98a3d008623841c8808d1ec618a451d85e91e0e13d429d84bb0c0603041aa801702661fb40f281790d564754522407f844a3684126807f01c60e5c47081a509af378c52641a59b42089412580e3072e28f40d287770066135c22e8a2089af1ddc0198a211966005a112c0e3072e36841ce89d3147a0e442f393a70c7e0e3c1128011034a11743bb8033144108961c88da101c60e5c1ce89d30c7e179c0218d430506238451e808d0bae3d8c3148797044a28ec2f4861b09ea14ec25d84db09ca180c03580c109ae005a3cbc0e3072e0e744e983911b42010c2f385d70506081c52186a30d86005c25d94ad0a7518fe2f393a701ea040c655863b8bae238451e8c3f0c7618a451d45e78086350c14288e1147a489c68d808f22e203d461f8621147613d431485e681c728241d189cf1cd618fc0718a0a8c7f283c31f8a13072239ac66480f5071e10f45b28a1e8c7f39ac11f863f28f6282a31fca090746273c73580e381c6) (q (ReplayFast.packedGroup 6 0xa0c3b28c9f24490a0e02386f1073e0a0c1268eb6993309dc0a08c91083a081ca0082310c22277c25d8b3299233b94514806704ee0e4427e837516aa081c0808141046233841d189e318fe277a514c27707223fac27e837706ea03b4035822d02811dc60768b6e873f011c378828684ef292413b8a2913ca0e7c5008cf1046240140768d891fd509de5248771192228041cf89e501d613f431482771fd532463b8839119a6323c076808300d6324441387611d2a2e642aa8fc29923200c581841d133d323e1bb861109c63faa3b8c77114fd32362a880848ee32ae45518a490722323407680eb13ca0e7c5008c8f1dca2ac43b8899f0a864b2c5558b550aaa3faa3b8c0ed083a1dc45cc8803185e01ac2c084dd24860692647c0eb0c66501478b899f002e1dc409a8b98991b2ae41c883770c1a18447f58f170b0e005c0d287ff03561a249c88a990e2a258a109d4591a1a209ca0287ff0b0e084a63dcf2b190131ae0ef86271f59317e22881df2852189c7b98fad066e1e7c84d4c559afe2b3455d4b35818204545b489e88f031a8c3c08b34989b066c8b9493982ca373c00b86390afe490a0b2c60d0c221a242bf81a4821f1c7c49c8bd30e3e201c956816507d22cf45178a9f09d2043a0b2ca9515524c0c39a87370e3e201c95683e9145e329c8278345189a25c41078969112a05941494c4d868a0d941fa8bf320be2d248278852870b29645228a95104e1e941c245318a621b5a41dca4311f21afa3b6c76d00d618340c188068faf34e43eb44f396aa3d2c27946558caa20ec47d4c498ffe200c16e81a50c722c0c65d4c478c661832620c55b03491e3e00d808f0a960aaa383c70b0e0e1e3c2a2427f84fa09fc3778046985f47e40424c2b8142267c1be4c238aaa1c6a610c153183a36140ad4bbf903e2efc93d4c1d8aba1c5245dc55528b510363228641081a20ec45d4c0f8c8239243024c0b83be2e5c4598c0508262f3a602c1df17e215548f480db00d52fc69dd8beb802219b40d24bdf80f6199a5eac7871e3d2f1e5e3871497971c5496d8bc78aaa01aa40dca6510352f0e35f86c70d520b0c5c34bbf95ca22ca5cfcf7520e1036e0a990b7030a036c2ae8016973b195c63347cf8ed6076420a87ce829b053431c4b9b80861bb42ea862b1b321a625cbc55b16bb19ac0d24b59882610549124abf8cc2197c40587b5287243ec7fc8324917315540d2477d8856047a284c77f0dbe1fb462e85eb0bd217b42cd86610a111b561a8839b01c511fe27386ed157e3e6423f8b5d013911fe5ac907d08fe323c340880521a212840b084e70dda1b54103871f157e03047cc87ef08c21df41b583670fd20d141a38349106222e420682b916ba2abc583870696b33b3c37684e7157e3e645ac8b63143e2db650c8e6b18b92d8e5a5839d13d2278ca0989dc96b33e644a9477d942e1df450f447f9d9e2d646478dcf0dda139c340847f0b02005a5aece7725392d6637684e7157d2d2e53f839d13b12c1e7578ab4919b22cc1f048738a0a25322d6c9530b5a23344518ab715562ac45838ab910e6262c5198bd900ba2922439c71f12a616b446688a3156e2aac5588a7f160e2f645248ab90f3a201c02e8a3323c62e6420f83e71ab229721f3c4e50bb616242a8887307ce05640ad801123fa3892591cdf1048d2c1e2d68b07119a228c55b895316461754519871f100e478c272854d24292c8e2d68ab91bae254c4518ab7119a2f6488d4b138a9a1622583c5ad15b72ac453f8a5d126f3564555432f8dd60cbc3ee472f939602fa2d6caab0e3e254c13485ad185a292455c8f2b126e1cbc537493794fe3e64583472f956e2ae453f872f0e6224dc2838a3e926f239455c481b996a20260ad86388b672ecc2f086e9126d16b64a98c2f261912d6336869a8903195c0d2447b875e470217bc2f70fa509a64048a6f0b66254c38f881b04d22b6c22b949508f612042ec8c2325c24c342d68e4b09692b6e4a9881f0e3e1ffc591895304d2075c40f881b14662b6c0088331092e2c4c1d58a1a95b72c8c4a9930d04d2075c4048a6f0b66207c7d8881b1466023c5898a1b07564bac409911304a208ac777838e84d316cc4a9881b15561c7c134930d15b6207c34e85d9292a177c24d8331096920262d98953103e17d459188090d3a1764a4a849907661a6a404cb230e3e254c40f8809261a16cc40d8a3303ba17d45a58a1b1f822d841068d009697207c4048b12966f011c6a0806a964f0bec023924d294d2c965d78a5c96472aac56dc6ab14fe2c8c2f48ada964716cc4a9881f14de206c59184271f82482498684e90d3a075c308931f0c712c8e50d881b14661c7c4a98b231dee2c4a591cc2d24f52c4e0198ab695b717d42d989530e3e2b6c50d84271f824c3440f869d1a02122c63d4adb9b7a206c51945b392a6207c38f85b30ffe4c322d9c953103e1c7c3ff85b30dd24dac55c47e58cda1f5e33580108b671c7c4a9881f0b662adc336801106621f947e08a1b10361c0e0198a328b6717642d987da896b207c4048ab7146612d4a4a85d901de2d840198a1a896b207c38181a70e8200442b081d709361a743eb84b48e83207c2ec85ad01de4d02381c81f0e82075c0a687028e83207c00885d901de01ac8aa87411af6069240dc953103e1c7c228881b261a2ae47958b2315b6) (ReplayFast.packedGroup 6 0x478c2b2812921ee012c3f7816509763c5c0d28657256e01fc96b86c3101a1afc1628ded19fe0e120b2c165021218249228131268a10f41c7823f0302379c91a880d198e13c46ea4181a552202c8b441658c66373c62386088257054c62386110c1203a431941298252002c413812b10061ffc2948ad28257012c73f41298016209c4478c490cae0e7a005c00b05de002c0958b3b025104ae40c8625030104a600581291e2e477402580171f8e30b40be8763086104a600586111f8e32b4616404f80120e8c164400b8096002c02786250c12136430680c1025604a407480df010605945aa8ad3053a50047b7820482cb002c312804b009e1dc2095ca1f149a079456c41298c1a012c6e786390cae3dfa027c6250c121364271860d1f32478c4038165197e037c581876d009e0b6c16b85d50cd6069434c84b7025604a429f918f0de5059630484e3097e373c58140cd94fe2ac455c8a5d170a2a8a005c1650016189c4af8b69176a182406f80e90d921b348f692250bc60812005c7a102ca13cc0058f4b07d2012c50f8a4d03ca2ad45418a6113d204146ca84ff06ca12ec066851f0a3a2cd408685bd0b8611c423b8621033627123d0c16509e6002c6f985870ab6012c49c8f4b0ea23dfc32b863902fa4d3c03586f7059e094c38b87750f42203c170945d033615fc51e8167148d15fe6418c7102ce289a279c00b26da2c14927400b82ca002c3138cba8017059402591df00163d2c403842d03a3054c402416583a2189c5b486091e2e267c0e886270c124c8c78b8cbd002e195c335804f23c61ff426e8165073f4a749b6404f900e013c9e841d18afe074402584f30a5210c456982cf0ffe1c6c3089243073d14a60c1817d0c223c5c00b44f39006161c78b84f30a51161e4cf81a50d1218322bfc1d1009615fa0d9c45d036515fe447800b0afe2d520e8c04b130a161c0258e7f0d12074421645878096161c005880699a70e5c0044587999e012c0058cd300d2161c3088dcf233a4d2a669c06b05a20f949e88dcf193e46f265fc9571d36479238dcf170e3532f679e81a482cb15540b2910701bd32ee3048bb509d21b248f241818bc23c7435081811f8d2c0e8f1876d1fba201a25fcdcf1606060c20f919d097d2c0e5aa90b700ca12fa4c2c6090c1a373c62347618cae31220e8c1a51b9e07422bfc38902a63c5c294d2430c7110be0c1817d188e1842216c639188e490a005d1e312722c0c0058e73002d0e7e6e78638842714cc5864135869a20b2025c04b1fd604d4216821284ef2a742218a2a842709dc1d79447026a012c7f5839f01d615fc217841d04260a6c3088761130a311c0d28cf51ada35bc65f8133071e09bc6b0442da1ea209c3ab8555034a005c0d5922f0e290dbe0f78b8684ef04d40258feb085a138c20e83e904ee1844060836f133e15542a8808503d214a45268cb3948a32be5209165147914a6294843d195627a451b8a83155e2a7421f8e53038a045c07a80f7071e265411f91ea9957110c654d4491ec114a62388d6b15c648e44f4442d826a012c7f5841d0c660a6e3b885290c1904d6025842d1dca04d414d4c71956a110c51841358096107409a8b059af2266e9b6844316990c1e1838ab48537012c14d81359fd610742aa899f02691dc64cd860c8537493c9b641358c2205947f3404b8ee2012c6868134809704d414d8b050096201c56b86110e3e12ec1bd8207188e054c95b8c9b0d822a7c9dc8ae2988f005c7138638960b1894306429b81da0a6c56bcc7116de201a514d30301390a6e09a86250536266e4cf899b0c110a6e09a86250d6203b4041829b259a4f446e385d515ad04d609a87719e96201c3a58b5501da019c87a882706f60ddc1d68a291e3115865158ccd1905150e7088e61101904d6403880309fa04d46238771104d04d6772813526d9017602e8a26826b201c7568ee5282e1c7c40181350a8640c43089243133e021431c858122b202342b045438a86069400b81ab22a9150e2a192b7275e493c38293c2826b201c7568ee5282e200c09a90312486069458292f9221904d64038ead1dca505c401801b1a5a327c9e8934d05a206943448134993f155c5ae4c9ba17a2a9a025c8030096209a1cfc0eb073d2bb68168a329453006c8de49259466292455c8dd719051f5678b899e8aff3fac20e876509d239b4308452b910e01aa216c42d085e020a294c555133d0cfe2aa801680971d6c469804b100e019c03483711b150a0e4ea83a3147109de13b8a290506019c20e8b9910062dbc4134277872209dc2bf8141050628a449287d509c618240348aed087a326c1c79423049602142a88e950972209c19f85290a56352c4014c9b80ce35b44cf854d17fa18e2576caed0746323e470881114992bb64ee89e916ca27623eac0470c665014443814709d2092c111843504fa1bc43ea87fe924b323c623457f94520a0c1c8944701d6249427e8aed044618442bf84dd1f5602fc67a813304de0e3c9bf91a50cde0692576ca2901d609dc1419447040e2bb449282130ec2184425d857f1922326452192a10142291264cc3a113f227d46dc89ec992329341d08a04873f138c7234283a8b2324420e8ee5145209dc0a08283040e50041188c990c220e8c2bf858719c2028408042839452019c034839104ee05040418c911dca))) (q (ReplayFast.packedGroup 6 0x45348001149e320453144318ce631b2210cbf307b717244e287b6873f1dfc0e8432b95a62f1a167c1a50aaa15748f1806b1012054c85b41d1806200041678a3103a21d4464187750e2a4d9c7a3820717ea2864177c55511a507461678a310062320c3ba81d107420e8c1cb89ff13c6286423687570aaa1c520e8c00100620b3c63881d0859f000401882ef087a111c22292050516296c53686731542132c53687ef14fa4bc427d8c3b1fae213447d86530aca478c167806a85df0004018828b05de07460e88a6c85df0e841d1839713fe278c50c841d04e9074652d8aa109961be43f78a7d20ae30ec35181d085171d445cb880717e215548f141d19542296c58e93ad194a42b456040318062074455793c3249d07460e8936c8317062c61f41d1806202a46bc899b1f3502a65238c71249e2ad2043c5c91be1009e0138a69141a1a943608217041e0602039c6a5083a1b0410383750ab212ba018cadb26da0004039803123be443c9498d79275e334c9d8808714a229ec75c86ab28de0742043d10f275e2bcc9d8924f2626412c21e813f100e478c2b282ef14b202a4043828b02cd0bbe8258af32626215c4a593e3128a372446283d88517250c4bc41d1986e3e6c0cd8779051504fe40287fd059d01ce9b68031083a493c21e83e1009707445cc4031878219cc00087ef0096107495b910f26da4b5c018820706ea42e45cc941700b30ebc00540318d822c74018404b8096016417788d119a604fc3528a4514b22aa453580a900e50bbe02588d100b2290c54f8a5714f22a8453492cf1d72331c7f4828ba62602a49f18d08827f04fc47c803111622c7426582c525324eac2f4857904270e4c4de413f8d82085c107813f030229645ee8a6a830330dc7cd87790502066c109413fa75a29b202cce932649012e5518aab14ba2ac46e68a6e80170f540788d2c80030164005804b00021d446f98f79104d0006000818080970004524804b00162bb2025c00b0516000455c8a5d26c2000609f82ef1442002c526804b141201fc000834500b20cac3ad86eb100e0fa46fe83628657016400588271be6312432b854285df002c09f805923be209c3ad82ef1ef228e2177c13f001601648ef882714821d6c526804b141201fc1458807148a4cf48f18c61108e33fc47282f1033613a442b84f907b504fe02c82ef0eb63de409f4277840e41fa09fc39f06560164177875b0096002c03f86b5100e0fa4660842104ee298451b933f020a2fd472a82530dd6149c103907f085e311c557806b027e225c43e82b307a6215c0f690a284ef012c005832b073e0164177875b100e0fa4210807f04ee16647088a23144e40f466484ff17ce3e3c72e87e70be21e4c3718ae7218e3312210c04b073e0164177875b100e3304195800b00fe2a7459f8a2b0a4e000427093a51c224d3c32b817d0c710f6e29383d9868e146a1cfc32b00b20bbc3ad804b001601fc40383e923c613a430880c10a610cae195800b0096124a195c00b00b20bbc025875b051637b450b832b1ef2282a195cbb1141d0bbe0058059013a209c6f991df05de110c51442ef945e28c43bc8761101904be21f8f9c81d3083c36140d587fe2fca02cc05901d20354553804b020a079450f8a37149a0fac005836501822ae4207809d0f4a4cfc1298a9d150639541f585f50fde183431489e9038a38a45fc812f115210fc32c8ff881ab035452480e91466002c81442e589ea2f3206ac04b001601fc07482771cce016417287ef102220349dc81290eea3dfc351874b183a201c1f480d51722288451e834512e236f465391370be2083c41640d5901a1dfc40888c90a2617d47088447144e3f3406a8857021218a44358efb0c1a16140f480de85cb002c02582771ec1035670886dd13a223a447a81c51eae035213bc6571cd62384a248639088637fa074c32b00b22ae40058a9d149a012c50f85f50fde09dc07489e9038a0b9421e90cb05de355a1c2ced50b090cae005805904ee2c5c17242ef87fa04ba074c62912ae18348f180e915ad0b96145804b05ca478c21084e312ae18446e7919d12510b9656b82cf82a60f82145c88f05b6209a143c15b1ade46fa13bc04b0cae18e40a98ad723c6138c73b416585e23782098c475215224ec60d885305ca3782097c67f1eae1952094c277148101660b2800b009601641778a1f157229340f28105146e2abc5538a9d15060fac3528e531b2a1fb41b2942509763c5c2f88bf50d7e0694107872b0cae376c145405982ca04a4005804b00b21d2c40383e90a5210c465882cf05b21c6c3088609018218cc097813115de1efc14382631c0628cc503807f06d50bbe00593f5001605943b8863302520bbc3088f17232a0692177c04b001601fc3b8860701d22dbc7b08e6b28920d1429341658252059416dc74b100e0b248f142d78aa61c52164c555002e0a766108159245d05960b281818016254a0b2c165155e012c50f800b00fe2a9c53089ab0d4a2a0c54e8a4d0bea04ac56b83e923c615940c080c10c1a18443198f17021206943fc86571cba376c77c8d3c83032a9c0318365188a1fac5f384ff165219745e64165801604a40958b6f15ae478c0b2861109763c5c623832b0b0606941ec83db02b2056c6b7939103024a9c10392b725b1060693e86f50fbd0596005812b15ae) (q (ReplayFast.packedGroup 6 0x1be46638f7f0cc61dfc2f48a31089e1e54351894b0fda22941a68995059e20b2096c85311d22fcc1ed84cd0a1604b4363421395a60cac03488d2825b1afc354821281ab035453f82cd025a12c228fc737095d12c650d800114de2a8c5588a490962002a279c657188112c637c8492895f008c257431f9296214c4a28bf3063d124e57993132096120e4a588a510ae1a8c2f48ed50fda16141ec82cf898a12c435f856d0a8d0b367a180d58782000406a8a3b148628f47ca86a322d23f3407ec5e9101e45d419340d580161be43f780fd059e035409682cd14f228546698387918a2bcc2f48fe92626252c42b83d90fda37243578b0f105a494c73a85790a450b3609680d5059e03f41668a0f19a6203c9898cb9088e313c8b490a111ee08541c38b32859b00c42898673059910862ed83858aaa1622166caf30bd23fa4989807d10a6224447482cd00a63f5c2e487af1be21adc3f68b7b063707d412340d5859e03f40008a6914c604b45068af31a220c6c36f409590a6025447b809301aa431a18dc80d26260b9e30a8384859f1dfc07ec00114da2a8453e92f1025a286466980fd15e61a8c36f901f070903f65508a7d1d823b5466387950d461614429884d10ae1fb4907886d05ce0d2407e412d8016033620e8b9916aa1d640a982cf1fe61f5a005c00b006219cc00080cd025a2abc5538de5020a3d3a096c12d1492375c4ac412d825a290c9678c83145904b6289831b0842291447c812c884310845358a17145e4f0c669847387d6118e40889811905108618d851308410c6e55492f114324ecc51840cd801600c4289867300020d440668a4d155e29cc55a8aa71bca28dc39086a518fe3d3c1a59325182a13143e9888311d2084c2e4877b0b19084e3db8c9d06360862066c00b00624ebc0008393019a118c1098a9e819b4ebc95b8a3d019a1fec51086df08960d2c1a684491329118e9d78463190628ba231d3af0726144c33984218e4204b21c9ca47190628c2168c4c51aa1084e9dc8f9a825b1de44068c010f5e16442b785c911d24b2c46f83c281b30d1c47b402799720602005c0310ce600040058027023203645578ab50e422a9a08cc8b714f9036600587ef000219cc01880270b5a482c66988b111f2144c06c8119153e4b3c393872515e63fa498992551296214c8298dc901a62214474836b068e17246f8821a823317a439087370e6a0e4c7f49313198e25e206cc5e915522a84396872b1daa084c62940278782144c95b802714922ae45378aa314fe286c55585e91562375c70f8af32626215c3f68d73098a0f62013d2b7004e2abc5398ab5154e37945418eaf143e4c942dc91690d82330c26681eb042e25242e4811911d1009e9d78027147a29f470f8b39101a386c10e4027a75e4adc16887b1004e290c54f8a1501b22bcc7cd86df0dc2334c2c28463218d009e9d792b7004e29140968a0885a34ebc95b8aa914da2a8450c8ebf18322c6c4068347042e19948a6853315c50af676a89ab030109e6262834907b22eac42b805985e6415a013c059004e17a43d887af15e60c5482c847280e731fc7a781ef0301009e0138a6a80b34aac6398cd30f2e17a43c387851972331c5ea885710a60b9c06980cb1851002e5cc841d00021fbc6678059155e2ad455385d318fe081c85c83750776002a02cc71f256e0f04018800100b229145238a430ff6338480481ef057a060202cc71f0a26016413c8a7b00e629e213cd3af199e1c7c3398279087a111c222910d05120b440358565084217a43d784739986368a210ca6b161a29a213cd3af0ce64e1c3d787b115e6416c82c83151b450166667871f083a2a8458d8207217201641ba41258cae3c3a066ce61101d029e4748420806300c40538a4915720334558877f05162562086c7ed1c562c72066c0cd014f120c000812514e62ad45308a4d006219cc6f28a83189651b427f81991b4a09e42488fd70a3a147c053810d0b7a3d2c4e283e91e0a20fc43b803d03920e8423b427988e610f4000812514e62a0c5308031090651b407a875109763d1c36886f704f24b52239c125150600045398ab514c200c424184ff1b4a51b462581991bca1d445268673092612ec9b384911fae147428f8715014e04342de87751e9627145d788c507d21abc23988312815124e092803109061d445268f470da2081c37b8231143e2fd41458a36890704940008aa714e62ad45308a8304031a8c6af41d185ea29cc6f28a831fae0bcc4298bf32179049601881251472074410084831442112c5238b490002405c51c8a3d0dee094c0b344838062049451c828b03a108063a880010402203a1cfc5e91cba30fc44c844f090507465218f95190228f2092c031024a0e7c2228443088e0744000828b202e288c3bf857f04a61bda092c39f03a200c42228443088e10f43bf8493024a28b451384f314450496000812514ae29442f486a31652231442b853f14160f6460c453f883a270c28dd2d116a9049637c87ef0a3629e4825807d121e04940b384ff0fd230f46d2871f0e8e2e644a18a148a3719cc40684f30f023daa279c4cb0bd213ca27cc853138a2fcc3d844f3a0963f5c42982cd97e62c3a100c7750e2e1c549b38f47059a080440886570ea2307419584bf8f8218e21cfc39f101d12de58789c50e6e12be56387b48927) (ReplayFast.packedGroup 6 0x9de3f780010016027402e86f900e601fc10e82cd051e09dc634428f843a2a8450c86a314da4b0c53e903d1f9a0a3a166c00b013a1dfc039800b013a3ad40008ebd0fde017437c807f043a209c55082cd1f52223c51842cd8f2a1e4c330880b197242a47dd897c851f29f46918482843b299c54b8e231526284c98986a3167242844068387043909e63a887170e2a25ac9b38f4684ef01740058827013a43d403f82771c6e09e440a90b5088e111427c427984ea062213bc65f0b7e11a20e8c7850db901ce02e800b104e43d202ec00b043201cc005882723be0172039d2b7001602749d7800100e628ec5228a47148623e441d8279253a2c344a38ce11c361b841e081f3056e169208cc277180101ce000800b013a310c9d781d100e6046453d8a9f0cb60a2e85a83f682334ebc64192b7101a4f8c8cf92a902321b84049818080e7320c54a8a931ca241849f1807284f329047308a45148e290c5108569161a417c5a4880f07920a3c4a5898f1e9d09de83892ca80bb02742b0913f04ee467c02e4277a586150c51842758f2e4c4c691904f1972252c4be898f222d086604e8e6127f10746005809d0002062e5358a6714da467c5314165989a324c17a816480470d141f58fc517e9002e0058b95001620640e8818b154e2abc0008a730016008c772821884e706641274219946e1a940f28105143e1fb465c8c15135639344c6893a83a31d6c3ff418f935624ea0c5c023001620643b08f60827f283c6f68baf141503562a88588810f1dd42b18dd480ef29ac3528a6880970564336863880630fac4c04023a3ba002e02594630062002c0258023010e01dc0f28cd31d6a2e8a03bc751072201dc0a0859d00ce176c272939d0b12427c2a98fab071e117c4c34087924a021c0f28cd3275e2e8a043c00100ee32448ed93af0726021c51d8a45144227bc2f486ab1d7e31743f686df0cca0d3428280a792361b82043c3a126dd01de3768cf1046240140c19015100a1ffa025c023001600c40258751027e2e640718da11d3a286a025c023001600c43ce804b00ee0792025c391083a0dd402589c88047008c5248ab91562029c62b4023801600c40008087149a29cc55a8a83014e008c3a88a370ce61fbc403806d07d23fac0828a1f1b920d8c103907f1e8e1bb425d8a05187638744de942101a9008e04380a7146e00045398a831bca2ad452680310a2619cc5578b070d5620dc6ee8b29118a4f8c1a5834d004620b418a831d21a5029e000808714e62a0c6f28a4d0016029c018413f8ea21bb466e8fd2814f2ad4289867305162abc58386ab118a20dc59493e30046029c6ee40a9a0b22b1a011c0230f6a12bc2e4905711d20bcc1788852814f07d418a831d140a0c6ca32888d143e0d244164087814e002c04387510df200c400087ef100e01b41f48feb015204fc3bf8ba3031628843478ca70dda09da0c5cc83070e289a09fc001147636c451240a9948e29b45188c7108c62862053c00b0516021e0008087014e02a47308a45148e28f451085e91fd23e6c4b888a50d56377446280cd87922fea054c0870152033402e8a7a819b021c00080a7015217a47f48cc72626252c44a88a5275e493c64193c30d56377446286e127c62fec0fa8290814f4aac861407780ee477a043c00b23be00c43ce8077a49e10f409f8b99100e107c8f185db09ca2c4c1f3406d8bb613941c2405583360c9a029c47522f211c2005c00b006200040298ab9149a29cc5538de500aa0e440f28c91074627a4315804308da176c3ab86a3049212ec2c485390aa601b202ac05300022a9c5418de500aa1a8c59440598b1e164478340558016014c553805900aa28dc0008ab5150629cc6f28a4d0062144c339808700ee110482b80a7140a37843518fbb025a0eb412484bb099a2514446824701261c7c21088d2814f30f418e851e810f144c33980871c9a3f5c82b80a7143e12ec21f831d10ae281442180411d662e044f484f50c5611b40218b76810f12dc39a8b0e80ab28dc0008ab5150629cc6f28a4d0062144c3398ec10f06021c502831d014e01542208475031e062a053c3ef20aa11da02ac853063e01540534087946e1a8c5418a731bca021c22090571f760334096c1051831033635186730fde0eb412484cd137a44e46a9408784a619cc3c18a8314e6379476087750a2630c442b88531086021c02081d10976133405381611c9a3acc5698a1f13d218ac23680430bb60b5c2c4853900db153c01b405980a6293455c800b00b2079464883a3083a09d44f440598782014c0008aa7156a2a0c5398de5149a002c01885130ce603346f086a31652123c0368a05063a090c2578059043101b6541848f0d46379459485130ce601b450f812d062a43141ff84ae8433324c82b831e819b03343c186a315722a0c6f28ec10f2e04b65418a731bca306476a827904e61242036c41d00d903360668a1e81ab416464e4087910a17a482b8bf3168a015426686bf0c061b1c354898301960862029c0d5001600c400082cd00a628ec5238a43147a28842f4844f169245d43518b81132a0d343fd405380a64ee440740538df20e4c0298c83144d014e28980010ce6430c663880d2626412c2f4894b00fa214c3518483110a224447486e10fda04b418d8053010d0b367698f9501aa002c8fd80011d7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x207414a8a6914f217a46de805d14590a56000881d056e0af414a8a7a857b17a414a8a6a856f00046de8213134e28ba065caa125e228640658aa8852b30dc965865713b5085e50685e9141d084e39082bc838745d40f683c9056e14ca065c001103a1a947a78bc5068a0ec451889ff082e2f8202ec9a7000100c637e800080473a64000401f800220744d386fd0ffe2f6440182dd20222cf44cf8dc2801737745354001803e0174005800100460b6c01881c304c6032c51941c385b61d2c3758cb5202e41fc368820d0142136c3aa855b0f82201c31c9491037b052433740cb8002017400f802305b600c4005807f0e9628dc5108a251456281ca248a2707ce40f4512838525d2289c43081bb00e64f4c28286e91296215c1ec907f128a081c81c40318e9643d43b782ef1ad1008e011800b27ce008c55c805d003e0b6c9bc40238046290c02e8a4d0016290400086a3214228ec3d2803111c2042c51e40318016323a011c05d003e0b6c37c87a5001600043f7802314e62a745538a37006201fc0828a1f081e37241f58365019610cc5608de51b5d00c600f805d0e9600c2098d12b06ed008e02e801f05b6002c0008023088604a49dc8445088e2894098807f140e06ae1c286a3214232e4096885712fa0f6410b92328263110c16d9449026100c646981c30aaa00c491781ab002d04c63a5880d0eea00c646980670425008e02e801f05b61be43d2800b037a00c414a807f06b6098c708905f211604c45b58253138e214c44a889d0046014c50a86771f760e4a1adca2d140e3eec8548cb916d6348c80f897c852b017400f800b05b61d2c1ad82951c210e4e429885f0d4625d449d941b23860a821add4491021070e3a581c2806306f4005805d003e0b6c515874b1022320c1ad807f0062284a1adc811052b195c0e1428d9ca21fb20e1c8b911a506f6005800114ce3714408413183860fbc238412d8d46318465c87ed131e252a039c641122d007e098800b003e2abc89f83c10016007c54a800114d62914557805d00e61d6c53d865b173201fc50b8f07216a141c28284ff14b240f41f383931296215c4fe889507b2250c14a90c912f9007e355835b037a01cc02e80011bca2a0c1e58a37003e2464096401f80162a74526805d0eb632445028c19069a0d2c86e801f07ce2654783401f8cba1964146861f15ce270459683ed003d0f2e1ad81bd1506002c54e8a4d00ba01cc3ad83cb00fe287c1c293d307b63c1c625850514c20e4c50290dd07ce252c42b83d9128626244a2939918750f9e61a857087271ba43ad8cb507263a2c543866f0b56005a1edd3d3070a0f0432b865d0726281486e8c9318320d1c1a4858512fa483c1fe8e7d15cd0f2e1e5805c86b706f4039805d00160f6c03f8caf07ce33fc32b8e6b07261e24571901f087a066c50883f714ee27d432f83851296215c4a288e51e9a210c1ad43f798320d1c2c288e487b7002c1ed8acb07b6002c1f3ccab15c50f6e02e807307971d6c5cc43938eb62a121adc3fd1286084418b834904d625bc292803e837b0004539800b19ad01ce039813195722aac00593d880e70004039800b153a2a9c5578a4d026206f41c98a1e831f063c4d586a519720d6a1c9ca73216a30544d5884b0d4a37945418f070a0a0f643f641bd826201cc5538aaf0d4a06f40008a73154e293402e839119220e8c4f4846d1bca2a0c1248f0709763a4c27a86ef008647120dec07302622abc0008a73154e30541a88a4d00162a7485a86a51bca2a0c3f68c3f01620e4c51b83e7089e06f407c83f70af50e4e005800114e63c1c2828c3f01622a749e98aa7182a0d4452690b500ba1fbc1e083db13d20f2c50287cb0726249a1edc0f907b50d6e4c687ed06922eac301835b254104c60398131155d08262f685eb1276140446b898d163a08221fbc72d105e2c6a098c00114e62a9c60a800b153a29346f28a830cba4f4c1f383db00fe39ac65c81651356314c33b813087b728dc0008a7300162a749e98a4d00ba1fbc1a883db19220e8c1e589e887cf1a949e987ed069a0d2c146920f1a562f34573894b0f962624305428d8a0a2654418828d0f1a238c5fd43db954e30540b28fbb20ae268449d889710a50f2e1dd876880e701cc1e58cff14890f2e03992bb001601cc000805d0f4a4adc4bb82cf19fe40f453d8f810bd24f4c6258daf05ad0e7e1d7838e872726842b842d79a461fb463180b10d06071457342cf99fe2a52085c8c90bd245d41e58f070fda36bc4a58bb9069a0d2c1cf8ae711de318c0858682859b318c341428b89561f2c7ea418f982a063a039c0730cc2197c32d800b11c229ec53c8e5f0f121b7c5a98ae3203e320c0fac5a300fa12ac44a88a511223f543e5807080e7002c54a8a930d4a00045208e5114ee198c3328e890dbe1fb45a98ae31906407c0fa85a3095623dc44a87cb0521017602e800b104e37cc0398aa3000229bc558800b1532292404e8a7f27ce0a2a147c447088a0c7a039c05d0016209c6f9805d0016209c04e800100e628ec5208a4714863e5487a8a09101a09de0a28b7b0d460876330865f101e14241788345177101ce02e86f90016027400087ef00e601fc10e82cd051e31a413b8a15101a198432f8385101e407c16b82ce870b2bc488b42d78c82171482842cfa4aa2714a1c83fd0cf1) (ReplayFast.packedGroup 6 0xe7482e924f07e60fd4225844918a2413c4be81f10a1109e60a589e080170d14535924f0016317422584490cb6197c4268b530be623da07fca2f144a1aac07f8b5284ef2a545338b3f14561aac62e8b391832112c224852f0dbd02d60da93af04a601740c0800108c202d41f3924f18ba087655f85c71bde4afc5058a23068a052e3558508823f1bb400083b1082e114449180cb16122ea45e782ab023e092c0a5810700bd06d602e818100061d4416e8119052a098c9c08a071456274406881b51e9600041f48b3d09ca14c20dac9ed140e034437c86b50fde09e451187751dd2171c6048c0f038250e4766411985ba00041d881b50dda41fc1178118836b1d443ff80471e96063e0008b3d0852123461185550146028413e418180062d5c0c0800300ba063c3b893af16e218e46e78ed8831f00044fb8922816b2a5452a8b391ab220340cd942d10fa02d20c0c00300021d440108b57030225ac6118f10830300047b48f4682331df47a540218ea2000434080fa800700040018aa100420ecc5e28119084e087427e8aa90d4a20e208cc001000600841d98bc51542017454b84610fde286408c89ff2862098c36a8215082e1eec5c78a7d036a23244088f5716ea2ee400991750fce1b0208cc00300ba2a5c12982770006286400080211542017454b8a7d15aa1a8c14d92f101f6048416e81188043000c02e8a9700422e3c94e40218006008400083ab178a427455086a30fda0604978402180ba000c4f18aa1152e000423087ef14320e7401089ff2862098c10a89231b9e0b7455492b325421cac25d80130fd6063c3088a6c831f0e744e0818e804301740018a9704a6008413bcaa915424ebc183924f253a3184178819b095607cc47b40218002000c1d88bc513c628645508a7d0d460a6c978800300ba2a843518fcd073a473c00080fb260609dc59e802109c6149a14dcdbd05ba28c213bc5f105ba28c44038bf912e21c7c614400380ba000c188421d8002109c28d41818002109c0768b548007000c00080bd084e081c60f8b1a81970004228906a8007017400183cb0196000c02e818104c6094c9d792b71692417c827929d10ae20f432d8b3111ce29ec0388b7a8303000c02e93af281e000c9d780cb000211448358289161a51c2065c00300ba2a4c54a8ccd20c2284c0658a2b167e29dc63f8f4f041e17bc2f8882d209625c440740cb800211448a7906a80070174188805d0002032c001818104c6094c230821d18ba196c6278189068a0514284421d941a413c5a4905f10ae236c429889d1d7a34444068b831e8212b46de41818006032c16e800108c2281c51281450d462dec07fc77f043a2032001c05d00060b7400080ff04c603ec314812102330a6c087cb3d16a903fe02e82dd28923172065c05d14260b745158a770d462e0c62e86151b79000e02e800108c2043c0658a9313be285453480d1000628b416e92cf153e30dc7cd904f0cc22ee487d82f107ce27ec60787b527aa3d2472286751cea2f944d785eb1591000e1ce80d113662d2482f8bf9068a413c4a5885310ae41746288885107e21ac1f9821b24aa262442e80030c0a03fc263906e81970174087800105b6060408c826306b61144065906b051209dc6398b0d142d09de14a800108c21fbc0138f9113fa3ce462282150fd230e4651840c8233017408782db03024ebc1f3904f249e09dc1128971114a04641c24393873a278213bc05d021e0b6c0c093af07ce4a74927904f04ee25c41c988a507090f9e00083b1082e11444918b09092a0c3c6e84119873a04644f04393a0be413c5a4894b114a0e4c72683ef031e27821c9c11914d5060654a89dd1426299c0c0839d07250b6e02e810f00020f9c13182db06b70a54701938113da27445038c5101a20d6a1fbc9d7073a28321f3c05d021e0b741f343ef868a3934068905d07e625d213bc27714490f9e1f38c5d0cb61984a24818914c6276463e8b49073a04b21f3c25313ba284c533839d1972388c3518b3922d2317485082f1033623da1e5ca9f255230da1e4c9231b9e0f22087c10f00ba0c42087c05d0796043c5b1818918b9043e1e5810f00ba00042309303209e0f9c13189ed29320f6c62e43e787960174981800104a611841f383ef282627621f7cb4920be1dfc4068189157e2fe487c895487db267c30843e7a09e11845bd84a918b90f6e3308bb88797043c02e89dd1456284c1ce89b317f22d2487c86a316722dec8508969089623dc39a8092857b18cc15e410f80ba00044918dcf16120f2408783cb0529043e02e80011246373c1e48b0907960004228906b05124ebc3388b0d021e3e821e5c00108a2105c1d88495275e0c3c69992ac879300044918451082e33cc5aa861101f613640a743939c9a063a1c4c5c7157d0e1608c8a1683032a546669061142626ac5868c1103da06021adcc390fd21b1472c40278e4226ac0134277800211845168a31140e1dfc13b42ef988218e40ac801085bb000416dc417100e2d541c4855b0e2222cc83542bd8c120ade3ea860c852b41d407140cb819629a202ec00117b201720e1c2f11c89032e5358a0d02464a6a02ec0010dfa007c000881d256e01746f28023143e00046de89a7146d017600f93af0046032c02e8a15142e482c507821718fe3d3c7cd8b0d05fe070a02ed2b70002)) (q (ReplayFast.packedGroup 6 0x283468880fb14d20434539411f8e3e0fa414e9236821b00045388513210a3bac08687eb01d2298c059c5ef0be202ca086c00114e2018453140fb941a047c1fb40e98812347c3fb40b380ae24ec46a894d099e03a2030cf2321423bac3f68ed522ea0d244ca8c170c3e2f34573821507360182011c02301662a9c08680fa827b054c69a829c81f700045528a5714f24b5c2f484ff1d7e45d437c915d27da046409580fb1486334c79b875e81f7000455285e91d7e13fc9f6811913be00cc516881f03be03ec8138fbd177e47a207dc001154a17a475f84ff27da04644ef81df103e45d4095915d006628b48b087a50daa3cdc67c80210fea0b841d98ae507d203ea095cd2b021d04662f4915d28da13fc8b0839d283e03dc25e894d198a24ec79b8d2a821b02cc553802314f200042898aa50bd2458408686ad0d5e04644ef811f184e3cdc02b848911aa13443014119a2c217a41ce941f184e3cdc08c410d800217a4552917500663afc086810f203e1e5407e86e0821f17a43f68349068e1614573920e821b00042f48aa50fda0d241a39175006628b48b08ebf283e309c56484a109463dc44628d2b0dc6195c1eb9255047e23dc40482b304a608f2059c0230166038608686a322c2038476a85e919da2942086c0011c0e297c71f86a3021902ce01180b3023e0414087411f99a61b54892893f01023a14813410f800202cc08785fb0eed043e00086a31502381c55d80b3004632e43f68fcd22ea043c12982e5127d043e00086a314064c54919892a8167144c0118673000202cc55d89e9073a0412059c0b322c23bac0828b4b0bd23afc8ba8c16820b32e435180e19dd645849ae893b131a1fb4065c349175638ac36140b38002279c7038a81073a034435187ed18660d1c1a493e11f9a454c262892b07b220b443d88571082407c0208e2f0239008e50a8023143d025e40f83390762017413f922f049a025c970409b903e0bec19c8ce50e3e34d43ba922f039e0382018c6c3217a0b141b740238002287450782171d7e4dd48ba8c170e7e02cc58d4021a2ea403200fc1a50aba2022005c4150015000e0008a43154a16ec56640018002032c5ec80cb0046000c01880ca800700840018aa31436000c558801f0136280207dc8b30022075c24c40cb8042000c55c80bd95621dfc8fb409b926a2aaa00fc01f00432f4c000401f800602f455586ab0006000400f809b143629fc0108a6f0bd22f640658bba817b007c0008b2b0179008600f800314fe008455580fb14ba000c6ac8ab0803f000c55c8003020a2aac087800314fe2ac400f919f1531043e001810515564f640018a7f14de2a8c2f480010d4620744d38a33004636f450d410580062ac43bf803123ed031e1c98a1680bb075c22c849c801722cc24d4003800201740018ab5153a002c21380c70d6a0414539810f140a42740608f4b100e2a0c2488aaf160e201462d84a31ab24f546078f4d02c204662fc8ac881cf0ee40ec80e70279043e06380010136002a082c0c716ae002a063c0010016109c02e8003183e031a07fc2d3236e0682005c00300ba002c07f80cb267d03fe0058003143e017407f80cb146e379405e91ef155d03fe07f936d01f7008423f40b589c21f02005c00300ba2ad455381190006017400582dd267d002e0018ab5154e017454e80b514e6002c50f814514c2010c063871f05ba00041d987ff031e201a05ac003156a2a9c02e81190016000c02e800105ba4cfc05a80fa8017000c553805d156a046402e8003143e27a40878a73073a2ad455382dd020a002c063410f80ba000c55a8aa7021e04665578721018d043e0018a1f13d20e7402e8001021e041415e80c70e3e201c29384e31679043e1e48000816b04844ab810e80170344362902280070004001800b016a109c2ce8765100d02d6001805d016a02f462140b580ba000c08f80cb0a2602d408c80bd275e203432d8a6314f631f40a5411f816a0464001805d0002118409582630196288c4f685c71ba6047c5178c371f36413c1ed412b8232017405a80030002118412980bd275e032c406821d101d02f600087511e962cf4214842b0aaa0caca2d8ecb2722310205ac05d0232000c05a8a9501962cfc355828c816b017400580030ea20b7405e8a2b04a602d45a48e2314aa203c225816714ed047e16e86f7202d0466005800300ba000476788bd0016000c767805d01fe046408f82631d8a4d6a08fc00301fe0174000846104a611fc9d78ce7260620341c492c882334ab4095880481ff00040108f4b167a13a42aa87b8817b017413182dd145502d600085e70dda010c65a86d1151a136c7d5400b8006000400580b5084e0eac5e28b571e964bc46ee8aa8816b002c001805d016a032ca1840b58016017400181191885002e001805d00020604005809b213a02f41d580f10456005c31c85ab17fa35bca4a8bd0801701740c08003000211840da800b04c602d428980cb26b6281c515877901fd032e000892302a6201495640b580ba06040058263036a000c05a935b2702281c51589d113da288c3bc8c37209e3ba42e3866103821ef43da40b58002248c065815312d620147d2400b836a01740c080030002118412993af016a144c08f82770016283450b8a070d56317428486610cbe0d2c7898b52801703fc1a2800b04f2) (q (ReplayFast.packedGroup 6 0x9400980231d2e325406b8a0f140e287c8508f2313d63ac411e8a09198e305c0b092df1a6a10f414e82c91fb201aa11eca0721421e944f58673103e08f46b08a0b09fe218c62f8905139d08f650380ad903e012c87880ad0cd63f7c00840d780020f0400989eb143e3ac48428c951d2e009437c8673004617d450780d714122de424384432102259206bc9eb21423c8c3d2867301ae2ccc25d823d1ac2282c12cc4ff10c6241409689ce847b207c4f586250bf6273c022944b09ea267410ec65721e1035e8508f231d621e94339820b01ae282c27f8b7d10c6096440b40d7903e3c8c84280d70fda17ec4e79153006e305c35e83fb0fe9035e2f785f1105a43c44b88b46806f1fac1a69175132a20f44a588e7126220b2012c0130ce6008c2fa80250b764adc72c8b8b13f900962dd8a1f142e27ac8779169101a19c41218241217a259c3fa8b0b101e0f142d2401380021a8c55d931514062874339802326362ccc79190a1047a004c55989b31de62e0459c8b7b101a128c0cd892b012a2ee2009c0010df2280c98a8b330aee1a8c8508f23143a19cc2fa87a50026292c0128cc71501009641e89110e8a0ff418b917d004a035c08a826a8027000450e8a03262a2ccc2bb86f90f4a0874230801300021fac35190a114062ccc540803706da297c3118fae806f12ec2fa85130c4a17ec7b280450942512c01b8d811881087610e8e1d158108f600086a315764284791932d078e20344078f4d033616147b5421d87ea38e20f8c7db1e5e1c520ecc001149628d49e5834507d6320c7088cb7174a0ba460d889d215e0c820e7c7171a0e1f7417c833a83930d5c57087ec836b05744b24181990a004206bc05104220c5c4a1836b08ee0d240e491c701ad05760b9817506d50536336814c828b0774005412d903e0ecc0ef862724de2b947768010821b05d43608ca505862592013c3310021008e0008023004e4c5a065c94b17aa2dcc7e540278002008c110802701960602082cedf02ed032e0118027019604340828001072e078403a87cd172504360008023004e032c54d8ab30d4643e40968b931c0e3d6c76a87ed06922eac086412d80022a6c559807504ea04b2082c1050197000450e8a13055e2862013c0010046088400080230196009c5528a151542290c9878cd30fee192c3268aa713523b4c80f8f3501c308e44a290a116e6057444686af1645009e01180cb0ce6000474b8cd3004e0384567928b149903867758a47156a421435190a10ebd009e0008e9719a63bcc5598abb025a320c406880f004e1a8c80f90a1088e124c7b540cb800211843398023019605140708aa514ae2a845538ed318ba4584019908320ee203c02b884f0336241c463844d00f7203c0cd807b05e21b9427f866681c3051407080ca828b000401180cb08c219cc28981b5028a2a945508aa70066458484190771da62ce44a2880d0336230422681c180f643ec25741b58002008c06586d5073a486431581df1e622d6c0218cf7172603d406085e92546180c27a84bb0a7217542ed80110f4e01ac0c18ba8828b1184082812d80023bcc5598abb101e4e7c40690f91e46066c2cd831f1c9a2ee2065c0011d2e008e0a280cb00462ae42308a6f1436000455b8a9927ce29fc2f48ebf1d4e2044464812c828b00040658a4900462a6455b8a1b214e29ba08fc00115323aa455b40cb8002008c08f8a0d14e200cc51280cb028a01fa065c001023e28345388a690046299c0658a4f1a4e3bac3d28a73291e25140da8a3b1a462ef42228c61129506d60008a71141a3bac693948f128a227c4258033144a118409189f3231a3edc7478373007625841ec928706c61fc462c411f8046060401180cb01c2000450e8a13143e282c32184cb250e347430287f70e7e39a40b88c168197000401180cb00fe047c5068a710daa048c0c7c0331449047e011811f03032854553800114f22a4c4768aa4823f008c065807f023e06040c78a9d03561a8c6f287ec831f032c011811f031e190c8b0928717d21cfc6308c168357190c1aa8c38831f1a8c728806114ed0606000846115761a8c9628e0715023fa44088dbd1e4604b68ba8bb8823f01fc23081811425032e00080cb14e2008c5338a69141a144c3d28a731dd6523c6938945023e28ec6918bbd088a26d45c8894a823f00045388a0d1a4e523c7758945113e212c4218033144a118409189f3231a3a3c7db803f18c2305c33089b881970004011818f01962a949528a931d4e28b45f18a430fee37a408f87f28197008c065818f020a000455d8a9b1496407c69181aa8197008c0c787a5020a000455d8a9b0d4632e479180cb025a1fb48e7866120da4a1c4c68f570c8a24ea065c46100021fac3f480cb15764b1454d8a8110223fa4085418f800228745098a1f0302119450741818002287450f814b8f9a283a086c3530d85008e0118a6f14362a8c086814b128236a20a5c00106a60d241a386a314de2adc361814b17561cfc219414b8002458455b410d804629bc50d8aa3000229fc2f486a301962ada07dc8e5108e2b8c1788994819732e43f68eeb22c2032a011c02314d2344407d810d14e5051609186d4821b00043d28673141a29c45278a63007b3c8c8508eeb09fe01842f785f116fa1fac4318c1710a6205c48d80e9107e0e7401e40fb8046) (ReplayFast.packedGroup 6 0x3bca110c0010441078600081e0840700041014091800202421b9c00117dd0dbe000931c832300040c8436380024b121adc00118050d5e00092fc86ab0004996435380024c5a1a1c00125790cee00093de86570004a26432180024c1218fc00127c10c4600093ca860f000498842f980024d5202dc00100b50ba6000877285cf000441142e580022ab216ec00110410b6e000882485a7000455b42bd8002292a14ec00114390a6e00089e6851b0004538421d80022aca10ac0011535083e0008aba8393000452f41b580022a020abc001087104e60008436820b000455240b38002280a04dc001146901860008a1b0e062ada009c73f0e31000e0008013154a28540018aa1006628b484180230bea2a9c769863d101a2a7c32b80610136290c09c8acd0e7206944b282ef0c721574801815d02b62f5c103808a813700045508aa71da62a9440686570c7a2a7c59c843d006628b4031c1a505de15540da406180022ce4552880d0336420c6308c0d1a4e0a6492a8025909643ec17888db0209000e0098a1500c2000c00086f9002629e40308a43004a19cc5528aa70f4a285401185f500a32f8c56685791d7e331c80f894b114e22ac3a180510c9d006640f801880c300940098a150046000440f8aa5154e00cc51681711b564b5c01ec21d101900960008013154a00f49878a4315262a9c3d28a15255229e40fe8be30fea1aec60680250c8e15f438f8cf9058a1dd4516917d06d62fdc60e813d0b4e0304199403d8002004c5498aa5154e28549548a79181a0f5c0198a2d102210f4014c2af027a47a41f0402580022a9c5528c611a4e36ac54f8de90b76203440780151fa219840ab925480270004009802500ea008c2fa8e970d26000403a86a303c242147758d2710522e4c030886301650096000809b0026008c0128abb143e29340198c55146e04f400b86390aba156c014801117fa06c4296872e8053000455d8033214a28da012c0010d46009450e8a13141209ec691949d105100960008f230d4642843d280291536292c691894b150200948b285ef0be2018c41640298d4642843d285f504f642140e4882920da00f43308d230d0628f443180288393349c2048a410fee014c10a815c81370004009809b0d4609ec146803305362a7451b8d27291e24ec54181711afe1b043fa820f03910a6e01986a304f6004c011908521420a6c69388290cc241b4408819705390abe3a682c8853b33fc3d286830052332453d8171144d0a6e2fa803d8d4600f453b428d8136004c3d28275143d09e609e923684ef195c0d342758d4642848428a1304f639ac5078c971052091602b906d10c6448a11ec55b034d026e0008013143a000455d8f2315361e94540916516ca2ab401285ef0be2026c51a8171827a035e19f909a81373c8c35190a120be25c4416820f16361b0c2bb80d6804b1a8c3f68ed50692000455d8a810c2645d44ca4013800219cc01185f5004a004c74b817101362ad20b8c6a31dd605ae3998c6512061fd204dc5f5000219cc3518b93007b00f407487eb00c100f628a90851dd600f2009c001004a004c011809b02d6287c526803318aa28dc09e804b0c7248bc33582ad002105ae3d282530ce617d40298a0900662e2c5108a45009604f431c86570cd62044780801080a73c8c84286a304f60364836844725be3d6402940d98d464284791882900fa101445084790fed026e01280130046207c19c80d90136287c0568a61150600cc51b8c81009604f43ba816a813703640098339103e1e9401286730136091401981710d4608f451342458d4609ec8508f2301360ce440f87a50ce6282c50784ff19022df44318775047e20a440b8161007234d497085df0bb201ac1d89495184a125a00cd2e10032177c0dac2a5260105c6025813d245e05ae31c80170d2219ac2aa834281b300942dd92b70ce6008c2fa80958fe6024e58d8ca51c0a1fd2012c0010d462aec50e801304a619cc0118f23214200940498a4b02d62acc7798b3916f620340cd80d9012905ae0008a4b0df228743d2806315021a8c8508f23198e05aa031c6a3068e083c031840f06c62c6c3618171080d05ae35185851799035e41e885712220f6406b4093800219cc12986a315763c8c0128a8101262acc7798b83167220340cd82e68127000454086f90d46428479182530f4a02b45bf8a5f10c620f442b8911166223dc18d820f01261b0c2bb80d7a39e1d12056c62519ca5024917402580022aec850932d155a0f1c406880f0336168c4528f6b2142215c59882450b09004e06b8025002619cc01185f51dd605ac5028215210e02b452681b517c502b6502821516ce2ad462c871f006628dc056804b0dea009a0b5c0010046004c01280d702d614544ff8b93042a421428a8eeb0ce617d4697803c82d7008c13a90850d46428479187a51dd619cc2fa816b042a09dc3138d2f105200f451e87a913b100f6351803d016601820b5ceeb13ea27bc6638be3182e214c0b5900284ef08542e78b32804f207c91787db0fba176401342758f4a00cc33986a304ea27b44fa80ad007a27c213ac81f0066316438f8275144e09e437a827684f3085459984bb291509d610a8b330976316438f881f0f4a00cc339948b0dea09d413bc04b053a48bc31c87dd0cd6009a13ac6a3047b00f451140d78002)))) (q (q (ReplayFast.packedGroup 6 0x9a489642df95320b4c321938883ff005c23f86b503fe29cc1078a9d07ea287c7538be3146e29348b0840d0fee0b1c1f481b705ae2abc6f28ddc85af1e9437c8cf90ae619f432b84b683ff094c00b87a507c607fc16b8a1314ce0854520840117c61fd4325864d177a407c5d2851b1d122a5416786ab1fa236dc5ff89911116165c37382df0e19146e10a8a67142629045f1864d0c9610043fa847f0d6a1e9437c813d19f2429479b82c505de29dc7288c1924a6195c30d834713290b5e3d2847f002e0f8c35a82a183fa0a84039c7a5057a407c02dcc61036a0d8c1fe805b1e0e312c40680730db60b5a150c47f0d6a1e94321912d250e1fdc73482c70a3628248b1901f17fe214c67c885f0aee45ec2ff8605038a0a8228dd0a709b31f3451e41fd941a0a3451d8433251a349c630840103fa407c691864710a633e442f915f058a07148d541ff83fe094c26c818f03b2190c5bc418f831e0a321f1c01708fe11841f183c10246146c509821514ee39448b08c271fd213e47448a951fa2377407e884b1f6a0f6213bc45104ed146e00b83e302460f04230847f09f2140432187cd1cd2015453d44f988a21d2413bc181027a1dd484d880d0aaa09da0c0c13d0a5a1c5c38a8bcb183a0a942ad8415030112de09e81a70ab623321f1c461002e07fc1b583e3029728340a5829c87c70d1401981b506c637ac146436b944a026c3e68a2683ff284c10a80331455005e23f801714362ae454c81ff04c628cc1b582db14fe258c0f187990f36262c09e852d03790dae00b847f143607fc1318a3315322ae453f93e712c602fe3a4880d017e20420ffca99157207fc16d8a7f03e3258c3a4868103e107fe54c8ab903fe29fc25b8962846b349c00a83e283ff1c0c169401788fe005c0ff8235041e2a7450f8a4d140a10043fb86490c8e2b3438f8a8309f22abc86e8db706d6298427f887d23d6214c120865d15c22f9a1b5c4e70dd23bc4308820701820daa27cc20f149a2b3438f82db0d6a1e9437c81e319f23de43ba8f37175e298211ac1ff05b6005c13185f508fe1ad43d2823509f2284c10a8a77148227e480f8cc700a21aac3c488e51e9a161227cc4f919661404691840718c2407c426886d0a36147c52c8a7b09fe196c2b5451b89ce1ba428d851fa2ca07f4507451b942e2f0456644f985b6078c3ba879b101a195c17742358a3611fa0ffc01708fe08d41078a9d143e2a0c502933f1a4e05c4557801521ba07fc53084ff10fa47ac11f84f910a60f8a27cc4ff0cba336c66489e901ea494211ac47f002e098c23081b1046a13e40b8828689f311fc23081b102e2101c1968a5914f613fc431865b133a13c2203c9fd22ca27d2143ca95065a27e211ac47f002e098c23081b103ff1ba40ff41b1a892289c406881111922e4406487491ef2288c4318bb8829f015417240bfa35210f43ba92db047608d46c5841507c1005e23f814f05b6005c50f8a13141e30343ba81e321dd005e0a7847f0dd60a1c1078a4d00662b3451b871f103632d4532815b002e16ac3378bfd0362101c05f4287829e0b6c23f84f9050e07c4280428789f2053c16d847f0066146c16d86eb03e24d14659843d159a1c7c40d8cb514ca0a1a0f8c6eb0e923a3436981f1196a2994274822f245e01ac86881488a374fec654877503c513e60a7847f0dd6139c74684f90a030d8c67f82e489f31bac2738e8d19662b3438f8f7889b32824509829d140e121c2be8b78829f11fc3758339029e287c5098a0f181a1dd487787491ef20c8a258c21f002a25120a7c33908fe1bac0a7820f06c633fc40682e50eea1d2474687df1ef212ec2db81c906da14721f1cfd11275053e23f86eb0962053c0ffcb89041a1dac0a9909a829f133425b845107620ce437580470c660a149268b2f03fe168430484e909c247a43aa814f07c5133622883b10dd61f3c65a8a651f56037c05f86d1029e13a43aa44b78dd61d247468cb514ca13a43aa814f213512c619c84610dd600cc5158a3718c2015451787491d1a32d453284e917121d548688149245e0c8a02acae319fe015442344a9936e041a241c49b146511fe00183530006120c1698a1b006612a4519849b08fd12b62f086ef00861a9c2e88d9918cd12a600182d325e6128e2d687f48937012c09e8b9728c1124e22881df18d60ecc94a410786720ec4a4a942904fe0e3c24b805d020e4732241c00308fe19cc50d8aa305a6008c2fa848317162aaa241c00309060d4a246c03305a5120e00182d3143605c438141bd855e04f42038fd900d60bbc00b855d0ab606f223fc46d00060b4c5248ab91532286c55193e71a46318481e894b08f33baca478d27128911d60b88a3288db000c1a9800314fe2ae454c806108d305c44b140018002219a231c00111e5117e000877688b300047c94441800249e221cc0010db110de00085ca886700047d1442b800241321b6c00106d901d60008074878f00041e3442980021f1a12bc00104ad109e00094868843000442a441f8002486220ec00126c9105e000928a881f0004832440d80023c32204c00121fd101e00089ca87ff000471f43fd8002381a1fac001258d0fce0008b9287df00046bf43eb800251aa1f3c001285d0f6e00093bc879700049cb43c980024e7a1cdc0011c1d0e5e0008e968727000497743858002) (ReplayFast.packedGroup 6 0x45845668be3203e2e942bc8ca114f633e40db8fe922be042457e40fd947a291461386ab0f123afc60c8347069245847e880fd127621cc37341fd8ce628ec5318a6b03ab10045668be31fa2331c2bc896502e60d941a3834901f506de4f08cf9058a057a09bc137148906ce00b847f031a018208cd3ed023106363a4903503032e5c008866d05dd053685280110cda075408181b281e71784342408788fe005c0308143001601bc04381d91ac20f0423081451d8e0cb452c8a7b0bd213fca368fe927da03d4079811913c103ce228881f03be0ecc928926f026603cc24c408780de01841e0846108fe005c0a1800b028a1ad428985fb010e0a6c0da83fd01660d5417280d10d5610a43f6831f1e920d2446285751591021e23f801700c2050c00585fb008a01bc37485e10a260f042308145103e1ad428d814d1e920cb453d89e10bd2309c5a884bb0fb214ec07b84f515923c1c462865706d2021a0a6c1451f723d744fa8e0113fa1994331880f0c061aac5dc8b1505da1c320a2c9f3065a29aa0a1c749172e22cc0c0804b245d04de3558135a1420152030c0610286083a064c033146d018606480608257207c375833900ba06da064c06f002e19cc3d280c9025604d40a6829c826b121c3fa818d141a28245038a0f042e4dd480f8443045104ae23f812b053a0a340e481b507fa026c1b68da51c9a076462584fb0cca026c8458145129602cc70e8944825719cc23f87a5025628345038a0f042e282c9ba908b184e13fc75f917518ee21344a5883d00424fb443a88f107f23ca42e687f50a3a0aec25e813507a504ae33987a503fe00cc0c7874925d206ec5118a27025a13ec63b866509fe1bac07a93ed04220ecc08c81df026e04ac06087e906ce1d9c30140c980de005c06481fd053a0af4146809b062211ca0fec48703fa28345048a07141e085c22192df0fea422c114d13d004107f6339818d8066121c5108a27144a309c21b8ebf0fea19343af82c50582457c0af818d203e2bf2064c47f01920a741fe809b04b247bc17240c9903e11fc37485e1019228345038a0f042e4dd48ba908b201a087c1148a16819300cc40f846104b203240fe880f03960ce417d83b1087a0f6a12cc81f0dd21784114c1b703ae19b434e41fd806627b41968a2e83cf1bac09641458e92207c3758339222206dc3ba81d7101e10f4a27412d8e92079c746406f802e04b403782d325e6018424d84a280df04b400b847f1f3217d4339806f041e287c5268a6108021fdc0198acd146e15e424d8a83155e225c43e873112ca03a496f87eb189a324a037c12d002e11fc7cc8145093607640378a0f141643bc5d88a1683b307240da835517620b92037c49b1f3207641e085f50ce61ad43d2806f04523b1c12c8243048207f43558789065a23945798584845328f45288a7b13ea27646fa8401203e2e9447291cb1e9a1492037c5f50ce61ad43d2915700de08a49bd823f1bce096642381fd80a229120ecc04b093607643b58153085e18e43358ff300210766375804b10362a2453286570cd6056c4068011085a1dd41974145825a005c23f8f990bea19cc35a87a5028a0a745048a07141e121c5bc87f5198e110c238857925be0ad42374145829a07fc37c8144829b0af40e481b501360c440ec836d2116331c65b8ebf17ea098440b4145806628840288a26809301245449156825b005c23f814500c211fc00b81451f3219cc3d281fd041e0a740e481b501360db447282e5029a02cc6b08e1d025a0a6c01d899d17f2390c29086630ade22fc2e6414582e2002c0a241fd802e11fc7cc86730f4a07f46b08145050e287c5038a0f141627ac8458ebf04b10a1e7cc8033146e0a1c0ff41459f32358440f82a1009600441988145025a114440f876b052e177c27483052582184214bd1e900d60a5c9e842a18bb219ac07781a50ed615343a04287903e3e6433987a502e21d245cb82110c4e3ec44af860d0cda2d0c06f42118066288c51389ed13a23afc27f88630076256a0fec01703fa11fa005c3390396207c8f4830b0ed60774572800a83ff00cc9e4414d8dd6072c0db814d0ea907f619c86eb03963e641d881fd03be077459b41fd903e2b94a4a849c836f1d24013411f823e29ba0a7cbe309b210ca087ca6b0f9a29ea00bc47f002e07fc131810f157212dc5378a9905a60f8c27c8a32821f005c0a7810f26b2083a087c14f03fe005c23f86b50f4a06dc0fe8a13042a29044fc84010fee192c326928d203e2e946508cf904223cdc53b815f2142043a0fec7a508fe1ad400b814f054106de0fe8a66829f07fc00b847f0d6a1e94230814f14e6083c54e83f5143e281499f91610fe61fdc16383e9036e0b5c55780151bba43746db8945131a25b444f8fce829f11840ff826308fe053c51584f9050d053e0ff826308c211fc16f835718c213e40a742df802e07fc13182df08c211fc35a87a5225a1f341b08a0f0c861fdc1f482c70d6a1e9469382d71a4e190c3fb82c71cd211843e6851f0bfe38041968a7a8a3f1ad42bb805519f1146e0688f91065a27321b0c6430fee44b41638e69250e098c4f68a07065a349c67c857722f617fc30287e701a20d84490895c85bf118423f8a2513e60cb427c8a6a83ff005c0ff8ab905be12de524843927e90b7e5378a9905a611fc16f84f907c7)) (q (ReplayFast.packedGroup 6 0xcc2414043804e29fc0148043009e297427f8ab901022394555408194360b4c01981431465013e2fd8028808700a440f802714360b4c01184930e05009e014800b0722020450f8043052a013c19c881f004e04ac0e586eb018e02fc571843d093a125c1ed81dd02ae0bec189402780160e440148043009e207c14a833900ba020450789cf143e0a740118a15192a09ec7918fcd015a195c3328c1721e2058409f8d35172e009c04b8271020d02b6339800b0f4a33fc50b80ad141613fc4318c891991010e0408a1f141e00a4339800b0f4a042402180091b420e8406f806f141613fc43182290cc6407c12740df8016010c00483a11b4204240408a1f141e00a433987a5004628540698a0b09fe218c11486631e46093a069c6270959010e0848081143e0a7450780290ce6002c3d2804301c6034c06f8217141a3afc9ba80fd22ea281c845894b10e203cc32b9125141613fc8ae946d102e25145738f2904ba0fe41a69231079d03ce0408a1f00522034875825921dd037e40f81091f32282ca2f822881a700a440f802328be02040148109143e283c11485fb14150206014800b0daa334c021881f06720e4404081cb000202fe22883028103002c1ce86d519a6010c01189df0bea1a8c1ce829b0722207c36a833900ba19cc0008b8b06ba11444f0871f245e0062021c81f0672409c0ef9495001a176437580230c4e1a82014c02915722a6453f804313ca286c005839514920b4c01984691465010e0148a7f15322ae450d82d30016010c0408e9d25e60b6c50081f1023d0206021802927ce29fc54c8ab91436020452e80d304c6258c51980bf189629ba069ca9912c611840848a9905a6037c5378643186613e45b28ebf01a628cc225844912ba19fa040c04300522ae450d808104c628cc9fa86e903f9020655c82d3010208fc4238aab09f21c0a021c10900524f9c53f8a991572286c169800b15461a8c0218a5d12c62ebc3ba813b02963a74500803314660ab4079414b801611841d4825304c611d209dc479115d010e9f38a7f15322ae450d82d30016010c74e8a0109ae00cc519896301e720448d4843d0379010e55186a30046286c169800b0422098c519817104ae0d72014c00b07221e9403f8029143e284c0c48a0f008628540798295139e0ce4375813b008e282c14284ff10c6332411f881101ee1b8c46489ba8277002c01480f30f4a287c0218a15141e284c0a5800b052a1bac2738e8d0275052e5078a13053a01fc23087cd07ed03ce5078a130312287c08480f30452282a079c7a5143e010c50a8a13001601fc2308ecf0295010e13a829c8053002c03f839d0052010c4ec89dd13d2002c079813ba2ca031a079c00b073a0a6c3a4827700660892021c02900161b541ce807f045e010c09d80f30daa0e740ff84510246079c0e9823586c606d40e483fd17cd079e53b8a55152a3a245d841d38c8647843fb828906be30cc300860514f629446fa87e70bd6131c11a870d18c234fa09dc00b072201fc36a802900860e74117862d03ce1d24375833908a20c8c917810303a648fc09d826f0da5079e0148043001601fc1ce86d5045e079a021c00b00fe0e7436a8029045e0ad402180f3841e2a745398de505762aba021c00b00fe00a415a850100161b5426b807f0102092c01485e7056a0aac021839d045e1bac079845107be46fc8f48159071a056a079c00b01e600cc5158a2f25d20aee0d58ddc856b1b5437582b503fb07f474642b58e921b54040824b0dd60ce44df80430bce028c61180a100d615747d58a8a855300cc143c36b145508be2668ecf01be07fc064820e83ff07fc15040df9d9e133437583390e923a3453286d3151213a47d580df045e1d542b382a9029248bc23e81da8053002c36a839d00fe008c143821113b227744f4829b13be196c351881106ba10f400080290b750a1e1438aa7041e1a8c019835d146e05c41f74287873a0a8414392d70b764adc1ae42a186c606d411481c8850f00cc0b88269944e5124511822990c613c2108c6ef1e65076e3a4922f0fbd063e7c28c7481e7063c506406f8dd2178431580f3127e010c1da85b128f24d1c03581db17350186482803b04863df437240178fe61fdc1fd908b1941002e00b847f00c2002c1698a1b00de29240c681b38b5a2b32037c06f00162ae450d8061002e11fc0a18aab1e561aac53f8b2514de29fc0a18aab04d21ad428985fb036627920fec4e509b647a484d948302a6242c0ad41b38bd21aac6ee8b5117da1c141a383490aea1294564408793b61c12005c06100de005c339847f010e29cc1078a1f001629342008a831bca24f45f187f50c9a06cc55786ab15d236dc6ee88ff07b206de2828f070c3e0664594866883671c7c35a87a50df22e5c5f8903519f215542ae8011056644f4336806b087a2c64404400b94e619cc35a8143155e002c3558a05150637946ee83470692437459481b314c2312c58f819918ed06ce6f28a83041e29cc33985130bf627a48a580d116a2192c48e8ac9163e3dc2043c06100de005c23f8087141a0a74507821726ea45d407e8a09203e403420187f50e62126c50b40fd878211840a18a1700160cb44f5408780c20f04037801708fe021c0d980fd057a0a340da82e50d5630641a38349198e03ea07ec6730d6a1e940fe80fd0802) (q (ReplayFast.packedGroup 6 0x13443f88c4b28da066401540ad8eea3abc6189285030e035a053c0e300920264001800d00162ce43bf863d07821ad43398461015a037c3bf880d033603f48b080e914c61fa41a48ebf118a029a07ec77f101a066c84180bf01a6251453187391d7e386c5dc40bf8efe20340cd88c1017e113417894370381037e84189f313ea458483b88c501e502b63bf880d0336195c21e80ad01be018c7cc8a7b14b2278490b8ebf118a39ec67d40e3801a0124001809900f62a0c12990830d6a11440378a7320ee038c462937501e7213c425888907b23064357848904360d9a071c7751d5e4a140c0406f88a22a0c006800b1f324db4530806300de13fc32b87751f1901ee59c877f101a066c31e825321060f04339846101be048c069889f1182240405f8325089a198c03d9375095d037e3bf880d0336195c21e80631f3229ec52c921705e2059a069d08320ee45844a240bf833623044808bdf089902660018049001a002c04c8a1f140e3ad459c880d087a112c2248a0f0cc623140b68a0d1f32282c27f8baf19f61b9435780f5198a08fc97f838e81330124006867308c200cc8418a27146e412c3bf8b39101a19945dc90fb05e21b8437287e909fe03a4257404988c2002c50c80990daa27fc0248003078202fc4f18ab5065a2aa40058a7d001a2ad475f84510782118406992f122a6036e068818081af2e5c00840d187820b849428bb9190d02fe0058a1901321b5402483c1000627fc006846103be2ad41968aa90f7610542098ff1172e3012056c62703be2d643dd4099801628640068461017e0e744f18099006628c455a8a7d1d7e01540638aa88133002c50c80bf073a278c006867300462a842fa8627171600cc5548a3108a22ad40568f3100c6195c04c40bf84a6002c50c800d0ce6118400186b5006628c405f89e301ae048c0689161156a29f49788ebf184e2d4406d80df09fe046206fc4d1108a235408e888128e9036e25085051ee2187c32b80f51012092c28140d780162ad40058a190066000c53e8ebf01a7002c518800d08c23e640258a5b2572218c4728aa9172e22cc008806305c2195c5dc8810817f002c05f8ab4818f0ef40ef8c0b1fe2105406d40bf817e04240058a19006628c40018253001a19cc0268a7d25e2296c75f92b910c6187c12780f50f2a2edc28140bf801628640198003001a189c77380ad946211842288bc914fa195c331805500c62aa204cd29d101a2e5c3ba928500210096332844b10210036013800b00ea2db40058075001a1184056829504c602648419303004a388c4fc89dd14ee203433188c50cca24ac5dc80e9017d0096230877f181a009205fd0fb05e239140e040258efe2ce440686610cbe420c6938299004a2ee204cc00d052a002c03a8461152e50c453e80990f9a29b2056c00b001a2d8c129800b00ea1184056803321064c0c05f8e2314ee203404b86630cca144c5dc82f103821b843f480e8817f002c981908308c200cc693904f0efe317414c8c0d0cc20e244a28bb911b20bc40bb40ad800600340058461152e00cc51892c314fa4a7440687cd01ae27dc75e400d8016003400c4049806628c2006c00d001601d402486d516d901260058075001a098c23080491426388c54b89f9101a2ce453b86650cc62ee46e982431e4a420c46286e50a3224ac07481c08093002c03a804916da003408484611a4e02fc056800b06b64b0c41540bf9a4e0424230800d013202b6841904f0efe317460682990cc227d44b080571ba6090c46e85c702ed0266005800325864a74406877500dd01260058075001a50c43bf8c0d271d00a659c821c801b002c03a8b6d004e002c03a825308c200a402483c1001a388c53b8a9718ba025c33286630a263b3c841930302462ee48b081c0801b009c02483c100520034005807504a6118404c80970eea4ebc981806f05ea048c3218dba813311842898ecf024606ac321800b0f9a29f43fb850906be4662024c029001601d4084846100923b3c1544049806609a2014c00b00ea008c0f08027006611041f9865b181a4a742cf877501ae05640ad855d05d212e40d285af0cdd00360058075001a4ebc280929d258618f4a39400d88da002c03a825308c2009c0068049012e1dd4711806f0052048a04bd303101a066c96183dd071229dc0b3808189fe3c2a037c45119aa0a7c027875309d215542608588809f29d484d40498016003498183c108c2144c3768f330246458402187cd0c8600a453e8dbb0eea420c83b82f1128a236473481768087002c8b08e2314ee2a5c728908303820082014d12d0c861c7c26a87f6804f002c00cc075070a0d8c406400d84a6002c230800d006628c45158a2316720e2462e400d88c21bb479982a88017002c1c88029004e286c02189e507320e545008a490672207c00c812b03961bac593881f0ed60f6c0ee800d2929006601480271436002c02189e5072a29241cc8a0114fe2ae4551804914ba31ec0058391103e0ce402e8a1b05a648bc0198a3308a202fc3a680188093008c50d800b13ca0e54524881f0732280419c8ce50c4a1bbc04c800b0722207c19c805d0951010e0138a1b05a600a400580431d3a2924500804f00de01240d986eb031a04b2027c0271436002c0218e9d140229fc55c802900462a8c0698a5d18f6009c0148a1b05a6) (ReplayFast.packedGroup 6 0x425c5578a9504f6063a013c441146e28b43d28052801b290c5108a4d19a22902005c3510001000e8b18ec300410006001800d14de000c16980011492002c5588ab914fe1dfc50d80d326262bcc825894a801b000c55c800b15621dfc1a9800d00020b9c0058001101a195c7cc81a50c723a949a986968007003400580010006083c0f28a1f156a293456784010fee420c56687390012009c539864d10962a0c46280f307b23d3456e4027800207940058ab5149a287c10784010fee420c566873900122a0c01380e9200605741a4831d062a1ae2013c001149a287c0058ab5041e10043fb9083159a1ce42fa867312c900261df899302de2512001c00b0002000c004845f053a0af410e8385051a2ce4406819b088a0ff40da8ebf070e231442b83d91bb90026001800b0002009c66980430011009e0018051014e003433990830efe2ce4406803308022f8c566901f0af201348b180d30ebe20040134033967200cc0008a3d14764dd407e40a7801a19cc0058001148e29b453e84011d7e309c5f187f50c9a1d7c663901f22be0b14429815f2291014600580011412010e50c8eb5141a3cd459c844520ee458c0704027a14237c42618f3e800700340058001004e117c10e838500062ce440683110cae3e641a181a50c7246045cb81810aba054c11d90fd10120dbc6c340278016009c50c863d142e3ad40008a09001a2ce4406843d0886195c50381a5172e060431c855d250a0a940a988090e1e361c1b784c8804f17d400686730002334c013804321062f8c5668579009b10045d293130efe01344b2831d2005010e0008cd300061ad40058a7d03aa0142013c00b0002010c0fb8cd3000600347cc80268087000466980030d6a17d400686730016094c7cc8033004e10045f18acd174a15e44d484450086420c3bf804d92ca03a43f483470dc2428447b404394fa014494b8a5a804f002c000800d148e28f45108a39026e2ce48258863087a036a006c00b00ea01340058075004e010c00680bd018d00360058075001a010a03fc31d009301247df84ae8087002c5b6400d801601d4000807f004e010c001800d152e317432b8a52801b0034000807f0006002c981843d0cb63dfc2158da68087002c03a8109004e02b40218513014e2db405ec00b000201fc006928d21060324825873914821d7c53340ad801601d45b685f5000201fc005810900ea003406880a7017a02b484180d71482388c18e8df117c6400c66540d780160004606865b1f2a07444cc40d1800201fc76780028087002c5b6800100160034021814f181a190c75e40438086299a064cc0d11da3af2063c00100162a5c52390a714d90036005800d14f902f6005807505422db4053800d015a000443181792626059a056d41314a90036000908314ee28f469393131a460032053c00b2586296c1148a7c80c7054455c4055882634c2000c0011436002c558848d146629fc1a9806300aa297449b804f01331d4c2aa8b9717e101560008a1b00162ac455c848d14fe118404c8aab2096015204cc0011436002c2468a3306a6018c036804fa3d2013c14f948280db1d4c036407b8cae021a031c0011572013600580bc8093018c01d8049292e1fdc0b781730c7d0126825803b009a01244a28bd51296203c87d81c280931994024406fa6ea0082031c73b06321fd41618d8c809b1ce42e187f30aea382a024cf211021008e3ba8c0c801b413c4a58f87128900060268001001a002c17c400d800206d4011800b043a00341c2820f083a2034825819b041e0f0410e84610091008e000829d00460a6c1ce800b043a026c1298003001a19cc2308385041e2034407908b033606d4825808110a6072444e88e91f32018c146850b0b91008e011804d8782002c000821d001a11841c2820f101a203c0cd81b52096012602a806e8047002c00082f9000206d410780230092002c10e800d009a07246ac8863083a412c037c06f05c9008e0058001020a06d41c2802319020722011c00100160874011800d053a06d40248385041e00ac0828121041e0f04109807b05c90126000820f0002026c02481b5001608740068253009a02040e44049800206d408286a3053a0d140058385041e1fb4015c3c90c2a2032000c001001a01240058a1f0c7a285c0158a0f1d6a3174332866300de203a015c00d0002002c1cb8049143e18f450b802b140e283c053829503be0264313800b072e287c7678b9714161bdc2f28d450c75026650780991419029e50782530102282c0268f9907ee026675f8c5d0cca05b2040c8632116059a031d439064a1ed2000c02b073a1b54006800b0002018c4f48081018e01349b6408180c600ac0248aa70d462e8203dc181172e1f0c14b4063805600041ce86d500920e44006863d0a2a01ec005800d08a2008c4ef83f3153e018c0ef81810cae0ca431d804f0f86295a000c0c900560124006800b0efe02640538c5d0cca198c36a846100660004026880f144602045dc40a78066289a04cc0331c7900ae0158049001a287c59c800b1d6a20340cd863d142e0264507866300df10f41e0846101a22ee470d871f172e516c008855502b2426a015c0a71506038c50280492106026400186b5001a11440378a731bca458483b80d31276015c42588d5015a3d3446283d91062122473a849106ca))))) (q (q (q (ReplayFast.packedGroup 6 0x67405a40178002009c00b881f1f82046408e876b01fe340432b866b0cda2034a4a80110eea0cc4184830506190476000881f0756019c0ee91b515ca525207fc001005e03f402280ff0dd23f0440f876b16c22b142b184e5066219442c485a90f4504660008fc10756363c3b58b6109d24e742c48c8d0c21005e00083ab004e00bc056846101ee027c6b0862d002e1d2405f91b3020e019421291bb2226157494841078002035c5b040bf8002039c05f4017802e335a05fc00116c20eac06b8555133e486a00bc1e70c86005c087409f8dd203f431780450bba000407e80450dd20eac9048b6125da3f6c26d8541013e02fc36840ff80020eac3748fed05fa3a34106806b09b6482457f40fd80020eac3748a9081ef00041d58d8f0ed62d842748f79280903ce1fc893b19f21eac077c9a5101d03a62ae87c081c703c431c40df80020eac032842502fe40147aa40d780d23fc42aa91ba817f1f440d040ad804e289c0568a2526ea309c230836b019228c459c802b128a02fa064c00108c20dac515802f13da0cb451782590376195c7e08d00815b289c75f803d000219cc51384611f32288ca2c84ff10c627440568a310efe2ce419386e4815b00043d2802f00c227b201ec461289231740d88a3080571dfc8a340278056009c04d820f020a06d415e83110d462ce410e8e111906195c1b1877506aa00f401cc001034a15742aa8865237a1d3c72b8084804f00ac0138a83146e2a9c52686a307e22d3c6528bdb18f2301c13d80391bca29cc227864d1652004c49d89130d661f4a01cc027154e00ac51b8a4d06b22d3c05680010ce617d451b8a4d18f21c7c5ed8ab50d4609ec6528a8312ca51645cb816125be05cc0b7900313d210f408e8117061e00e407a80c914c213fc01d8b7d140a08fc5a040c98002516406385e10c4a020c7278f1d1fc21efc1b940ad80022a9c351827b18f22d3c65283f115062a747c28e53002624ec43480ad1e5a439c4f48efb1a1a13fc53040ad90de1a8c21f894f1296141c5948b7d0c421fac5708f290191009e0158027148628b49dc804196722d3c06f8c7915c644f42bc8cf8804f00ac351827b1e46009c056818f008200944148f8301be28ea056ca2714424ba45129163198e4032013c00100561a8c8508f2304f64214013818f015a1ca40208025129620a444a83fb0fee05cc0b4816f01ae516406f89d3022e03dc07187eb0c2e0a4c1e981f316f9038e35187ed089e07e44ca83d10dbe202c30d40df88864b7a06bca4102524b7a020ca3d14ee0fc42218ba50861009e00085f500561a8c8508f2304f642145138a21004e331c42b8829119e10143fb864902e6400c0b78a2b28b2274408e863f04c2096c36190bb0e1100ae02081050d4606d4107809b005600f614683fd006f1fb422786a31f9a0d348ba941b211603ec168803680570104082820f0d464284037809b211606d40128857007a0e14462802b0fda113c22a403d903e034c1aa803d03b101be000820f0756363c1b1850108b2203469a877500020eac03780891b264bb2064c1f307a5031e00086250d6101060008461075601045538a2d14f2031c53487cd0bd22a4c75f8f8321160094010816d05660fe410f8aa10fea2a7c7e0871f019246d403594950cd603ba064c81f0aaa1c542c4922f0c6e13bc33681d7225e1a6a063c0010756363c0208a79145a2a9c23080c921163afc012883d11fa031c06f80d715410386312868681bf000431e8c5d153e195c0d2855d0aaa491c8de40c7887a037c06340d7800219cc2fa83ab01c246d43f987f50aca0fec32740c9801629e45168aa715264aa460687750f261e541eb8ed31a6a325c4a880250c8e49541598bc680830324351827b00822a0c06b8de514e6113c3f6935d1f060d3449d8bab1652237c17b8d751265035e02086a301ae000433983ab212e2abc2fa827b01a605ac55a40d780020eac84b8aaf1b1e01d469a806f24120224976806b09fa449c07f406f81a20002020c6a304f6032428a8f23008201bc11083f325e23e0c010406f80021a8c13d8f23031e01bc84280ad0b760eac05e8fc106720cdc06b8f83105200944fa80010d46421413d893b0412157a06bd0850d4609ec0c780ad0e521c7c8508f2314c627cc0128c17129605841fd889500d61fdc2aa81690b121c5425d87751e9a00dc149406f94ee299c728806e8083000484286a304f6063c05685bb0e3e428479183ab008251645cb80df01c20fcc20f8025182e0fec3fb817302de045c07a80f7071e035ca2d85550111038600085bb172e0eac05e91b5066215545f5404180021a8c8508f23210a14541d58a77004a305c42b883d07f6210c47887f70b9a05cc0b780df00822954a0284ff1a29010600085131a1a277408b811d01ea03dc020838f04a6035a06fc43d292a13cc40840d7847e427c5be81e91329032600083ab08c211045138a370f4a1a8c842909704f628bc7918fcd0192034c974806f1449034e00083ab1b1e34d45cb9495236a03462aa899f01420de2064ca27145651245b28c97048a2ee2063cae3153d02f60008fc1103e0eac02e871f0b7648bc3f040ad8d4609ec3f987f5217a0fec6fc84c5127617dc17b40a7918628ac1958a21136a2baa028ca3708422d3c526404da54a4dc2021c001045a088c29540338002) (ReplayFast.packedGroup 6 0x92c0c28084830f000404484e30c2230bc0c2c551133d05ee005825308c2000c08483a7115a22d443f817906d6417c7c281c716ea422c4294179800200d427e944707d2108c11187f5280a1c7c2dd8f17237503ce3f980f30fed02de82f8f8513be318405b41778dd233aa0b5c9f9074a2772077c5bb1f0a37a43fa83f50706191c1fc905f01dd05a61b1881081df24ec4b480ee82bf4dd40acc5e9004105460008e6f0c2104be00585bb1cc64aac969890d025d05267498d76825f132c5e14129889e0d345d540f5903e075c25a40b18002401497591130dee08ac5328084805318442708faa804f497c000401d800228b484b8a2e802f09ec2054003802e000c10783110052000c10780170622026c013801d00020a343d282bd041e02c40598ae3211638446418b6b05ca1dd48c08c1d0e2a06d41b185550cb6009407281c906da13aca368905273a029457340b180020af45d6835519050076001820f002e0c4415e809b004e00043d2820f1d0202cc571908b1c222dac17291811ef206d41b181c906da196c0129459120a0a6a004c317058a09aa001c017004e00740018a37149a01d455a83f10ce62d3c63c8eff025e1ce45418009118a02c45398de50c9a2be4437889305ee07ec3f486af079a0f4c4a682f31e523b744968b1e81632a0c55a87390e3e01d433985f51f3225945308161200613fc09587ad1a29000e00e8017004e1ad405880f5000605447c18a47147a2ce483b8eff209625a2001ca21144e4ba4518901f000503d675e90c2816300040138017003a0b9c7bf865701623e64a2c81a50c723a9405acdc70d3902c6961877f27f5007600b8027016a056400e8a37149a0fc4539867301622abc3558de515061fd47c18db711fe06dc17b40b1800229341f88a730f4a1ad437c8bad01ca37945418a0514c21fd45a78c770af2193407a8cf9227a0c5c162843d04ca468c11f839f13d102be25f806a803b00040ac80b50f4a005c01386b5003a2eb40728129021205240a8908b147a28e451d8ebf004a13fca368da526ea2b9c03e8853127602c4057889b07f21fec0aec3d303f61fd20a4c673002e28840dd8a2725d22894663901f22c6198c8068041909a479c8af401d82b219cc05a8017004e1ad40ae80411ec23afc3c486ab108e2b8c33290c3118a0bc441e801d26ea239c65085450e09039600085e10dd21d240368e8d05fa16cc36984db00d608ac9488b970292004407281da82bb005c01386b51ec20104355884715c642840d74041a78628bc0208a4482b302d400b8051002e009c05a82db0002230c9fd871f0eea1e2489f8bad02af1c5c38a81cf24ca1ba479740b580021e9401380b50ce63e64a2c815714c227a454184ff1d02281401d8cdb0a4201842c985911f19055e00080b528b2009c7cc87a51d02005c01386b5025319cc094908b02a228f44f789d314723afc01284ff120905462218040825319cc51089ed13a2288c5138cc7203e00ec27f80cd9d7e205a05ac017004e02d40008a37149a0fc454e8e81140a2d3c3248c791506394c0668aaf21ba12c44a585070cb21e2c7c640cd8e3e2a743248647149a0b6c3d286b50df2078c67c8f790eea457c53086771f1d02d6013801705b64fec3ba878903c644fa00bc001002e083c04d8027016a0e1410e8129101a2ce432b843d08920eac1b181b507fa2d7c37f88c5114a0334172808d025a48245b092ed039207749689433040e020414d830f1b19033635580cd1bb904b6000806d24122d84889817b0c7104a600b80b5041e009c0948f9900b20762094c017003202d60008027002e038c05a8fc101fe07240da83fd223902d6000802f013e08d202cc0010756363c0568b60802f00040948017156a28dc77f80750ce6009c05a8a731f0641dc57c894511fe2a0c096851309fe312ca36936d0332023461886692412016480286f71e3504b600b8027025202d45398075156a28dc7c18eff20ee212c5418de5119e19cc096808d26922c1c3d7814f998602a2096c0010d6a48245b092ed222608ac06092910922128426840b5800201d47cc80b526da02345b041298002005c013802f140a1e9451b86b501c604a407f8fc11506379488e8a608253000453983ab08421fdc3f983e907f60fe488983751602030410386050c0215dc25387e7127633e454787d281c7046407b40ad89d201a43a9808302550236033808c802f00040948017015a009c1d5812d01c6019c032842525a2444c8d9814b8f3e4a440a5855d133d052e561929c828700042ae8c2a81c7000401380ad002e04a40968b610aca038c09f808d81ae15540468ff128b50236046866b22b2069a09fd3af2762443c94e924f1dfe3e0c4b48fe90277118c14040e3825a01b42ed93af01c61c7c2c08b710002069c67180f119de444a071c0010bb61394036812d273a16242a8843b000202949d7929d249e195c2258ce301c6444c1f487f508c6198c09d89ff15523d3407d413b9a3205b4535412d800219cc2fa8f99016a2d842b284e902561c7c3f987f507f237e2095c00120321b5c11886f68253000400b82dd015a009c1d580df16c204847f880d70aaa1c5490d8ecb1ae24c7c0d34121a53a4b0c31e82a31529035600084e90c2218245c4939d0a6a035404240ff823a03fa05ac00103ba109407681850c22)) (q (ReplayFast.packedGroup 6 0x4243d28ebf02060e8480f810b01ee27c2081c0031d7e050405381090ce61e945108a3b13de422c01285e926ea01f4426894b113621d407b8a3909fe51b48ae881715ce3ca44a2825d069a0fe40ae86e281ef000437485e10c560834072911f1ec22e7403540a780063afc05383a1198e407c4f689f313f6252c63c93750025029e75f8a21148628ec76d908b004a42149ba8d0881270e844f9405da8b20002018c001001a0074001839104a600c410782bd07460a6ca2c84b3004e0a340e481b506da041475f8863241e1a8c42d4031803a000c02e803100de000c1c880270006029c1d18a21148628f451d8edb004a024a053c9d113b2274c4ef89d71db603da049d375105100c6000805d04a6003400e87a500060e4408484b3004e19cc0188a83154e29846f28a7309fe51b43518be7165234ac13940318126407c0188a6914f2295c7f4810a8063002c80f800307221a8c84290a1014e110c1f88e110206042c531843122c6132c0ca8031079d042e3398cc704a9040e34f8a4f14a203de9ba80e1998e20a2053c001144a4ba451184cb0491024e51c800b1442290c51d86a3163a243476d8f8328de20a46928969000e07b44088195135901760008003003a0034a2c806f0002000c1c88e8128b2094c014805d050501be30e8a4c80bb19cc3d2800300ba0e8c80f89d113b20094158405d800219cc3d28003072228845218a3d13a6422c01290971d7e13fc640881702021dd408980390cae3322014c00128b218943588f5f0496088c041833504fd003600e8003001a00a4028c2bd074202ca014c003003a0034648801b005101364f789f908ca27ca014c00323b6326452087cd1475006e000800302820e4407584fd288e0b6409c817f00363b3c90d8d61005204ca00dc0010006050427e830701d60e444bf801b09d9003600e800d041e0c440b4400d801a000400e805127f601743c4804d175a44fa02ec8c30d461cfc39e8f232142029c0c78a7714ce394401b400d800200740018e81005e00341d189e913a227746dc89d8805f000468684fd288e0c1c116852900d500760018391003a083c049829b074a02cc017806f00020ce440f805d1f8204740ec8079a45e34d43f0402f80020074001809305360e94059802f020a0ce4107809b072201bc40f805d05f6339438f8775245e0b9403c828d036a0ff435180bd81c2198c57b80bc81c31a8c30d85070a0a02f63f686bf0e0a0d341a58b9e80f30384000406f80020074001809305360e94059802f020a1a8c10784610f4a0854630806f00f20a32037c001003a000c049829b074a02cc017806e8127000c1c880c9003a000c1c8809301470424150820e81271e9407e80c9020a1a8c1078461042a00cc1468c6100f306d41b1810b16c900ce6868000803b000403c803300060e447e0811d019202fc00e809301e6028c3b592e10eea2dc468040a380023f0440f86f5017a028a049c0030722032408c80f7023217d41c880c90ce6034c21392b7012637a200ec00300f20e4401980c9017e03fc07380f3003a03de4fd83a513bd03ce00080c9023a207c19883370fca01ac34d80f5091600442a69289034d007600580e7103e19cc0018391017a01743f987f502ea0fa404f84970bee192c21e8457292a203c3f285b5256e00747ae827b0fda113c1d2834d0af5039e0008625018e182430684e325f503260008fc1103e077c93787e50d3901e60198001005e0ce405e8fc1103e032403c87f507d23404073881280f3000417d881f00f21604677881316ba5252051c7f507d2028a03cc11d00f1039e3359494819300040178339017a19cc2fa80890aca1fcc3fa8df907f20b0c58d8a2c817f28141d289e881471f8c8b68496813f3444086407999fa0002019c00100060e440bc8033140a0e944f4809f01ee03f46f2842114e6358431680bf00f2461204fca9d146e28147c28003074a27a4553818d0d463ac46f28a73255e04a43f64033800205e423087a500060e4401986b501ee027c0b591b306d602dc087801501460e9420340b780021d24083842506ee050c948409f800205e401980f7013e18b46b086b508c21e9408480e7017e2d842b280c903ce028e7c2905f0146196c32f93e501e5028e415880d0c86366a019c17908c2000c051816b00660dac05b83a519a227ea019c001000605e4051816b0722363c08180d1256e007405b8033074a27ea068c0011a6a0342081c0011b1e4824976806b06ee0cdc11381a1010a155c4cf40a382f206340518e5114ce2a4c5158a7722ea3e0c077cedb1051028e0bc818d08c2000c1c8836b01de062403380690e9a15544b98c23245e028c081853c8313000490481890aba0dd44199480831b000400184fd288e0fa490491270fea1c7c611825682f300040018391005e06345498a9d145629dc76d802510523e0c5338179030d0636000802f00060e440c68aa7146e2a0c3518f8504f606640c389e91bca108453992af089e247c61941998002002c1298461021200d41d38a61115e304c4a2418d800200bc19c846100060e440bd818706d603bc0c6806700d21d342aa8915237506360009209031215742ad949506ee125456f817f07aa1c4a077cc6101dd06260009209133e0dda0c3c001030a18cc15b9404830b0004044833909c618440c3837104fe) (q (ReplayFast.packedGroup 6 0x2e5c0a6403d800204f401e40558b761fd200dc00100360eec00180551aaa0074000808f9bd24a9484b8202810b000411185c0803b000c09e90a5003a00c2032c9b50d75015600080eb09fa165488182af0c22311c26e815a807b0a9c85b91030e9a308a00dc001002e343428982530f4a135c00d800b002e042401e8a83154e10846f2840d26ea1cfc8128c330236212c0559132807b00740188cb31bd24adc10192a50c960cec13d8fcd147d00c6001813d07c210f422e88110022195c11e401d8002000c1f49103055e1eca00dca3b14e629a45338a630cb6014c408908508ce111c22282cc802f006c00083b90006104400b83771b6a037400e81df0096327c45987010021007600080030822005c9f4801c8037005c00180fd000236d41dc841106ee470403480dd09be154425c94830f1e143a00bc0010006005c7fe801a803b0b7400083b90822114424b82cb2905005e00e80170002083c01a81c9020a0e146408090803b00040058017006a000c4bd812304a611841e0801d029216ec6f493190c9a192c205812f0586451c95a8aa0803b000c00d81df000210445d4818080370004001846112f6020400bc01b002e0072012c0010006104413c401d8002000c4bd828d041e11841e08ffd036a0d8c75f8c3f101a20440cb87951771005e000800300360ee44bd841108c211447fe801700aa33cc11b8374802f002c00183c10b7637a495b87f5254a32940ba801680370004001897b006a10441dc83010246028c91b813d0b7644b40f3400d80023b243fa400380060074012801b007a0034018805119221dfc8ed8c5d0cca198c0b690770056203c11c8a20807b024c51d4031948e0e844ff401b803a006c012c001003a000c1c8802500de00f4018823119e2401418381830272442416a8065008e13ac13e8ef5047e211c08040658002030c018403d8002000c00e8025072200c41188cf1018640140c8928f01da011c0428e79027100c6001801d004a0034017c06f082e0e8c20f4025800200740068025005e08c4678838b0322030436b84bb26ce12442408f7e805f0094129800d014e1102012c001003a3a1c017401d8002023c01e8003006203bc06b80d5072200948d9800d012e007405f8eff1f0641dc032808d249e4a744b4904b027503be4f983a513ad01960008b61241201940a5911281af000c4e883a513d90356000800307220034018803d004a023c8d982dd01be007405f8461050e041c090408f801a023c10780250136006404680ad03b1023e012809b007a00c4006808f01aa28dc5028a8314e62ad457c808d1d5e2abc7a688c50d561f4a06ac0250136023c01e80d7001a02b62ed808d253a195c671409b80022d840329480811f0004012803d08c2003403a82dd01be2d8403485650136023c14381211fe222ea047c031001a023c2c5833d001a0b7403a803d00060e44981843d092e0fa43fa87f70e760cac225896902da3e14533409b94da2a5c3e68a7c812f278c1d289fe804b025c339803d00620034001844107e608842f48025041e28145538ab51f0608045b386a31d621ccc12f8b29006f02a43db40258bd200dc7c18024812f00f40068461010301d40f083f30442196c3e68458807b000401880030722020405f8045003a363c04b8b61007a026c00684e90aca1bdc0568b4d275e493c94e93b10896112477f83930fea0a041fd83c5229a25e204dc0010c4a176c2eb80c71dae3604115938325d500f6000809700060e446c78b6109d250140008097000600340188081017e0e446c78b61003a00f406a8ff10241025e01880030102003405f801d24ee0e9448440818062003400183910066358404b8019000200340188003072200cc6b0809701020b7437b84fd01be456c80c40978002077c6454081801a0064018818c80b3102453040318002094c00680970062026c107821d036a020406181c88063000402c809719e24014904803101ae139421d8581133d035e2b2800d011a4db409f8b4c80b3000404b9005241210941f4803104a600347cc805909d204ac38f936d0fea026c0e481b50102087204bc253001a110404b80a784420fcc2f480a7041e00de08286a3006d029e00585e926ea00945538ab516ce1a8c08d827b089e2e1a012cfe9004a05b40778aa0812f0004001800d00620e446c7808900d2020c06b8001001a022401880030722363c03480830de2110404b8047086a221c07b80a726d903de000800d011200c400183911b1e01a404186f10882025c0238435110e17d433980a7256e0c8496b8485021a4c62053c001011215540d285870fca1a2c85540978002002c1298461021200d4a2c83a707e6088445a8097014d035e1c2836d0791029e5538a6104022ad204bcfe9004a422c03e4031800200c400682dd00ea094c23080030722029c07b900501be482431981032366025c06b93ae820713a40a3812a81ef000401880a7001a011c03a825308c20784378843507e6025c31983850f9a08844438088814f00040618001001a01d423081e107e6196c94e84590f9a088404484e30aaa0fb2018c001001a00d4084807504a6118401890051d0e0fa415080971c463aa475e40318002003401a810900ea07840bd82a0803b02cc1d2829a801b0074001800d0062050464891db00ba01440018141014e) (ReplayFast.packedGroup 6 0x41dc01e87f520a617a400183c1198605a45538a4d02ca1a8c5b38fbb1832062e0f7818282d300f400b80130fea414c2f4919122ea4c4c201900c82bf00f400b8013156a291c53e87f507d2100c20281d7198e20a4550403d8006057c0ee803d0e3e0134009801701320b9c9a4803f0c5613942ed80010b121a5c2a8863501ba0cca01ec15f0e3e004c001803d0386035c0e981a702d21b5c06084bb09be4d9c06e9107221e43b4301415f809a005c009805d07e6088493585e923223fa48b18cc701d61cec989900c81d72a8439f8c1680cf33bc0eb404d809a004c00b809d004e4c0c5208a971c46299c53b8445228e057a026c017002603ac0cb809d004e01340338017002606b2033c0170026009c039800301d607740cb818b00ce137c2728d610c5a1bdc800818f01b906b68968a3b14da3af461e418b8026005c001809d260610f4075819703ba009c38f8001035a062c10c846508c506b6039909f11760e3c2a58faa832f009c0f340eb8026005c04e8027044207841f984652321015617f8f96804f009c0018197028603ac019861109d20152013c003032e050c0c980eb0026035c01381b7064218442aa84dd0359079e0098003007a075c06b81d3034e0fa40b487f50fee1c7c1ad86d70e464d9c26f8383220e0372005c00b178500069ce800083cb401400041df985e00020eec47b0001076e5d6800083af4fa400041d5902600020e9c38b0001058e0b1800083a3002c4a841a1834200020e7cfc10001072e7fe8000838f384c00041c39d0e00020e0ce3b000106f671a800083772d8400041b78b2a00020d9d067000106c656f8000835f444c000419d833a00020d5c835000100b601680008187030c00041a7a38200020cfc7c9000106669758000832f13f40004195a52200020c9d4470001037606e800083234064000418f96220002044c089000106368348000806b00d400041899a0600020c1c00b170d05fe678800082f7002c2054179a12e00020b7c34f000105b6a02800082d714340004169a31200020aec97b0001055e38e800082ab4bb4000414da41200020a5c37f000105268d98000828f002c4d14143a206000209fd101000104ee882800082733fb4000413380162142098cd8f000104be288800082572e9c000412997660002090c3ab000103b6076800081d703ac000411995a20002089c3750001043e1bd800082170ddc00041038832000207ec41b000103de208800081df08cc00040e18456000206bc231000102ae1118000814f0edc00040a3875a0002039c3af000100f61dd8000804f000467785488027000401e8027041e000c009801b03b2026423d403d8006004c013801b0145009e0538013004e00f40398a61140a000402e8a730ce6000c23d809915062abc625946d21ba21f40cf40a7800201cc001801308f61d7403b8001075e29cc21087f707d204c2039c03d0026009c039803f8002017400b86730212000c23d8099012200fc40793871eba458c1d08abd0f2a05646fa403f9d8e0e8422384450126458c01f809794a237d453d880d10fa3daa049ca4f14c6366c9738bae8123000c1e0813680e7000401e80030026009c6b08017075e11ec03385650eba01cc03b862d200203041578cd703ce44b432184650c0229ec39887e7014d01de000815509f901ce00b8109147a23841148a3880831d240ab402780020eec013403f9fd201040ac403d8026000c00dc001041a11ea009c01b002602cc01e803f01460a340e483ff020a0a341fe8af51fae01da01fc013007a005c082801b00a202cc107803f00e501de339800309360b9460a87cb137900fe289828d002e0af4084800307820ff40da901f0d462d7c8ba885310ae506c3f6883f007e01dc00581b5051a10a461d80ab098a246c42c81ef04cd01de80f894b114e225433980030782194c24d817502de0b941aa84771e9a0b8c2554073802600f41468215002e01ca01ec05d002600cc051401380020ebc00d80910026005c001803d00ee126c0a440778ce6000c04b849b0b761fd40ba80770c96024c000800b07d2000c1e085f7256a081c161837d081603048038a5114b23fa48ba8bfe812f035c0014091800600cc009801b002e02fc5538a05149a29cc6f28a8322c6046c3518eb100ae213c59488e7113602445538eb10d46000c1e085bb155e35dc36090dd20e2082c04b40bf800602fc06bc7f71bd20fa409e90a5006102fe3398003093616ec3fa817500ee192c05f80d5a56e290c54f8403011d02fe00585bb0fea4adc00183c104f6102c07080a794f6023e8508a3e80ab0004075944709fa449c1f487f50e3e16ec38d8610802700043d2801b00aa004c1d7808e8027005c0848aa7140a2934648801280ab006c01ec00101d6000c1d784fd12fe0fa401e805480272a74a47842114e610347fa87f722c6004c49d884111d6064c35e820b131a17fa04bc2910e15023e00e808e809b01344fa4065947627cc5348a671a465264758948f00ca20a200dc01b041e025c04f80030936076204fc4b30001025e0518001042a005c686828d00e701cc107409394862a7c52b8a79198e100c2f484fb17fd01de53480770219006e0008003003651643398253096602440a4800b0b761fd46f48175256e4b5c04f935d0d8209ec5ee85f7170e145c52c4091827a)))) (q (q (ReplayFast.packedGroup 6 0x1a8c5c18b7b21421074247828f037e033c08b86190369010e001849b0f4a0014107800b051a009415e8215020a3c8c02d402588c20014021802505ca001408286a3041e000c1e081348087001408286a3041e000c1e08459070a107436f819b0b363c8c5dc400b800a04140058043043a083c1c282e71706203432b836306da189400980030096049c306400b800a002c1e582e5020a000c1e0820f06aa20348b48f23078e4284571819b03e9012607b8049038e07540ad8c9f1165010e0018043003901267f987e50c71009e17380b4802f2e5c42481808017000c00b802e800b002c00183c1009216ec95b8005009a4c643f9817504f61afc652894502f624ec46f8027275e4a7492783c3088e111458580cb1551009e5028ab527262aba002c049256e16ec0058013000a009c0a080530fe61fd4201817500ae29cc50289e919362abc6f28a830c9643742fe8b29128a24744a54057804e001405f80490b761fcc10192a500ae305466b4057801616ec3fa805308061fcc95b8203011e0192003c0030782051453940058006012495b85bb078217d401387f30fea05d4029840300ae1afc3608ca5021a12ec425884f0ce605b446780070a26082c26780050266129a02bd2b70b762a9c54f83d700f633fa029ca43256e16ec00183c10fe61fd413d8ca502ea05ea024c01300a6107c00583f300b208842f4937500be050403980570ce601245028aa724d62ad4758892f029e3272024c013083e002c9ba901f00921a7c0ac405f80a601642308081000600340c0405980a6002c00980030bea00740a080570ce60164553926b0d46025202cc0530016004c20f83f3000600740398cc70282015c0c082a505c219cc75f88530092421434f805922de24ea024cebf13f62a84769831d1e6a012202cc6730bea004c20f8003210a1a7c28a896501b205840df92df02e610f431f83df00b2040c041405780e6004c20f81e1013a01560e28d2322be2dd480f82be80a7000c005802e807b0b0416291a2805f0abc09e814307ca0f8489383810225009e0058003003b03dca4191270331002e0058253007a00742dd92b7004e1e9401f804d00e64c643f986c1080a100c325818303de17dc3f64027803a4adc2dd803d0016094c00987f51bd200bc0ba80270c96100c02b88e700aa035402986bf098a1b04080870703da060a02acde500aa2a9a029c03d003a16ec00587f504a600bc0138de90c96014c06a40558d82062c3f6401d801600741f9822100aa017a039c4171499017e11093750bd2000c1e087f30fee49aca108147058e331c5af823902b23e2c0754055800602140518643003e078432b8181187e116c1268cd8803b094c005803d00261e940178003093600746f28aa713d22a0c5268421153a4abc30093eb1fea046c57a891f0d522ca4367402f8026275c51d8a73005e29a201ec00b00061184091803d004f4adc2dd800307821fd46f4864d0c96009a01ec003001a002c230802503020202013c17b04f60ae45538a9f07ae4532006c453054a06ca005c02700aa4adc051805f001a0132003c7f30fea05d42fa801304f6002c360803d1096060c31988cf000e144c267405f80aa4adc01380a300be00a400692d7154d017e95b800d154e2a7c9548cfe80ab009c3fa83e90006014605180850362042c00f80ed03be34e403584dd0aa6360c25c866f018e143a021c003014e04c40cf80f70026114491b800f00be09b424b849516121a54021404d95422a9c31e8a9e807b31bc3044027804e1ccc53c87330f4a16ec001926b23ae31740f086570302007c055808a805f0e8c02940278b761c7c12980130006005c550926b004e00bc0298a46804f03dc05381c7011206340b181df117643f417784dd1b05005e0018013093605bc157813d0286022403583e101da068a009c027002e004c026803d0736009c0098384807b0134013803d0026087400b82bd03a607246e08253041e06d44318166807b009c082804d0026087400b82bd041e06d401e83fd16be4c4c6638857166201441c2839a80a3094c026802700260e148b48b1b03d6091a026c0270e3e0134028828d00060774009821d002e0af4107805501664c4c0da8fe9198e20f44788027036a083c2b28013043a005c15e838508b237c41b1865b01321724289834280ab009c38f804d00a20a3406b817f0dae03041fe8e2080a301dc001404d804e004c01e828d020a087400b82bd0212083c026805101660c7498981b507fa3fa4663885710a6210c5f98fd709961af4a5f404d804e083c009803d051a041410e8017057a094c0da83fd1fd2331c989885710a62cc45f98fd70d6e1fb41c2831b22d100f60138013002e042402e80330542027201bd2df1a11009e0018055004e00f4026807303ba026401b803f00ce1fd41f481130216038406e84df0aa212e409281a480cf2a0c31e8a7a807f29cc31e8a6a806f0134001805503ba026400b801305ce00dc55a803f275e203431585db09a501560138037007a0134339801700260fcc110806702d22a9c5268a0504020152033c03d002e004c013822107e61fd482985e9156a291c5508fe922ea100c60b4037806e00f4033403782be013402e8253007a19cc00b801307e608843fa905302ca05a45538a4d04020bfc201846b006d059600b801307e6) (q (ReplayFast.packedGroup 6 0x19344a280230cca198c4a5400f8006002400e80210016292451980130046195c01380470c62028c5cb81a50c7215746e3800f068200949268010804f1bbc2f080a3172e069431c855d01e2003c0128011242634d40be810a804b028c0d481cd0f89008e0018e1115710086001801d14de002c55c8009149228cc53f80030bd20424129809f14ba13fc75f8e110cca000c55186a310b6187a00ec00300122924519801300162ae400cce110cae38c401c400b8012002a009c003278a2ae2005c00320650026004800b0026005607b8121246e0324078810a8027000c519800b14de002455186a31572003455585ad1e5629fc2f480bc801b048406481cf023a207c07a80f300f1002e004881f0016012400e400b8006002455c800314fe2a8c0738a5d01a631ea004c003000e2ae454c8009001629bc3218003001a04f408c8e8314fd00366f48006801700240ae80f708a248dc7fb801c801300240018007153229bc321846115724f9c0e8400980062a6455c80091402002c52e800d13ca29fc9f384ff1339003600181210262052c0a68a7f01a2258a005c00315460484098803300162aac69a80d1029a05540359127066e46dc0d0400b82f2001a004c1210012061c0018aa30d46064c0b682072951002609080350309001e00182d2800b139c30880ed0ed60642001c0070012083c00280030782009415e901f001608741c28459083a10f400682e507d60f9c35593e30b36168c44a88a51faa4cba006c00300620d8a005c007041e00140048025057a0a34009829b00160b945718447203e1aac850807d112233fc47285a3114a13d4423835500e206d41fe81d90a02094c7a686e90bc203ec29b80c51c41002e3d2820f004a0af480f800309360a34107805b042900260058009000e00140068f9906850036003800b0a02083a005c00700120e1410780050006203400b83628013000c0028009000e083c02181d91f321402004c009000e0014001812f01ee0064090813f01ce00ac025922501621a2c344849e8013038c00240078016001c0028013004a01bc0098025028205fc00180f10722035c09d800d067e0404004863d0746278a006c1e501fa1dac0ed80228017001c002800b0722001400980030282035c0f2813b07d213a45c6400b80060e4400980f7025e04ac22892372906002c00793c10b41001e0038015001a00dc9ba85e900424db49a48075156a2c1c28987af198619cc8a380a8804317d49278fe9184e0094004802104723b0c5544015800e00140068015004e4db47cc8074804f001c0068015000a004c001929d0cae00ac0268f990c7206947528026805703dc09f81af033206ec91b80e1005602ea01bc06714f900ae2a881a4801b001c0028003001a00ac00b809c806302640a186fa8057001c002800d0062000c00b901f000a4c0c223803700561dfc62e803b00aa29dc825803d00fe27e201ec2530186059c1ee403b8026276460689dc806f004c4f18055152d005e04c8143002d00c60018a3d148e3e5459c904b101a10f40cd80db11c1005601f8a6c8013291431e8a46800f00c400a85f5000e00140048aaf150637945269163164200f401d8036807b437444b8a0507d2079201dc003002627a400281b901f20bcc48e8471187e483ca3680c107d2197427a8a6102fe06740878a9d0dd217844e4853709b6056a004c003078204dc00480218f22458c3558ae32142111c01b4009a2c6004c00286b513c229ec80f8ebf0bd2309c8ba802110a6100c8af88cb0fea1c7c09489fd007a002408a81110c06483c28284d0806300c437c80150bea001c3d28003149a458c24d801313d2001435a8a9d08424abc0e287f30aee457c67c4031800a1d24001903500620b240a1403790a6252c6db87f30fea192c43c4023988e13da00ac007000a004c0018023002a29cc51d8a631b364b9c5358093203e211c4728ebf19ae331c46286e9005a08fc27a85e1107a01144f9853b11ce246c26d8bfb014a0a240708204802b014c00180050082008c00387a5002627a45028aaf150629345908015153a3e6453084ff19b6018200acb2121ba000c1e081c5002a457c01b803b09fe19ec66d8d08806f015c32e8c93006d015e64b89b880a7000c00280410046001c3d28013009a19cc7cc809100a6000c1e0901f1d8e015c67f86ab108e239457187890cae428412084470b46021c04b8895114a1cc4282829117f5015e52c8a7b007613fc43180cc80a727844ec929713a90136659804d00060f0480f805514ee0b3c54a8e89198e3afc32b86ab108e2314043807d107a1cc444d88e7132d013600989e113b245944ee404b80d203bc09d404181ae1bac0948e150ed603b40ab4023800e001402581db000629cc531849b05b6299c0118040809700140038003008704f424d82af05b6078c0c4845d245d001e00385f5004b000c07b80130c1e06ba003c461000a000c097802501c6001a012c005001b000c097800b8006003407b801303320484228923704a2003c1c74005800a083c01282bd00160b943c881050796000c1e083c706aa211c8508cff15c6168c0cd88950516001401282bd00160f2c10790a105ca1e4467f8ae3033601f444883c70b462294423835500e1002e002801305360414005828d004a0af41d18043043a0af41078459070a) (ReplayFast.packedGroup 4 0x62f086e90eba13940bb80010a6e3604404400f8006003c54c400d80060014005800d0b5a000c0078015153100360b8800a800b000c53f8009001a004c55586ab164a1ba400240138012002c0718042801b000c004800b01c62ae43ba8f2b09360032005c003157228cc0058a491c62001c0018a330016292400c801300121d241f8811f15721c5460e855501ca4d9c70881c10002195c057401980062ae4519800b1492320c0018ab9001629fc00487751e561d240ed87151ef228042aa8a5d02a213fc25d800d00ba390c4f2400d85b6078a005c003001600342d6800f1532000c53f8a6f0bd2002407f81cf223a2972006c00300321dd40058ab9001a000c8fb4019801600243a487150aaa048405b809b0291003e0019453000d002e071800980062ae4004800f1492002c0088aab14fe331c75f80190f22252a00cc003000e29bc00c8de9000e192c32689448033001c0018a490d3e2a8a008c003093610e2007c00300162a8c55c800f005e2aac05c80031e5616b455586a3010d003e0018a7f00162a8c55c800f09363cac00180a30052320452e400f80062ae40058a99000629fc4b182af02860142005c003001e28040058009149228cc0098aa31572004400c8a6e8023000c5248a33081e000c00386a315724d7453f94991d62))) (q (ReplayFast.packedGroup 3 0x504c54c400980060004005835300123e64090800f001a03dc09f804b15f606ba006c0030002001c0028ab9001a002c5558e1f0d5628cc4d8924e801f000c00083530012030c55c81cb015a026a005c00100060d4c004800100da05340d58f99025a06ec04d81550016037c02286cb037a1a243468540801b0004003800306a600247cc871f114601b4005c14d024206bc0dd809b02aa013c0a480a10aba0652004c003000a018c54c40058002000c558400180062ae453f800b000a0034524801115563cac3558b25000600240058005001a292400885ad15723cac007802d003600048b5814307c2054c078816b00d5) (q (ReplayFast.packedGroup 2 0x228c55c877f001230f4524400d8006003c54c800d002e002a007c0050006018a006c00500062ae400482ea80170004001835280130014001800b15560024a428a5c80170004001800506a6002400586f71572048409c8c5d0cae007c31c81a501d2041a005c001000a000c1a980d7025e2ae40aa8a7f011a) (ReplayFast.packedGroup 0 0x40018007001600344518005140233bc0f24005800e00040018005001a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464015 : (runProg 6 (evenMask 217) (s2464015,get4 s2464015 0) p2464015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h2 h44 h45 h51 h52 h58 h59 h61 h64 h91 h110 h122 h123 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464015 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3206 u122 122) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),(R Z4045 u124 124),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1494,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z302 71),Z3475,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,(R Z4130 u107 107),Z1000,Z1000⟩,Z1621,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u91 Z503 91),Z3752,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u71 Z1148 71),Z1757,Z2707⟩,⟨⟨(R u70 Z673 70),(R Z3973 u124 124),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u123 (R u91 Z1355 91) 123),(R u70 Z1941 70),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3311 u124 124) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z4077,Z872,Z872⟩,Z1517,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3550,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z4149,Z1041,Z1041⟩,Z1640,(R Z2487 u110 110)⟩,⟨⟨Z557,Z3901,Z557,Z557⟩,Z1186,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2754⟩,⟨⟨(R u71 Z717 71),Z3991,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1393,(R u71 Z1988 71),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3352,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u51 Z902 51),Z4094,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1537,Z2340⟩,⟨⟨Z421,Z3608,Z421,Z421⟩,(R u6 Z1073 6),Z1698,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z583,Z3936,Z583,Z583⟩,Z1214,Z1851,Z2775⟩,⟨⟨Z752,(R Z4009 u124 124),Z752,Z752⟩,Z1428,Z2022,Z2891⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3413,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z963,(R Z4112 u127 127),Z963,Z963⟩,Z1587,Z2392⟩,⟨⟨Z453,Z3663,Z453,Z453⟩,Z1110,Z1727,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z633,Z3955,Z633,Z633⟩,Z1286,(R Z1901 u69 69),Z2793⟩,⟨⟨Z786,Z4027,Z786,Z786⟩,(R (R Z1477 u89 89) u125 125),Z2054,Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z3210 u110 110) u122 122),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z847,Z4050,Z847,Z847⟩,Z1500,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 Z310 71),Z3495,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,(R Z4135 u45 45),Z1004,Z1004⟩,Z1626,Z2467⟩,⟨⟨Z527,Z3810,Z527,Z527⟩,(R u71 Z1155 71),Z1768,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u7 Z688 7),(R Z3977 u127 127),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u123 (R u91 Z1366 91) 123),(R Z1952 u110 110),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3317,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,(R Z4081 u45 45),Z878,Z878⟩,Z1522,Z2264⟩,⟨⟨(R u1 Z373 1),Z3559,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z4158,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),(R u57 Z2497 57)⟩,⟨⟨Z564,Z3908,Z564,Z564⟩,Z1191,Z1833,Z2758⟩,⟨⟨(R u71 Z726 71),(R Z3995 u107 107),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1400 u27 27),(R u71 Z1997 71),Z2863⟩⟩,⟨⟨⟨Z190,Z3373,Z190,Z190⟩,⟨Z925,(R Z4099 u124 124),Z925,Z925⟩,Z1549,Z2345⟩,⟨⟨Z428,Z3613,Z428,Z428⟩,(R Z1079 u150 150),Z1705,Z2579⟩,⟨⟨Z607,Z3941,Z607,Z607⟩,(R u57 Z1226 57),(R (R Z1878 u5 5) u45 45),Z2780⟩,⟨⟨Z761,(R Z4013 u127 127),Z761,Z761⟩,Z1439,Z2033,Z2897⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3424,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4116,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1595,(R Z2406 u45 45)⟩,⟨⟨Z460,Z3689,Z460,Z460⟩,(R u7 Z1120 7),Z1736,Z2685⟩,⟨⟨(R u6 Z642 6),(R Z3959 u107 107),(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1912 6),Z2800⟩,⟨⟨Z792,(R Z4031 u127 127),Z792,Z792⟩,Z1481,(R u57 Z2067 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,(R Z4054 u45 45),Z856,Z856⟩,Z1508,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3505,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),(R (R Z4139 u45 45) u127 127),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1632,Z2471⟩,⟨⟨Z532,Z3817,Z532,Z532⟩,Z1168,(R (R Z1798 u107 107) u115 115),Z2736⟩,⟨⟨(R u7 Z697 7),Z3981,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1375,(R u7 Z1967 7),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3321,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z4086,Z886,Z886⟩,Z1528,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R u1 Z382 1),Z3583,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1056 u69 69),(R Z4162 u124 124),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1661 u161 161),(R u57 Z2505 57)⟩,⟨⟨Z569,Z3918,Z569,Z569⟩,Z1198,Z1839,Z2762⟩,⟨⟨(R u71 Z732 71),Z3999,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u91 Z1406 91),(R u71 Z2003 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3380,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z947 u115 115),(R Z4103 u107 107),(R Z947 u115 115),(R Z947 u115 115)⟩,(R u91 Z1561 91),(R Z2352 u45 45)⟩,⟨⟨Z437,Z3637,Z437,Z437⟩,(R u70 Z1093 70),(R Z1716 u2 2),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z613,Z3945,Z613,Z613⟩,Z1269,Z1883,Z2784⟩,⟨⟨Z769,Z4018,Z769,Z769⟩,(R (R Z1452 u61 61) u157 157),Z2038,Z2901⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3443,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z4121,Z981,Z981⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z469,Z3696,Z469,Z469⟩,(R u7 Z1127 7),Z1744,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u6 Z650 6),Z3963,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1312,(R u6 Z1920 6),Z2804⟩,⟨⟨(R u1 Z802 1),Z4036,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1485,(R u57 Z2080 57),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3304,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z866 u2 2),Z4059,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1512,Z2188⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3522,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,(R Z4144 u124 124),Z1034,Z1034⟩,Z1636,(R Z2483 u110 110)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3866,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1176,Z1806,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3987,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1389,(R u7 Z1974 7),Z2835⟩⟩,⟨⟨⟨Z141,Z3325,Z141,Z141⟩,⟨Z895,Z4090,Z895,Z895⟩,Z1532,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3601,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),(R (R Z4166 u124 124) u127 127),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1687 u105 105) u113 113),Z2548⟩,⟨⟨Z577,Z3926,Z577,Z577⟩,Z1207,Z1847,Z2767⟩,⟨⟨Z745,Z4005,Z745,Z745⟩,Z1413,Z2013,Z2887⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3386,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,Z4108,Z954,Z954⟩,(R u91 Z1566 91),Z2387⟩,⟨⟨(R Z446 u2 2),Z3644,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u70 Z1100 70),Z1721,(R Z2593 u122 122)⟩,⟨⟨Z622,Z3951,Z622,Z622⟩,Z1275,Z1890,Z2788⟩,⟨⟨Z777,(R Z4022 u107 107),Z777,Z777⟩,Z1457,Z2045,Z2905⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3470,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,(R Z4125 u107 107),Z992,Z992⟩,Z1615,Z2444⟩,⟨⟨Z481,Z3745,Z481,Z481⟩,(R u71 Z1139 71),(R u51 Z1749 51),Z2700⟩,⟨⟨(R u70 Z661 70),Z3969,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1925 6),Z2808⟩,⟨⟨(R u1 Z809 1),Z4040,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1490,Z2124,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z4046,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),Z3488,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,(R (R Z4131 u107 107) u127 127),Z1001,Z1001⟩,Z1622,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u91 Z506 91),Z3754,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u71 Z1150 71),(R u51 Z1758 51),Z2712⟩,⟨⟨(R u70 Z676 70),(R Z3974 u124 124),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u123 (R u91 Z1357 91) 123),(R u70 Z1944 70),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3312 u124 124) u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z873,Z4078,Z873,Z873⟩,Z1518,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3553,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,(R Z4150 u124 124),Z1043,Z1043⟩,(R u1 Z1644 1),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z558,Z3902,Z558,Z558⟩,Z1187,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2755⟩,⟨⟨(R u71 Z720 71),Z3992,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1394,(R u71 Z1991 71),(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨Z187,Z3353,Z187,Z187⟩,⟨(R u51 Z905 51),Z4095,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1538,Z2341⟩,⟨⟨Z424,Z3609,Z424,Z424⟩,(R u6 Z1074 6),Z1699,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z602 u5 5) u45 45),(R Z3938 u127 127),(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1215,Z1852,Z2776⟩,⟨⟨Z755,(R Z4010 u124 124),Z755,Z755⟩,Z1429,Z2023,Z2892⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3415,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z972 u148 148),(R Z4113 u107 107),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1589,Z2399⟩,⟨⟨Z454,Z3665,Z454,Z454⟩,(R u7 Z1113 7),Z1730,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z635 6),Z3956,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1291 u58 58) u154 154),(R Z1902 u69 69),Z2794⟩,⟨⟨Z787,Z4028,Z787,Z787⟩,(R Z1478 u125 125),Z2059,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z4051,Z849,Z849⟩,Z1502,(R (R Z2165 u105 105) u110 110)⟩,⟨⟨(R u71 Z311 71),Z3498,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,(R Z4136 u45 45),Z1013,Z1013⟩,Z1627,Z2468⟩,⟨⟨Z528,Z3811,Z528,Z528⟩,(R u71 Z1156 71),Z1773,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 Z691 7),(R Z3978 u127 127),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u123 (R u91 Z1367 91) 123),Z1958,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3318,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,Z4082,Z880,Z880⟩,Z1523,Z2267⟩,⟨⟨(R u1 Z376 1),Z3560,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),(R Z4159 u124 124),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z565,Z3912,Z565,Z565⟩,Z1193,Z1834,Z2759⟩,⟨⟨(R u71 Z727 71),(R Z3996 u107 107),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1402 91),(R u71 Z1999 71),Z2869⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z926 91),Z4100,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1550,Z2346⟩,⟨⟨Z431,Z3632,Z431,Z431⟩,(R u70 Z1086 70),Z1707,Z2580⟩,⟨⟨Z609,Z3942,Z609,Z609⟩,(R u57 Z1234 57),Z1879,Z2781⟩,⟨⟨Z763,(R Z4014 u127 127),Z763,Z763⟩,Z1442,Z2034,Z2898⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3425,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4118,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1598,Z2410⟩,⟨⟨Z463,Z3690,Z463,Z463⟩,(R u7 Z1122 7),Z1741,Z2686⟩,⟨⟨(R u6 Z644 6),(R Z3960 u107 107),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1914 6),Z2801⟩,⟨⟨(R u1 Z795 1),Z4032,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1482,(R u57 Z2072 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z4055,Z858,Z858⟩,Z1509,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨Z315,Z3517,Z315,Z315⟩,⟨(R Z1027 u5 5),Z4140,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1633,Z2479⟩,⟨⟨Z535,Z3820,Z535,Z535⟩,Z1170,Z1799,Z2742⟩,⟨⟨(R u7 Z700 7),Z3982,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1386,(R u7 Z1968 7),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3322,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,(R Z4087 u124 124),Z889,Z889⟩,Z1529,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨(R u1 Z383 1),Z3585,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z4163,Z1057,Z1057⟩,(R u65 Z1670 65),(R u57 Z2506 57)⟩,⟨⟨Z574,(R Z3920 u107 107),Z574,Z574⟩,Z1200,Z1841,Z2764⟩,⟨⟨Z735,Z4000,Z735,Z735⟩,(R u91 Z1407 91),(R u71 Z2004 71),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3382,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,(R Z4104 u45 45),Z951,Z951⟩,Z1562,(R Z2353 u45 45)⟩,⟨⟨Z440,Z3639,Z440,Z440⟩,(R u70 Z1095 70),(R Z1717 u2 2),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z616,Z3946,Z616,Z616⟩,Z1271,Z1884,Z2785⟩,⟨⟨Z771,Z4019,Z771,Z771⟩,(R (R Z1453 u61 61) u157 157),Z2039,Z2902⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3445,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z984,(R Z4122 u127 127),Z984,Z984⟩,(R (R Z1611 u64 64) u160 160),Z2435⟩,⟨⟨Z472,Z3703,Z472,Z472⟩,(R u7 Z1129 7),Z1745,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R u6 Z651 6),Z3964,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1316 u89 89),(R u6 Z1921 6),Z2805⟩,⟨⟨(R u1 Z804 1),Z4037,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,(R Z2086 u45 45),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3305,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z868 u2 2),(R Z4060 u124 124),(R Z868 u2 2),(R Z868 u2 2)⟩,Z1513,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3524,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z4145,Z1035,Z1035⟩,Z1637,(R Z2484 u110 110)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3868,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1178,Z1812,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3988,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1390,(R u7 Z1976 7),Z2836⟩⟩,⟨⟨⟨Z161,Z3327,Z161,Z161⟩,⟨Z896,Z4091,Z896,Z896⟩,Z1533,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3602,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),(R Z4167 u127 127),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2551⟩,⟨⟨Z578,Z3930,Z578,Z578⟩,Z1210,Z1848,Z2768⟩,⟨⟨Z746,Z4006,Z746,Z746⟩,Z1415,Z2016,Z2888⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3388,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z4109,Z957,Z957⟩,(R u91 Z1571 91),Z2388⟩,⟨⟨Z448,Z3645,Z448,Z448⟩,(R u70 Z1102 70),Z1722,(R u51 Z2606 51)⟩,⟨⟨Z625,Z3952,Z625,Z625⟩,Z1277,Z1892,Z2790⟩,⟨⟨Z778,(R Z4023 u45 45),Z778,Z778⟩,Z1462,Z2048,Z2906⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3471,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z995,(R Z4127 u107 107),Z995,Z995⟩,Z1616,Z2450⟩,⟨⟨Z487,Z3746,Z487,Z487⟩,(R u71 Z1142 71),Z1751,Z2701⟩,⟨⟨(R u70 Z664 70),Z3970,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1320 u89 89) u122 122),(R Z1926 u166 166),Z2809⟩,⟨⟨(R u1 Z811 1),Z4041,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1491,Z2126,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3208 u110 110) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z4047 u127 127),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1497,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z3489,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,(R Z4132 u45 45),Z1002,Z1002⟩,Z1623,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u91 Z512 91),Z3756,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u71 Z1152 71),(R u51 Z1760 51),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z682 u110 110),Z3975,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u123 (R u91 Z1358 91) 123),(R u70 Z1947 70),Z2814⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3313 u124 124) u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z4079,Z875,Z875⟩,Z1519,Z2260⟩,⟨⟨Z368,Z3555,Z368,Z368⟩,⟨Z1045,Z4151,Z1045,Z1045⟩,(R u1 Z1647 1),(R u57 Z2493 57)⟩,⟨⟨Z560,Z3904,Z560,Z560⟩,Z1189,Z1827,Z2756⟩,⟨⟨(R u71 Z721 71),Z3993,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1395,(R u71 Z1993 71),Z2859⟩⟩,⟨⟨⟨Z188,Z3359,Z188,Z188⟩,⟨(R u51 Z911 51),Z4097,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1543,Z2342⟩,⟨⟨Z425,Z3610,Z425,Z425⟩,(R u6 Z1076 6),Z1701,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3939,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u57 Z1223 57),(R (R Z1874 u5 5) u45 45),Z2777⟩,⟨⟨Z758,Z4011,Z758,Z758⟩,Z1430,Z2025,Z2895⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3417,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z973 u52 52) u148 148),(R Z4114 u45 45),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1590,Z2401⟩,⟨⟨Z457,Z3668,Z457,Z457⟩,(R u7 Z1116 7),Z1731,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z3957,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1292 u58 58) u154 154),Z1905,Z2796⟩,⟨⟨Z789,(R Z4029 u124 124),Z789,Z789⟩,(R (R Z1479 u89 89) u125 125),Z2060,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z852,Z4052,Z852,Z852⟩,Z1505,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3500,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,(R (R Z4137 u45 45) u124 124),Z1019,Z1019⟩,Z1628,Z2469⟩,⟨⟨Z529,Z3813,Z529,Z529⟩,Z1158,(R (R Z1796 u107 107) u115 115),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z694 7),Z3979,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u123 (R u91 Z1368 91) 123),(R u7 Z1962 7),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3319,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z4083,Z882,Z882⟩,Z1525,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u1 Z377 1),Z3581,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z4160,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1655 1),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z566,Z3914,Z566,Z566⟩,Z1194,Z1836,Z2760⟩,⟨⟨(R u71 Z729 71),(R Z3997 u45 45),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1403 91),(R u71 Z2000 71),Z2875⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3376,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z929 91),(R Z4101 u127 127),(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1555 u27 27),Z2348⟩,⟨⟨Z433,Z3633,Z433,Z433⟩,(R u70 Z1089 70),Z1710,Z2583⟩,⟨⟨Z610,Z3943,Z610,Z610⟩,(R u57 Z1235 57),Z1880,Z2782⟩,⟨⟨Z766,Z4015,Z766,Z766⟩,(R (R Z1450 u61 61) u157 157),Z2035,Z2899⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3427,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z4119,Z978,Z978⟩,Z1601,Z2412⟩,⟨⟨Z466,Z3691,Z466,Z466⟩,(R u7 Z1124 7),Z1742,Z2689⟩,⟨⟨(R u6 Z647 6),(R Z3961 u45 45),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1306,(R u6 Z1915 6),Z2802⟩,⟨⟨(R u1 Z798 1),Z4034,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1483,(R u57 Z2074 57),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z4056,Z860,Z860⟩,Z1510,Z2181⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3519,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1028 u5 5),Z4142,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1634,Z2480⟩,⟨⟨Z538,Z3823,Z538,Z538⟩,Z1172,Z1800,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3983,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1387,(R u7 Z1971 7),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3323,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,Z4088,Z892,Z892⟩,Z1530,Z2317⟩,⟨⟨(R u1 Z386 1),Z3586,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),(R Z4164 u127 127),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),Z2541⟩,⟨⟨Z575,(R Z3922 u45 45),Z575,Z575⟩,Z1202,Z1842,Z2765⟩,⟨⟨Z739,Z4001,Z739,Z739⟩,(R u91 Z1409 91),Z2005,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3384,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z4105,Z952,Z952⟩,Z1563,(R Z2354 u45 45)⟩,⟨⟨(R Z442 u2 2),Z3641,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u70 Z1097 70),(R Z1718 u2 2),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z618,Z3947,Z618,Z618⟩,Z1272,Z1886,Z2786⟩,⟨⟨Z772,Z4020,Z772,Z772⟩,(R (R Z1454 u61 61) u157 157),Z2042,Z2903⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3446,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z986,(R (R Z4123 u45 45) u107 107),Z986,Z986⟩,(R (R Z1612 u64 64) u160 160),Z2437⟩,⟨⟨Z474,Z3742,Z474,Z474⟩,(R u7 Z1130 7),Z1746,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u6 Z653 6),Z3965,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1923 6),Z2806⟩,⟨⟨(R u1 Z806 1),(R Z4038 u107 107),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,Z2117,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3306,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z870 u2 2),Z4061,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1514,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3545,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,(R Z4146 u127 127),Z1037,Z1037⟩,Z1638,(R Z2485 u110 110)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3897,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1181,(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z709 u143 143),Z3989,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1391,(R u7 Z1977 7),(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3328,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z897,(R Z4092 u107 107),Z897,Z897⟩,Z1534,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3603,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1069 6),Z1695,Z2560⟩,⟨⟨Z579,Z3932,Z579,Z579⟩,Z1212,Z1849,Z2770⟩,⟨⟨Z749,Z4007,Z749,Z749⟩,Z1418,Z2017,Z2889⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z959,(R Z4110 u124 124),Z959,Z959⟩,(R u91 Z1572 91),Z2389⟩,⟨⟨Z450,Z3651,Z450,Z450⟩,(R u70 Z1103 70),Z1724,(R u51 Z2613 51)⟩,⟨⟨(R Z627 u69 69),Z3953,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1280,Z1895,Z2791⟩,⟨⟨Z781,Z4024,Z781,Z781⟩,Z1468,Z2049,Z2907⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3472,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,(R Z4128 u107 107),Z998,Z998⟩,Z1617,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z495 u27 27),Z3749,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u71 Z1144 71),(R u51 Z1752 51),Z2703⟩,⟨⟨(R u70 Z667 70),Z3971,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1321 u122 122),(R u70 Z1935 70),Z2810⟩,⟨⟨(R Z814 u145 145),Z4043,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1492,Z2135,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z4049,Z845,Z845⟩,Z1499,Z2158⟩,⟨⟨(R u71 Z309 71),Z3491,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,(R Z4133 u45 45),Z1003,Z1003⟩,Z1625,Z2466⟩,⟨⟨(R Z522 u107 107),Z3757,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u71 Z1153 71),(R u51 Z1763 51),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z686,Z3976,Z686,Z686⟩,(R u91 Z1365 91),(R u70 Z1950 70),Z2815⟩⟩,⟨⟨⟨Z88,(R (R Z3315 u124 124) u127 127),Z88,Z88⟩,⟨Z876,(R Z4080 u107 107),Z876,Z876⟩,Z1520,Z2262⟩,⟨⟨(R u1 Z370 1),Z3557,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,(R Z4152 u127 127),Z1048,Z1048⟩,(R u1 Z1649 1),(R u57 Z2496 57)⟩,⟨⟨Z562,Z3906,Z562,Z562⟩,Z1190,Z1828,Z2757⟩,⟨⟨(R u71 Z723 71),Z3994,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1396 u27 27),(R u71 Z1994 71),Z2862⟩⟩,⟨⟨⟨Z189,Z3372,Z189,Z189⟩,⟨(R Z919 u27 27),Z4098,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1544,Z2343⟩,⟨⟨Z427,Z3611,Z427,Z427⟩,(R u6 Z1077 6),Z1704,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z605 u5 5) u45 45),Z3940,(R (R Z605 u5 5) u45 45),(R (R Z605 u5 5) u45 45)⟩,(R u57 Z1225 57),(R (R Z1876 u5 5) u45 45),Z2778⟩,⟨⟨Z760,Z4012,Z760,Z760⟩,Z1433,Z2028,Z2896⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3422,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4115,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1593,(R Z2404 u45 45)⟩,⟨⟨Z459,Z3670,Z459,Z459⟩,(R u7 Z1118 7),Z1733,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z3958,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1909 6),Z2797⟩,⟨⟨Z790,Z4030,Z790,Z790⟩,(R (R Z1480 u89 89) u125 125),Z2061,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,(R Z4053 u107 107),Z854,Z854⟩,Z1506,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3501,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,(R Z4138 u45 45),Z1022,Z1022⟩,Z1629,Z2470⟩,⟨⟨Z530,Z3816,Z530,Z530⟩,Z1163,(R (R Z1797 u107 107) u115 115),Z2729⟩,⟨⟨(R u7 Z695 7),Z3980,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 (R Z1369 u89 89) 91),(R u7 Z1965 7),Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3320,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z4085,Z884,Z884⟩,Z1526,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R u1 Z379 1),Z3582,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),(R Z4161 u127 127),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1656 1),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z568,Z3916,Z568,Z568⟩,Z1196,Z1837,Z2761⟩,⟨⟨(R u71 Z730 71),(R Z3998 u45 45),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1404 91),(R u71 Z2002 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3378,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z935 91),Z4102,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1560 u27 27),(R Z2351 u45 45)⟩,⟨⟨Z434,Z3635,Z434,Z434⟩,(R u70 Z1091 70),(R Z1715 u2 2),Z2586⟩,⟨⟨Z612,Z3944,Z612,Z612⟩,(R Z1237 u27 27),Z1881,Z2783⟩,⟨⟨Z768,Z4016,Z768,Z768⟩,(R (R Z1451 u61 61) u157 157),Z2036,Z2900⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3441,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,(R Z4120 u124 124),Z980,Z980⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z468,Z3694,Z468,Z468⟩,(R u7 Z1126 7),Z1743,Z2692⟩,⟨⟨(R u6 Z648 6),(R Z3962 u45 45),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1307,(R u6 Z1918 6),Z2803⟩,⟨⟨(R u1 Z800 1),Z4035,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1484,(R u57 Z2078 57),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z4058,Z863,Z863⟩,Z1511,Z2185⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3521,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z4143,Z1032,Z1032⟩,Z1635,(R Z2482 u110 110)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3854,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1174,Z1803,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3984,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1388,(R u7 Z1973 7),Z2830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3324,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,(R Z4089 u127 127),Z894,Z894⟩,Z1531,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R Z391 u137 137),Z3598,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1063 6),(R Z4165 u124 124),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1679 65),Z2547⟩,⟨⟨Z576,Z3924,Z576,Z576⟩,Z1204,Z1846,Z2766⟩,⟨⟨Z743,Z4002,Z743,Z743⟩,Z1412,Z2011,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3385,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨Z953,Z4106,Z953,Z953⟩,(R u91 Z1565 91),Z2382⟩,⟨⟨(R Z443 u2 2),Z3642,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u70 Z1099 70),Z1720,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z619,Z3948,Z619,Z619⟩,Z1274,Z1889,Z2787⟩,⟨⟨Z775,Z4021,Z775,Z775⟩,Z1456,Z2043,Z2904⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3469,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,(R Z4124 u107 107),Z990,Z990⟩,(R (R Z1613 u64 64) u160 160),Z2439⟩,⟨⟨Z478,Z3743,Z478,Z478⟩,(R Z1132 u151 151),Z1748,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R Z656 u142 142),Z3966,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1924 6),(R u51 Z2807 51)⟩,⟨⟨(R u1 Z808 1),(R Z4039 u45 45),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1488,Z2122,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3310,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z871 u2 2),(R Z4062 u127 127),(R Z871 u2 2),(R Z871 u2 2)⟩,Z1516,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3546,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z4148,Z1039,Z1039⟩,Z1639,Z2486⟩,⟨⟨Z554,Z3898,Z554,Z554⟩,Z1184,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2753⟩,⟨⟨(R u71 Z714 71),Z3990,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1392,(R u7 Z1978 7),(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3351,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z898,(R Z4093 u45 45),Z898,Z898⟩,Z1536,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3606,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u6 Z1071 6),Z1696,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z580,(R Z3934 u124 124),Z580,Z580⟩,Z1213,Z1850,Z2771⟩,⟨⟨Z751,Z4008,Z751,Z751⟩,(R Z1427 u124 124),Z2019,Z2890⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3412,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z962,Z4111,Z962,Z962⟩,(R Z1584 u127 127),Z2390⟩,⟨⟨Z451,Z3661,Z451,Z451⟩,Z1105,Z1725,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z628 u69 69),Z3954,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1281,(R Z1900 u69 69),Z2792⟩,⟨⟨Z784,Z4025,Z784,Z784⟩,(R (R Z1476 u89 89) u125 125),Z2051,Z2908⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3473,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,(R (R Z4129 u107 107) u124 124),Z999,Z999⟩,Z1620,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z500 u27 27),Z3750,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u71 Z1146 71),(R u51 Z1754 51),Z2704⟩,⟨⟨(R u70 Z670 70),Z3972,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1353 91),(R u70 Z1938 70),(R u51 Z2811 51)⟩,⟨⟨(R u65 Z821 65),Z4044,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1493,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464015 ok2464015)
