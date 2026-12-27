import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2467448 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9445818464107210014928) (lf 155655) (lf 155655)) (node (lf 10773132750418740527108) (lf 1187845) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 55531042021443) (lf 105181121531399715726917660)) (node (node (lf 1433759) (lf 141304358969585) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 10201735192) (lf 7315365933) (lf 7315365933)) (lf 13758980291) (lf 1843297)) (node (node (lf 118207768879251) (lf 3227943) (lf 118207768879251) (lf 118207768879251)) (node (lf 12617949332) (lf 117660227125306) (lf 12617949332) (lf 12617949332)) (lf 132506252353741) (lf 61029942616135)) (node (node (lf 12684861595) (lf 3211615) (lf 12684861595) (lf 12684861595)) (lf 139100906021045) (lf 999917328870719638) (lf 68727060930605))) (node (node (node (lf 873787397950718084) (lf 25233924200) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 14630821978) (lf 56628540203047) (lf 56628540203047)) (lf 56630687883331) (lf 139103053717661)) (node (node (lf 5570207763) (lf 3227907) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 15302008932) (lf 4228243499) (lf 4228243499)) (lf 7315497029) (lf 141302345474265)) (node (node (lf 88520954929301) (lf 3178809) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465886920854) (lf 138552693194836) (lf 104465886920854) (lf 104465886920854)) (lf 14295916691) (lf 8781695141208057757862)) (node (node (lf 6375596059) (lf 3424615) (lf 6375596059) (lf 6375596059)) (lf 8523341871) (lf 136903762026649) (lf 132507057823917))) (node (node (node (lf 1253513) (lf 1711436586065690716) (lf 1253513) (lf 1253513)) (node (lf 11879637129) (lf 1187847) (lf 11879637129) (lf 11879637129)) (lf 14564253893) (lf 69825498701855)) (node (node (lf 46731190509587) (lf 3326221) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781505959783715651750) (lf 119856968712216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6376005711) (lf 15504023779)) (node (node (lf 32437673615379) (lf 3162439) (lf 32437673615379) (lf 32437673615379)) (node (lf 94902964506261946789871642) (lf 139652607492186) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1531274456545656852) (lf 16712016103)) (node (node (lf 1318945) (lf 3424627) (lf 1318945) (lf 1318945)) (lf 1144019321196232862) (lf 122610379350219) (lf 17114734831))) (node (node (node (lf 1679533) (lf 1720444884832075838) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 14630838362) (lf 102815948431523) (lf 102815948431523)) (lf 14564335753) (lf 123710025162911)) (node (node (lf 117110136348821) (lf 3227927) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 131953475846196) (lf 3691405347) (lf 3691405347)) (lf 16040714439) (lf 13134550210374361710628)) (node (node (lf 837756402579759250) (lf 3424597) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094124085) (lf 136355548954736) (lf 4094124085) (lf 4094124085)) (lf 52232641470535) (lf 15906660523)) (node (node (lf 6644080675) (lf 3375485) (lf 6644080675) (lf 6644080675)) (lf 5570617411) (lf 53332555817037) (lf 1974385)))) (node (node (node (node (lf 548883) (lf 9445818464106941382832) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 10201636888) (lf 15369281699) (lf 15369281699)) (lf 13758931139) (lf 123709890977949)) (node (node (lf 1187857) (lf 141304224751841) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 12215001142) (lf 15906218155) (lf 15906218155)) (lf 14698537163) (lf 53332555735073)) (node (node (lf 100615985488019) (lf 3244331) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 126456320278586) (lf 1499191) (lf 1499191)) (lf 5839167571) (lf 13208364209916567371814)) (node (node (lf 14832378013) (lf 3408225) (lf 14832378013) (lf 14832378013)) (lf 139100905971869) (lf 119311441764505) (lf 13429788191944442740780))) (node (node (node (lf 565253) (lf 17181909208) (lf 565253) (lf 565253)) (node (lf 15503515811) (lf 15301910628) (lf 15503515811) (lf 15503515811)) (lf 13893165251) (lf 9298167940976811278492)) (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 16107315312) (lf 7449600047) (lf 7449600047)) (lf 14832738507) (lf 9445746397716005191888)) (node (node (lf 88520954912905) (lf 3522875) (lf 88520954912905) (lf 88520954912905)) (node (lf 450585) (lf 125358687682646) (lf 450585) (lf 450585)) (lf 14698569923) (lf 1908841)) (node (node (lf 86441664369572614550798358) (lf 3342701) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705567) (lf 16711884953) (lf 139104127590573))) (node (node (node (lf 368645) (lf 1711436585126035516) (lf 368645) (lf 368645)) (node (lf 96768164659336) (lf 10201653272) (lf 96768164659336) (lf 96768164659336)) (lf 15638077639) (lf 69825364451407)) (node (node (lf 46732801187861) (lf 3260687) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703085) (lf 131951596797976) (lf 7583703085) (lf 7583703085)) (lf 7449731147) (lf 1892579)) (node (node (lf 10404368998033204142098) (lf 3162443) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 94905178115550791936065562) (lf 136354475212896) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 117112149942421) (lf 16175145189)) (node (node (lf 6509830169) (lf 3252619) (lf 6509830169) (lf 6509830169)) (lf 4228358177) (lf 121510733373595) (lf 132507192058063))) (node (node (node (lf 647185) (lf 14093884496544365527102) (lf 647185) (lf 647185)) (node (lf 11745452195) (lf 15301927012) (lf 11745452195) (lf 11745452195)) (lf 1044949476048404616) (lf 140202699612375)) (node (node (lf 7822230220957683957892) (lf 3195163) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 92484965266054652776169490) (lf 102266795671606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 62127843434573) (lf 128108474425509)) (node (node (lf 1286173) (lf 3408215) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 139654620758136) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755446259734) (lf 16040681643)) (node (node (lf 6644129827) (lf 3473789) (lf 6644129827) (lf 6644129827)) (lf 13356277955) (lf 68725718605909) (lf 62129856716849)))) (node (node (node (node (lf 1335429) (lf 1007667) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 12214902838) (lf 12148121765) (lf 12148121765)) (lf 125907840311491) (lf 139103053766861)) (node (node (lf 1187977) (lf 1157564759124410592) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 14228267092) (lf 12684992677) (lf 12684992677)) (lf 5436448843) (lf 1585320401457250336)) (node (node (lf 6715326495144419672198) (lf 3211569) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307680279) (lf 139650460008506) (lf 34638307680279) (lf 34638307680279)) (lf 6107619411) (lf 13208364209366475784230)) (node (node (lf 8117414157133615939732) (lf 3514795) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135011022429847708) (lf 16711885015) (lf 16175177901))) (node (node (node (lf 1613957) (lf 8389615707) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 16107217008) (lf 100617059360931) (lf 100617059360931)) (lf 15503843527) (lf 53332690034775)) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 16912621692) (lf 12819243183) (lf 12819243183)) (lf 15906513101) (lf 9445746397715736690848)) (node (node (lf 972865490711134356) (lf 3522881) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 991285) (lf 138552827412566) (lf 991285) (lf 991285)) (lf 51132995625029) (lf 66528037642341)) (node (node (lf 14966595743) (lf 3342703) (lf 14966595743) (lf 14966595743)) (lf 140200551866551) (lf 52232909905947) (lf 62129856897103))) (node (node (node (lf 9887797121271134814212) (lf 139104127525053) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127555161342088) (lf 12214919222) (lf 127555161342088) (lf 127555161342088)) (lf 15637995657) (lf 105784551419033653416149022)) (node (node (lf 99516071190675) (lf 3522835) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686383) (lf 100067638165556) (lf 16174686383) (lf 16174686383)) (lf 14027448523) (lf 1859747)) (node (node (lf 120407194837147) (lf 3342667) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399583387) (lf 131956697071716) (lf 103916399583387) (lf 103916399583387)) (lf 121510330671253) (lf 1908965)) (node (node (lf 725166411895472272) (lf 3449251) (lf 725166411895472272) (lf 725166411895472272)) (lf 499745) (lf 120410684874907) (lf 17114718439))) (node (node (node (lf 647215) (lf 140203773386943) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 16107233392) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 140202699579599)) (node (node (lf 47832447000599) (lf 3522847) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187605) (lf 123157516910646) (lf 3557187605) (lf 3557187605)) (lf 12396716465226540220432) (lf 130307497435301)) (node (node (lf 6241361947) (lf 3539287) (lf 6241361947) (lf 6241361947)) (lf 4094074909) (lf 122610110881991) (lf 130857723052202)) (node (node (lf 11476983971) (lf 3383707) (lf 11476983971) (lf 11476983971)) (lf 13624729795) (lf 53332555767885) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597575) (lf 1666398938913718322) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 14228168788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15369674949) (lf 123709890928797)) (node (node (lf 1204243) (lf 3162371) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 14630920282) (lf 1433647) (lf 1433647)) (lf 5436448837) (lf 141302345490649)) (node (node (lf 7896026205551422750854) (lf 3391797) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12752183462) (lf 125358553464916) (lf 12752183462) (lf 12752183462)) (lf 6107586579) (lf 128108608413863)) (node (node (lf 4228128799) (lf 3457381) (lf 4228128799) (lf 4228128799)) (lf 4228341807) (lf 136904298930389) (lf 16980484301))) (node (node (node (lf 1122439) (lf 8255135803) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 16912523388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127008023044291) (lf 53332690001999)) (node (node (lf 945840594210685075) (lf 3195149) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16040452267) (lf 100065759117336) (lf 16040452267) (lf 16040452267)) (lf 8707854109071898132676) (lf 6778806339)) (node (node (lf 1269787) (lf 3178821) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (lf 1531274456545771588) (lf 15638257893)) (node (node (lf 12819095703) (lf 3457393) (lf 12819095703) (lf 12819095703)) (lf 140200551833759) (lf 104576584825608357357895706) (lf 69826438291535))) (node (node (node (lf 1286277) (lf 139104060407996) (lf 1286277) (lf 1286277)) (node (lf 1342097980676988962) (lf 14228185172) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 15638143173) (lf 140202833862875)) (node (node (lf 117110136283283) (lf 3277077) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 119858847760436) (lf 3959857203) (lf 3959857203)) (lf 13893198023) (lf 59930430971973)) (node (node (lf 102815008776339) (lf 3260753) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844155546) (lf 131956831289446) (lf 855787295844155546) (lf 855787295844155546)) (lf 972894631594852500) (lf 2040041)) (node (node (lf 1335331) (lf 3187075) (lf 1335331) (lf 1335331)) (lf 5033730115) (lf 990912328639266970) (lf 17114718383))) (node (node (node (lf 1695889) (lf 140203706269886) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 16912539772) (lf 3288703013) (lf 3288703013)) (lf 113813212455107) (lf 9371954918371161194654)) (node (node (lf 84022336846697872777953286) (lf 3178789) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557072917) (lf 136351656640566) (lf 3557072917) (lf 3557072917)) (lf 16174948559) (lf 1062975421309026468)) (node (node (lf 6241624093) (lf 3490139) (lf 6241624093) (lf 6241624093)) (lf 68723570810925) (lf 8191327264458147414166) (lf 68727060930661)) (node (node (lf 1351717) (lf 3506559) (lf 1351717) (lf 1351717)) (lf 8338874188302428700867) (lf 68725987057693) (lf 141303419363505))))) (node (node (node (node (node (lf 286727) (lf 9445818464107210014896) (lf 286727) (lf 286727)) (node (lf 10773348923200854310916) (lf 1089553) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 55531042086981) (lf 123709890978005)) (node (node (lf 1695903) (lf 141304358969569) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 12080021521) (lf 11879686315) (lf 11879686315)) (lf 14698520779) (lf 53332690051153)) (node (node (lf 100615985504407) (lf 3309863) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148048020) (lf 119859250413626) (lf 12148048020) (lf 12148048020)) (lf 16175079633) (lf 57731273252903)) (node (node (lf 14832345243) (lf 3318163) (lf 14832345243) (lf 14832345243)) (lf 139100906021037) (lf 123709622509781) (lf 68726792429645))) (node (node (node (lf 1089541) (lf 141303956185305) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 15033171973) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 56630687948871) (lf 9298167940976811344076)) (node (node (lf 1812127763) (lf 3260675) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 15435874321) (lf 7449468971) (lf 7449468971)) (lf 7315628109) (lf 141302345474257)) (node (node (lf 84122774184073) (lf 3359035) (lf 84122774184073) (lf 84122774184073)) (node (lf 450613) (lf 139652204838996) (lf 450613) (lf 450613)) (lf 14698602707) (lf 1044962122311188646)) (node (node (lf 4228112407) (lf 3457383) (lf 4228112407) (lf 4228112407)) (lf 8523341855) (lf 16711950553) (lf 139104396091597))) (node (node (node (lf 237585) (lf 1711436586065690684) (lf 237585) (lf 237585)) (node (lf 15637733513) (lf 1105937) (lf 15637733513) (lf 15637733513)) (lf 15637995717) (lf 52232909938767)) (node (node (lf 46732801122323) (lf 3162383) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 123155503644696) (lf 1450033) (lf 1450033)) (lf 7449747535) (lf 1876195)) (node (node (lf 50031738740763) (lf 3211591) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665770) (lf 125359358771296) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 119311307530437) (lf 16712016103)) (node (node (lf 2214846489) (lf 3473779) (lf 2214846489) (lf 2214846489)) (lf 1144019320927797406) (lf 122610379350171) (lf 16175194319))) (node (node (node (lf 918828892453732484) (lf 1720444884831944766) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234467) (lf 15033171975) (lf 11611234467) (lf 11611234467)) (lf 15638077577) (lf 140202833862863)) (node (node (lf 6641530511650192507012) (lf 3277079) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405331) (lf 136351522422836) (lf 3691405331) (lf 3691405331)) (lf 16040845519) (lf 13134568224772871192612)) (node (node (lf 981871590655615122) (lf 3473749) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4094124077) (lf 138554572243056) (lf 4094124077) (lf 4094124077)) (lf 1540282755446358086) (lf 15906463915)) (node (node (lf 2886000675) (lf 3391869) (lf 2886000675) (lf 2886000675)) (lf 6644359235) (lf 68725987057755) (lf 62129856946257)))) (node (node (node (node (lf 548899) (lf 9445818463007429755056) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 12080021509) (lf 99517413499043) (lf 99517413499043)) (lf 14295802051) (lf 121510733455565)) (node (node (lf 270353) (lf 141304224686305) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 12482723857) (lf 11879686309) (lf 11879686309)) (lf 14698504387) (lf 1585320401457348688)) (node (node (lf 118208171532435) (lf 3309867) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405351) (lf 131953878499386) (lf 3691405351) (lf 3691405351)) (lf 6107603027) (lf 108202919607636519910162470)) (node (node (lf 12684861589) (lf 3440993) (lf 12684861589) (lf 12684861589)) (lf 851282596235411612) (lf 15101272279) (lf 16175177957))) (node (node (node (lf 1122437) (lf 16712007896) (lf 1122437) (lf 1122437)) (node (lf 12282355879) (lf 15435874309) (lf 12282355879) (lf 12282355879)) (lf 14430036163) (lf 9298154428528259072156)) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91277957943850287122169894) (lf 16643981329) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15906480331) (lf 8302034753247350751392)) (node (node (lf 119307280490633) (lf 3350935) (lf 119307280490633) (lf 119307280490633)) (node (lf 991287) (lf 126458199326806) (lf 991287) (lf 991287)) (lf 14698569875) (lf 62129454243941)) (node (node (lf 10805829787) (lf 3162479) (lf 10805829787) (lf 10805829787)) (lf 69823216672799) (lf 9150593986187843240088) (lf 9298240007367613317292))) (node (node (node (lf 368669) (lf 141304224653533) (lf 368669) (lf 368669)) (node (lf 127555161342116) (lf 12080021511) (lf 127555161342116) (lf 127555161342116)) (lf 14027382921) (lf 69825364451359)) (node (node (lf 83417800140907063963435012) (lf 3293455) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 136349643374616) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6375989319) (lf 15504007363)) (node (node (lf 10404369013426501156891) (lf 3195211) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 94905178124557991190806554) (lf 138553498501216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 121510599237829) (lf 16175145189)) (node (node (lf 123705863954589) (lf 3375481) (lf 123705863954589) (lf 123705863954589)) (lf 516145) (lf 122610245066955) (lf 132507192058031))) (node (node (node (lf 647175) (lf 141304358887647) (lf 647175) (lf 647175)) (node (lf 12550791339) (lf 15435874311) (lf 12550791339) (lf 12550791339)) (lf 1044953874094915720) (lf 122610245099679)) (node (node (lf 1237015) (lf 3244315) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 116560447045686) (lf 1482805) (lf 1482805)) (lf 62128917192783) (lf 130307497681093)) (node (node (lf 2214830107) (lf 3424599) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860085) (lf 139654889193596) (lf 68723570860085) (lf 68723570860085)) (lf 12617996332616565440534) (lf 15235375275)) (node (node (lf 87650737709102135901454371) (lf 3506557) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13624713411) (lf 51133398294557) (lf 62129722499121)))) (node (node (node (node (lf 1597573) (lf 811091) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 12482723845) (lf 15369347237) (lf 15369347237)) (lf 125908377182403) (lf 139103053766813)) (node (node (lf 1319057) (lf 1157564759124345056) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 14362001425) (lf 15906218149) (lf 15906218149)) (lf 5167996997) (lf 1585320401323032608)) (node (node (lf 7895918115861830975622) (lf 3309873) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 30239992635415) (lf 117661971955796) (lf 30239992635415) (lf 30239992635415)) (lf 5839151171) (lf 128108608643271)) (node (node (lf 1302559) (lf 3375461) (lf 1302559) (lf 1302559)) (lf 1135011022027194524) (lf 14564384921) (lf 16980484325))) (node (node (node (lf 188423) (lf 8389615675) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 16643981317) (lf 127005338427555) (lf 127005338427555)) (lf 15503909063) (lf 53332690034767)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 17046683665) (lf 16040468655) (lf 16040468655)) (lf 14832738501) (lf 9445746396616225063072)) (node (node (lf 972861642219094152) (lf 3547567) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120606745) (lf 139652339056726) (lf 8120606745) (lf 8120606745)) (lf 51132995624981) (lf 132506789404901)) (node (node (lf 10671579287) (lf 3375473) (lf 10671579287) (lf 10671579287)) (lf 140200551866543) (lf 104576584825608357357961290) (lf 62129856897071))) (node (node (node (lf 1286289) (lf 140754468831452) (lf 1286289) (lf 1286289)) (node (lf 127555161325704) (lf 12482723847) (lf 127555161325704) (lf 127555161325704)) (lf 14564335813) (lf 105785658228184424664121374)) (node (node (lf 117108257235091) (lf 3178773) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686381) (lf 102266661453876) (lf 16174686381) (lf 16174686381)) (lf 14027448519) (lf 1876069)) (node (node (lf 102814874558611) (lf 3178833) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 136354743648356) (lf 105015911211163) (lf 105015911211163)) (lf 990910679573217476) (lf 16712081641)) (node (node (lf 1008894837821505680) (lf 3473785) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1441185969645944864) (lf 999920078253867210) (lf 16040911055))) (node (node (node (lf 9961593105864873607174) (lf 140754603065566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 16643981319) (lf 3288703019) (lf 3288703019)) (lf 50032947060803) (lf 140202699579551)) (node (node (lf 47830836371475) (lf 3359011) (lf 47830836371475) (lf 47830836371475)) (node (lf 33538661834789) (lf 125356540198966) (lf 33538661834789) (lf 33538661834789)) (lf 14027448525) (lf 1062977070778040516)) (node (node (lf 4093911069) (lf 3359067) (lf 4093911069) (lf 4093911069)) (lf 8389107765) (lf 122610110881943) (lf 129757540335786)) (node (node (lf 15235080355) (lf 3408255) (lf 15235080355) (lf 15235080355)) (lf 14161600707) (lf 68725987057749) (lf 13577312605488242360368)))) (node (node (node (node (lf 1335443) (lf 1859795) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 14362001413) (lf 1368103) (lf 1368103)) (lf 125908377247941) (lf 139103322218701)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 15033171985) (lf 3288719399) (lf 3288719399)) (lf 6241787981) (lf 141302345490641)) (node (node (lf 1253401) (lf 3424565) (lf 1253401) (lf 1253401)) (node (lf 12752183446) (lf 126458065109076) (lf 12752183446) (lf 12752183446)) (lf 14430150867) (lf 131407143297191)) (node (node (lf 6375612447) (lf 3506533) (lf 6375612447) (lf 6375612447)) (lf 4228341791) (lf 123709622493337) (lf 16980484269))) (node (node (node (lf 1237127) (lf 13946306041455445753914) (lf 1237127) (lf 1237127)) (node (lf 11879637157) (lf 17046683653) (lf 11879637157) (lf 11879637157)) (lf 127008023109831) (lf 69825498701911)) (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 102264782405656) (lf 12819226791) (lf 12819226791)) (lf 1695823) (lf 6778806307)) (node (node (lf 50029859676187) (lf 3195205) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064487963) (lf 131956025983066) (lf 33539064487963) (lf 33539064487963)) (lf 1531274456545771540) (lf 136905372803303)) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (lf 860289795624386718) (lf 104576584816600607743361050) (lf 69826438291503))) (node (node (node (lf 1417349) (lf 1153060608667254972) (lf 1417349) (lf 1417349)) (node (lf 1342104577880981547) (lf 14362001415) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14564237449) (lf 123710025195679)) (node (node (lf 99516339658901) (lf 3326229) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 123157382692916) (lf 3557187619) (lf 3557187619)) (lf 14966972619) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 3342673) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366643761306) (lf 136354877866086) (lf 103366643761306) (lf 103366643761306)) (lf 990909030104334484) (lf 16040960203)) (node (node (lf 2617548835) (lf 3195259) (lf 2617548835) (lf 2617548835)) (lf 5570601027) (lf 999919527894007962) (lf 140203773452495))) (node (node (node (lf 1302663) (lf 141304359002361) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 17046683655) (lf 4094042157) (lf 4094042157)) (lf 120410416455883) (lf 9371954918371161129118)) (node (node (lf 84023517438318590189256710) (lf 3195173) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464594523139899412) (lf 138550679928886) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 132506252353743) (lf 1062977070777794724)) (node (node (lf 85837127663781805736280084) (lf 3277149) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810909) (lf 999917878962176150) (lf 62129722662989)) (node (node (lf 55528357404707) (lf 3539327) (lf 55528357404707) (lf 55528357404707)) (lf 1613893) (lf 68725718556749) (lf 141303419347177))))) (node (node (node (node (node (lf 548871) (lf 8892402629997261095088) (lf 548871) (lf 548871)) (node (lf 11611185315) (lf 1187973) (lf 11611185315) (lf 11611185315)) (lf 11953868503918561476612) (lf 123709890977997)) (node (node (lf 1695919) (lf 141304358904033) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 12080783412) (lf 11611234469) (lf 11611234469)) (lf 120410416439491) (lf 53332690051105)) (node (node (lf 118208171548823) (lf 3162411) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366241058964) (lf 123157785346106) (lf 103366241058964) (lf 103366241058964)) (lf 8855446076609906966672) (lf 61029808365639)) (node (node (lf 10805813397) (lf 3342687) (lf 10805813397) (lf 10805813397)) (lf 139100906021021) (lf 14564384981) (lf 68726792429613))) (node (node (node (lf 172037) (lf 140754200363224) (lf 172037) (lf 172037)) (node (lf 11745419427) (lf 15033475168) (lf 11745419427) (lf 11745419427)) (lf 12027664488512300269574) (lf 8265136760400524181660)) (node (node (lf 3422740499) (lf 3293443) (lf 3422740499) (lf 3422740499)) (node (lf 4228243495) (lf 15436226662) (lf 4228243495) (lf 4228243495)) (lf 14027432139) (lf 141302345474209)) (node (node (lf 119307280507029) (lf 3391803) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691421721) (lf 119861129461846) (lf 3691421721) (lf 3691421721)) (lf 14430134467) (lf 1071984270166769830)) (node (node (lf 6375596055) (lf 3506535) (lf 6375596055) (lf 6375596055)) (lf 69823216705591) (lf 15101272217) (lf 139104396091565))) (node (node (node (lf 368657) (lf 1711436586065559612) (lf 368657) (lf 368657)) (node (lf 11879620745) (lf 1187975) (lf 11879620745) (lf 11879620745)) (lf 13356277897) (lf 69825364451415)) (node (node (lf 46731190542357) (lf 3211535) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719405) (lf 125354526933016) (lf 3288719405) (lf 3288719405)) (lf 5302214727) (lf 15369789635)) (node (node (lf 50031738707987) (lf 3227975) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665754) (lf 126458870415456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 121510330785989) (lf 1908967)) (node (node (lf 6509830175) (lf 3506547) (lf 6509830175) (lf 6509830175)) (lf 516157) (lf 121510733439179) (lf 16175194287))) (node (node (node (lf 253969) (lf 14093884496544365527102) (lf 253969) (lf 253969)) (node (lf 12550774955) (lf 15033491552) (lf 12550774955) (lf 12550774955)) (lf 1044953874766020804) (lf 140202833862815)) (node (node (lf 7822122132367603810436) (lf 3326231) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840803) (lf 138550545711156) (lf 3959840803) (lf 3959840803)) (lf 8781650092566125297862) (lf 13134568226422339960868)) (node (node (lf 981886983952629915) (lf 3490133) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124061) (lf 139654083887216) (lf 4094124061) (lf 4094124061)) (lf 1540282755446358038) (lf 16040878283)) (node (node (lf 3422871587) (lf 3416479) (lf 3422871587) (lf 3422871587)) (lf 6644392003) (lf 53332555816989) (lf 62129856946225)))) (node (node (node (node (lf 9518817198302440767492) (lf 1007715) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 12080685108) (lf 125905692565667) (lf 125905692565667)) (lf 15369543875) (lf 139103053766869)) (node (node (lf 401425) (lf 141303956250849) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 12483436602) (lf 12685025453) (lf 12685025453)) (lf 981897982156300482) (lf 1585320401457348640)) (node (node (lf 118209782145171) (lf 3408175) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405335) (lf 136351925076026) (lf 3691405335) (lf 3691405335)) (lf 5704933443) (lf 13208337187768711561254)) (node (node (lf 14832345237) (lf 3473761) (lf 14832345237) (lf 14832345237)) (lf 1135011022429913260) (lf 136904298930391) (lf 16980517101))) (node (node (node (lf 1220741) (lf 140754200363224) (lf 1220741) (lf 1220741)) (node (lf 15503581351) (lf 15436128358) (lf 15503581351) (lf 15503581351)) (lf 15503777987) (lf 9298167940976408625308)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 16644186232) (lf 11879702699) (lf 11879702699)) (lf 14027432133) (lf 9445746397716005191840)) (node (node (lf 720660063086346376) (lf 3375425) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120623129) (lf 131955757547606) (lf 8120623129) (lf 8120623129)) (lf 8043744303020015894674) (lf 66527500755045)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (lf 105015911309487) (lf 1794139) (lf 1957999))) (node (node (node (lf 630813) (lf 141304224653501) (lf 630813) (lf 630813)) (node (lf 1044931881714614408) (lf 12080701492) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 15638143175) (lf 69825364418639)) (node (node (lf 83418980732527781374738436) (lf 3326223) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 138548666662936) (lf 11879702701) (lf 11879702701)) (lf 7449731143) (lf 15504007331)) (node (node (lf 87421711769747) (lf 3244363) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559979) (lf 139653010145376) (lf 105016045559979) (lf 105016045559979)) (lf 121510599237781) (lf 16712016101)) (node (node (lf 123705863954585) (lf 3408249) (lf 123705863954585) (lf 123705863954585)) (lf 516129) (lf 122610245066907) (lf 140203907735759))) (node (node (node (lf 385055) (lf 141304358887615) (lf 385055) (lf 385055)) (node (lf 12550758563) (lf 15436144742) (lf 12550758563) (lf 12550758563)) (lf 1044953874766020744) (lf 140202699612367)) (node (node (lf 47830433718291) (lf 3277083) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094074931) (lf 117659958689846) (lf 4094074931) (lf 4094074931)) (lf 62128917192781) (lf 130307766132933)) (node (node (lf 1946378261) (lf 3473751) (lf 1946378261) (lf 1946378261)) (lf 68723570860077) (lf 119311441748167) (lf 130857723248842)) (node (node (lf 11208532131) (lf 3539325) (lf 11208532131) (lf 11208532131)) (lf 14161584323) (lf 68725718605901) (lf 13577312605488510992464)))) (node (node (node (node (lf 1204359) (lf 811059) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 12483338298) (lf 15369412773) (lf 15369412773)) (lf 14295867589) (lf 123709890928845)) (node (node (lf 1450129) (lf 1157564758855909600) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 14362484822) (lf 15906349229) (lf 15906349229)) (lf 6241755211) (lf 123710025212121)) (node (node (lf 7896026202252887867526) (lf 3277107) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437260579116744491030) (lf 119860995244116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5839151123) (lf 128108608643239)) (node (node (lf 2214846491) (lf 3391845) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 136903762043033) (lf 15906676941))) (node (node (node (lf 319495) (lf 8523833435) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 16644087928) (lf 127005875298467) (lf 127005875298467)) (lf 118211393151171) (lf 69825498701915)) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 17046839422) (lf 11745452199) (lf 11745452199)) (lf 15906480325) (lf 1859683)) (node (node (lf 972865490711134344) (lf 3391811) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 991257) (lf 123159932829786) (lf 991257) (lf 991257)) (lf 46734814781461) (lf 136904835916005)) (node (node (lf 12819095707) (lf 3408241) (lf 12819095707) (lf 12819095707)) (lf 140200551866527) (lf 104575551798932480008470554) (lf 69826572574799))) (node (node (node (lf 1417361) (lf 140754468831420) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 12483354682) (lf 1400875) (lf 1400875)) (lf 15638077637) (lf 123710025195735)) (node (node (lf 99516339626131) (lf 3195157) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080961229026328720) (lf 116560312827956) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14966989007) (lf 59930162520133)) (node (node (lf 120407060603027) (lf 3211601) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466222637226) (lf 138553766936676) (lf 104466222637226) (lf 104466222637226)) (lf 8117540287063797563540) (lf 16712081641)) (node (node (lf 1008894837821472912) (lf 3506553) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1597507) (lf 999920078253867162) (lf 16040911023))) (node (node (node (lf 1302673) (lf 140754603065534) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 16644104312) (lf 3020251173) (lf 3020251173)) (lf 1486230763086635074) (lf 9371954918371161194702)) (node (node (lf 47832446984211) (lf 3391779) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538661834773) (lf 126456051843126) (lf 33538661834773) (lf 33538661834773)) (lf 132505178595533) (lf 1062977070778040484)) (node (node (lf 4093878293) (lf 3391835) (lf 4093878293) (lf 4093878293)) (lf 8389107757) (lf 122609976533143) (lf 130857051963562)) (node (node (lf 15235113123) (lf 3441023) (lf 15235113123) (lf 15235113123)) (lf 15235342531) (lf 53332555767837) (lf 13577312604388730732592)))) (node (node (node (node (lf 1597587) (lf 1851602) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 14362386518) (lf 56628003266595) (lf 56628003266595)) (lf 8412670172895966150788) (lf 139103322218653)) (node (node (lf 1812111379) (lf 3195139) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 15033573472) (lf 4228259887) (lf 4228259887)) (lf 7315529805) (lf 123710025113761)) (node (node (lf 18143619768341) (lf 3424567) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282282134) (lf 131955623329876) (lf 12282282134) (lf 12282282134)) (lf 14698586323) (lf 1071984270166999238)) (node (node (lf 2080595991) (lf 3359079) (lf 2080595991) (lf 2080595991)) (lf 8523341883) (lf 16711885013) (lf 139104396091621))) (node (node (node (lf 1368199) (lf 2072701) (lf 1368199) (lf 1368199)) (node (lf 11208532105) (lf 17046741118) (lf 11208532105) (lf 11208532105)) (lf 8486466157489704943750) (lf 53332690001951)) (node (node (lf 29138736029715) (lf 3260685) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 116558433779736) (lf 16040452263) (lf 16040452263)) (lf 5436465227) (lf 6913024067)) (node (node (lf 32437539397651) (lf 3227973) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576115739) (lf 136354072559706) (lf 34638576115739) (lf 34638576115739)) (lf 1531270608053633044) (lf 16175145191)) (node (node (lf 14966841503) (lf 3359091) (lf 14966841503) (lf 14966841503)) (lf 1144019321196298414) (lf 104576584825607806998102042) (lf 13503521126143398363182))) (node (node (node (lf 1417373) (lf 2089087) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 14362402902) (lf 102816082665643) (lf 102816082665643)) (lf 15637979273) (lf 123710025162959)) (node (node (lf 117108525703317) (lf 3162391) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 125356405981236) (lf 3557187603) (lf 3557187603)) (lf 16040714443) (lf 13134568226422340206660)) (node (node (lf 120409073901723) (lf 3375445) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155389082) (lf 138553901154406) (lf 104466155389082) (lf 104466155389082)) (lf 990910679573102740) (lf 16040960171)) (node (node (lf 2885984291) (lf 3219847) (lf 2885984291) (lf 2885984291)) (lf 6644342851) (lf 1810525) (lf 140203773452463))) (node (node (node (lf 1433735) (lf 141304359002353) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 17046757502) (lf 4094009381) (lf 4094009381)) (lf 13893214411) (lf 9371954918370892693662)) (node (node (lf 87421443301523) (lf 3227941) (lf 87421443301523) (lf 87421443301523)) (node (lf 103915996881045) (lf 139650191573046) (lf 103915996881045) (lf 103915996881045)) (lf 15101206733) (lf 1892455)) (node (node (lf 10805813403) (lf 3342685) (lf 10805813403) (lf 10805813403)) (lf 103916399665325) (lf 972895731106496662) (lf 62129722662957)) (node (node (lf 55528894275619) (lf 57349) (lf 55528894275619) (lf 55528894275619)) (lf 46734412128323) (lf 68725718556701) (lf 141303419347153))))) (node (node (node (node (node (lf 286739) (lf 9445818464107209818288) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 10200743941) (lf 12148056227) (lf 12148056227)) (lf 11953940561512599404548) (lf 139103322218715)) (node (node (lf 927837191354318982) (lf 141304224751857) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 12214255633) (lf 12684992683) (lf 12684992683)) (lf 13893198019) (lf 53332689952801)) (node (node (lf 118209782161559) (lf 3195179) (lf 118209782161559) (lf 118209782161559)) (node (lf 103366241058964) (lf 125356808634426) (lf 103366241058964) (lf 103366241058964)) (lf 1728595) (lf 13208364209916567371846)) (node (node (lf 12684894365) (lf 3375457) (lf 12684894365) (lf 12684894365)) (lf 139100905971885) (lf 136903762043093) (lf 13429734148748914294828))) (node (node (node (lf 303109) (lf 17181909224) (lf 303109) (lf 303109)) (node (lf 12282290339) (lf 15301640197) (lf 12282290339) (lf 12282290339)) (lf 12027736546106338197510) (lf 9298167940976811344028)) (node (node (lf 3422773267) (lf 3326211) (lf 3422773267) (lf 3422773267)) (node (lf 7449468967) (lf 16107044881) (lf 7449468967) (lf 7449468967)) (lf 13758980293) (lf 141302345441441)) (node (node (lf 119307280507017) (lf 3440955) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120623157) (lf 123159664394326) (lf 8120623157) (lf 8120623157)) (lf 14430134419) (lf 1071983720075411622)) (node (node (lf 6375858207) (lf 3309933) (lf 6375858207) (lf 6375858207)) (lf 69823216705583) (lf 136904298930329) (lf 139104127590605))) (node (node (node (lf 630801) (lf 14020088513050138345532) (lf 630801) (lf 630801)) (node (lf 15637815433) (lf 10200743943) (lf 15637815433) (lf 15637815433)) (lf 14564335815) (lf 52232909938719)) (node (node (lf 46732801155093) (lf 3244303) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703087) (lf 126454038577176) (lf 7583703087) (lf 7583703087)) (lf 6375989323) (lf 15369789603)) (node (node (lf 10404224882845128286226) (lf 3342663) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 94905178124558541550600218) (lf 131956428636256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 121510330785941) (lf 136905372803301)) (node (node (lf 6509830173) (lf 3539315) (lf 6509830173) (lf 6509830173)) (lf 4228358193) (lf 121510733439131) (lf 140203907735783))) (node (node (node (lf 385041) (lf 1720444884026638398) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 15301640199) (lf 102816082649251) (lf 102816082649251)) (lf 972891882010476680) (lf 122610245099727)) (node (node (lf 7822230218758660702340) (lf 3162395) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959840787) (lf 139650057355316) (lf 3959840787) (lf 3959840787)) (lf 1712209) (lf 128108474425541)) (node (node (lf 981886983952621714) (lf 3359063) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8389107771) (lf 138555109113976) (lf 8389107771) (lf 8389107771)) (lf 1540278906820018198) (lf 16040878251)) (node (node (lf 3422904355) (lf 3441021) (lf 3422904355) (lf 3422904355)) (lf 97322144410151951708749891) (lf 51133398294605) (lf 62129856913489)))) (node (node (node (node (lf 1204357) (lf 1007699) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 12214255621) (lf 125906229436579) (lf 125906229436579)) (lf 117111747289283) (lf 121510733455517)) (node (node (lf 663569) (lf 1157564759124410608) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 14227767313) (lf 15906250925) (lf 15906250925)) (lf 1679437) (lf 12986944728738600452128)) (node (node (lf 118209782210711) (lf 3457327) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307680295) (lf 138550948364346) (lf 34638307680295) (lf 34638307680295)) (lf 5704933395) (lf 13208364209916567142438)) (node (node (lf 14832607389) (lf 3490145) (lf 14832607389) (lf 14832607389)) (lf 1135011022429913244) (lf 123709622509721) (lf 16175177933))) (node (node (node (lf 1351813) (lf 8523849851) (lf 1351813) (lf 1351813)) (node (lf 15503646887) (lf 16107044869) (lf 15503646887) (lf 15503646887)) (lf 14430101703) (lf 1826911)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 16912449553) (lf 11879702695) (lf 11879702695)) (lf 14832771277) (lf 9445746397716005126304)) (node (node (lf 7969714099905612644488) (lf 3440961) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 434201) (lf 136353804124246) (lf 434201) (lf 434201)) (lf 1744981) (lf 66528037642343)) (node (node (lf 12819112095) (lf 3309935) (lf 12819112095) (lf 12819112095)) (lf 105015911309471) (lf 51133398278171) (lf 69826572574823))) (node (node (node (lf 630829) (lf 141304224522429) (lf 630829) (lf 630829)) (node (lf 127554490237064) (lf 12214255623) (lf 127554490237064) (lf 127554490237064)) (lf 14564253833) (lf 69825364418591)) (node (node (lf 86321931657363) (lf 3391763) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849709) (lf 139648178307096) (lf 132503030849709) (lf 132503030849709)) (lf 7449862223) (lf 1859779)) (node (node (lf 102815008792731) (lf 3260747) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 126459138850916) (lf 105016045559963) (lf 105016045559963)) (lf 119311307415701) (lf 16712016101)) (node (node (lf 123705863938201) (lf 3424633) (lf 123705863938201) (lf 123705863938201)) (lf 499761) (lf 122610245001371) (lf 140203907735727))) (node (node (node (lf 647199) (lf 141304358756543) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 16107044871) (lf 837765199746654370) (lf 837765199746654370)) (lf 1044953874766004360) (lf 140202699612319)) (node (node (lf 47830836387863) (lf 3440925) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187621) (lf 119858981978166) (lf 3557187621) (lf 3557187621)) (lf 12396644407632502292496) (lf 128108474179749)) (node (node (lf 4093878299) (lf 3490135) (lf 4093878299) (lf 4093878299)) (lf 68723570860061) (lf 119311441748119) (lf 130857723248810)) (node (node (lf 11476967587) (lf 3359103) (lf 11476967587) (lf 11476967587)) (lf 15235326147) (lf 68725718605853) (lf 13577312605488510992432)))) (node (node (node (node (lf 1335431) (lf 679987) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 14227767301) (lf 125906229502117) (lf 125906229502117)) (lf 15369609413) (lf 139103322218709)) (node (node (lf 1712273) (lf 1157563659344281824) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 14630469649) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497035) (lf 141302345490653)) (node (node (lf 7896026205551489900678) (lf 3375413) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642742935) (lf 123159530176596) (lf 105015642742935) (lf 105015642742935)) (lf 6107586627) (lf 131407277777095)) (node (node (lf 2214846487) (lf 3424613) (lf 2214846487) (lf 2214846487)) (lf 4228341815) (lf 15101272277) (lf 15906676909))) (node (node (node (lf 581639) (lf 8523833403) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 16912449541) (lf 127005875364007) (lf 127005875364007)) (lf 127007486173379) (lf 53332690034719)) (node (node (lf 14161240211) (lf 3178765) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 98966247473176) (lf 12819226795) (lf 12819226795)) (lf 15906611405) (lf 6913040483)) (node (node (lf 972865490711117960) (lf 3457347) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1405189058061565976) (lf 125358956118106) (lf 1405189058061565976) (lf 1405189058061565976)) (lf 51132995510293) (lf 15638257893)) (node (node (lf 14966579355) (lf 3441009) (lf 14966579355) (lf 14966579355)) (lf 140200551833775) (lf 104576584825608357357961242) (lf 69826572574767))) (node (node (node (lf 1679505) (lf 140754468700348) (lf 1679505) (lf 1679505)) (node (lf 32438747504683) (lf 14227767303) (lf 32438747504683) (lf 32438747504683)) (lf 14027366537) (lf 123710025195727)) (node (node (lf 117108525670547) (lf 3227925) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (lf 16040730831) (lf 59930162520101)) (node (node (lf 120409073885339) (lf 3244369) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466222637210) (lf 139653278580836) (lf 104466222637210) (lf 104466222637210)) (lf 990910679573217428) (lf 1974505)) (node (node (lf 1008894837687255184) (lf 3539321) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4765294659) (lf 999920078253801626) (lf 17114718415))) (node (node (node (lf 1433745) (lf 140754602934462) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 16912449543) (lf 7315234859) (lf 7315234859)) (lf 1486237360290627659) (lf 8265145767599913156766)) (node (node (lf 47832447049751) (lf 3424547) (lf 47832447049751) (lf 47832447049751)) (node (lf 29140480991253) (lf 131953610063926) (lf 29140480991253) (lf 29140480991253)) (lf 15101206735) (lf 1044961022799544484)) (node (node (lf 6241361941) (lf 3440987) (lf 6241361941) (lf 6241361941)) (lf 8389107741) (lf 999917878962176198) (lf 1941613)) (node (node (lf 1017906985415508131) (lf 3473791) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 14161633475) (lf 68725987057741) (lf 141303419363561)))) (node (node (node (node (lf 1597603) (lf 2039929) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 14630469637) (lf 56628540137507) (lf 56628540137507)) (lf 1630279) (lf 139103053717709)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 15301640209) (lf 3154468903) (lf 3154468903)) (lf 6241755205) (lf 141302345490593)) (node (node (lf 1677910037) (lf 3522871) (lf 1677910037) (lf 1677910037)) (node (lf 104465886920854) (lf 136353669906516) (lf 104465886920854) (lf 104465886920854)) (lf 14295916739) (lf 1071984270166999206)) (node (node (lf 4228112411) (lf 3408231) (lf 4228112411) (lf 4228112411)) (lf 8523341879) (lf 14564368537) (lf 132507057823949))) (node (node (node (lf 1630343) (lf 68727731888189) (lf 1630343) (lf 1630343)) (node (lf 15637733541) (lf 139271) (lf 15637733541) (lf 15637733541)) (lf 14027382981) (lf 69825498701903)) (node (node (lf 46730922074131) (lf 3293453) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 117657945423896) (lf 16040583343) (lf 16040583343)) (lf 5436465223) (lf 6913024035)) (node (node (lf 50031738724379) (lf 3342661) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624193450027) (lf 138553095848026) (lf 67624193450027) (lf 67624193450027)) (lf 12544200348022960848916) (lf 16175145191)) (node (node (lf 8191210140627843104918) (lf 3391859) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1144019321196298398) (lf 122610379350227) (lf 16175194343))) (node (node (node (lf 1679517) (lf 1720444884832075870) (lf 1679517) (lf 1679517)) (node (lf 11745468587) (lf 14630469639) (lf 11745468587) (lf 11745468587)) (lf 15638143185) (lf 140202833862871)) (node (node (lf 117110136316053) (lf 3211543) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (lf 14966972615) (lf 13134568226422340206628)) (node (node (lf 120409073868947) (lf 3391829) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548349) (lf 139653412798566) (lf 1548349) (lf 1548349)) (lf 1761367) (lf 15906660555)) (node (node (lf 3422855203) (lf 3277179) (lf 3422855203) (lf 3422855203)) (lf 5033746499) (lf 53332555817045) (lf 9372026984762097385646))) (node (node (node (lf 1695879) (lf 141304359002337) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 10200743953) (lf 7315234853) (lf 7315234853)) (lf 120410282221763) (lf 9371950412022486253726)) (node (node (lf 100615582834835) (lf 3309861) (lf 100615582834835) (lf 100615582834835)) (node (lf 12617949348) (lf 116560715481146) (lf 12617949348) (lf 12617949348)) (lf 16174948557) (lf 57731273482311)) (node (node (lf 10537361557) (lf 3162463) (lf 10537361557) (lf 10537361557)) (lf 103916399665309) (lf 999917878962077846) (lf 68727060930637)) (node (node (lf 55528894341157) (lf 1105925) (lf 55528894341157) (lf 55528894341157)) (lf 55530505150531) (lf 105180088500219139439820828) (lf 141303419347121))))))
set_option maxRecDepth 524288 in
private def p2467448 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bc426d8bd710e5303e5df8b8704ca2a7451284a900c6060c1ab4bcd970e2efc135826d04ca2a745328a25105e20c45a68b35091612242418bc70042021c0318bcd02be0ed45eac18f06ad2f4e1ab81bd0ba92f365c38bbf04d609b454e8a65144a20bc4188b4d166a122c5e680211797057c2ea4b87977e09b45328a2517962f4c5e38b35106a2d345c3835707622bc44188b4b106a2f545a64c0d93a61b74457c8af13312f565eb8bd518171d644134c098b5220a25f1c5a915852f662b2853b178b2fcc4b34b87944a29945df826d17a62f1c59a88311696206c5e2876d0f1a2d1c3c98b43153a2eac0b48777106a2d345c68b27179609ac407880d1536298c5118353016e053c0bf887900422f64043862f07aa147c5a484bb162e1cc45c389cb139a273c45a88ab115a259c4ca89b70ac6159436e86df080607e41828adb03fa07fc02888b71172226c44f8899118625044aa800d084e13bc07987ed0f6601ca5e2ca2514ca2efc1368bd3178e2cd44188b4b106a2d345c68b2717960994407880d153a2a6c5318a230f5a1d745e287c10fa2216442a8193076a2d1c5a285dd10f60d5c5a480b7029e06cc5c3872f0042018c4e589cd139e0f5428f848f116a22ac4568b17133a257c4db85390a761c24383821b08460c84578821f044201cc46188c51136227c45b893912a6227420384ef001a1fb4060877d00a12f4e5df826b04ca2a745328a2517a62f8c5a6882f106a2d2c59a815d02be055c0438bb91756018c3b6861109c6174a5f1cbd3177e09ac1328a9d14ca28945f18b4b10622cd40ae815f02ae2f345e28bb900c6174c603c4b70ed92f8e5df8bcb180e2efc5e98be317eb1d9c40e4be3977e2a74512818306a62eac5e58a650eda2ee442a80b310f62d241958bf497a730245df8bcb17a6176c59a8835169a20c45a58c0717c6212c4394be398122f2c5e985db166a20d45a688311696215443d887917c62d22604ca65153a2f2c5e985db166a20d45a68bc5076a0d5a603c85917db1d8440e4bd397962efc135826d04ca2f4c59a883510622d345a58bed10393016578832315b52fb63b0885510de0d5a5e9ca9d14ca28942ec8bcd169a20bc5a58bd30c26018a5e5cbbf04d609b454e8a65144a0d445f68b4d17962d2c4188b35178e176c5e6c66f0cda021a5e5cbed169a2efc1a68a9d144a0e045f28adb179a2f2c43d881d0ece21d2601c6c9103930063e0887497ff22740064bcd95b62a74532881b0eda2f145e6887717fb06ec5fb4bfb9156257c29d4bf9818614ea5fbc32317eb0c6c5784bf3916a25725f8c74f0de52fbe4b38562976700340ff8bb297db2efc1a8826d04ca2a745328a25105e20d45a58b35070a2f9e0318bd38c2217645e3c52b0a5200825dfca9d144a2efc5e3881b06b62f4c5f38b4d105e20d45a58b35070a0e0c2ec8beb8c22018a5f3cbd3177e2f1c1ad835d10362a745328a25076a0ecc5e280870ee22f945a58831166a19b42ed4bd3977e0d6c1ae8a9d14ca28945e48b4d076a0ecc043847d09122f4a5e3cbbf06b6299454e8bc7169a2f9c5e287750ede2efc5128be5169620c459a8489010e2fa61d9835c97cf2f1c5a68bbf076a0d725f2c38517552f4e59a883116960e141c18062978f2efc54e8a25105e2d2c5e3835b179320bc5a5838517912f1e3b98bab070a0d6a5dfca9d14ca28945e98181177e05740af8bb9179e2f145a6882f17922d2c5d58bc6979f1dbc3ba82950956018a5dfcbd303022a745128b35179e20c45df4bd3953a28945e9815f02a62cd41aa883510622d345a583b117562bc442a8bd790f62f561958b4897a72a745328a2517722f5c0ae815706aa2f4c3b78775175612245a58087105e2f525ebcbd716922cd441a8b4d06aa2f8e1d88be186562bc25efc5930af92f761938ada97af28945328bb9153a0d540da8bd30ede1dd42558bd700422f640ab848900c6021c1498bdb857607da5eccb3502c620d44188183169a2d2c43d885697af2a74532848b090e2cd4043883517ab0ecc5a64bd3836a2a745328a25057e021c3eb84dd169a2f1c417883516962cd40ab8baa979f2cd44188b4b178e2a74512818107060e040318adb09522f3a5e8c87b10ed2f3e59a8831169620d45a68853179b21ec5e5c33116912f2654e8a25105e20d45a58b350706120c0314bc7953a299451287730ee21b3c368802102be056459a8835169a2f163ec87d7010d2f0e4628bc180a2227c45c4bbf97562d2a5dec89900192eee367848b0ee52ee636786d100412ede0648bb5801a2ece028889913b222da5d8c7310dbd2eb65d688c2975f25245d6c9d912a52eae3cd879900c52ea6244866d0ba52e9e1d28860974b1de45d1c37310852e862198576973f12141fc4b9d843e08845cdc00d00e622744ee88c4973323140394b9790822e5645689e697270fbc1f5876c972304d45404b8f883e1c325c6c5250a4e00825c5c2290e452e261178722970f0cac19a833115e22b0c56d88210e521cbc3988b45168608bc10a8041049d2e1606f855897070cac57b4b818e5e20825bfc0df06052df610a86f696f72b7c3978ae096f32dc410a8b7296ef2a045bac32915112dce17f8b7186560cc45684b6f96de2d4c5ad872b16c12dbe5b78b4f0e5e2d425b7c72d0e622d625b6c02d015e05fc0b0807500c5) (ReplayFast.packedGroup 6 0x15343124d9590fa2152498c87d10a522ce45989309b2718ec42f4d918a1217cc6c8853a98c7318c3714d9199ce211a5cacb95132d363e04a809104a5363639688209b170254048822f049136263848aa49b0f222c4294d8587f6156a6c1c77710b1360639d8d7f910e209a6bec0bb06052ffe1af82fe913b277444e489f913e10045ff4d7b838e2f0e5e180729af3031c6484d7784361c226bac777185d30de04b809510fa30da6b9c7450e3935c645b8050972f2e5c4e74d6f84a208bc5444d6d8b2216a454a8a811ad714246b4c0c70a752ef663186dc9137226c5de4d659aca27526b3c9eb1acb319c29d4d6386e62112646c523191926be03987bd1196260c4d74d61903a0fdc6a785c510a52f7e0838bde90cb0e744324d5f93b225221c7c3eb094e10721c6c38f00ba0e326aec51d0ba9356e42b88550c4232e26acc6b70f7e2d6a6abc82f108a278445a89ef174d355611782509aa7148c28d862a9aa308cc38f4d4f98321232694c43b1a5135362c885a3164d352e259841c9a932ca43958b2a9a8f1b0437b4d458a46176c2e985810166184c0b044478af6111c2c04beb8c262faa6a1c4310e3935063df871c9a7f1cf438f4d3d9822208269dc8351a0934e640582b3100134de45589890d1934d64e688209a6708941274d31844e0c72697c9f51a5b32bc4104d2b93a62082694c7c90e39349e3bb86f29a4b08d418e4d238c621a32690c4190ab9347e1d28cd69a3b31844e64d1b8522018a68cc6c90e3933ee5198cfb171a30245034d178e1a345610d831c9a272104688cc5d13c1343e2ca882a99f728cc67d8823195931a63d78c689a1b1f0460e4d0b8a061efc4004d09916a27bc66b4d078c7634161cf88629a07310c2b14d0193a225aa67fcbc50ac533f64f8896699f72e345038cf98b5220aa675ccf914552e365c68cea99f331445134ccd842a1d2c37a4cbf8f1a214a64ec51d10393216361881c98f308543a586c30f161bd2626c4c1197d25fe4ec897e97cf00a40128c84919b2614454c073115223325c6c0eb171a03c45078c791816333450089ff00460c6c18e8c9d146e21ec51d8837106a284c50f8381189a122418082ff03da2f1c40e8bb902be03541088be698f32e340788a0f01d631e46054cdf872a335a661c36b068931e6656831b063a0e541178a2b1986288c44185991476285c63c8bf31931330e1ca8cc3146e21ec66f4cc399f2284c1b38cc299f30e541d88cdf9476335c4f788b512ba326466f4cf78a2218c42db4cbd8a4632f25c6ca1b01d616445c64cf592be27944c44b8d940227fc0118329141e0c6c18e822b044e2e342be857b09be06f40434cf387022162678c15f06b933be3dc885e99db18fc4334ceb866a28ca628c029004e3142674c4190de532e63d18cb89987337c2f98cc31931339e5ca896099cb1ebc671c6b70e0d338635b870c99bf167450b4cdd8d6e1ebc395870899b708bc38f4cd987620d5a66bc63b10c533562178c3899a719c43ed887299a310cc38e4ccf845e0c72666c32f1415332e62e8986999312f423a4cc78576021a662c5911051330e4b28845116227aa5f9cbf313dd330620f8706997f130c42f491993ca246265ec6550af532ee4f2899499731e940314cb78b0e32b265ac753104932ce219857e996310542a94caf915a273a473c9d911cd32b63ac882a995706f41e14ca990c6133c4304ca78bba1752474c9dd11d132963bc872b185d328e2b184cd10bd32863da885e993f22d44f78862993b20cc4178a13076228ea64dc38106ad326601480251921325e3318c92992b08543a886f499271f5c4394c918a1214f2647c367108932363338c8b8912176a644c40f0aa5321e3d48062990b17cc2a04c838f8e21d2640c84518ff273463ec9e513c531ee2c38828987700a40128c3a98f3223443087af145d31de31a886298eb146c2c1865f0af531ce10a82fe98db14746364c718f8221ca637c48b0bb531b630185d498d71b243914c69916a27bc4304c6791622592632c6e118c714f44ccc9991376258a630c9e512bd317e4e58c5d93e227ba62dc70718b330cc4e54c57939e27444db4c558cd21602629c5e31089314635b86e0920327244804c4f8f7e1c7a491c8b51245313650089ff075e0eb40434c4b886630e2624c41908dd311e3c98854988b108c2b184cf0e0d310e4b589d113e931062198722987f231c4a2c9c9128930f628886430846158a61dc50b0a7930e628d85850af930de3e38808986b22344124c3393e22672618c4b300c530be35b86de985b169c4144c1989523062615c51b0b0e15ea3d0c6f70dea12d43d08062983f138460f4c298fba13840434c2784da1dd2612c2290e861c8a611c7bf0ee930860fc8304983f0afc0434c1d910221ca60dc4ab0bb130662558852982f1b1c40e4c158f9a304e43e8872982326544f289cc981f03dc07a8b9c97fb2b0c0638ada97af26ec4d14bcd817614ea5c3cb8717ae2d325e4c3b50ce621e25dfc52110392e1e5e68b4b170e2efc135826d04ca2a745328a25106a2f2459a848b0912120c5e38021010e018c0af861317a52f5e54e8a65177e09ac5c38265144a2f345a58bd7070a018c23e808707022b6c1a6876917fa21e25ebcbcd16962efc5c3876310b22f345a58bbf170e1da41358a9d14ca303c1da83b1010e)) (q (ReplayFast.packedGroup 6 0x15c0298879115a18ac72d805700a618ac5228a05178e171c6a9c26d06b922b65588aad0bba015c0298603153220c442289e7115a265c7308d531b85398640e8e5901b215641fd86b515521f443618aa116de397e3bc86dc9cbb213c34a805700a618b4314851d10f2396e40e8e5902be176c3b4835c9cb329145028bb898f71f0444b469598f62ab434a8e578b3a32b272ac35f06ad394e04980910b3a38c2728c3231509393e3bc8aa09c9b141c40e4e4b901e159264ec6c31939383e707812e9c9303ac2b24c7b9b8e31ec34a83351502167c6e1c32b066a2e445448a8101fe037c6e14c8f9066323a723c8331ac539160fc82fe9c7b025c04a8e3c9c870ec443a4e418e52208271fc7770f82201a455c8ab13c6210271ec7c1101138ee3d7885e9c5720bc04b80951c5538e61b98e2c9c6f30cc4f04e3593e226ca719c7df0ed938c606f813698f71a5463d8e2f987e2ab2716cd11108938ae40588090eee1eb44208e299a22217a713c09701221ca42374e258f5e388e3978e119a5e217a63dcc7b1c221a542c3882b10521a5c710c7551125387e1b98e1d8d1a386e4228e1998fa262270ac09301223782708c69500f201d430686170cf531ee02980570cbe19a4314869518f62ab46dc86950b0a025c0498091026a04dc2ba8e0f8aa2119a613c6d1184d31ee43d8c7a9b53107c6d44dd781b20c1261fc09301220cac19a8a891502041c2c4813497b321f46d848b587921a3234ac05700a62f6434a865f0cd2189234acdd717b22a44317805700a62ad434a8a9d0c4a148c2e085c3187e2aa47088095012e1e3440387ad1c1e177470a88b513de219c1ca839d151a385e40e876706b93856394898713962084556868d03922a042ca88289c2722d44e588209c23383c394878d0bba01dc5228055140a213c3fb88870ee21db455681f51772208419a826f139627345408357116a22ac080839513de257c05c88630176203c29d4e0f8f1a025c04a80911c121eb43df880b154a213c4438aad1c1a27bc45a89cb1b1a0cc45508a85042a094a706c85f10ce20dc1ca8e0a9c13025c04a8809109620126fece05100d30fe02b80530d2a18945ec8523190a2f6434a8a9d00ae014c31285230bba170c61f8a891bfa2ab455087311042272c45a899d13de3822705c357151938266018aa1156a18bc04b809100ae281455287af0d6e1c2470088670e0e086c20e8395083e119c2b983209bfb2ad431780970122015c50285911bfa2a943d78c8515421cac35b8e01083a119c20f85750e0e268445689f510ce381e1ca831a9c031b3c40e4dfb8d922a9261fcab5152218bc6fd8c3f155a2ad4407880d152237f455287af1c0138163bb86dc9c0337f45528591012e02447008e038eb211b2700ca45140a107c2ba881d17721b0c05c8aa101761cac29d87071866257261fcc3f1702380c2198aa4987f37ec407880d0abe290404489cb139a273c45a88ab115a26744f7895f131614e434584eb18062a943d7872f10ce1c2438382a507560f5c2128c3f00e537ee6fd8aa51c022ab42198e031bca272a701c09701222084394832d08da164c5404e019bf637fe5528dfd812e024421987410b2211b26fdc7af10be27bc45a89cb17022ab46fcc7591bef16444154de79b962a0234ac6950d2e379c6db491d93a224726fac9f51be727444d04df193f2319c29c4def812e02543c6880a9bdb20d44b989bd13de16cc40c885f08e21ad43d6876c9bd71ebc5528de98d921db26f3cbd90d2a378e6f18db29bcb22d44f78d049bc7024c04883351502378608381349bb7014c5028107021a03926ebcbd900ae014c31686550c5536ce1958a8897b336cc03a80791bb619dc2e18bd90c5e17746eb4ddf92d227944df4dd7903a375c5568c0315222a5454e850900f229146ee86c5087a025c04885a90e9a2a0423481c907f614e469bcd3712bd37763ac8ddc978b158c5e285389bbb025c0488ddd07ea0fbc2344ddd812e024403c8a4500ae281421e841d08d1375e5488a95012a02446ee833110422a1419587291512094c1288215045e375a6eec509148a28144e589cd116a22ac4b3895f0aca368407580bb01722ee26edc69517b13766360881c9baf2a943968aa097b3375c5568bd91723024c04883351721375e03c807500ae014c41486970cfa21ec316496586be2112458c8b112ca368267fccff1b41375620f84669ba703c40e4856512ce22d44c3868c9ba3031c6d08dcf92be22ac6e6c9891b9707243464dc990f620a26e3c33115092f6654885dd0c5e2f626e2c7d110e92f665ec80eb152a14242b28967116a257429c83fb1b86007404b809100f2291423784670e8a10f26e1c093012201d4522813702252f660758a95017614245ec4dc199fa272a6dcc335150136ce2df805700a6189434a862b00ea01e433f887f0c5e17746d98db9150136fe19a8aac9b7b01d402980b702c536ee07885649b672a4454a8093012204dc2848093012202ec6d0895d026a22d40758db29b730cd46dbc829155936d64ae80f1116a36ce4b385649ac335843b64db1812e02543e08daf8f1a201a6d6c7ad100936ae28485389b531eb43834da7812a02446aa4da58a5605826d1c41f08d13686284853a9b3f34f436f4d9d812a02441968d6e9b3708d43934d99846a1c8a6cbc05700a6) (ReplayFast.packedGroup 6 0x3aac43089f313ca278c4208779190a2a82755caa90a46376c40e4e59952a3a2c556833d0a461a54755858d0af6043472c4eab952a3a2c556833d0a461a540298a05148a015c3168c2b186f043461b4e37905e1de46728e3710813aa60b9868c9d173a2c6d9491f9266247a745c33d152a148c34a8e8b0af63a462c98db89d172a540838db89ce32f5c3834e098f7e3822736c88518e11ba664786e89ccb1dac1ad4e0f940a29146ed8861106e2a345dc815f0bb637fe3b5835c9bb71ebc6fd4d6f82be2ee261fc52310391c5e3d6876e8dd322b4546454b865a2a2219ec695012e024c048805300ae177454c854b067a189431586b111163a44745884f10962aa455a8aad1ade2a5419a8a8106562e4409b8ddb15110cf63748aa10a962a6404b80930122177438b8617153a37fc556833d15521cc461f8a950a2218c44108e7113962a044f889670ac6159420f80eb1c1d30de5dc881c867b152c34a833d186e399454a4c379bfe2ab438b8617153a2a642a58093012214443188c370e5220844e789cb13a227c4736896715021594075812f01be371a753c87d0f8e21ca73ec8351c2130de38b8617153a2a643188511067a152c04b80911c1230dc3d68ab5106a217c4fa89d112d6158c20f846c867b152c19e8c3f1b6138be2b187071c072f5c4b64db1812e0244522807908da11bc205843c987f37fc717433d9b6237fc556871715321774427884b10fa2ad461f8a95067a39026d8cdff155a2a943748aa10e5a1c5c30b8a9d1532380c6d88ab49c0720d431a8daf1c2137fe6ff854b105136be04b80951b5d37fe38b8617153a2a6443d8ab50c6a20d44438aa90dd2152c6ff80970122380a6ffcaa1083e2684552872b0f5e33946fa885e93431d0441547178dd22a842a58a990d2a025c049805300ae1774558862910621ac46f68aa90ef221044f389d1134239f455688830e2e37fc55a8a950a3615dc415841f19ca1d0c5524ea58ef221044f389d1139e3a8e39888209cfb1ba4550854b00a6015c3148695012e024c3588ded15521cc455885dd153220c43bc8e7c9d3f34b44f34ded911a37b45564dff9542223438b8aa9152a1cac6ff4deb812e02543bb87bf10091c5e2888ab110622a8402a8057111a220c55487ab156a1de4322884113c227c44b989ef0b66217c23887ad1bd51ba638b805300ae18ac74f86e89d4327944f18d629d3f146c6424e9d8e6a1c7a749c73510551ba634a80970a96024c02980570e2e18a4358862b0dd22ad44418e9315591ba654c854b00a6015c38b862b0bba3a743744c498e9a312274ec35f152a19145588831108a27844f889ef10be312439b8749154a370e3d78aa88dd32a5454c86450a96014c02b87170c562ac441885dd1d3a27cc4f289e31ac62a143748dc315591ba6415830105fe151c374881c9d3b2a64558883110c60e541ce8a8d06ae36f46424e0b87f63a6a6b7c09501220cf441087290e5e0cac6b78aa4867b191428889cd139e272c4f289d113e225d44fa833c9bdb30fc749433d906a37b42db886302720e5419e8e0a9893025c0488c489d0f107c2b147178e2e3a1a74bc9f70fe63a564dd89b89d1722243584e8780f2015c3c986c30eda12345e2c3f710391c5e2a5807700a601e402b8e870d861c5c55687931b921f7c39a86f3104a222474a47178d861e4c2a58a99012e02442ee8e8b154a1c5c55a8e971522142c74c83fb1d3a11b420f8433152a19145e24e9d8e523a6e4108d1d0a713a6639c86f29d2f1cdc67447178a96015c0298093012e1a5474886251d162a9474b86f30e2e3a147494e978a96015c0298093012e1a547488e958c4a151440e4e938662370c5424e8b9d0e152c34a8097012601dc029807900ae1bf43ef8e8b0c4a3a4643f86b09d171bf42a58e8a9d1f30fc54a4e8b812e024420c84671d160fcc40e4e8b948a01e421e8e898a362072743c7ad0a962a6434a80970126014c02b879d0f821b0c55a8e89155a3a2c54e8e870c493a363a48ce89d17222c3584e898f3a025c04a88870e8e202a743c635106a217c4fa89d1139e20843948ce89d0b146c2bb4e838b1e36e2740c6c1042a1ce437b4e79873a21822a5c54b1cf2168c5564e7f8702311a296c01b003e14b2463c8c700e539f65cb882098b7316c4104e7b892611d273cce6b0a9539de2cd8db89cd70cd4734c5a51501379e075812c929327644a484749b2f1f44439454b9532024c048805300ae2a743128d971bce04b42a54daf8f5a36ba2a5c54b0b3a2ab22a5ca810a962a742ee8585152a14443188e6913a239aa73ac1c90d2539ce43e8c709ce3273c4e8898b1cdf18c46e54e6d8bba39ae4c58dca9cd3025c048896b139e158c20f8e4108d1399e1ef84749cc71a341e68cd69cbb332c3464de78bba379c2c38e2e9bcf2a542888631152a03ac2b2896713e2261c2cf8de6931f26444c748ad915a0ec4544805700a6397473186289ccb146c5d04e5d915a0ec45448e5d1cc7220c7304e5d80ae014c316851d103a22b41d88a8910da1a5472e8c1d1cc30cac5564e5d80a6015c316851d0d2a291402a8a05112e2ee40af85db0ed60d6c1c98e5317eb0ca454048ad915a1a5443c835506ae39746de8bf49cbb171c0af8e599cb2207272dcc7f109122b6427805500a60e4c427835f1cba1a8444188850d2a))) (q (q (ReplayFast.packedGroup 6 0x22dc54e8603152214244af87290e622aa46f5884113ce27444b0853907f636747348e2692bf20844e689e513c621043bc8aa90e7a37aa45bc7e3156220bc2a08aad15422ddc0448a010bba1a0431d895f104227344e789e513a2278c4c589f5108a2104345868d1b26335c0b982810ef21e0c62682a900a21ef445b89d91355257e5588aad10ba1ca43988aa9112238aa3f1c541155a2a843f18aa512be1ca43988e091551257e2a08aad067a181c5bb860d152214242af8097012217744108e9b132a27344e583fb150216ac4f289f108ce257c4b3841f0a76047c2b34995954a2ddc19e860d152214242a08607153a2ab42ee8821139a272c4f289f112be259c29d89970c76265455a49978176024c0488bec932b0cf434a86c90fa221cc42588c598921db23f1cb77067a183454885090abe15043038a9d155a2a8434a8a41011228042ee872d0d6e265c2d5811b0fc6363474d89cd13a6272c20089e5137627c44af89a312ce14ec3838c450e1a159c2b182a7181e026c31e88b980e603e446489ad11c51f8e2a08aad15421cb43f187e99c26259a3f1cb77067a18342a0855f0c0e177434a8aad153a265c2d58aa1152214246c689cd13ca257c29d8d61156a2f642ee8b770a820cf43038a9d0c1a157c54885090d2a2ab44cb85ab15421cb474d8403012236344e689e512be14ec6b08ab50176273c4e8892f13a626ec4d189b9132a108421186b7148202540448a01155235b42b2863d0fc61c2410d87e9049207e436f877d00a222dc4ec88c300e60b1c3f9868704361adc3968a41012a02440448a01049207e436f877d0fd6014445b89d9118601cc15283d306620d7c75a47e9843602ec5208095012602440448a05148a280406480c1150a2e74544812d049203fc1038bb9186d1f8e05d8d8d139e27444c5892f13a626ec4dc89cd13ca26543968a41011228043d687b300e623144ee88b91ade1a4c3f187e9185e07e46e4805101920c0c5424dc984fa0f4c1ca88789adf02245008687038e01443be82c90fe935b605d80930122379a6b0c0bb0126024431d8bed9bce15924cbcaa11522265c5f68ab497df03ac2b34bed8d6e1cb437e85090abe290404b8091011201d40298a45140201e46c68e9b13a6272c1fd8401137627c475e89a312ce119c622870d0ace10f410d80eb181e007429483f11512176c0b08bc787620c824cbc72d0a1218ec6c68e9b13960fec4f88ebd17dd15066f78aa9178e2a945f68aa10e561adc2a08b77067a265c3068a910a12181c54e8077140a01e402b8dc9156a1f7c31d87af1c5e3af420e8b93109620a25f6c54116ee2f1c2af80970122291403c8eb08a83265c2a089ef90f6302a4b5c74d104d171e3be86de8a8317745bb8bc7132e0cf43038a9d0c1a2a446f7850900ee01e455a87df0c76171c427884b10462fb44fa89ef1d7227444f883fb12c225ac4c385410b521594346811d15012fb65e38aa51bde2aa43d7833d132e181c54e8b770c762814522885f1c1a20dc2e48a8d1ade1db22e3c997067a183454885dd17da2a142e389f513a225846b645c796ee2f1c4cb833d0c1a37bc03c80770fbe157c2e38d610d8637722e3cab5178e2a946f78aa90f5e0cf44cb8607153a2ddc31d860d0abe21443c98e0d1bba171c40e4bed96ee2f1c5528997067a18345488ab51bde181c54e863b15521ebc2ee8ecb10be219c41b8395151a0e041ab885506aa171c5f64ecb8a12024c04889f513de27444f8896112d6261c29d85650d1a02ec08e80eb025a2a02764c87b10e537be4cb88870ea637ba763c88110493b163a98db09b2720bc6c94ec3905e210275bc5dd191d265e5bb8bc7132e3adc2af8ec18eb236c275fc0eb02693af604b80911ba93aee39586dc9d6f16744cb4eb586022a124cbcab10d2a025c049805300ae18b44cb85a30d6122c664780c7116227aa71bc395063d265e5bb8bc7154a157c04b8091148a01e42ee86a11106223455a8aa9105e3ac455086b70ef21cac71b8841083e279c23389d107f6265c36e4eb18e9a11bc236840d087931262e2881c978f1a5475a8e59067a1b2475a8c03140a29145e385c50b8e3adc5468c490c1a015c294841d1d622a745bb8a910a121d0455a863b106e3ae468f886315120e5411a83189d73025c04889f513a225ac6d185629d6f09b43b9885106b53ad6758874100a6015c3168e0f8b3a20aa624c7411d622a74364833d16ee281452285dd18922ac4306879315221bcc37a850907f614e44ae89f112ce3ad43e88ab50c76158c20f8e0f0e453ad6364871f1c1f383c40e4c499d62014c02b883d0c5a16746244eb38b4620aa758c741104e1a844154eab99ce14e2745c9d112c139c640688409cb321ec6cb4e5193321b72707c1ed178d376e4e88996986f2f1c40e4b77952a3a2c55685911d162ab45bb8dc9186d36de3b285da986f0cf454a85230d2a15ec5028a45186e2ad434a833d152a3a2c5568b770a4615dc20f807700ea2a241e1839f1b6e221c554882b0e52207435a87131c1e376c5528e7113ed36de7458db696ef2ddc7458aad152a014c02b85870b1a18b25bbce59151239447558e8b155a39647298b769d5f22b41dd4ead8ed6176a755c695152a3a2c556833d0a4639645448ab1012e024c02980570bba18b4358888d11062aa455a882f073e) (ReplayFast.packedGroup 6 0x16747ae49d18eda0a243ba49c985ae3d6a4e3c72b19c900865188020938b28744e349c3943227124e0ca11138526fe51c89c0937b28944df49bb946a26f24d6ca3d1375264650689ac930728244c84979945a260a4baca2912f125ce50a897492df28844b94959940a25ba495ca0312b100e601580388047008c49542ad805e3c0a043c2ad1eb1006600c8086802f005c0434015802a021a010ca710041271e52e8020938b296401049c394a200824e0ca79004126fe5328020937b29d401049bb94fa00824d6ca4d004126465248020930729b4010497994d200824baca55004125ce530802092df291401049599486008203ec07d004101ee03d8020807f00fc010403d807a008201cc039004124ae4ff802080ff01fc010403b80760082028c92b00a10036495800c91cb24ac47248db9256236a039c98300e522964c188a4917b26b445e48a7935a229a451c9ad1145253e4d68958929726b44a748a19392228247ec9c911f923864e488e091af272446b48f793ba23da49bc9dd1295241e4ee890691f7277447d48d593ba2352482c9d9120923764ec88dc91e7274447948cb93a2232a49ac9e5137d23464f288d083d727940f540ab93ca02aa499c9e512e924964f2892491e327c447848c993e22322494c9f112e506a649981a8918324cc4604915926624a2487c99112f124364c8896e87cf26ec1f342ab93760aaa41dc9df107523de4ed883a9033271c40c48f5938a2062479c9c1103123c64de881891df270c40c43e7926e0f9a468c93507cd0ba648a82e88557243c15548cf921a0aaa0f5c8f503d5232e47b81ea919323cc0f541a991e206a20bdc8ef02f502ae46780aa918323440554073919601ca45ec8c900e501464608050917722ec02848a7917a0142006c8a700192296452800c9147228c00648a191420032607c033181d2e7601a8b9c9133009c44c4f338d863cca762c59d1d89219641b88649a3f20dc68f4c29807e30a207dc03301f5308e3648c228597023416540cd804a03325d3c837174d080601382008407009c10140f9806603e2111c0350445109601b8424884f00dc21344078052101a202c029080913be04784ee984b1b3461244f1811e13c2065c02501953d964178ba29ec720bc4304f618e9a37da781c2851e053d6604a8f589c2b165470a4f5f8e86369a6a5c0311a9510f601f843c8a0b025c28240e3805a038a073c02d01cd039601680e481d300b407441d1812607420eac09303a9075e04981d6983f00fc60f411180760442089c03b0225045e01d8116822b00ec08a41198076046216ac09505a9074e04981d2847300f411c441d8062107210cc02f04313c160168f04871f00c41c74f5d8e9e20aa44cc6b70d7a1afc00682031132276447c4f5b902a0b8410086de9eb30a0c16a4f57831e18b47aac06107253d4e24485d29ea312243b94f4f88761c9a7a6c4890ed93d2e24486c90fa61db27a4c6c90e4d3d1e6dd8abc9e8b01042364f43891213927a0c5230aed3cfe66586909e7b162c2bb4f3b808204da79cc7630bb1246e4e8891a9e6f084c37a4f35882e1bea799c7950eda129c3794f31836e0d5a797c51116253cb63c7879100c53cae5d588549e5309941aa48c3918601ca793c47d0ed93c9632f88769e4717e41bd884487570eac790c64110c522fe0288983117d3c7e3228f1d8a22158a696cd2d136d3c6e0c686aa9e33178c58a4f178586094a4dcc9b91376263278acc7d12d13c4e41788429e231adc58c4f0f88661d1468c489d913a0032786c5dd0ba524f64e4893c9e1709ac1aa4f0992aa24ee4ee893a9e0f1d6467c4f05815e05fc0744f0383de0862780c04102593bfe2ee88589dfb1f4438f4efb8d861bd277cc41f0e393bde02085a902693bd641885e310813bce0788abc9de3310c6dd4eef808211ba776c28506a93bae3e888789dd31eb443c4ee792ce2082772c7ad1a313b8e10f86bf0e113b8665e857b0a4e058a5d6c4f1175a01ca73ec6351cf93b7e13683549dbb0fec3704edb881a1bca76cc66910f13b5e1618ed584360922769c1c10d213b4662c8820939f273c3834e358ef23b324cece3513393b3e24383f89c97144458a49cf9026159a4b3c9cb13e2259c4e789d113ea392c42f4ecd8fde210c765cc7d13693ae620b86f29d6b0d741aa8181179d25064ec89409d6308bc18c4eaf85be0e941a24ea9846a0c82734c51d0c1a215c6ae8c2b8ba60a540c08c1900c50efe0dc81bd18550ef61df8081077938ae4f3898b0bf23aa44224e278756384e32788629b331b346cc4e0d8c42187c0314e098c3618740314def8c721a4425f85629bd7017c030838a9bcf06f41e04ddf86060bfc0c580e49b931d5441349bf937e20626b7c2090de935b64408c48998f00f46634d618f9e0ecc43a4cb585a21f3c4044c498b2232d261bc7470df52fb61dc887697b30b6416b8ae89773146c2c3855693c70ee43398876935729d404348c393b2230a4d1c59d1679265e016818b1971258640c8ddf0ac5257e01680310ab522de4b08aa5116e2ad43f18ab10a822ab455086950bba257c4198a8d0fa221e41d88db2932b225c4394961954a22dc55a87e3154215045568695012e025403b80750e521cc455487c7101221e4364871f045e3aba45bcaa50fc62ac42a08aad15422ddc19e85dd105e)) (q (ReplayFast.packedGroup 6 0xcbc06641e183c2080a875c1710bfd43a645f908ca173142406190b8a1cf278449485b2a1cb24544f650e38a7a438663388f4a1bf437c5cc48cd8a3a180c2ab4651919a194286fd01f11e14376330865d1fe5436e45788eea1b3023c04687f2a1af20dc1d390d58f6e2182643c7a7190d43468688093012e1a5435950d38a36155a868c093012e1ac2867c0370066159a866c4ef205701444ad436985b20da481550cb8b2e180c28e90349743162c5d050c98e0e204c2b150c78e7620aa862c5f906de2112861c36d21831e04421411d9a023a2c7fc811d1b4142fe4fa89f9217b3a2c680898f1b423f147fc49b19c3221023dec9b10f7942ee84f8ab6a17303e42b250b785ce0d1285ac5931fc542ce3be87eea1631754831855aa15f40fc72350ad89da12843f650ab8a1614e2854c1c702ee1a32853c51b0b0a154a852c6b716bd428e28e860d0aad42860f48258a13f16a47ae509d894e176284dc74d0de9426628d851d1efd425e2898562a12b3f9454950939a0215aa848ce471c321a2a847c5e31c8d3dce0478f72a11b269c3c3508b826604d40c281d2a11303ac7fc50878a12158a842c5a91341420e3b690819096174a83fc591174141f64948986a0f7107c1fc507994ca176283bc59d206941ae83585d2a0eb1e2c379507381923682838c52b103941be2f2813f0b6d12562db84950b7941b60db80b8a0d706dc2ec50698d22126c3465067846e1c9a832c4710ed9346668c8b2aa0c705fc05780e2a0c31e4c42c505f86c20d12534c83714d141762918fe2a0b70db442182770685416606b8190a0af167c81a5055950a005400c80171321414e2f98c8ea0a3273463e8c8ea09f31f47234f198be63c62826c51b0ab1412e0c48136a0933444431504796361ebc58e4a3f88ea25440288a3f00194116248868a814706740518148a0870a8412c45ff8bfe229c4bd5041802e26ea81ccaf920722b2a81fc9eb131e1a3213ac1dd04ea096246ec8dd01f140f65ca8842a077026c28a8564a07318bc31d8fe5165d40de20c86faa06b10642a950338a2a028c2b250318826154a817c1990d1940b606182faa057032417d4bf98a1e2fe2651c64d194540a626685629a0719346818ceea00f18fc80343fd91860ff45cc502788062f0a812cae10f5e2b7a811c85710aa1ea45f550218e7a33421fecd7107fa227280fc6bb0d72227280ec63b1ff140563619014a0371434287889ca0330fec37b501783e209ba705c5dd1c1540563c986f4a02716a480050118a122cca807c107201b164c219857ca01704e42ea500984aa1dba1fec50d07fa14e2803cc4d0d1540165448a811c2a2a52801cff915293ed62c88fb4a0031d344124fff8f26214a7fec5a91f693fee36882630edd3fe628485649feb17d47fa4ff78a1223ca7fac1c70d193fce00c8015007939a636187970df130ae3bd84ed0fd9306642b8853185617524afc60d10ae214c14a851d12be39a47f9818b00c630642ec80af14c93fce28e860d0b3a155a7f8c5e71f253fbe5a287af168d3fb63c986f89fd717d42f88bc09fd31434287889a8a3314644504fe7954629ac5e14fe58a3616247f1c1070af53f863ce88009fbf041c18d4fdd928224e27edc5190a2e050c5cd4fb18a1227d44fc8e8b1a023ec44794fd9931e1a2a7ebcc4310bd3f560638fd38bbe14ea7e8c32f15993f3e49a8fcd93e6217a7e5cdbb15ed3f2636087350e393f1e1d483a717853f1608e868c9f871cec4134fc1892211d27dfc0eb06353ef60a28bb49f7716844144fb9913a237c07c4fb7872e2bf27dac74110493ece047808b0d21252e476894b08e92a665a18b290c622cda4b7ca990032005400b896e9f63263c2b18fa10d153ebe203800d127d3eb6203894912713e861f184bf0a7614e406184991f413eae16c89349f173e2c0a34fa9914223aa0b5c197014605ac0a34fa7929a11d27d2c6b70d763e6a7d1c83710722d027d0c4071272250444d86bf084d3e7e52e8f9d926a27ca7ccc6bb0d721adc01b8da101863e627cdc037098a3e66213800d128d3e5e3a088269f2b17c47c9c4030a713e4623a88a112993e3e56c863115ad3e3658b8b150c622c4a7c5c8e917313e265cc88d501953e1e49b84749f0b14442b24f83906e20d45814f81906e29827bfcf7f1f022cd43228b269f0318d431d8b249eff2d34599863116813df612f87709ef72d242f18b3c9ef319c433980189eef135426f846c9eeb09b475a4f7389da13ac5e14f719b1a2caa7b7c45308b220127b6c0f10ad13dae5a685e3168119ee03c80750cf53da620d86f89ecf0ae415e81f69eb708cc3934f5984da3cb43b74f039e5a1db2700c08509b61dd44e8826e99cb1cf438e4a7d89be136c1fc4a79807e00ec2be4a758376045a538cabb14ba2ae2536c4df087929865308a69873a218a532c1b702c129866828ae894bb0e944314a5989c61f7c52ac0810cf92946017802d060519e6368881c8ceb19e40418674949b1fdc3fd876c949320cc4178b10948b147c7004a438d961c7251ccb430bc62cda510cac101e22bba50cc559031a154a4efc6950c16277a50ac10d063528264188833160528164198e4710821de456e4a0380be05824ffc03f007a1c9a4f8c76d13a21eaa4f2c1f10631277e2e0860f13a2018a4eec59d1341276e24583f893b3) (ReplayFast.packedGroup 6 0x1ee007807a8077003c01d407f801e01fa01ec00f007929e60078a78807f003c01f49ff801e27fa706c00f1c1938260078e089d6b003c75a4f2d801e3cb26efc00f1bbd356e0078d5a9973003c65c4beb801e2faa3d0c00f0f41018e0078062979f003c5e74bab801e2eaa5f2c00f17c947c641a864510bd47be2cf80e2a3db129c24651eb851a0b528f4c18102c1479e1438772a3cb1de461751e393ea47866578b80a3bf0a1413751dd8306058a880c4c12201476e0c68300a37f1b248df51d9801e00ec01e831d138225645d583890602036c1948982a3af193c1d18866a3ab18ec34551d390fe214a5d9c40308022eca8e8c567099615928e7c78d1001473668e853ca397043c18d469d8d3a119a61ac755186946ee36487d522d9130e26184eea37321f443a51b79086457640686dea2af06cc08950ff8e7e336a87bc8891f77168c4124a518a2218c42b14a3d81de28f20d4c143073606a251ec6471ff128d636e8a31892e11da516c10f064128a63038852944b19346774a1d861e008202dc51100b52836273846880b719142b2405983823c02018c0eb1c0d00be44087c11c8500b61d18bc2805720d43228862802721f443b40118a2218c42b2400f80260044007802f138600ac8db89ba8057004c008800f14a226448ab8059005a00ac7dd85a1026e04cc87b81ad0d4a074a017ca2513ce34046f98caf145a28d402d802f006228f202dc011001e004c5289157132100be5068059005a00ac8ae802e806300440078013141a46ec514831b063203ac083821b143a43fc4bc803119ba1d54518402f80b600ac0178249049e1d548de4a25a37228d45128a3d947a1d648e551c98be636aa8aec317025a04cc0d785a703a528968dc8a350eb247248ae40318a1200c4015901d0ace289420f85a308d5472e413888122b947260098011001e29444138991111a221c51291a9137d43fe506802b005e1d0c87f4a2da37628a4506802b005e3634516822f1c82093a8e3c5090acd471635e86bf1141470e2e991c189c61db20cdc7d70cda21e20ccc1990336218a8dfc7d10e4d46f615882d48fef21e43fb8876a37746e451a874f006200bc8c851b98022003c00991b794a2459a7f6c6c31fd946d6171850f126946ce34984c109e146c60788ff89423100429c4a0d9422294450651af8bd220c442251ad8a1617a429d47218d921c82392c22d0e4946ae2f98e46a09b162482651a98be645a28d3c8fd040546962658706a3470afc1e14be984d62fa28d0c82f0bd219148249168a33f1004450519d90c632a4328519b84d60d728ccc6311b75465e3bc8848a32b313427750c1813a051a1bcc3792181464e6e08566a3231b0c37b518f8c1a463628e855aa31718d441a8863231316dc1ca918782720d5a8c2c5fb108140be31e902ea30703dc2b2518191e2272a8bfc83707523c82676c7b519d945f63da864d10cd45ee43f8872a2f3126424d8daaa2ef05e40ba8da0a2eb164c2bd51738f6a18fc42f51718cb221da8b7c367108545b6135876e9cf320dc73c516b98fa45ac42050218f7e40828b5cc61126a1b5429c5169905e358a8b3c331132145960de81b706b1458e3318c14a2c30704096515f8d721aec44d515d80b600ac017915b849e094c15782d49d9b20bc3d78ecca2b30dcc4245157865e260a8aac6451a75454e09b8133035a074a8a8c8871b91453e3c6876ca29b27ac4c78dcaa2971de40105149880610045da514791e22782508c323142145160e0868ca287136c2ec5141836a0eea89fc7d910e944f60d881d2a27718ec7c051398f0a0dd442450d38b06434a89bc7970f2a018a89ac0df0601380e2b38e030e1944ce3a9846ea2630fcc269843ca25f10842118b9aa25b0e1c1c48062986321544298387071230c268dc85510a61bd40c78d1a92bf257c306885710a60e0c1c284b500c544ae2858fd4a253055c2ec512787d210f2892c5030d653db631c8f6ca2470d5c143835ca24306ac355511f842a1bd288ec6b5103643d436e511b908621041bb83750936433288cc6a90d6606c40e85117863a0c6405683af022544561d88354a2272e1c41c8b04a1b7436c36e5111842a1e5c3ca82ff0606062c031510f906644365c38b04a2172a7400b80151379442635d82db11e52ece0fe8bb29a831b246a0510786f21e14421499d8d760b6c49a430f905e1de435b872b0f5e4424430830f0e0e267c6f98c7d136e210c1e387ee861f1ebc417910910c226741ca885f0e561adc3bc80370996442c4db89b51bb637cc63e8c2f0dba314466e884110860f5c10d849f02f209f4883910d128610942b0830ea21b127c10d81db072a24ec44e84050a1e0c3e479830f06322a1a883c037220d442e41787af2212217c265803710c226740d3872b0d6e1de486c87ed118622a44a9894722161b7445789e91082126c34184eea217132c1eb8499084a18ec27751098f5e1cac35b882f0ef227d44f989f71bb637cc63e8e95185e1b746288cdd1082210c86c827d03b6127c0bc88bf11fe3d9410051079782440a4cec7af0e561de4152829d19ba26743f7510583660442881c4cb2203069c5cc50ff845e093a87ec751008211aa853c415214d43ee00b8019007543e63248ceea1ef00b4018855ca1eb0fec2a950f38c8a2ca2878c50b0b6d43be05680e2a1db)))) (q (q (q (ReplayFast.packedGroup 6 0x1cb436886cf0ebe2564375925f24ba499c74f8e64a4bb206c04b809100ea01e402b843d0cee119c2ec924b015e155a375c713107a1b2492c8aa50ae21b3c36889591bba2ab4550872d0eee1ad441089cd197631f436e8e6507f649a4548859724ca2a722b8c09701221b143a486eb08d211bc2b88a6ca4b3015402b86c30f551c4e92e871324b149ae2cf8db8a47340ac2784e4f92aa13c2389cddd155a206c04b80912472154c54892691c9e279c657846f08ce1c4c5c08aa4a4d301dc03a80790be617a454e865912dd499e03b807500f219a432f896f0bc62a72727c6c31c9e399291cd2451bba2ab403b807500f21cc43bc8821139a31f436886cf12b239949328a9d0cb2165c91c896ea4cb3774556881b00ee01d403c85f31522156c2cf926381b22a04930c33320a9399636786d112b2206c03b807500f22104424883110660d7c4b78a8d02be39942ec52478ef2491c36e525d8d862a8492e925995521d5c92c525f910a434292ecddd155a0fec35a87310ef2496e69e86dca4b3025c04a880510d6202a6eecddd248949366f987069bbb1b4c926859d0b221b246ee524d903615049268a910aa60fbc2ab807700ea01e4368895901a603645409257865e415292ac7531055494e3688958a4a3072472e524f9112220c558830f1569493602b852f0d86492c04b80910eb211ba925c3ef083949260af85d89c7f025c04a8e3ea48f22bc4f48840a48b1b0c55052438a223e740155241816a207291cc5e9152143d6049809100ea349a174c8a305d143261a888589df32e641ba8bc09d7f3be42b14dfd87f61bca6d8c21b0e45349e09b8135015a0462618c3fb1a4e21025b6c777100906660cc8aa50e8a0664552855f012e0244236846f07d20254049809100ea36745408135026e02b408c8959046a09420ccc55f012e02446fe8c311d7e272c67e81991b622a442848563083e1d442364199954206645b685dd0fc62a748178ab09b631bf42af8db10e9210645548ebd0f5e432275fc55f1bfa2082618c55f1bfa208461889ca9bfb1bf404b809100f21ca491e4c319866317431d8a9d00ea01dc03c864512de024c31780970d56180c54885090c0e2ac441785dd0c9a193c52080891402208474d89cd07f6318463e8ebd0a763b0c422817509420a045e08b990f761c3c1528f6283332a845b68a9d0c762a845b68a9d1b1a272c67e89cd18c2157c42e807900ea19f40498091103e0664540924318623afc6c689cb19fa273465d872d0d6e025c04a85691dce3af43d687af07f637f45544c318dfa21742af8db10eae22525b6d23921a106665508d8d139633f44e68c6110ba157c03a8079153a19f49218c31248243d408d8d8d13aa263c4e58c5d139a32ec657872d0d6e2904044807700ea280403c86dd0dc21ddc13f924512de2db4558882f1b260c3c7158783144a1eec0288bc112b62e640cc84f10d212db602a805710b235745b6838120c549166c689cb19fa31744e6872d0d6e29040448a01106a1444015805b1cfa24d42b182a901de03b40ef912ea48701dc03a807900ae2a4428485631d7a0fec20e838f0a720fb42ef85d312dd49065508557186336344e58cfd18ba1cb4520808900ee01d450080790a0e148428e851f186215944ac896f01de03b40ec802b1cfa0aa4897502f8c7620bc5208089140236344e689cb13aa32bc63e8c5d131e38ac7618d93144a335c3c287830f7640bc5e1523f81be155a91cc72d1042207c396923910ba223c37e855f012e024403c8757247b11b4893846ea47710f41fa83f10ed948e64e58c5d13a62f5c4e68cbb0d6e1b4c04b80930fc6222c3558aa90c5e1ebc66e89c710ce3af41cf83fb0dc2076c4e58c5d13a62f5c3698a41012e024c04487e311161aac554862f0f5e33744e3886723ae108c1d0923780e6240c11152358f2a10443b684e107f148ce1b38ae8a4171ce4905523184da1dca914c30305fe062c914522f85fe48b61be837f00c548ae3639224a4530a5403152278e522a943619225a2221bd25edc6d10eb60a4c5ed8eb4a1ab0ecc3ec8878853b0a7486a5223908221143bf836f1ae143266198cfd2191488636b8786a43f243c4fc521d8a5614a44e04519896e063c03145178a2e146290dc933106a16cc87888630992067c04e816d055222f44638b9911da228480f814705ca24d25d6c8350c6a20844e689cb13aa39f474d893318ba263c20190f110c6401c345819f05522eb290cd2150c3a382465c9217870621527c5c5bd0b66067c0b88f8aa42b215c42983851971484e5d5838910ad484628185970d51483e116871ea41b2a2400b801500322702905c73f0f55482601480270dc9481e5038a7f117d481639e87bf1a821c7c2168235007d480e8da82e11141450e28e91431ab948060648ff523ff33d46d051fd9502005c00c8015130547ee27685f123a947e618c831d0372044a898c46f226211aa073c0b101cd47de0c580e2a3eb0c0c0588ddea3e70b245e1509787ae425a618c07700ea01e4283851d0ac618c44b7400f801e30c24afc00f12bd44b6007912ca1bb003c86e50fb801e43ea643c00f190d44de00791369e57003c7955111801e444268dc00f1a3530660078c18a047003c8114ff3801e3fca7acc00f1eb13dd60078f7480fb003c03e4f03801e3c0a4efc00f13bd) (ReplayFast.packedGroup 6 0x2fd42d490f4867b1d146ce40539b660cf455a8883155a014c548809301220cd41988a81150a166c718433d9b66014c548833d156201dc03a80791c2a2ab42cc888d155239dc5408e5320aa20ac1918dfb151139de8148b749bf73d7c3a78dfa9c2b014c5488e8f00a62a4473b81989b07218c0d1856496ef142474d40539b061694029454186ee0fd62fe884480a72ddc55a805307ea2ab2029cb77156a360c2978089012e024c048807500f215042d386ab00a604dc0689003072a0e7c1ce8a89151a385418c867f103a1734294835d03e22562801c0931b06169c048833d15622ddc55a8541012e1aac317813501d620bc43189f513e63404801893318fa461a029c0930122014c09b8135015a03a28c3c0930a82025c6c185a70d5618bc5bb8ab5067a2ac4417807700ea01e470a8655078625bc2f491af191e43c41af918715192dde6c1833d1562025c0498b770bba49a42d286aa9d7b0b1c8f94da78f020b243f74b779b66360c5bb850911062ab44428aa924ba0fec92f8da7154a1cbc75e4da786562a243a28da6a4bf16946c14b77952a163c5bb525d9b66220c55688851552142474d87290e5e4966552832b1b4e2a2275ecebd10412dde04b8093152a2ddc32f86aa9d7b272c67e89cd18c2024c0488ebd1b42159c05d80eb025d494e2d98841249f11c43bb876c9b7302ec0964d83950236fc6dc8d82a48b45ac203516f878607c41ae50d1863a0f0a6dcca811b722dd2817c529103936e66dc8aad111a2aa44418ab5067a2ac45409029812a02441978a851ebe2a941878aa1042a1d3c1294e91915226143294e8387620c6a735c0ef0c9e1592732c4cf2051328e67e8c5d19452f2e2958bca9bf72a849278aa4986327d44f98e8b18fa30c429c4ded99ce46b26eec08910392e46419916e8ae3130426787ec867b36cc049833d012e2224556887f11162e442b84db78916174a6d9d0d11b0639ac5564b898e722e226c1c5a321a12e463178e6b0d5529061989054867b181c19e4571956a15c45508089012a024403b805500f20cac1988a89150a08546c582ff04921f7c4268381116f405c3b745719b662aa439883f51042272c67e8c5d0ae22a5445b8a95072a1cc441089cb19fa165c5488fbf1ff128061c08d82916f2aa4044886310ce203c3d687af0ac62a9420f822f0e4d15c674183f58332378c54a40899bf6377455683f51d2202222a5c303015a377a1facddd155a15c43618aa10e5a20844e98bd707ea022402b924b0d6a025c0488467083e15d4386821b116e2a0418e854a916f024c048813487eb022440d85770af60fd445b8089103615dc1fa857b0202494a45bca8124a637745568089021a152a3f2c7e507a51a567488aac811301e43618aa11bba2ab4396857115222a5441089cb19fa14240448ab10fc6206c03b80750d2a03ac2b2862f0da222dc367895912de02cc2ea48b78ae22a4428485650c5e022455886c30fc6025c049863100b62a7455a887f0d5d22b61fa843c8d2b37745568093012222b418e81f30d9e256419a833115021a5454248ad9bba36cc556469581a204b22b8cddd155a1b0c0448ab10fc6206c03b807500f215c41f786950aae1b444ac80d324c51ba64108c110dc11a566ee926b155915c60448ab10d861f8c40d855b0da21b3c4ac80d315023774556807900ee01d406c926081131b0c0448b77115a1ba402b8053107a18b42af833d0d2a206c04b809100f2492c36886cf087a256423386a10ae220bc4198ab5151a21cc0af8db68ae33774556808916ee22b43748a910bba14245528aa10e5a015c74d924b1b1a273463e88410db615c2456c6fd0d8222da374c089067a180c54e8aa5248a37745568089067a1a545bb85dd107a40bc6c68ab5139a31f436886e910822124419835f151a22b4367887312b21d9c389c15f06b51ba604485dd107a1de455486e91c7d022636180888cf7235c06540898cf602222b8cddd155a36344e98bd7139a32ec35a8097012a02448f28d9f15521ddc38940899542377455686c9154a36344e98bd7139a318465d86cf0da2256435a8097012a02440448571060607e48f28d9f0dc22aa43bb83fb0e271d5c2348da9100915c62b8881b00ee01d403c80bb015e03642ea8a91235a25ba044caa10da201dc03a805500f2415410c80890ef22aa404a80910eae094a044cddd155a1b245528d8d13a62f5c4e68c7d19761b3c3688959013215c440d86b514820254048808900ee01d450080791cca367c36e81ff03fa0fec24f824904361c341eb889b1ae217f42f78a9112de156c05785d48cf72a846ee8aad0e5a37ea2b8c6c91bba2ab42b88ab5105e19ec3618aa10c5e20f404b8095154a0c3c3968d8d155227344e58cbb18fa317442f886319de1eb438988070d322242389c395105e1ad4520808914021ddc3b08ec310861b7436f835f02f209f424f83551f8e2a32375c821155919ee6ee8aad0ae22ad40cc8a95012e024402b86c90d862a94550830f155219ec375924b08ce15d45c846eb9bda434233dc6c9154a15c455a86c315420c3c55486cf0da225646ee8aad03322a5440d8097012a19ec37585530aae02bc05685d918721d7c3b2844310091bae3648aa50d862a841878aa9012e024402b924b0eae11ba2b8cddd155a20f438987770d922a9492c85711542)) (q (ReplayFast.packedGroup 6 0x24407581251baa159a049c7e31cc22a2402b8a81155a1bac41089cb19fa014c54e8093012201dc03a807905fa04b40758107152a00444ac896e8fc72a140cc8ab51cc22a24044881d0a0e015c5408aad0dd620844e58cfd139a318465d86d30fc6014c54e807700ea01e4180885905fe44d405d877703f22a4429d8c2f0bbe2a944b787d11c6208d418e872701d63b12558ccc108cd2a1619e8053150a1f8444b4aa98b3e155a542cab115521d5c5424d8f81760c1a6c5c0df0ab52dd6136876e950b2dd45424c55901a1b725bac199156a025c04a87770f822012542caad0dd620844e686d3012a024402a8a851bf6094a542cc7d19761bac04a809104a6362c0fc915c8dd72ab4394872d24b10cf655686eb0e521cc419e46eb955a1bac5588a851b8d2a362918c54950b38fc1958a89104227344e98c7d17ae2e446c58a8d101a2a145ba4d8b80ae2a040298a9d108621041af85f3226a2a425bac091012a092410d8199156a362c1d88aa510ea1eb46de46eb955a01e403b80750dd629024cdc22706311bae0298a9d0da61f8c02b8a810112024c03b807500f2215c3758a9106562a2440e899b1e020c0c0758107040e2a54718896f10423704008499b8a0e014c54e8095012201dc03a807901760bf41248821044e27347188c611fa625ba4accddd0606081c71846eb8b3e037c79d433d9b1e2aa202bc6eb12b22ac471f8b75115e27a47298057108238f46ee405786be25645588199156a014c54e833d154a2dd445789d31b1a2ab44cd898f0da6022403b807500aa01e402b8831106620fc4b78a8d03921a343178d0d1bba1eac718826d246217441ad4e538dd625645588e3f16ea22bc4f48089109238f440e4e3f83322ad43bc8e3f15511bae5ba88af13a60cf40cc8ab50da6394c43e887b16de1baa729cb75115e27a44e9833d154a066455a86d300aa015c5588d8d155a220455487ab0ef22e44546808900ee01d403c881d1c7a2104424883112de38c41368e5310da1dba71ec053153a01dc03a80790be6178c8018a909b7f108c7b64b7596ea2aa40cc8ab51b7e22043a98d8f833238f455a4b7580a60cf4552872b12b22ac48f28b750fc2225c0fc87591b1d2dd66058dbe92b30cd4556819913de2ad219ec74516ea0cf40cc8ab502361b4c3e8895896eb3d7c5ba495980a6022404b809100ae1c74668842d0b561074237433d948a066455a87d1011201e402b8c030a3a148424689590eea07c419e500590f6209a77ec6bb03b61b7a760c35f06010cf6760833d15593b160448e4d083e10cc2b38a949d8302240cc8ab50e823bf269fc7c71a7d36be3dd8f63054a36f26cec3fb0db936263c18bc2950b07e46cf49e59bea219a2c3ce2d10c106660298a9d012e025454289e50f5a06646ce8a951b123d7c55287af0d6e36bc5548ab10eaa20146c7877703f21b7c41588af0b0e27a45488dc38be63b0a6cec55f033227946e189dd1b39370e0298a9d1b862a040e4863b150a27940cc8a910f5a014c54e8097012a3d7c3ac8aa50f5e36bc5548ab1100a17cc3bb868d1c323b0a6e1c1991b8642145524dc38332157c4f28097012201e437e87af155216a43a99133224e11b26cecaa51d8a370a0ccc199154a27943d78aa910ba1eb43ab8d9c9bc7100c74d4695894612743494199955a066454a8de303321a5454a4199955a0cd40cc8053153a18ec54289e50f5a3b0441089cb19fa0224540859f152214242b1841f1ae53b060448ea98e52336a4f2ca85011227943948ea9155a1cb43988aa515521efc66d4ea9950a3d7c5428053153a27946c48a950c762a943958aa91d8a2a446568dc90b52221c5408ab1039217cc72e8d929bf737ec10c4d898e5202540488d89155a1cb46aa8aa49b131ca46fb49e5950a3b041ca89e5155a20844e98bd7139631746c48ddc9b7b1adc3844d8980a62a7403b807500f236f40298a9d00ee01d403c863b1dce217c73e80eb101a25bc1908e3104363aa46c449e580a62a74760839d151a2a141ca830901122794548881d230e27d44fc8d01131e40148f9cfbf2039461e044881d00a62a7403b807500f2461c6deca9523e6148c6de518790ba014c54e808900ee01d403c863b1b26217c558883512de38c4136835d0ba21dcc613878d1ebe1f7a802c053153a2a5480281c924bd36f64b7863510bd27965428089103a1474290851f1b7a25644f2835ca00714744b74ec180a62a748c38aa50d6e400c556925d152a18ec43389f51a0237cc384821b152a499c548859d1d81499e0298a9d150a499680e926381d60c7292ed003155a2a141848053153a157c80281c924ba27e44c7925f1bb949862f98d62a4bf014c54e807700ea01e4291851b12de2a4431a85df0d1947ce044807700ea01e48f9525d811201dc03a807910c247ce41a8c3f12dd400e0298a9d011201dc03a80792005461e5428053153a022403b807500f23d7c55690039042272c62e9002a1eb34bc7b1502986be3912801c86110ce20d431d896f187e2a52747c77d1ae139de4fa8d011ff136be3d78aa9110e36ba729c35f06ce3b7c5464e318a5614a44ac4e158bc634ec6888ec29bf70254048825303da09426d9c25304a207b410c4d3b8c6a34ea6cec053012e025440488050f1a2242542ca891cc22a145ba8a8117eb16546564a859512) (ReplayFast.packedGroup 6 0x3122916c05324594b9689a830325c70a44970c18f07214b7e14a92dd85260c1a96dc68b215248e296cc05317561dba088c5770b02164c08852d780a60e141c1834f00c62fac24185d6a17b014c18e8723217a1c7a913c215244d3b2e76587eca5ab1374969c5230bb62a342e992d1830648d2798c1bd1e614b3e2cb85568c2b014c30a861900c53f9e4088fe693cb1ebc4f28cdca59b0e7c43352cba5962dac4188b40a59720bc41a8b3ea5932d8c4178b64a57b2d4c836c335158936d60298015003247624b7c433237d165602992130b2a2eac0c6885106011656029896f24264aec2ee880f10aa0e1c89683811c1a12a47c18aff1622165495e92c30d9e21dc43a89730c5e138c3ec801520da06ec33980bb01a20c6c580853b157636d457452c38ee61db415c826ea57b014c2ca896f10aa0e0490992bb1f062c4489684a9070e383436887730eda0ae43eb92b710ee19e4339852c8b2b014c4b788550702484c95d8f8316220e1c7068aff225a12a40c7800f0bba4b0496187ad057e1f5c3e88871257a2c2495b83b9037206d457492c900361b4433c87730a5a371c37c8b070e5616544078d7d0a7542ce16490b28b2b20344ae8c61186627343838b81083e2c342bf85951bbd4b2695f877310361b3c4b980b901a24b161948abaa56f014c00b8015003225ca4b7c05324264aec2ee82eb06723e8c41c92b7070e44b44288e0d1c1212a458a8b3518162cf496292c1057e1f5c4b783b9258f0cac57752c18eda4b043b852c59f4621d441c8fa31b8a2ce419c880f101a1eb43e087d90fae4af44b78b810e5e27344e989cb13aa3a6c6308bd719fa263c29d87090e0e0f5c43b8193143e2a5c407862f0ce60cd4854868b164a13ac2b2903b173a03e406588d511bd4b0e02987c11e061dc443a92c18da24afe15b826ea56f014c95b52bd961620e459d52bb80a61844309912d1e55484e029921310a54ae60298381256f3cac8ed8856a56b014c3ce8eb91a3528660298419206a1bcc37b8a19096e0a4c031506d903606ec83652b389b20fc424648c180a6120c031860902a2175209ecbc1113a030409e88c098831d1462052b1821a0c82957c7dd10f14ab62c586ac975b1cb473e85df0a161ebc5d65235836648d2955c6ad0ffa1aaa954c3530ee50486090818503a14a9e15f82b70edd4a660de9298a54b17a476152a38e6e1c7a950c15706b54a7e3968adea53b10bc2bb50b98eae42e294dc4a509621db294cc1b50ba94a5e1dc83b720a94a5610f8200a527080445288fea52301042d550c18b7616cc0d090c0a51f198c946c7cd10e5042e085807aa51706e405c52898be618ec284882f13ea27cc4fc8e8b1a0231f44c78dab1b42158c761884523aa100c0ba84230f0a48e2943c3a505be0c52942c0fd00f5025e41780971d854a0e1878ae0a503029c0a3527f9cf234445c8527d8452093a93dc2370e3d49e649a89f310d109660f3825897b7014c245848302ae057c0318bdb00f949de5c892759a2229a24d7cc5d1252218c42f85b3055213244d752738ea6168c232527195a60b7c568526f8c621a2a936c6b70be61de4935c50924d3451c420526783720eea92fc5db0ba6060c0b0525d80ba18b292ccb0b0ef22c1a91ac0b302c148c6568920586522ada901c053002a43ea8f2c6b71d75477e7f98ade9e333c6458b85e91669461e26884a50a0945761c785db0ba6060c259862ca2af04142bd513f839234dc6b4513384560c62897c1d303aa06140208132a20b062c1c95103876e44fa880c671192543e60298017003200544df50c588d611b4256841ca1870ac412850bd8372307a85cc04104a1428615e8076a0df043c2bd505b865e2ae280bc32f157d01de0298076a007014c3398f79002e0054906803d00760c827f9c32f158d3e864098fa088f31b3c23c462780a605fc03146238c46017c3134fe7902a480a7d2c0c721712ece0138bb29f3700dc8974f819066416a23cc47924693db65158fe69ebf0ce47c04f5b90664312762c83321853abe41c906e9d430f7c7cd43e587ca3e92700c4e31c01024e41980929cc31b249024e53811e440271fc83521f138f601b91029c631b347ad4a5d906e29726fdc8371d5d379636892309bbb09dc8504dd5856a405a6e3c1ef23bd370605991049af711ac269846e9a87014c00b8015003225e2663cd4315012a8605991569503014c00a8019002e27fa19ec22f16b5024606980b880f3014c6634077802e3fca03acb2116d6407459840539af62a0403c807700ea024482a833d00a6427c5504d7b80f201dc03a809124ad3306406885e812b07e41fd86fa8123014c5508095012208543a88252956b006c1078dde955b07146bd4aa598c236aa54ec3f709192a561d88318952315a4544cc4319ad2a16083831c81c7006c07149598b2611ba45bc9e7217a27aa3f1c82f1a0d1bae5e09100867b0cc455641999d4225a2092c63f19dd025e6f289e081270dac42140578b4220aa029c053195a014c02b85a9150102264198ba480a72ab403c807700ea014c520405581d60042029c199156a39845448aad0dd60cf45428821139633f44e68c6100ae2a040298a9d011201dc03a805500f2207428387e3109a0e0404983030176037c548853d0a760fec2ef896f0a462a5404b831b063a21b445b4097812e))) (q (q (ReplayFast.packedGroup 6 0x508e198942186462be2a0fc32b15d5507633685d3283714a4295807e9407006400a8a03083950660c09234a82f07e412453f5815e4fd2a0ac6dd21b622bc9f4941393d22e42a08c5290a5601f2a07c30f16c1502e02f806107214f361b98adca0f34f3483c940d2816005aa06c1bd036a3572a05c6d1254d4efe4498828a0f34f3483c93bf0d8e1bbca02940904da1dbc39b87490fbd502615d940784ce07daa02c3b3076a005a9dfd3bf20f14fee40d8859069e176283cc01f00364fec40d86e7083a0e3c02f90790ba54fee3a893faa807292441b8b0ea803218c43093d30f5e4f529ffcb0d27fb0ccc55d53fba79a0e3c9fc8017057e1db29fcc1bd036a175a9fbc3b9076e005a9fac17f02c1470626d91c0a7e7081c0fb4cc385b2330a9e6c489279947368e68820a7e304cc09a818501d14fbe1978ae2a7db2b849f5c32f15914f9658e850916594f369e68083010a4f941e053e99602142457f53e788b2110c2bb53e58cda110c22a87d709c94f069e08b18a7c719b42eb53e1910a1aa29efc86313ea3a2c6578821163e2d242f98538a79f2da45b58b23279e2d329eec82116b54f6e5b486e916ad4f665a28b1b1cc62caa9ebcb6b166218ec5a553c3a7862ca29eacb450c762caa9e9cb65165a18ec5a353d196662d348e48b22a79f17cc74d53cd891237929e5cb2f0c762d229e4cd2f10c54f1e366881ca78b225442953c38c762d0a9e0c5f316854efe1c78de4a77b273441093bb95f20c9456553b9870a018a50eca1d12e94ede03184831e054ed63b7878f1e5a4a8691692a0a76706e40d9835ca7630aec1e153af836602cc08c53ad96ba17a459c4db78a5236da9b7c01726dd4eae3bc8d9ea7530e1c3d28854a74f1f0c3e29202a74b1d2c40053a39b5614e42858b24a4fb081c93e53a18e9648929cfc2e711e14e7698585898b1248fa9cdc589209a037c2ab84b31c1a4e66896939784220c1a9cac9291395494e63e893324a5413606f904ca5471b049514fbd827e3ef29c9c18102c94e461c78468a71f19cc9c747a390fa1e8a9c7c67100ed4c5e36093168f1301444d48788a71b0ee43328878945b08dc1908a2d0aea38c29c5c36b012643968728344a713239c0a351b98f9e46e294ec58525394e1e1db83b900314e16115831ea707198c8bd4f79803210d47bc53818772042419052f58fb64bd29bfc3b926f7040c18f52b189161db2516ca2d06424ac49a6935326f600ea516c3b914594dc69b69370a6fb42843914b898d822e229bdc4390e4d4de60869352a6ef043c9b353758562201a69bcd370a754dce23885b2a6e306f427182bf26df005400c89aca6db138c0de82bf002d4dae08685270b014da618e872726cf1f543e99202a6cb1f243e59202a6c723f445d536189164b0a9afc019002a005c4e2535d912e21da9add203076e428443c535984a2093c14582d4a6af1f5c43c535580c6106c2a953538d9a1b2c01d535198fa3bd29a7c59b0c2a155a9a6c7db0fba480a7bccf790a4a16029a5c42f0afd1a9e099812d02fa074c3538872a6932d7c5738e8116ad4d1e1d888789183196c46053458f8a4cfe168880483eb1dc43b681f504dd464e284919310412146428933ea687036c1805341870233cc99fc30101b632e2731c82f0be6398c422863b078a0f4472e8cd69cc717cc417863b13c227ac62e898f1cc54cf61e6868ca67717a42dd5337a66e175299cc51d1aba4cde2e981570906018a99ac81b0eea27446ea53338a5214ac4bc533187063ca2997c33506562ae26add1f9044e00f23d1cd5b0f464ca2996c59d26571d4c763532990aa214c30f912ca64f0edc9575325839a0ee408181bea647082437b5321965a1ebc595531f894e1dca98ec20705fd4c6e42b88530f471e8c896531984d2005a7b4c9270685151e2a3838707123da22a3c3052632151c6438858a633038418253178e6e331a2a2c81b0df2106c2a2931590b24c4e1c2838300c53da640d8063190e3da290cc88b24314c4613681f6a617146c985930f86562bb2985c51b26164c361988ad6a617146c290851f138a089c18e91f901be4baa984c9251bf54c1e1958ad0a60b2eac42c530398be39e2980c87510ee0ae42718014a5ff0d4c95f52fd8f861f1400a4c538b5a282462952fb81a62aa228ccb490bbe2cf2029c0530a3148a60299228a45f014c917521980a6486290ac053242948ae029922a801f014c007495f80a6257a896c0532259437602990dca1f7014c87d4c8780a6321a89bc053226d3cae0298f2aa223014c8884d1b80a6346a60cc0531831408e02990229eb3014c7ac4f7580a63dd2781c0531e05005e0298016802b014c00a401980a600627bcc0531ef138360298e0c9c13014c7044eb580a63ad2796c0531e59265e02989969ab7014c6ad4cb980a632e25f5c05317d530a60298c288f43014c3d04c1f80a6307a031c05300c52f3e0298bce9757014c5d54be580a62f928eec35b06aa06d48ee52f98a1a143c5ce52f78e7a1f2497ac4310e414bce0298077002a006400b803f0e414bc635b872d0db94bbe3c68770a5db014c307860b00c54bae28f85210606081c01d52e581be4b92820c053003241024d5c0530cda19bc4d552e980a64ba4339867100294ba602986730ce2005c7bc89baa44b014c10a9224a5cf0e7c5b24c49911a) (ReplayFast.packedGroup 6 0x41e637386ef213530e63ac8c3920f20fbc1f585290ee64a9c5c983530bb606f49de542b95e60c9c56e540f84ca1dca83ccc3920f251d4976947f0eae503c373873928ed503e83c947528fe1d5c2a8845918721ca4221845d0e8a180c976860f0a3a503ca3b86d1285652041e181b902ba5172a40c081057e3df403e81d30b9202e479d81169cbf2d5c5b28e5f16d550ae976851d29020afc7be85c11d09503e30686030c1e14741ca83af075a50ac0e981372912522ca078b52a91720844e58c5d280220bca28548996d2521e19a8acea90b20bc75254838da251729d3d203274e12243b85481a8560f0c0dc81bd0afd50ae1d78f410cce005ca15547fa0f251d43018c390c1e0ed40e992ed0aa21164221845d08aa0ec41da83b31ea251f400a9203025e4cbc4dd547d8cda1f5c7a1547b8f821dbaa3cc6691e8151de95382650ede1dcc24487dea8eb41e43a88d4aa8e717043b684e30fbd51c66c98b00a8df2c347238ae299033204410546d99160052a35c6e710394276294909c98731d4461c509d803a122c84e5469969a2c8c573913f159d519e3048062a8cb2c842848b30a8b306340c78304a88f0afc439543395fe4fa474d53db83ee01f29bac335157930e683c8c39037a1704a24937517264ef62718018a6eb41e461c85c1289206f49ba92ed1ea20fec3948757078218340de85dd10e219b44ef8015256e43e435a8975004220cc92353758966352c925801f1c02006261ccc3920f2110c1fd845908ba1154a2c851d0c06154430692ed0816511c9ba9467277e4ef415f83c09ea3098c00b86d11ea14ef62ee83950e523d0ca32807905624a9c7a486b5049207e49ed940328664ef29bac60d0c0614743a9937528cf19e4a335447a0f25164205855108aa117422c8c3908860fec3ab9446a8cb3d0c7fd90f9002a4adc4dd897528c700844198ea4a88f4bb430686030a3a511ca31946510da20a2a32d2ed0c1e180c28e8ffb28ca519e0dc81b528b951960e983bb026e512403e81170b9202e2a31c60d0c06147444b8873057e0eec0da85db0eca2efca30c67900f5517ea288b66a8bb02e403d54478bba1ca41dc83b7288e1d04a2f87d727ee5172a2fcf431ff6517687c8015256e350c010897528b720cc35b9246a88f0edc1dc8995103a1f5c3b29446a8b30e3c6a5801d0a524272a2acc8f160d30e683c84b3088651540de85c10cce512400c920318721072a2ac52327cd4dd61e08891057e4dd2a29d2350bb5514619a8acca88f005484ed09d0bb54fee4c1833513754ef65a98b67248e2d829b8cb1916ee2d4a98fc821163e36ac597509d830606d40b05079a77a4274373907921eb41841c18385069a4c7c0315079a13a1b9c95393bd20f20e54394937121ea06f4a21874d081a26b44df882f288d43d69b8909d0dce4a9c37793bd20f20e543948db71796512c03f89ad137e426c39b87492082350c01087af21e94dc684e93bd26e221c4a2a85cb19094dc69de83b50762427437392a70dde41e46db8bcb00fe270484d832b20814aa69168304a13b4ef4954851d26e221641c18385069e42740315371a6e24aa4a0693bd27f65144a219079072a1ca4205897500fe26b44df944f0ea61d04010830f1a85513e4d689bf105e01fc3179452a6e34aa4a0693bd27f65144a21907907f621bc438866d1726110c03c91bf1a86214c4ba86b726e243e4a278974a8a34aa428e93bd20f20afc15b83ad28a251540af848306b64bec91687592889515e57b832315c151169979421a8422b8a9fdd2a9281a4ef483c83fb1b6e2f2c99c8d5d00fa25d403f8265069e216487c93fb135a51143b786b50d92350c18780210ea6513c8205445935a01f403f90f9072a1ca43d6945721ea41029fdd079277a2f2c6db807d00fe50341d8920d06564dc63ac89baa5534ef483c8395071e4fe492492a928a25154438937109c60064a2293fb0ee60d3442c54458c5e1ca403f89bf105e5114a2bc7530e821f7aa2ac76d0ee2206c1a985d8a8a30afc5c9807ca553174c2eb881b25514ef63a893bc9ea714ac7a98014a89706d403d852b0ba94ef683c944b281a4ef4a288853287221bc1e05451a77a41e4a25940d28a20f02a29d3c9208151469de90792896503428e8ba921f241e4a25940d277a14745d48019002a25d403c803f237e350c35b83fb287221bc22c944f105226eaa27c019002a1ca441089cd19761b743bc8757004150e628e85d527ea11642ab53bda0f2512ca06851d07f60afc953944917261ad4241807d08b2155c9fa8d5d277a14742ab9439077951365a98b69281f2d9ca078b5aa87302b415d831ca77b036428e92fb05620adc39483b710de214ca1c81f90eb24cbc5a98ae30dc232ec9de544b871e4fe4a248a032836174c70084e3249601849604a03871e280c00c85d9083a206c03092c2a8930afc7be92c0a88f26b431793c9137551164dd93c91359510e00a84db249314ac9245441a85e2da29c5c2d9271550fe1998acca87b2c243d78b0aa8772c3457182d9068950e606c80d7071a0a5c03154379fa22b92a1ac54b0639417e16c905ea86734bca005431810a0eeaa14c583285150b628e942d0bad50be57e832715cd50b69fa8556a857199c00c801514f150a62bd8e852406043421a803ea84f110c2058c39021a01f2a12c0150041)) (q (ReplayFast.packedGroup 6 0x52e6a58865b29b21752a58c4890cae174a9edc76f21424f6c3ef54a5869252661a1819f029151fe5958dbb158d4f7e1908077214a00f2821c34920860d129b3c15100c54c0641994b0a32b2c0438a8e46a24300540aa94cd00c54476195920c874b1d441d250a584620c8253ccfb315351c5659385f316250e9653c8081074a1c5440d851d071e1dcc6e3852b00f607c4a3f845d10b21d5c8f58248a1474d8c100502ba39a05dc74d4a798e2a147420e806100be0e3c295881b074a51fc3b6877314f24b0a718c2df15f1280e5408e3113fd1c561d2947f0eae1c5422c845510a6280c44a865b22421752501c3a528fe1c54835838f08b2428c241885908ba44b433785d5035606cc09a90628e2b0e94a3f8c390e2a280c42c885328721a6432b88cd2926062c2418063225a11741468291214a42841244a038e2a0e94a3f8c39083a0e3c02f845908ba174c2ec9493246a195c42994c30d3e40aa38ac3a528fe1d5c61c871508b211742218a0310b210548518853287244b49fa8895228621ac852d4af14ca0c6ca10916725f64cba532c0ad0075280ea3f841d071e017c2e985d92926058491a8a65003619b450187d92932074c815c12f1d0b4cbc57c8c4b86522b2a38ac3a528fe30e47a594c7287211642218c4b26ce19f21d2c75718720fec38a881b0a3a14ac6a5841d08aa0e3c02f8061091e11643b68773284e4b0c0f88a79074a196ca6243a581060e943ef866f26b931562f98b44874b1eb4291851d0a0e1ca43e88319279e500c62a8b0d16ce4f2c57c83a527bd3156a018821139a274c4e58cbb18fa3a5462e885f223a21849e9948d21b21de462a92090fda1b944218683232a05e413e902a94f3058498c84e30bad1c5653c94750e2a196c2ea845908aa448238ac75714f23a1461c87292602195c38a944d143a18bc1fd9133214a2082a27cb1929722c82a13c76d05721dca38aca791d0a4c0432b947518721ca4a638459082a509c00a9203002e4adc9b7944f074a1c544e054278d921f54a57876f04be52942ab530194f251d42e99439071d44765838ba715e53a16a3a86590ba6175422c8455071e1aac0d5943894f31d5c61c83fb0e521d14742862f223a513453c81bb10420c6c8524a798eae1d1422c84431d0a447453283fb0e5229e452c867d010a12243b687710da2371c137828726021544a495301a89a537c2ab83050bba534253cc7570e8a3a1488e8a79289942964e689cb214a32ec62e8e5f26021ebc57b8a5d16154c065848a5d15e942964e689cb1976317472f940310bd29e63a28667143a11642218a65082a117453c855725da17042e194ab00fa509c05c8101265d29e63338a1d29924c04166825f0ede0af453c82050491287600a8a1c9cbf2d5c8528e5e943b43e46a18017143a4dba980c06301ba4c02a64c6d114f14c06a51932e94cb352c20e838f00be01842ec906b246a299400d857d14b219f43b8808504dd44763a2875708b2110c742845528fa30e41fd872926024474a6454e59a7a527aa64c66f161a2d4c4d58b6716b62d84a2d87d90d6e1de42ee94af0dba155c4dd88af01b227a40498ae2a23b1d5c3a2872918721164742844308aa51f498084150cde0feca64911d0bba4bb42e094e329a243e2a71c7d91ef9447639487570e8a1164221845528fa3a143378c3926021054a6483fb0aae538c0318d3518720fec3948cbb293e1f64166825f299a0b0411594e528564474a74cafb29cf0c9c572511d8ef24472a72caf7064e2b82a4fc015293d538e06b8821139a32eca4f87d929c352bc03e54c987f653242a894d525d953262ab80d901c2018c41089cd1976527c3ec8ffb00f9527e87c8d43002e25d4010877925e14c063378d4b083a0e3c02f85d914ca51dc3ec8771112e4c02742c7570e8a53248ae8415088611641fd8729293e17742a892ed1d0a5354a2694d129bf2c3c5b18b3116ba2d2c5b588370f5e18ec70854dd840a07daa6dcb0f1cf22daaa6cc0810fbe5272a4fc5d30912155ca1c949f29af02043ef54d19042273465d8c7d29a153561088302a9a72124422883324b15346a678a05160e31563bc8c551d49533e5858e4715c153363ec825f0edd532e0ad807aa8b72c345a98b6716b6516c5b054c98eae30e49ae53679dd61b247a58dc50cde21ac8df876f056a2a02625c6c91e9615dc625866b24064d9c3b7872704be3752a63c6c91e96352c20e838f00c21dcc8359319258553162eb86ab03560582a61d13321f553065ca8092a97f084417f54bd911e1abc0d581d0a9772bcc1878af6a9732c741878b1aa96f0a1c18254b5873e2ba2a59d40b05fd52c61b5834894f315f40568a78a95f1b4498c876ea95b06ec05c54ab8da2098c3b9549d82a2056ca4e8062a95306cc0ad832103e201eaa53c76510395296031826f01ae01f2a51c57d2943207408686d10075524e2e994930bb1527e2ea94390c4e02bca4ecffb00f5526e9fa8304a9330e3c50187710bb20ad491a8320a92f0cac574527197b249c2a4ac31b063200ec1189202a92706dc9fa4715903a1c5419054919bea21a287dc01521f601dc190548f8656508c568548d961e0e9457d548b88b21154354542d8bae1aac0d5942ca9130e745835481873a2c3aa3fc60d1a9551de00a8160a8eb180c6a5545d8c5e176a9dec65709c9) (ReplayFast.packedGroup 6 0x180c2a94bd1a2464bb2526c06124b9216e45089088dcf0a441c945bf8d8a1b1c01d44598a5200640ae85da87df1d141d2c3ef18721b9c1d28bd114990e961d285bf071e216c259841d0a520fbc37385db17d6184c00e845d08b2492c22185dd07f61ca45269479281e48d40b081ab17262eec1438283050a1eb417f94dd01d204bc9e794f595c650ce1978acaa79f20844e98bd722e23b546de517196362ddc5954a4d874a16fc1c7885b0966107429483ef0dce176c309801d249629340b080832a4a0e942df838f10b612cc20e86e717d6492c5dd8287279d29361d285bf071e216c25986e72a062faa373c85b09660e942df841d0a520fbc61c86e7149a45c48ae46e7874a16fc42d84b3083a14a400e845908aa0e3c22183ef0bba30e41fd872922ba176c3048a4d0dce54340b081ab0d622214a7a943328b5293642d84b3074a16fc20e852907de4574304838f0bb6007422c8455249654340b0808303561ac45269524aa1b216c25983a50b7e107429483ef22ba1824031838f2a07492ca0754dda6e22ca2a4dc37315c551ae31d8b128b7f16fc206950ca0f30e747db4bd5aa062da2373cf250d4251e22dfc85b096630e42df806302ae2f522dfc6e710b630e42df43a58eb20e923fbc7c117250e961d2885b07de30e43fb86030c1a4d723fbcc39074a0fbc3fb43a590b630e43ab9079081651ac1d25475844a5372a35c60d25da16fc368912302be545283cc85b25da30e43738413074a16fe2df940e930700fc01d857e8b7f172489143ef8b7e216c2e084b328d60fbc334866728ea1d343a0924b2a490fbe1f7866f0cda216c2e084b3293641e49258983083941e683c85bea9370fbc42d92ed0cde19b461c85c30b82448c1d294e300310fbea3585bf10b612cca4d83ef14aa51d4925874128e551d642d92ed0816216c2e18c392a4d0fbea4d885b0b8251d41f794270dd5526ea3585bf10b617043738735293629643b65527a2460e92a4dc5bf0e6a1b9ca35885b0b82549aa35c7530b7d4c7e5a59275160916fe2df83ef003e216c2e084b307f61ca45c98bbb2382509c3d686eb29360064337946b263e4b0c02e82870c5a4f3c3a29524a79f293442a531f8cde18bc2ee826517d64f3ca7a882f10be27d47458caf263d53d6a7a8b66a8d716fc42d85c107de509c8e080190cde18345dd92ed050a0a1c132855117261eb431785dd0e520c1ca35951f96ce54761988ae4a8d72924a7e89e713c232bc62e882110be2da22dfc85b18720e942e185bf06ba51ac13292ed1a95526e333866b00311bae32b865b00310a7657885f315d509ee14e827b0dd547a68f4949a90b7216c1f783eb21a9541e1cf8af8a95b08ac160480789aa138c40350d58a5241ac8e18983a84e00624bcc8811ac1216e3ac8983074a25e461c90d52a62216ca94951d094e52b242dd5072a5e1d5c61c83a521aa54c41fd872910b637fc42c92492a55216ea83952f0eae30e41d290d52a62260c1fd87292386547c92495250eda21ac42d952aaa3f30e41d2951f21a954c66f285cf1aa554a66ff92492a5137fe2e78dfea95b54742e78d5306ba09941358063031654a4a569442aa5326eca948990aa3f173c1ab551daa3e17629edc66f02be2fa4a2150d5aa0e260c1d289791872174c2ea93372a3a1224132952f0eae0d54132815d17960a4486a93db0da2545286ac15d21aa2904820552f93063212a96c225058154a601d803d064e0c7c4e0552382ba0d72a8ec983074a4cdca8dc38310b1541e36489831039501e26f84e30e4d098613081f693071d644c152e7a5ce2bda4c1c45913053ca61cf8af49ddb541c58e4e51903639424c1c51d08ba14ac283897907f61ca477689bb1386264401d91cd018e4fc44c14eed874a30e46f285d11aa525e61d28c3912f23ca4259855125da48b477692a89e53116461c83a512f214742ab80e1082a48b4794806292f30e9461c89792a36352a4bcc45912f1394600b8225280d25e61d28c392a3a492467983fb0e52548c221952d0ea61d04a948de52a2a51e44e1897912ea00844df89bd138a1adc3bc8e51239154a69248cf322e254a2a96c7450eae548c1d28cf31872547492483fb0e523794a95c9bb00fa01fc03d94e4aa533794a8a5407a80e005a9f0c65927c1549e32b95258eda509c3ef5523874a30e4a8d55218bae547e1a88772aa371bbc20b922d2a355476253838f245a1bbca8dc35506ae4aa41328626aa33407459555179baa1dba52ac08514a9545603e807f00f62872a89c30f160d08de11b8318aa230c8c5744e33a84e470c719550f972a1b721d2c759074954363a683a4aa17315458d55098e2a2cc2a83cb630be62d1a62acc5516b945c64419170a4eb49d4647550594922112a81cb0d2a03323c6888e78a9ff1ebc73c54db8f5a536aa7eca49108a0d9c588916915a550cea199051104153ee42283671ac62b4aa7cc36706e62b4aa7bc103240553d65908b77166153ce29186550ba553c61978abaa9df166c91f53df8a564f7aa76c0b300753ede7db8b10a9d72c3c58285f315fd4f3e80893cea9bf0e7458453cba7962da2808d011164551c673c8b0f28e22c12a6cce79296a2182a68c0dd0aad470e24491c2a9930cc456954c786622b9a9b7d2b714d24dbaa0cc655283153161958afca833148c2ea94190afd))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4201840118c23a545eb8c5d1b42559cac88bb7259220bc3d790d919ba2b948eb8bf9019235c444d821d11852ede63e86b7223624d45578ae505b62eda7a0d44d1042162c2af86b70d0216b44e689d3139631f45eb8c5d2ace52f49648f41138d52f688d8b63155e1ebc4e38cdd10c256e442f511b861e21141b98ae083a31a043ab888f0ea2513439481d116b22d3c5ae8b1b105e3a942ee85fb29b60f1e4178779163628ac5358aa310422cac4e689d3139614246308c7d1d2a317465195711e26446c3f687f50f6e0f1cab0886283a31d5c4478751289a1ca4a6e81d116a22d5458387af2a020fd42ee94db165115e65b194ff161d07463ab95ed0d6e5374a01888f0ea2513439485792812142441089cd13a6272c65d8c6118fa2f5c62e8ca318a2559caf7845f297252f4a5c95ed2bde500cafa81d100c552e60c281870601074602e821103a248a46ef801d0a5652e2afac5090b4a01040e781cd0d52018c27b827104220bfc181828d017609246d0853d043601dc24f8cdd053208ac5538b632ac22982af7c5dd24ba36841088d7c8af31d5c4478751289a1ca4a6d85791041536e2c584498a461aa422485768af3274c5eb89cd18fa1d5ca6e86b72806177492e94db0422046c2a582ff0af2259420f89c716c5569655d94ff1591536e92e85dd0eae223c2c595ef280627344e58cbb18fa31741d295f10422148ca8695a505fe48a44b294daabe32aec6478acca9bb1d5c4478751289a1ca4af88b5116aa1ebc1fa94dd16510fd64178b190a1220844e689d313963a5462e8ca31b4e217c7b183a107e95376291858b29ba57ceaf7922eabe31adc3a887290eae51344478821139a32ec1d28c612bda2874a0495f12be648b41bf94bd89fa120ca5e55f3979636dc98e9514abe31774302925d1b4248b46c7c2111b1d5376108820724ba53745e59514abdf181427e86a8abdb2c741878b20a8132cb41878b30943b148ca8695ed1796117c2ea9337296254540d5837d0422287436894091dbd57b6302925d245a52faaf5c3352a962b3aaf4c59f247d4e7e7f4939f1135579e20f8ce0abcb1e3cad054a5800e0b940ee94a4abc73cb4ad64da58ba636942eb425d84ba0d52af0c60d197d577e2848aeaa217006488555dd9e5a1f147be55db84ca0d6aaecc1c90195575e58282d915b55756047808b0d25574e45489470ac14ac63c28d9f04fa3c4a894cf750a3a4ac44dd87911e5a122c9769128aba30cc456e55cf94d22b4aae6c33115bd572e56f95c986662b1aae3c9f314d157162f99274ab870d7c6c755c18bee1e0c76155bf9b7a0a9443055958f225652adec51d0aa556ee1be94be86db1e141b68f12ab730a9426581a70ca156de420809329d556d69e09454ab67441c6b855ad8da2492cad68016ab37120cacd55b1815e0c02ad7c1f91b1d4d8600f86cf26c156b63e294aea9b7536c7fd55ab807a0922ad4c7c5002d569e367848b13a156964c180d10605568e6478b0892e7323c4b946af82ae4974a9d81870d5d56862418de4ab3f120c0c68062937b270c2f989bca517519c9458014ab3b4a842418772ab37476c031559982ae176a950d2a100c5565e1988ad4ab2b0df416982652b27084414b558792aa561a958cf7513761b3c9584f758da23dd25dbc2dd176d00b61d0802cab231ee42118706ab1f19e44c1558d9b7a562e10d8318ab130ebc1d69040ab0f2e6427881c50d1d4ce69769338aa1b1b3c245950cab0b0cd455d5583a45a55d2ac0c78f090613fc20a860b097155fe4e689d3139631f4ab48bd718ba55c46d7956eaafb0b9c7cd557b897e1c1a9dcd57526624ee2abcd12d10b155de4a984f0aaeb0d5c1aa81572ad555ce63e95690059443641b910ca2e32c6c20185fb22e155c63c283751e25276e36789daaadf20bc31f864117322f042fc8377108955b625186dcaad70994031556998fa32ec3c192f1093e3b0aab3c037006a1c327a0c41f1e8155965f59336aac71eec9b8c3a110c1381624184b887eb31f4630882f1632299c54f8a272ac217ec9b884a110810dee1bd83f4987314742cb8c38874b1ca41fd8e05074900b62a0802caac3193c5cc8bc12abf17f48bb8844aabb100c3c186dc8ac3132c2b083e10849556e0d5817d03a148463019210a96752cc914555781b24632aaad5552aad55661989024aaaf085c5f59060aaab0a443c986c3041e44b424192c2aaa739e457f55519cf22b4a6c3c79d0c0e361aaa7c5fd0bf635c22bcc5230caa162c2bc554d8bb6060c89b554b8b3e2e12888c2150d86444437c554981fe00eaaa3c6bd0e0d2e1628e8b84aa8b1604226857aaa4f1474a93521da43a2072a93c0e12a4d550e0aa85d48e2f249c4fa834310c2095438b554186d60b641a1553f8a3a180ca77553d8dda0e92a9dc5d70ec60d6a973cf29259220bc5ae8afb0f5e4b32794c86310be4b9c3d78f28a97b175c44786a90b4a52f2a83d50716d154e69768d5ca887510c5e555378cda4a32a9ac3af075a005aa99ccf3042e2faaa98c52b137554be24583f90eda1384a9255299a262182a93d2ed0ab5543621583f8aa0729942ac54dd8baa174c0ab847f00c5519e0af8bcb22460d5c2ed92ed24ba063c254862c88bf1abc22f86aca0830054820516d8f8a45b29e7d2a71e1549763029466a49712243e1876c9873) (ReplayFast.packedGroup 6 0xfbc8b88c3926262c7c586883705b239e44fa8df311e6271c284841f28322cba558c7571daa030455888951dae2eac30988569daf21540604ab18eae2d845ad87af0082030439486070b4a3b5c3bb8bab29ba2c3473c89f513ee376c6f98e95156153760ab953b0cae196c82094bd84d60d6a76bc0c10c0e216276ad2bb2ae63b543bb8ed72b992aa628e8aa89daf4aec39495591b1a1ebc020872913a63a545eb87ef1dae337276ac7571daa2254a5e885301813b56ab992bb29ba1694ab9953f297a010495d80c10e520fbc8b893132b9a3b541c5957f839e062c09b4ed590420a3414889d317ae3b5466e5573a5761d5c7a0556189064c4a805c35f22e24c4c585883729b60e7416c8a69068a206c317900aaa7f52f406087572a7e225442b555983f25734aa5c6b71b3d54fea5e92bb01821d5c7a0885929bb1ddcae685a500821ca4a6e8820a9ff037446654dd8f5e1ca44e689d319763a545eb8ab18fda139c39486b70f5e0e9455854bda57603043ab872917d652f4a6e8383051a3d040208249043653fc4fa8df319ba5732a7fcf412ab253fc73c8b08a9ff086c768ced119b953763ab80c10c0e22543098f2aa9b720dc1ce836105b21c5aa5ec7570182181c44a8beb0c260a4479554858a460a9295dd48516b61d5c5b087af0d6e03043948e11112a181c91b805f257655e458687771cf227d46ed86df03f24b7a958ce112562225279cc1571e724a82a42c0c10eae38dc39480c11042272c62e89cd1976181c91b805f2af21ddc95d92df03f2081c6cf8c2f101a537c99988630c5e36dc2ea815523b14b7e1c482fea577181c02f9579071201740ab93b9254254ec15b826d0cae196c6da52b1a35248de3038bab07de45ce8b98858a353169406d81cf1e7545ce3039213225a21348b8c4fd1c09446688c8858a2370e0467991198602036c5d54e37912a3842711c50508cd384695d921299db120c89695790eee1e6c6cf862718410f1e4e89338818303043ab8751289a531c06087570ea25134a4380c1078e2d343a88b5716be1adc5b5875716ca51343948ced10424eac4e681f91976318463e83a52a962c8c80885f30a76570c8cb4ced8e5233b469a4d5ba5be4bb2676c77916be1adc65d8c6118fa32941d281f9209a2c8c2f9919710820d7c4078a1d979a0c1a1e3c7570ea2513439488210eae03043a8944d078e531a34ecdbb15f90f1e0608a1d16662dac3a88b5716be1d5c5b289cd197632940fc86b7074a272c67e8c7d0ef251344478b91078e2c445919011290e16940208ced0c5e3fe42b180eb083e1a7409a4ced8b4a57ca5dbcc7d1086150449a83751176077c47e8200943b1d4406089cd0eae5134a6387510eae19540608b5716be1adc65d83a516d62d9463e8779111e2e4450e8b1092fb0c3c5a344558d56115461c43f580a225f430042a58a5214ac6ad41d190c224d415281e5246d03063ab8751289a1ca40e880c107ea2d445a78b550f5e20bc70887af16862d545338a9f144e20844e689d3139631f474a8c5d1b4e3d8c1d0956f0efe17dc76143f58e520fd45ac8b5d168a2edc410882f0ef227344e58c7d18ba55c4761885f22e6218c2fb85f90f6e0e8c7b64bb7968a2d745158a6b154620843bc89cd13a631f474a95711d861a0c2fb87ed0f6e55ba1fac3f52a3a1ca441083f516c61ebc4e989cb17ae317466e8579043633b43178bb710cd33b6add933887eb0c3c7a0872910420c3c35b89cd19760cd41d2954b159103060e887570ea2513439480c107ea2d545a18b1915ba208463f91a887eb1d443ab944d03a2030467687292bda0fd4a8e40c199da1ca4060862f1c6e2d445aa87af105e388a71bd5ed07ea2d8c41087af13a6272c5eb8c5d19ba219c10d8bb699db2d645a78b5d16363154a4240c18e5203045138a9f14ce2d445aa8b4327821ebc4178b81139a274c4e58c7d1d2a31747618da71ec6217c3bf83a12add030639486b72bda0fd45b1882116961ebc4e689d3139632ec6308e9517ae317467e83a5138e33742bc821b018201d49eb80eb25ce38dc43340c184362d8c3d78c2b155e29dc51b855f0a462edc433886119da1904407950d018217745e593372a2a08441328e3d8da207da060c53b1d3610042128943128e250445482c7043a1fbc44e877d018235c25dbc395073e112618c8afa87eb0c3c4178aa7145e29bc5a38821139a272cabf8c5d19de11220e8c757111e1d44a2681d1078e5734ae8911b2a390f1e2cb86030a3a54fc466855301c2115488c41d18d021d5c3a8944d0e52074431786550cae196c1fa8b59169e2d748b883c687eb51345db8b5116aa2ca43d783f4976f1adcaf69409104227344e989cb17ae317467e95672b224b9c7fc80eb08924b24a01882f19ba43e410d83ad063d112665d8c5118fa1adc42f88630f5e1eec5538b63256255ca0e8c7570ea251340e895cd03a21d5c4478751289a2edc3948b5116aa2b7441087af139a0fd463e8b2922d2162c2ee8448976f07443ab8751289a1ca4af68bb7281238f4417951c9c7b1adc41089d317ae559c4e68cbb18a2272c62e8509126a446c5b18aaf15ca1ebc4e3899d05ba218442f8421113a0e8471e511b861e3d061988ae0976f1ca43a88757176e223ca6d4bb78d6e51342ee925d04e23d04a04850910422ddc4e689d31396)) (q (ReplayFast.packedGroup 6 0x21ca0d5c60318da522c22f81ab0aa9114622888769e7b3cf422480c1299e1f5cb1095f590ee0afcafa54cf8eae2654060538b891227c279ec4490eae0304394887710e60afc79e8821139a31f43eb938b2c2a0cac14e538ba70e0ee4a674f3d81821d5c224887710e60afc39487d71e7a06d41dc8d5d0bba585441046a38842303a228c2bf0a4657ccaa28c1f25aa480a224c729104211445aa80c127161a8c39489d317ae2d7435b96230f5a21b4384821b06561122b11c8792c424e341db90f8ac430cac57d44518eae1ca4228947996b22d3c584877908ab3a7c5c8445181824e2c22a86a30eae1ca4228886d28f2208287dd0fb2c3b040c18d54798fb21eb4340885d0e5216b44e689d3139631f45eb8cfd28f217fcb0e8a27153e2d445838b29163251544198ec50a1215042fd85dd00a236dc4c2914b03260c6c0758ff92c3f4744329561d8f5a1ca4ac6547993a62f5c4e68c7d0e52148c9f3858b2a1a5514a3c914b021e107c6718bd8ac232f3c14383908bff2f644e696110bfd2f661958af28bff31f465d86b718a217fa228c0c12716115435187570e5221e42288bd91041586eb0b81351a4e0edc9015617835e06e409a4bd990f21a044e68c7d2c2e2f64a2a832b0bba2bcc6db938d076e452a5eccc7d197616b435b8c512c2617746db8bd922960edc2ffd61b18fa584c5858ba50bfd2f6663e96130bba1adc2d681b507721754283893517b217fcb0dd3fd2c331de45c845ff8d6e31f465d8b0b1516496465288430bfe4bc28a5d2b722962e42b0bc83306562ba49c683b7256d1146060852327ce162ca8695f32a8a51e403c920308a20ac41db932f291e260c1038248ac2b273463e96112c272104422836724b158464199496a99f005400b92b7229626f4a67514b802a005c8a58974ac1f2d645a78b092a161de4a67c83310814ff69f28bb715ed301e2418c0688ab4e2c3018c6d0b2e4ff40d58454a7fb180ca1c538b8eae225a79ec019002a4adc00b8975004220cc75285dd2871113627b808309ca4f8c6d2844d02fa1aaa68bc523085e3cf22aac51d0c0631b42cb93f50aa91a8e06084890fae1d5c04186a3277a27c440d85db027221e41ca87ab05260a543bb8729112e13dca3e8d1705fe2d7456f8b0910664e2a9dec05f096e369268bc08501060eec20f889709121ad440d8ba90bb6182491a882113a62f5c68b46a38eae583c24480c10fae021404187290eda1dc440d86d11b8e09bc1438ba90bb601742ee8a4d0d4648d49fa93bd0d421a94aa2830508a204bc41089cd18c231f4af89611299e28149fe561196422cc46b58ae4ac1f030428e8ba90c06225ab06c3b500f6519e2959466ac171b0c9255477835605f4a3b56098be62c6ab03c1810721485e3e0878b242d55064199540ac0b35748c681b527e9485e36192a70ede371c37c47a597d61e9490b512993561f3c1d9912917a24f6a926d24d13cd0f1e24483c6ac070adc97785c1197d5806796924aabff0d9c4198c7d124a2e441a18777201157f61db9040976f0b7c49a45ff893e09f40bc85ff0a622edaafdc017003225d2afcc7ad268d2f462e18bd0abef0edc43a55f5877243e2af9c66903725512af7c3b31eea01f2a1cd4392ba714742ea93f50ab54356367848b21a93ab640d815f1d5a1c4a462c6d11189549e02e9526ab9721d4a9b93f6ab932124421883329d5570e3469236ab732e44a7555a58cd221ca4edc52913b555fe5989509191e2c02ab9c66f289555660728300a7ff21f470852ff876a501400c92bb802a270a958c101007548de6478b04a2e321bc97f85da930719a42c9898302025512554c0dd15510a6e5eb8e950f6636f414d87eea19b030c5d940c181562da4a6380c10eae02ac5b492b1290d402ea49918c815702ac3a8875701822d4c8058e3715ba0cc45a950ad86662b12805d5d1246e46a483641d18d6e07425d3cbab0c262ac65f2885683a330bc5d986dc815702ac95d8ae3156250ca055d2bb01562b7c55895c881571ca406092bb156207443bb85ad175605a480595731b1a1ebc35b89cd13a62e9c65d8e9517ae314461792f121b21fbc3f690ad2ace271c66e81fd03fe0a6c2758051117e22ec1eb8f73127e251c48188a10c8210142128223018602aa5d3c7af139a274c65d8e9517ae314461792f121b21fb44e381ff09322e9a805c335156d2e9e25f90cc83a32ac495d95cb0e521d5c06092bb15620fbc0e88ba722e24f125d3d3c5104227344e58caf124a317442c931320161ebc5d39550a017402c57041d195624aec06087570e521adc303882113a62f5cab389cb18ba3a544e688951f9a3d04ad287af19ba271c86c832f03a12e9e73c93fe83a3573c2658adb15a6190441b90d7174e574c0e853fda7fa2b4aa9fc2650e253f36308931310a9052e15a81f1047102ae20182d70d6e14247e68cbb185e07fc5d988a701ea02ac476901d029634040cf89f510cd3f3641b8fab1f9954ee0af807e9f5720dc7d554dd9fea2eca76bc51d1dab167c2a94ab1a57603043ab8ed516b62d845718ab106be3b5c44a83e117ca53721f0c7af0d6e2b8c5398a33161a20dc1ce82d91cf227d44f98df311e6249466e89c707c250ec1a180a903c60a7c45289030646088aa6ed313283318444294ed78082169476b957f17553b5e30387af0d6e) (ReplayFast.packedGroup 6 0x183460c44638f4e5062226d4f32a9a0f6e2e992d10bb506ae3a881ab089a1d5c06087d907b6230440d85290a5626ec6768e91040e4b7c5d582ff07de55e48f584831c0a1dcc23181f104913a46571962f284533b65f585c50f3652aa460c3db0356113406087d90fae4104460867919da49aa460c3db035611340608ae311822b8c3ec87d71d224102935cdb729961752866c08704913a462ea929903660c6ca1148c1a846184c3ec87d720820ee4a2943db8356113406087d90fae41045ad8b530d6e1d5c5868b610e522d9c419877917220d9c4f389e12c72376c4918ca50dba0f6c1dc8877112e58cc06087d90fae41041dc88c100ba514a42dc53b08bf0324866444d8eae06ac060844d10b6206c294852b27e626ec22f9625040e4b7c5d5445f95c60cbc56580411d22117ca114e9190360214244845105aa1dd499a8dc70491216e060926b0ba6120c22685d5175236dc0d58c1910b63a445d5884d02aa26ec949817f040e0c12949c1ab018249ac5d4845f28413a46a4e8e912081216e0d580c1089a117c241875f2af2508222fc45f10b549ae2268beb0f3606ac060929308a25334820845f24d54a4e2268beb0f363fec30981ab01821b3c4dd848524d733b4a104485a2f650e422f916715c641040e9832f09122b2c2ed80ff27ea3c02226c1ab16b62d4c35b875716c203045b38779090a206c2838873161a2d9c4198897172211344f389831c6223ca242c1ab16a61d5c5b08b670ef22c3406084851752175409c89831a2e2be2872c5f324d5345e16f883306ce2e441cb90e4930726549c6885babfa21e2242c1ab16a61d5c5b08b670ef22c3441987290bba2104a2d89e7090a260c40e43db94e628cc57c82df072e0d141a188f303ba09d41ed80a910b5260e1758b6716a62d6c5b08ddb194a07e41fd8b0d10661adc5398a3301821b44367887310f226ec44b96050132497458f82710802260cb1d82e52525260e06095451306152a242cb6716a62d6c3ab8b6110661de42ee884113ce376c65289e112460fec35b80c115c60b640fe94cf18722c7c200963b1a2e121482082992c6e2072b1dcff7165d58e616387b31c6958de5398a330da21b3c43c89bb072a0264aa088a1121209d2106c7a9041a1be2b18d4f115a558a664388590df20a441c555f3842a0c0aa53c0d100f550c60419430a2cf0edc43c4485abe63b6222fc3b910f11126041801d090a05842ed4341a0c21754148818100c506ae0d583412a7a1e4c36184490df22fac9b08215041241841c581810baa14ac8b34341835603041a0887f0c0e117c8bd87d70fb251dc2eb8db58eb6474a1a0c0c106821f643eb87570356529c40d85290a5658a4b188db500f6081c96f8bab05fe0fbcabc838723d6120c702877308c637541244db5802e36d442c9579071258d62418da4ac67148c87d82a4ac6303040d583410fae1f64a5396290a5614a4a47962f8fae58bc5d5875b0bae05440c094c310da215ab17c85310da58b618d899b007558a6295852910362fac2e2879b0ee652ac6e3828700f60bfc52054a7868258a4a5385d2ac5306ac5f596292c570e1ca5f562981820d043eb9629291e588c43b56298682523c0d580c110da184ca29c81d0eca514c18d541795d62b446b48ab8868303040d587570e520d0440d85290a5621e49f994172c4a2eac8ec820725bd5896abc84830ed9505ea0b948eaadb127cab65417a7e620844e68cbb0a56148c294881b076e0ee4b1287770f3646f419882a515ba2b7c02086b7282d589e56e86b715bd505e56e89910dbe089ca0b562590b21dbc7a69319050e09ba9f9c81b17d617144e84341818206ac9f98340a8733844462887917524f9e1db8f51877201e4720d20306390d061a0948e9b730e5c9064341818206ac72089cd124a0d04a1c887310f20e541db83b927ce36e42ea8ba902724a5c82f92b69b7331842ee8beb0c26212c84e8f5103a60cc419a8ad515ae264455b8da1008203fc6dc4341818206ac1a0948f27e733b42ea8db71752174c241957917561d7c3b1815102aa476400b822527e533b64628e108683203406081ab28721ca44398879076e0ee41a08679103a1b3c46285d50ba63d4c6768974918b2fac42794be868321e4a6483411752588a1a0c879072a21cc2ee8beb1096231484e82710682588e1989296868327344928811101e122403f85db0ee2026409c825506822734630836106ca2b745418adb15aa282c7ca853b1176235c19a80caa7cf4f9ca869545021a480c03f96158da230faa1cc51d0c1a1754a1c8db70ba605442418bab293958163019604a91744dc3ad8609291511363eb848908a2497422655f58bb652aca65554d8d4232f27a6c7d71e99230692e88c10ba5522e0a885d6a8f3073c35552d589c24b520d5c75103554d761dc935ca2430a145dd4f3d891636dcaa693609d2352bc890807c8bff083c03d45558c1e4bb489b8e69050a1dba228c48913a111261098e688357030442e87290b5a112479e86810356155451b8a77155e2d745aa8b210d6e21cc3d6845110422cc44e989cb0a122f5c67e8c451b7a1c1c3eb84212bea2bec1108c0f1ff21f6487c81931d211556060875708923cf439485550fae208422881ab0e52273463e948b0d0216b42ff9478a91721dc15f93870772452a2aac0c10892))) (q (q (ReplayFast.packedGroup 6 0x5a960c881af03a95a8e419891513da53ec2f9829d2d430ca4561569fa13e5a76575832915795a6e1918ae6ad13169c41642f785ee168cb44569595920ca457b50eb883e139c23246db8db60bea6c8c88d104d28967c090eb06890bde17b81ab105616a4566963d2d2a0ca4b478afa85ef0bdc0d5882b144a16a49e0945513ce3a2c58c8ac506522bccb038df7165259dcb508da0944b0bdc0d5882b144a36445828b45168e1de45c889e71bb632940fc85a92d3536460d5882b0b520bdc0d58a252d3a5a7c5848b59158e20cc3bc836706522bd46fb9607165659dc6c896a18baa02ec52692e106015a7e17b81ab2d3e2aec6fb832915d25a3eb3b968f2c0e176c52684a925c2476c316569f835637dc512969d0be620ccb0989e71d16376c17b969f102e5a2c16f96070a7602ec18181f9052232949708af72cee1752b4fca252d3a17cc419961313ce376c35b82f711e6141c9f28ca503f25a3c17f8a4d25c15a7617b8a2515fe2c6c58e883306ce1de442189e71bb632940fc969b85fe0c0c6ef940b01aa14ac316968e85ef06ac6fb82f6ad232b6caebc32f15850bde51282f716862c5c5a2910f168e575c5938adb0d6e14248a38ba485ef06ac17b8adf065e33e456342f783560bdc4198ad3065e33e455d42f783560bdc35b9627263f0cbc67c8ac485ef28940d596910be653ec4f5898f13ce37cc6808e8b1bb64c7c40b969b16162c1c5698ca505ee14eab4dc8170be60d9c16c82e505ce2b8456e8a0b14962a0c56b882b0e5616a48e49639188a2adc20081c9113a1a3431e8b98ad232b5467c95ed865e2af298fc5f329f6279c479850915ae33e4b3e4a259a1a2894449967a9fef3fdc4fa497d96962d0c5a2897d16993a46af68b18944b5a545124d8986462bc2512ce91168a2d345a186b71696443c5828b171536298c5118b270a124c7c56d95d71f5623cc4f989e728e228945348ba30a8255c43dd864f1b114c7e98f8e91035633e456183292d222bc2b49d61103160c0a748d6951d224b7ea8592de9d233a44b498b0f16422d545b58b3127ae2b9435b96998a125a5e5348fab13e55a4e74887e103565a5cb49882aad2f29245888b2316ae404457382d90be6358c35b9146ad2759bc2f985a92cbe1adcb43966d15a559be57f8b19162659bc1b3863b0bf217dc93b87852d253a467488b5d16be542ca6f95a31492278462e8cd72d2a2caa748ce912d2b06ac6fb4e918b5a3a445878a3714ee2abc5908b5516d62cc49eb94810d6e500c2848a6913ea27cc4fc8e8b1a0223cc492898f1f2a01d42b182df05ca0b9c7fa80eb0842108c57d831b063a228c45082bb11da22ec1e080a306c6064c1a38257118d3a463f081ab1d2253aca8493c10be617e42fb8b230c760d9c93b878510565a4e50b8a8f00a2256c45f89131646542431d8a6913f622cc4fc898f073a16a455e81c900e31a441e984f100e20b2a748d31f0fc206ac41585a91d225a46b3b968f8baa581e072830306020844b0356778a5614a48fc8ee31bbd0396057817f01c94c7e52692e10bba16b4b4796771696298c54d8b43162e2c145a6910f263e48dc35b8367073a540426789e713c21eec74589232d225a2caeb5691868a23cc0d085090ca15a3e0d585dd1bee4b7a29ac2d929f60d9c93489e71bb6246c371853505f559de0d5882b0b2259daa55d4ab15e55a361948afaad17205c5e6cbcd060159b6b378a1315162c045888b0f27d22c1c31d9289280653ec42f8cd713ce1eec1d18e8b1a0244245fc96699f36158a748d66f2cda59bc7489668acef1f84b3b9689835620aab41cdc70ee559de2ee966f035616a4b3b8a1315162c045888b0f160e2aec31d92892806374453096832b9d59de2ee966f2cee5a0cb2f86b72d0f5924a01968505b259f4b40568595ae599c5725683949a4b8418082ff031a0394316801d015a12cc257831d063608f415d84690782020c21e566facde2bfab40cb3127ae59fe6e88accacfb53ec4f388f30a12405ab3dc1ab104d59e655e832f15a959deb3792df2cd216a4748566996d62d5c57e9011149259a2748ce912ceb2becb38c32915993a46748967124ea18ecb39c329157d59c65078a8715da4a2489d566f96422c8cb338b12acdb284c545966d16014b7e5848b5d25be2d7ab36cb11161e2c1c574966ba5121f8ab34cc8f0d6e0b7c8a356678c7649d2b32c87b1c213ffe44486071ffd598e81184632259598657a832315bd597e56e965d865e2b12870d0e10a71596e7029578acb32224a67565793ea376c6175655910e4ea45f5931aaca70c8c57a565186522bd2b27c32f23f959361918afaac970c8c569530982724c22b24cae72c8f0cbc567564586462baab21c01512e959065b187af16d558fe5a887af16ad535e04194d6ac7b0cbc572563786462bcab19c4b70f5558be10b8e689c4700fc03f8e22ac0b005ca1255fd9a22370aafdc7af24fd553601d831caa8b4fd418155139106533e2d18828a9570ca45624e35859238d2765cecb1081516ea0c8b1083571d640d55453802a57eaa1ccddb1d1632946d08d7d83f235f2a0cd51316154b7e9ea9274a5a3243447a5293a3f23b8e0f6803c9d234f0c93a447b8106017c302847b1b49306616f86b70a1223bc40c90db17ae100c20087070e123b8c2118221181e04f45cc48c18a3a) (ReplayFast.packedGroup 6 0x1552a25c1bd2895520e40d9482a7bf14a49ef4c77906a31da9cdc51b27354eae39893aaa67720c499d526f8bbe49ba969c66925a544ee19c913aa9ff166ca7f4aa98c1e2aa2adec05d2bb954363ec95eea7b74f6c5e554778a525432980c2d92601427684e8db6998720cc66153258cca4c9297dc52125f5366e3668d9aa53b146c94e539d8abe4e72048c521012149ce28192729eb31b447ac5079867241e2106c6c7041945ee32c917aa8071834ade51ed90ba500a828c3eb23d9014e14a80529df72f046b88b992d46226a242c2d90be620cc8a38e4681d33bec82882a5035616b457196c7065e2b2c571942300825b44074852b01fe0c6c18e83b9076e01e47a987d70c261212074c9bb0d9e14a46db848b0c262fac2ed83db175603a422494cd28ee3c02b68c99b044e0edc9ac5669838a1a1cb3456cf8c7a5b2e0e2868cad471ecc10e8708ac171ec45cc5051854a5b2c15285ad2d9e582c15296a306622b7c5728ae10be641445c056cf946629cc5ad8b1f16922cbc5718b672936142416c91ab0be620cc4f389e113d63aac745963b1246263c1ee8bf90a761adc35f88a511460034064890b11da24fc203804f0932410c349819502913bee1528efb2d954a5e1d087bb10cd3bee15292971ce61e340d585ad2d8e3becb0556cd8d6e46046c64efb86622b7c56b8ae70c7629a44fa8caf1b1a2b743618efb0de60824109840d082e26445f5852b06815b1e5198a7316b62c7c5a48b2f15c62da49e5850905b20d8441b839d14d227d44f989f91a0223cc492898f203a1af435f943b1fea028c8198fa885970b2c1e95297854a5b2c94b96a32d8e547c42e85f32d0a49d419893caad9753245865297854a5a8c94b96c79692582e1988adaa91f1e2cb055297ad8e2b7c5718ae515ce17cc41987c129f6279c6578d8d15ba523c3c5960b252e21e2b63c33105b206ac5ad8b2f16ce14242f991ab10663aac4f383fb2c761ad435b907516a55a8eacb8b1eacb7027482154f790f20c6c3e787cd29ed49965a48f17866a2b0a61bc331156d0a960d582a521ee37dc0d58cf903560a9493296bf2cb63c5c61b881f2d465b1cb648b09160a2c049f48abb15d21ebc31d8ef125995b2641b90792d72500458d8b2b27aa2bd44fa85091a0251fab63c2a51c2259dc46285d50ba6039424196c3a25a0c02b5cd0792d3a5b0c3d78e7913f622cc4fc898f13ea27dcb5c96bb1a0214248678df30f5e20dc31d901d23f617d47d9856319f6108c21086a303920ca473580ed15e61adc39588f305ca3e6c45082c7053622ec14083d2ad472d1c5858a2f14de2d6458e93e5165a2b249e98b51106e1adc0e48a6913ea27e47458d0111e6263c7ca856305ca0b9c3488def084222747275265acb60a9461b81ab24ca33e4949d3ed2c624a4c81287af1fe54a4e3c986c30de61bd420683fb2d4641c494956a3acf239e44fa92051d163404b638d792d4549960d58cf92cb63c5c61b965f2d92477c9f6965f2c621ebc35b96791fee2b6c56b95510c760e744fa89e51a02086c9324ff7906e0b647fb56c9a4e259ec41b90792cf2500490289f50a1223cc35b91deacb706ac15296c92d7e33e4b2d56bf8d861e4caaa86f4acb73c5c56782a52d92384461b96bf2cee207446285d3230e0e3c3af965aad933c5c0d58cf92c91283620f8a0c9e6b213479a912cad8f2b6c55b8ad101e240727e5d3e5165a2b249e98fcaad8b51fc57a56c3ace62bb2b60cacf2d7f0ca457e56bd89b211b2b5cce7913f2263c4fa8df31a025ae4b5dd6a115e15ae6284863b203a47547d9868d0ac633ec27581c90d472b1c55c8ac50e561a8c6de4ff79cf23fdc9024c37854a06ac6bf480b910e408c3ce885317d60a441468c3708a6202a78bc2a503564012779cef316250bde78b83d2854b0a947b082f6aa0b5a2c1af95049e8f3d1c589522b841e48aa152c2a52d6f168c65656b5865e2b4ab51c3231571481680b8ad69b730c8c90242a5854a0bdcb518db92d672bec19496afa13e2b32b51c2a515ca06ac415832f0b522b32b47c32315ad329ea139682854b0bdc0d582a514925a8c65396af160a53ac58896b1213e5a3ab58cb010c764fa4b588a60ad5f06ac67c96a32d1e06ac17b82a52d46329cb5796acad631b0c61856afa9e25abc1948af0ad5f1b0c3c586f30dea10341078c850be62924283852b186226b489d89c4994f33e45918b1314922c5c57f839d19ae27e44c7863b2d3a2af4b3b81c92c0e329c34656a3854a0bdc0d596ab2d465ab64498826ad572bfc58294eb16022c44569863b2d533744b53d09f15755a8e15282f7035633e4b43d67929e2599c52485f32d0e1b0c3c588130de60fec7555667865e2b6aa78cac3157e2b3c2f99666854b0bdc15294f1213e0bdc6dc967ba58a2ba2a78c2a505ee2b4c84f94f09b73427cb3b8c84854b0bdc7ae8db905ee16a41528c849b730bdc6dc8f5c9d573aaca7d4db985ee5a7cb3d81ab0b5236e492bcc85103648926dcc1ab190a206c2958529022a495c1ca887903361f646dc807b04121bd489b875b02a2175c0c481bea4af20cc1b38c8501ce14a4295881b2d4649c41c68343068a095409c96a710f2066c3ec96a924ae47f2b54d2712d4620cc1b38345027204540d581bf00f6075c0c485d70eb635bab53c81b10da1dd43b785c5226e)) (q (ReplayFast.packedGroup 6 0x1adc35a8be32476202c1db90130d6e58da91dc881002a006400b901312e92f8eb278be32cb9400635b8b19213e57b25f1cbe310150f8607483e116562c6c2848b090c5e4004b4b8b5ea0032cac337866d16362d145848509090a2d747fbc87b1a86440cb294ce799ce210234ec69d159d35fe00a80191afd202e44087cf10e90f8607483e1101640048ca8b0f0cda19bc43d92b706463fda800cb0515fe18bc1f08b0f27d22aec89f85dd200259ec52a948524764adc1e084db0bb24aee550831aa47706f48e8c1bb0635400655d866d0cde21ec95b83251fef440c574480b81d2202c6e490011fee46562d480410eb23ddc33e81bb03623bda7fbc2eb2c924fb43d78ff6a0033c1c800505f90f63022800c0e907c227bc7e84f458646416a6e4c2eb1b0f3c1cb3c4d7f802e270a405c0e907c2202c8a88b0e9af31b0c5f1c78b254d202e074880b07c218bc41287551afe2616598969916d5237eb0191b8904b22046e4480b87c245445904535910e1d1c405882487fb1d4c2d48ec687c30ff41f08b010a272bfc41e94eb160a18bc90083732d522c2c5458a5324b22c1ca69872b13ce376c74584b197f207421f0c3fd107a18bc25888931302237c29a83e1200112c61fe862f0962144c84f853590660b6441e82eb130a4f94284850f152654248ca8a5b164e2ca46a489eb0ef214d4a0a898f29b9261641982d9090a23c45a38b4313c22e92258c66d10660b641fe95ed213e2c7458c87790e5650543ac85a9181201041fd886b08d611bc91d84b10a090ff641e82eb0fc20ff458294eb130a5aacb3649858cda19bc44092b70f9e21d41db951087fb18bc16c883307fa237c4c0850911e612144fa8a691699260641e950924ea2cca46fc83305b218bc2d68b23151e2c4c58b8a1724ea29a493b839d0bba128c2fc89f513e623cc63e89250a0e14546618f81027235c42ec88e709b605240c9867c87fb19b433783fd11023024289c83305b220f417585130a125424b3e4513890a575a1fec8810f8221d41fe8c092d390ff63e091032b964e1c95d43e18a1212141a0c32f17c5078e289842112c102560638d79012a0bea074c0e9054a2d6c0d582eb03c6181c1f086b716a640548308db71bd60d04104953087c303a40f18607054a2c345978b1f0a122d6c1f08b531b0e2d843c991d316d23eac3d789f31cf10f8607481e30c0e0a945ad83fd07c22da48bd887f0fb21f5c82094330b4a073435646539b6e26ec295926a87c32d84586836105d60f821fec6071116140c19786a90b4a2b2a0f1c2a503c60ff45b344cf93061f6482043fd854a2d6c35f86bd0d6e1ad4586883301d21a045978b1f0a1229cc5558a330b5a0ff45b081a5019217f46b38540834b1afc35e86b71066142446f878105923b144f389e913c2340474a89231e8a159c2b184cf2bf60692267c4cf09821fc20d2c1a50ca626044c288e91152028c1cc905e9e8b1bfc3828da698d33b144f38e8b009e14245fc8faf0a71237e419836105b23d142fd891511be245c1ce8c689e8b20cc1b082d90a12358c4f389e11d1634044918bf9114223ac4849043014605240d0856491bf20cc1b082d90a1224544538d71122e246c47689051136248c67e89e72086028c81991d127c10ff61528b53161a20cc0748b2f163e14245ad8a73155628cc0d5878b11be2da468194db1d16246c7a283fd019217f429d43fd86c20b6448a85fb2a022fe493a87bb0c9e0ff27a2c78b054a06ac074832f1596523c1389361087a39b62d285031e8924566b888bb113623f4061820305f5237e3c588850f821c5e281880083c70a9458f8b0d16ce20cc16c8b2f0a1224d44b488ef17ae206448a88f113c223cc1b080e90d022d6c5398aab146616b44218c8f0a821ddc2518717174a0de45a98bc1114e35c445d86c311be23b4482893d29b639b49f08423099e474438880a32602078c82153e186c220cc4218c8f09460b64b6a81a11f4b0e6c82f4e6d85b2142449a896910322454478895d12c23fe421080a3080e417c29e839b072e3e9238bc2a5161a0d844198b1f165e142416c88f113c2210c64784a30eee150447989f501d22d6c5b08e6d16a64f845b4839d0d861c5a9f0cb611066142416c88f113c2323c2ee832f27c22b2ab6ac653130226145e088a907323e029f0c5030b4a4f82736c83314e62aac5198785178239b45b48e7914d21eec3278d0317315b4e06485f50a7559de064853aac731df40ff8c2e81d30a9458682eb01d1486e285921aa5b7009496d52239d8a488aa00c85d28014d6e087935aa1eb1e4c87a5243906a490aad2c5232ced28b61db8a2ca56b1d2495a54838d9e520a99dc50b2675334e3e895a50d92371466988730ce658e2b51c88b2752382498d56698fa2220c43986590d92198c43a81bd2c7301e43938a81056e1dd495384ab2565486e012921aab93022cb3452db9f664b6a4d7c835135d00b6417802c827b406c09e4717906e1c5a353d3f50d4d527e00c949ea44720cc9114f399e72018a945c15f25153e8601b8fa0a41320f4ae44e238072388a357c05d0d5d340e2118d02939348244e455ef8e5658e214dc72b053552a60da94a8a853146ca14542d8c0650b2516c7dd14592f6e3b18bdaa00719c48014daf8e5a36ba900c5f52401577635f96a2a917196ca4545558d86) (ReplayFast.packedGroup 6 0x16a4962498195d22c0457f8b051516284c9f482a50c5e1f84b2a8b0f29d6374c55d83fd162229245309289160e1d1cb5841a5854a18bc04a81a513022a2452a8de7130a39dc56b8b33165a0c6418d839d14d21ebc10d81bb240627d44f28df316521c2439488272456224ca0d90529cef2a241528a551bce18bc4cd8f29063603ac0dd92032836417c5a68e7714d1417e07585090c5e159468089f514d23ea45b590538376295490184db181646544628aa10bb13ca652a8de70c5e2b9c56d95cf13ea34048f94985812a06944c08a89054a3ca456b8b33165a409c4c24ff78e9a5afa794c095054a06944c08a891fee3ca4813c2a514aa1d3410a922b0472092c809d1eb05fd3ca604a82a5034a2604544862f1e523ffe8ca96b92d813ca65b288371e524ff44f94ff78a1218bc5739271106e3e74ae74a89854a2a2443d8e110cda19bc43d8ff7220641527fbce1115a20ca46048ab695130a94337866d0c5e2a247fb83e121f13fde152862f0cda19bc5448ff707c24d7a7fbc2a50cde19b43178fa907c2442a4b2cc6118fa24d44b2968a9f5317cc2848833191e279c4f58e8b1a0223cc4c78c9923923684867909705ce0b947fa868d113607247ccc8d3019534e66058c6990de530a544ca8916db2bec65685a92ce12a265448aed195a16a4b394a89995a16a45448af1053a2ae48a68c8e9513142441982df18d223c456189e120a52606152882522a229546f3862f17c634e418d80eb0376480c26a84e313022cc45a58b6b290201d441b8a8893030c6c18c89810a1203ac3a9882b0b5215942a5896918fa2e4411d8b6c9a7318bc69c8eab8ea633e269cd675106653c44c0850918d22bf414e927498d30b7c9688dba97c72b9c56d8ae50be65a12512d20300ee0c72405c3b710150696152809515aa069452a86b32caa379c5128b192d3e427c18d82150a95289652a8de7163a2c8c1ce862f13ca562c5918b1d0da626168ca96c88d672c8c359889312d63a42359c6b316321d1c36188df8f16447a359c7e116422c8c58b86d32cde4952074c0e9190a1a7e84f95a4834b0a94337866d1afe0f84074cf072d3902560d280e90d3e19645b480ab161a0b6458f8b2f0a122d6c31783610d661ad435b86bd0d7e2d4c46f86070f2643544298a6d0d321a6ca6d846d1d16246c02080951595237e5b4839d06c20b645398aab14662d9c93b927514d2128c2fe89f513e6246c63e89251f022452359d69716d11a7e0d28b0d01d216b417596c71356508c1f0c3b7226507a63e7887d11bd0696074862f034a196c32b86590d66203440a81e916124adc35b86bd0d7e2c1c7ff8b0f16222bfc5458a1314a60f8458587af10be27d44f9891b18fa0dcc7b285411ac60de4251891483d307a4303888910a61a7c19788b198122b1a34fc6b711121e4c604965c83d3205440686590cae196c340862f0b5a07a434f8a2b1546350c5af8b5d0532537c93a927710c617ec2fe89f318fa24947c09541117e242c6ee469f8d6e16b431786810cb207a4175838d102a1ad432b85a314b222c453489f513e61d6448d8c7d124a533c34f86970d362614512832f2d5d28961b58b910eee1bcc37a8417224e10340fc8213041211b417d8063007202ec4d9c1550321261635f86bd0d6e205440682eb16aa522454f8a67144e2d44502836b06f63e042fd891487c31e2c1f046b381d2069432c862f0d662c6c5958b092d322d7a359c0e9034a196432b865b130a2c0495b829916222bfc1758be30c0e22244298857052a0e2c0b481870eee22245888a8b1426294c2d18a250d662c2c27387af0f262c1c39587ed136e26cc6ed8df318ba1b74b1c959123ae409a5f1cb0f0b4629647ae941894b3168c61a4985834a59644c24a258b4644924c2c0e9034a196432b865b0c5e0b6434085ad03d226145498b331436296c598883724ea0e741b085fb0bfa29a44fa89f3123623cc63e89250a1e14342998f8106860bec45d81dd1141261628482d9130a20cc478893513c227cc5c8936f0eee0f84b4b8b650ef222c61978b57213e2b3a1f0c88d0ea6140c69c41e985b22a3c50b8b2316420d8441b9275073a49dc53484a313e631f44928a24834b03a431785ad07c220344098815034a29ac5a28b1b14562cac58488b106c229645af94df14d248044fa89f31a02249480e8563068a0d0c1f19033014607a47d44a598cda19bc7fb48b1834a2cac58d862f16ba31545a28b091456204c4068d6313ce42444588e8b1a02158c25f8f98834b069435b8815101a18bc1758be314b2294c5808a13160a2c445838c6916161ebc42f8fb10e9a427c94994ea98d314d4b554a59834a295435b86b50c5e31a452c8eab13022ca4598874f20031e4c80a8fd19b8e1dba755c1a518d21adc755919505d65924b2f874f25253aae1758be30d6e18bc8ca82eb1fa253c4458966698d3069435b91510eaa4654175965f2d0e3f425f1d1952cf10696337866d034a417c43d964f0d6e1ad4b2e85138f261f649538874834b2f8c800866f0cda18bc0d28b010a262c3a0d2c5ad1e0e0692458c813101a0bac2f994fb1d5642444f380291d1634047d08562834b593c7e88299202e31a45318b4714462a6c56181a50bfa22c2634c6bf0d7a1adc9f585f3116242bc8488a47140e07140e38c691ee52f8e337866d1102)))) (q (q (q (ReplayFast.packedGroup 6 0x5c885935f241a25d4011892b2cd52ef6040815d0baa176c2548f570c5a0d6c0c6928b1513122c136807a930b2c4c58b8b2115d62c8c3f18d1122d12606a048b28918b52ec57d48199d222c8a342c5a31eb9194e419883716d514d63f9877b09dd09ce3aa9688834b20dc16f8f9e81d31d4491240ab81d22d2404a8ae3161a2d6c5978b1f034a2da405593cb04e61adc7948b532d7e2d9a139cae3165e2da405593cb16b62c7c2848837073a29a44f989f51a02158c5a4901d13f2263c7fa89fb11663a2c2d68fa916ce09ccb3188950f3a598c46282151e6a2162139c421124a2c7c2848a73155628cc5a98f95126a0b9c172889b114235c4475836301460d1c139825707a607147cd4513842a48ac1f141a581d22d2404a8ae3161a2d6c5978b1f034a1ad435b8b5305ee2d9c2f98f2920e22074647862f0a52279c0d589bb1d16083c80c91c885ef1e4caaa96bf2a7a1be20d2c0e9012a2b8c0d28b6705ee598c28989ab10d61b0c3c986b32c49144e074809515c606945b382f703565afa1f1c253049e0abc11c42f781d2025457181a516ce4ffc17b859507c618bc0d5865315f2144c1948acb01b62eac02088c50d090f8e07481a516ce0bdc04a8ae30b2a0f8c29a80e9012a194c57143e381d22d4c597809515c606945b393ff16920bdc2ca8b6f15f20ca456583e30cda19bc4d5886b0d66206406880db175652bc86a89ba903344641818389225a081c89e848328223c049d785d88d6717045f5884b29c50f8e58f8b5b03560ca45658b6114e62aac5198513008202ec06d8bab07c61774342c85905fa2604129808123d50f8e284853b12ba31846198cfd13123fe42b18c451fea5b3c34580f5083e108427384ed1df611a43be83fb17790bde07481a516ce0f8c0748b1f165e02545718b490c5e06ac17b86539c22231432942f78c5e14245868af905be0e5c47a881918ce22cc1948acb0a2602ec06d853b17561774342885906be0bf402082f68a273844180884f0d650f8e074809515c62c7c58681a516ce4ffc5b78b5316c22d245ad8a73155628cc59783e315f23844289853590de44cc4d54513812a03a45ad8b0d16922b8c58f81a516ce4ffc5b78b2f14662aac5398b6116a60f8c7088af9163e144c29a85dd0ca526061c496352259194e6db86b30ca64fd42ea85d70a5612244dd93f72929194e32983b913351ace1818301040e0e2489686532c6914d658682e505ce38445398a33163e1accb45884f0a691ace284895d18c233f44c48ff90ac65b3c346842103923ee229ad68b1b420e2489680bb09060c0c6d282070ca5144e28488f512c224344c7841f1ff203ac18e831b05760ee4436807728fa134427393351e1a1a2a267cff52bb21a321f1c50905be23d447781e312c2319c486898f115e2f5c2118f951ff23fd407b80f5181e3bec6de877d0f6630bc0fd8f9a834b02540748b1f161a2cbc2848b4915c62d6c5398aab146620f44198fa90be6323c31786390c7a279c0d58e8b2c7647246d082e705ca0b7c1fd8af9034a2d4c9158c85054a506c9ae84ce854b1b0c83a41a58be6323c4f5898f13ce3a2c4f0836710663e54200939f113a234c4a98b992bde13c434981c9038e032a074c2a50c5e02542d681a5102603a45358b45163628ac5518b2b16122b7c2898b590a6a29545af8de714d227d44f989f91a0224944c7901d0ac647ec7fa80eb07c60c6c57a80f50d3e409c5a7469f8d76457c4508d7111d60d8c0518dfa8a6b2b7c317866d0cde350c14c9665168a2a8c5358c5516ba568c4f389eb1d1634044c78da11ff23fd4b67868b0d1a026c27581c91f11144eb2a882525bd03a60d288130d6a2034152862f012a1adc0748b0115a62bfc5838513161614d458887af10be1d34b5f8b0f29d630c229ac2a50c5e39dc5748a890bba53ac43d92128a27260434f881c81d3069435b82a5012a14d407485130d663fdc52a8de70c5e2c645948b5116ae2d0c53489f51a024074075831b1ffd1ace15286b70c5e224c359896b1309144e1528ae715aa2f8cb13874d232a4a4a074c2a50c5e19b433785132cca0a94337866d0d6e1ad431780e916523904576832911bf3d742d48abe81d31ad446f80e920a6390640e90710a52525403c83b71c81414e8298af1213e5a82829d6b31e531afc35e86b7102620341b385f3108a279c4f58e8b1a02263c8e48c991b42433c7fc868b013645e47d748df8d6e2c645aa8a9f144e2d0c46f829928a5144e35a8a0b15062b5c56a8adb2c4e415414c88df15ca21ec28948df8d7e204c40683670be621144f389eb1d1634044c78da11ff2158cb67809b1f3514d6152862f104a14d4b2a86b30d6e26143a386b511bd26165aa8b572b8a2d0a29acad517c614d4b13480b865247f20d2c2a50c5e02540d28b4516362cac5848509101629545af8de7106e29a44fa89f31a024074075831b176e2bd2405cb1b168a2c24152862f16562b7c7d4966516b906961528095034a2c045698aff160a26144058b0b1cee29545888de70f5e0c6418d821b01d640744b68d0117ae27d466e870928e22c1c39496be9cef0a94336866f07c24ada405cb0115fe2c149f49655161e53ac4058a55162229246f3831b01d640744b48c6118fa541449a480b8cda19bc40592b6930b26145744a89960a374cb534985995a) (ReplayFast.packedGroup 6 0x30c63a68c30a05f1e5495050278d861e4ca9990238df20fbc37a50198b920d6280bc2db1f5d2f1e03b9203178e48327d9c52b19093746417863b0be614248b48dd113ce27844f58e8b1a0231744c78bf9219e407468296cf1f6622e27fbc89312d5216e3ba941b22e10d067fb8341213e1b0c42d92309fef0d0484f8323065e3fda7ffcb6b27ae4b327fbc6c310b62ae25f7cbef06393f367838ac29f731084aa34f9f931e47527c4c89318153a465648979110254dc5d391fc9cbf0fec3a3c747054937266e58ab6974f19bc1da8876913f0b5c479485ba90a2072231d02308c64c4a351c979110254dc6d28d7f0cde21da1a0c89f10b60d045418a4b14162b7c56b8ad515b62b74b138ae115ce1cac28490250c7638bc351898b1fea22c2351c4210846282c5418d011be6407466e80eb0436303c18e8ad086830d043ac931e86830d043ac8cf9202d0d061a086a29373071434846a39e0e3fca1a0c6a30eb20d0441546a38d6e37242848ba70e563a4442d86a313163c1cb23863b0f5e480453c88b1065e281a351c72b1bb634046288f072c8e18ec80e87af01d6142468086b70e5637cc62287071b7a086c18e86a31f6626e486c46a39be60cbc3514ba7913e397a42dc85b103e02ac43d89c3974e270a7a3c2c70fdd3a4601b8033006a380a4e1cfcd10a5216e44f881f0156216c56f8add15ca2b841878ae71a72390473b905490b7227c4e1897d10b62cc45ae8b21146e29dc557964116aa2d8c5b593d70a121adc39592011c5e22c421184211a0237cc03a8cdd01d6303c10d831d1189270e44f881f0156270c7208d3921f239de1da8bb29387227c40f80ab138639045d1cba31766514c69ccd3902be2fa25d9c15d1aa6319a5d1c3b3280a0ed400c96429387227c4e1881f01562e8c78391de9747397c3bc8bb313ce2e8c88785f322b1319e040866f08b258325d9c7791bb61adc75d8ca51d16319c5938b8714c62a6c28488f308be0b745d985fd1b41319e1978c671e0e2afa633c5f31d16376c2848c670a75116624584589cbf0cbc62acf071591270e40f80ab16322c741b98e411b4a31544f391970bba4f6c69c8d7f0cde05746db89c29a731f64135950d0d9e122c3ba4c55903e02ac58d8c55101e1cac3bc86b71bb634046f98ebb07f634e2720c66d033612243eb8c27283650742ed8a4d2c6638a61a987709a732c6c40f80ab1b4a34e443c94670f5a1f643838d7f083e05744ed89c39aa6270a69cc62f0cde34e43ac8aeb19f23d1a6d2c3b325fd315639586b7174a279c6f9832315d60ec454a821b0e121eb49a3819b0cde34e2458c6b70a121cac7178423131626dc4fa91fb252e475c46190b31ae1216e4be889310b620bca2785f311622d3c9e1963f1c5245a2458c5f318aa2cac9ea8dd11161315662a940890b725f45af8b2314f62acc8088b5716ca17cc1b987790e5621244f38ddb1d16397c42d8ca498cf0be46524985949a58ca44fc81f0156227c3d2c8870f4a485244fc7e1103e02ac6338985113e2a0c5058adf15ae2b5456d8add15ca2b9c944882f19ae0e542448d092492057c5fbcf5706ad227e4c28c67113e2fda66fc6cf2c012fde59080850106207c0558e411f3d227e73b8c6719be20bc4c28bf70a12227c5a193c32782358c6e889e7158a3a2c68091c90ac60fec3a984f90b52107c232489f905e12ec04280830fc2207c055889f1b4a39062ee94431a1312243e18bbd184e01fa44fc509105e17cc6b189e713c23a2c8848c5d113d2fde6338cdf105e261440f80ab162e12243e18c27177a01fc924815f0bba3d5c6b1835713c20e54684498598ce1f844c2867d037606f418d8bf715a22a0c5058adf15ae2b5456d8add15ca59ac5734bf798ce261433e81bb037a0c6c317964d19be20bc5fb95091ac6278462e8d0506362bb25fbc82f0fc239042848bf71f122d0a5fbc509105e3a4462a8bf69c830c6cb22498598ce1f8440f80ab130a2a0c5058adf15ae2b5456d8add15ca2b9c944882f19ae364c1ca87ad28ce3dd45de8990930b319c40f80ab130a2c841918afb1f3e2ef42ee8bcb1c8226fa7cfcb4b1d565a024c2c9851cef0cbc7558abe930b26146338cdf105e142473b8b4327863e269e0913f1ac62b144f389eb1d1634044c791c90ac61a2c1fd87530b5243aa73bc509105e1f8440f80ab1cee3a465a2950b1ac6279c4f08e8b22123174651889f97f2335c1d0889e9cef20bc62a832315e22ef46d285dd179626f4720c26d2a6a0d747ba815d2b5137ee431885f072a1eb47ba4da59ac6279c7458d6b1d562b0a62ac63b0be614244178d6313ce27844f58e8b1a02442462e898f17ce2fe494b868b2b921a324c2cc6719be20bc40f80ab16262c6c58b8b190d6e26145de8c5513e631f45d18d630eee17745e589bd2b5a09b41d7952298ab20bc66b8d93072a1eb4a338f7513852ef6367902e930b2c4c58b863b105e2bac4c282d70fc60e7c2ee89f518aa2f2c6db88f30eee26f42838bbd2b59337e1978eab159d319e40f80ab12f22204a9b8d0d0cde41541fe964e98ab20bc8248ba292eb1224acc9600913f18ec2f9850922d2279c4f58e8b1a02263c7ca91c91932433c7d9889f2b0d008e87c80151a8635fc03b92030032005c885935f105e0c844ba802312564a2466f4be3a1f200546a18d7f0032)) (q (ReplayFast.packedGroup 6 0x448c5f543e396320f8c5a152ffa7c24bfc96693fd1e96096c4c253fda7c24b345e587d31b6e4fb67ba807ea7c34b3436493e125fe4b349f689850e824df6a338f892376006400b803f26f94fb69f09467259a3e246db874126fa00fc7ba87d5002d4df69be8a02a7d71c7c11981f12a464bca9f0d2cd0d924f0e9e1825b8c224c4c5f586131756099412d53db90564f562278250a7874ee43cc84832a4221629dacb1916522d5c9e19086a75f1c8c850871ca74f1f4c66352ffa59a1cd497f96aca6df10b420689daa6bb137426c871ca63f1c7c2708722a5ff4b3439a86c10d3a1e4c83086f3082e4c4a97ec713144909ce4468272a033406456652f985ae3e7275dc6b713323aea96fc67900f94b36b5b8022a58b1b14363807ea52709ac3618eb4a5070d7c91dc82f10c634447894587905e161a8f9c28d06a908661498218a3bf2b9c1928acea2db1e2c361916ca33f2c1c5848b1116160c3c58751958d86099489b8772a24b3f9c37984ab00c5446eaef8aeca0b720bca94498193022caa80ccac715920c3c5624fffa4ba4cda7f3c6f705261bca462cafd118a2bd27c4c45902ba519c6a9807a88b30204041845898cf020c6334f4596ca1de45ab4f3795be2b9c572928315b93a4606382fa9c67289c5338a9f1785381601f803b0b010c5608383151fbd34c6168822b04a134362f995f10392570a5f9c7551a1d2f8e291915d0af651dc9584ba7a0b62b4252ac2d104a112b6236846b095a1412011cdf900452716b078b5c937b0ca4567497986462b52489c31d00f20c6a465c07726b11a8e42c84b926251a763098beb190e3cda159c2b304a113d61d69358899b041c69843ab85224f3a1a0c84f2626120c924431580f20c72165cf452461096e80c940e843f2fcc6d041278912506c2ec4023903e02ac1a081270046449410f8d392cca39045d98c6726bd087e4bc88812a6e2e9c9af4023824e2ccc5958341103e02ac266950916624494594940900462bb41cf8b2b16521adc4178b13164e296c5498a1b0672087c6e1809713ce2784320863f123a317443087bb118e238412d839f102e143c97c80fb862a0ca407d425b9d1623cc29c82e305c2467a10fc30f0d6e20bc3c18785059627d44f98e8b18fa46d4422854106be22ec6b8830105fe241405d81f9043e14fc47984011fcd087e470891d073e205c28688a1043e0c54465832904b601b407d42cb873e20bc4308ca9075634143dd956f173201cc4f68bc1122622cc0e383770595008e40f80ab0476008c8ca44cda3e6446c36789c50a563ce21f1cb5715e62d549e190911589091617188a0824f207c05583411c661f84b2a823b024e34e435188811a1a2ef428495370c5e19bc5e3801521f2442c4de8dd307fa3a4211dc6d104da3ffc9da87c3002e05741ad95e52459049e91d881b068238ccb2a9125103e02acaca802317c6057c0938a5504d6176c24192a0824f207c0558341224a38ccb2a923b00462f8c0af875510561b3c40d87e1099a4bf41e180152886560ca3383570bba352c029848f09ea18bc536835f100a4b14284824507c60c0c09380bb1b4208ec4ae8cfd0d3a3fe473580f7157109161228468899b207c0558341224a38ccb2a923b00462f8c0af87551056565440d87e10106064c07e91df25260bfc1f1922f017613fc22d835f091e1e3c2418e050bb61774317969d047714247c48cff1b4200dc266895d18c23a2c67e898913ce1a7453c96c50f76230c4a984f123aa2e1c4228b4a80471b3cb2a881f0156008c11d8713875a44ca11dc9ad25fa1b3c00a9443091208ec17f830300a629943b8834d063508ee4d6801502be206c24485db09aa4bf43aa86cf259a1c4c180876114ca201411d831ca59b26b400a815f0912176c26a944325fa1d5417e805301724e9c402834d04760c624d6c3af02120c6a011c7e11a1226b403e807b004548ee838923a99ff142467f52c5962e2c8c5758b21105e38b46834f898a1236844ae8e8b18ba33f44f38f890d3a20bc42251df82be14ac04180fd25260bf43898f3123bd4a4e0af852b017229d494540fd81a203f405c523b903e02ac1a08e33232a59548928be29fff1f1413593b49f133ffc57d4be38fc22ef468489ad00fa01ec5f14e33a24a207c05583411c6634e45de96651c822ecc633801500ee00e47c44bb39a72005ca028bb29f131d649ac4e33903e02ac1a08e3310361b3c3688f891e730e0479c953f266200f403e807b0076434279ccbeb19e61e6479c4e33a24a207c05583411c66006c8f98893247630246ef481990322c6a91dc341224a081c71951f387024c72719c81f01560d0488d91f31c660bfa90acc0700c538ce916837d090638cca8a852b02be306c2ed91c12a4947ce40f80ab042238cca8a852b02be306cace91df238219f4a928f31090648b260dc7ab2c66306a8efc15f0a564cdca3385db069a566a093c0d1024e02e2719c48b0a5238cc3d59633096a36dc8358a7d0cf938ce294848b1c6654bca13947322b9446e1c082ff232a0e04108830117d6446c67980e50f323ce464d85292822512c1e15195a0e22ef48b8c03d2a9944f6337960c8f3f1e7c75c5125868242ce3619052a15f1b0c1079310a12314242f98dd2a0eb017410b87a0a0bf13fc23450538e9e4892824d22d245e0c0410b80db00c5) (ReplayFast.packedGroup 6 0x182c28e859f22964c8c28291f722ae048a991c0830912497a8fbc1ab0a0a4636020923ca2970f1c5d98e772bad39a63068c1b9cae15563ec8994824706ac28e859f0ab2119423780d30246519c2bd843c84cf0b3428e8ba91b6e175413395e92a4e555c196855528c2574a2aace5702ba570c820432d810234e40b0426784ce0b36336866f059a0cb460d92ed0b8215548c68e69297601dc00b8015007e46fc8a54e698b82155497687d929c6277c02982930d921b3c6eb914a8aab4bb430786c30aaa44dc73487d92d05463660d918d1cae0b3485890c923df508c5b88ae2a16319bc33690b0a31b182c28e859f0ab2034cae287d913be1b44a614c1b865a0b3428e8ba31836549caab918d2926122c24180632c5e452e337866d1cae2dbc8f789ab21f220844e68c7d229547be03e825f0da251d2864c897220527c602f805d13e21eac24594e0983719bc3368e570a3a154c2cf8c1b216355344d54ed58ea24c8a60dc51d190a1f64196851d231a524c24585530b3e395c166866f0cda306c056950b2889306e28e85530b3e463483191ef183601f2711d3bb15c5306e02e8c1b295d2e8e28e8c02865b0b34337866d0cd218bc72b8d39178e2ecc4d594bb00ee43e400a935f007e00848df8d431702272c67e832d0bba183c976860b0b82388c8ca859f174647f4752880f1b750cb669c8bb3178e147476a8c672bd20cb48fe4ed59a7252da166c66f0cda395c28e860d2806463c2cf8ed52926120c1669527175655e2166d445103a1d943af885910a6062c8fb838b10de005411582cc9dab43244e1412989ee1364355812908cd099e28e8ed52161097620c92ed0c16085c1be95c904ba572c954826700321534711425d87660972aebc0191c45572e28e92c5103957261da815d22455716337866d2976005c71155c3a3fa0cb45e3559986522be2a6ec3b729b93546acc8d5094db0fc4536449f893e126434555a98e8a08b4a2786cd0e3d551eaa38b5cab3710b41fc55998d961b3403e51ef8a3a154c8f7918cab171d1412555879cee410299cd4152671553682a833323f9551e5ac8adf161202245a755299a7254a24c8cd3917662644a5bc327178d11267fd851d010a1224224807f0ee203646e394b6aa7b36dc2e985d509060544796949caa6f0ee45b84fd18f163f4437a55338eee447aa98c15b0bb53f9e3618fe6878f1f5c2448c27078d42c628e90b0aa5f0cac57a552986562f1aa8dc60d0f36546a0f1c6bd03c5548e3b88283100954866a1832b22062bd2864c86b10de183428e881d277237fc3cc877121921762a8ac2d30422094aa88cc8700c6216414886f4aa1b363460892f0a80b0b4c12982931009099e00b8267280a0d52a85c3b7270954263e888731cae183444b550596c61cc45aa55018dda0fbaa78c7dd1329230643f88c0a9bf21f4af054dd912e21d2a6dc66d0cde2a025cfc6cb173e0062a67d2a906fa0a141ad4fc391023f0a60ec7c71839449e89384aca98714742a985590c16277c06986cf1c4531a6336866f18d152ee336866f00310f1e28e83c6a47f376c65243c78cda1f5c24483c70bb61b3ca9d4c6798ce34e428e899120aa1b3c33687d7078d44f600a80190071322e0e981850312155a4c8cd39227a264482a815f1915430e3618a18919750c40cd42b3919642841594d5ba8620eec03c90c2859b097c16682c0970b168428e923f01be356c2d08b8507de20aaa5cc9db2aae01f2a4ad651158d257e4af9402991719b4645520f8faa483aa42c7d3271551b611790bd1d61519e294848b24bd50ce3ea87748893176c2e9818308911c8e96685cd0e4619bc1da8eea8e474b343a08722a7d701dc01f91be8e471734a19866d259a4fac3918d3900294fae3668017280a1f749f547238b9a50cc33692cd1a7200643648722a89f1f7403e842d148550ce2e692cd28e651b4a339433289d51f6a5c81d2a89f4b3439a86c9289e51b496685cd28e651f43e88a80a8fb173496687db283601fc5cf8ec922b951b696685cd28e614ac0af946ca8e70ecc9575467a8ce005c9ff92cca8cf173496686c90e46519c60f92af0031519e3ed84370e39513e2e69443acd24b322e6d2cd0d921732716c82f1c5a217aa19d3ff002d50669be881ca80f0e7c57d516f89be138c38e45cda2de00f4966881d0b9a5064a03801704ce0d743a08c1ea8332074966874326f9501e0de8d52856b0ad415c871ea2df00f49669407103a0214041941b0b9a08d48b74fbb911a1cec7dd541584ca1e443b7403da59a1d04759803ca8132b74579832515893d5621f86aa807b4b34364803c8f4b017c7aa403d8f4a00f4966873b0f7e08a438f52ff86462b923d2c03d0f4a4b3439d92ff283625d29ffc4890fa6309a9f6c4dd09b2366a01ed2cd0e8200f4b5652ffa59a4bfc60f537d8a5214ac39152ff88b24b5e838807a983f4ebc03c8c1f0e3d4346a5e928a807b4b3436487a5259a00f49e392d719da09b442c835b02ae2eaa01ed071103a14a4a08803b007a01ec86847a5a5fe1e94a3392cd0e761b249be87c90e3a10dc9f6537da59a1cec9be87bf27d54df63d292cd0e764df2391c03d007e1c8a9fec3f1007d4df6a338f8926fa1efc7968a8113fe055ca088c6e973f10dc5cf53e18032005c70252ffa59a4f8497f86cb0d9a01fc0af94671796))) (q (q (ReplayFast.packedGroup 6 0x331a126d2ed01221f043078f2d1ff6537c1e38e7704ca01dc89e87710b920d6c16986e704990b3e28e828301221f04a9e811717520b3caf491fd1cae0cd482042cf8a3a2ea472b8117050602443e0953d03a7290482041178506395c04887570f82537c28e80811a72459c1f7860f25da3cb40e995a72b7a0b3cad685c9100a01f4224844301b202e49728116889316142bb857b087e540a221d4450b3e034c79d43ef850602443e08d390102560428e8db70baa4fd4ae985570892055496f42978102021477586c9183d0a0e337866d1cae147414182971356480c00b913d066a47f406f859f191604ba14bc09107de0a0c04887572b021f0428e829708860384a93855708a620241588874852f147414195e90cd202443ab95810f8221bc33c8297081601f406c85570892055405c913314e911267968063059e3dba14bc51d0cf234e4334855b2aae52e4a49944f14d90a0e048829705060fbe97685c12b790a5e72b866f0cda1172141c0910eae56043e0829708862aa404887c12b021d5c14b844329be0fbc1c68283081619bc0ea844900fa32d4168822508ae0942221cf2d00c60b3c401429790de0244a6f83ef071a0a0c205866f0cda1f0472b84430a0a075414b85cf089226ec98c952c8b9f024420585051cae2b2c3e0851d1e5a56b47b7807d0aae02b4a859598852f19bc0488283081614140ea94df07de0e34221851d052e112496f4297812219bc141840b0a0a537c1f7838d08320fecac087c10a3a3cb403195ad1ede097ca66807d0aae0a5c35a86c9015a07e4a8594ab292a1cb43744505a5f62aa4af1807c888756043ff82cf2b5a018c03e8aa903aa11221f7c283081619bc3368e570122537c28e899122510a0e337866d01221d5c3e083ef0886183c9768d510b823cb4ade877100ee44f46e382830499110e72b866f0cda11742218e571dae440ca2244439cae19bc336844308bb29044d5444390de0244ac087c11cae3b5c221806304be048ca22444982aa4162221c3ef0a3a156ca4980d709164b7a1f7c66f0cda395c048952922510cb69168300859b089c190425dab9a09746c68adc84cf08bc97a425d9b1a42b20b0c3b72149056e0208d3082470b44a564091812219646368597024602bc46641238122196463690cb118214743018ba91b6e048c72b815b07f6058403d851d0cf1058603b8017007e46fc133415b98720242091c0810fb20cb403e86d113e102460918419082a02440b0815b04ba280c1668443089214141f74449802a3d4c3eb844925d9110e09184150122056c0b0825d18350b3622e87aa84bb006c28e860d24d609720adc12301220584166840b082a056c5d9844308320fec72b851d28c22dbc8208d3d293d0b36205841502b62ecc20c851d010234e43ec807d295e1eac14a829323d20c142a885d482c3024409184151cae1474334866d0cde058406c80150fb20974a6e82cd25f629d405c85cf02aa018c7be845d852a0a4c6eb42cda5da17041668f7c84bb03643069579225a4bec0ea89b317550586337866d0122048c20a840b08320fec72b825d16de056c0b094e513550586091840b082a02440ad866f0cda10643ec807d295e1eac149922882b7147430695790cf24762048c45d0122058472b851d140a056c4ca4a059cae11740488554940734e450244438a3a542477586c90fa22ea4a06844288bb02440b0801b1cae1474306926b25f63d4c3ec91672889110e03c8c1f08861c9a048c66d02c219bc00a8e5718d2432409183fb083219b40b0866f002a34e46348e5701222e8c5b7845d2d2a280ca048779286d024672b8123083231a433681610cde00543ec8d39082a0fec55492fb00c6170c2e089df29c61b2402982930122117407f8b7298d3058472b860d25f651140b0866d0cde00546349102976714741e3932288bb2d845a98b670ef22eca1f7d3672a7105860b08e57024610641f7845d08160fec28e867904cf2dbca9541618246102c28e94610a3a0fbc30685d5024610542058e5702c22aa41334a039042273465d940925e259820b0c0632a36058222ec40b0a3a542477586c90fa22ea4a068c1f0886280a1f7c3ef08b93546337866d0da2005c3ec89de88bb395c091840b0a3a4b7c85843ef8246102c12e866d0cd214742cf83ef224e19e401c43ef824610545548063081614741f7845d05260a3c33c95aa97672d845718b0d16a62d9c5ad94c123c9099e33c93fa84bb19bc33686c90fa2280ca6d89ff08863542091c26725da048c12e850581b25352166c05325b90976166851d04ba1614a3b958e84bb048c16682672a12182c976851d04ba06ac9918505176611942a694d4976722b440e425d8c1a182c72b8d39078e2ecc73b914b04ba350c00c9453208243e42a686b700424eac633c1f92551048e8fb82cd04ce14740918e6902b71f5c00a815b0bb61d948384a05878e39dc00a4123859a099ca8492ed0246319c0d58fe704ce1474166812318ce4c8c72b95091cd218342ee915723ee1eb4502841f13b65182502cb6f140a20845a98b6716b651bc35b924c940b27344e98c7d17ae551c38386b716a22c1c5028b54a3ef395c133860d059a26528abd041002e43e495b801928c6514a633ce57059a099c734860d078e2ecc73b91fd18ce0ccc8204123859a099c73495090c1a) (ReplayFast.packedGroup 6 0x216c19c885d0b5a21dc6a8822108b205746a9807b0a560d02110cfb918c23264284910b241a005400c801728a60b3c4b0892b0d6e36f41108b9d173223dc8da4d519a8611640ae8d53266601ec1a0d565068254fa6a2c1e912de21cc65a8c8b8912309ca0d8c8a996b02cc88e4c8ba83a559442582650ee1096e05981e90122322c3eb8da51afe11640ae8d53138601ec5e583411d5a096a645c1e9016602444b7887910e635fc2448c27283650742ed884b1c51216e77587d10d920ed44398a8109124ffc228885a98db05241a44c69959230e606895f298370ee49c38c13802a45c25f1c3b92c392ede6a183350772587456346f7903a1bdc107941a9767085437d4aa998fe363253cc04126b1281610a8f3505fd0b3e21182ce9407436464c87ef0fda45e475e496f876a21e2359c2211b7919b61dc93f7270e509231cc22f2545155601b8033238e296a167c639210d08c649a8d34822300dc019919314b502ce0f4809101664b343a08296816704440f48231076e02cc0488111163e2d245b385f303d20b3c11883b3161a323c4f0892306ce20cc15f8995165e21cc1ca852301022be416f8345065204e456585d5213a2ecc6bc8d4b0356164c0208be308de1ff4ad6423190ee21e43e78896822307a422482cf01662cbc3ec8ed902221b0c3c992a682230b3c0598b2f0fb23b6415b82b103d221cc69c8523010215546a285770222120c2c98231159623041978a7915c515560f486b301660b3c5978d3915f215540d58523012219b42bd83db230e0e3c2378041189519b669c81e901660b3c597855503561f6476c82b105764f522aac7d91db20aec4b74447803a1552059caa90fb20b3c0f49167261e3b646bc8873176654bc4f889cd18fa07a469c8a030fb2459c55482cf261e148c76c8873176606ac1588081140a2edc5c887772b5a2014336844701663adc2ea4bb78fb2459cb104a0583d228125d9c6c9052e1fec9534aa983d21f644ca8a0383d234e43ec916714063b6415882b710e6148cb0a866d04622304a24848316e229e689695792b262faa53ac5dd0a7528163ec9167292d280e0f487d922ce0b3c98749b3871e461c334929108c923063af908084631f6443c8873056e08c4953466d8102519c03e455588560442167c0910abe23041678d3901550b3e46081e91a7206ac16785550f9e459c33649ab8d8637f2336d32f16e2144e0208512859f23040f48d39059e19b44d987cf22ce54bcb1089ab0e5a2f624d5c509104227344d58821139a17cc63e8c8f292d27c66c68bd8936719b428488c103d234e404882cf05322dbc41089cd18c231f464c89c50fb2459cb1089ab0be6534c8bb8bd90be6142441089cb19fa433c4ea898f13a62f5c4e68c7d19761adcaae8c4506ce44e4b678a8b178526ae8878b0516862bc435b8bb68cdb07a404885550f9e19b22aac2cf03d215524c8c7a10426018a4b0c63d2305230616781e929e24abc15d88098d9234fa3eec32b150d0b3e048855f059e34e40f481ab01561f648b3808110f24cbc392c0411ab51b9e1918a868d671f3c609466da2ce507a334d187272111263ec9166859f1f740f492af056e21cc16784488a0b11242958c0288931f74ad4444386c62f02167c52b0d921dbc118d2d91096550a0f4c0910cda19bc0f494bb00ee005400b803f046246fc96642318cde19b40f4910b0cd24d7c0488d7f0c5e26ac1188d43059e43e41958bc7256e0fbe79483311f510b3e0f489ab0cda19bc167920300ee0cc482a8e1110de0c82167c66d0cde4472118c1e90cda19bc00b94bb002a4faa0f4c1e9012208c49664283806622e2118c6c90e86483a0f4c0910c5e19a469c8449015607a4336866f04621d5c048862f0cd234e405583e1283e4c3ca4b952f05060b3c41086ff06620fba167c9cd18fa1412141d087066a25a41958c7d059e110a118c299112e440ca90941f04621cbc5c14231904227344ea828318c231f44c780372afe108c53c82310a0b0cac22ecafb059f0a74647423199322c145858b0f29d63fd48e496cf0d16127c7b982cf0f0248220f4c1e90892117411886c316de1b44367807d07c202443348d39015620844e58cfd261e024431786691a7202ac3378ff901d62dc4997947d01a23c02118cd3908921f64337866d04622dbc3c994af299a4d84838807c846311742248505046202443178d390cd202ac98683b71042272c67e8ff901d64e122e7c793202a540437c4505812219a469c80ab0fb219bc336832b243a19e498c85cb0ee9117669c86690122112405583e1283d08c688186b3076e1f64b12831920e22ef411891d888af2e4457f44498d921d1490743ef866a0cac1f784431f522aec0ad8ae888872b340ad8afa87df2b0c0ad8af0859f17cc7fa96cf1df10a0e4e689cb18fa33f4843957e849b0b7c4b041d38e8a1c9208bcb171b422c9a048c091022e19644429210822f0b3c97680910f82183c7968ffb2b4e0a0cac0851d03a6045c03d949d01b202e40dc8878822f074c04887c10eae0b3c976860f1e5a0fbc7fd8117227a54520e9c2cf25da02443e0860f1e5a3fecad381170506395c3ab824d03a601ec2248879035e0ee4933844329e91126a9b88788887167c069813083a7395c0488757022e0b3c3e092ed0c1e3cb40e983ef89f21224a9143c78d92)) (q (ReplayFast.packedGroup 6 0x27344e989cb18fa2f5c67e8b911d8a19a442d85410eee1de46af8af30d86028c40a82e705ca311444d847708421bcc1fd88d0814725fc48288e7124a24d435e86bf1136410c05190330282587a14bc0b3110a2e0c059887f1376196477583950d921f44b10832b15d20a5c4e68c7d2bfe2e4493887770ef229e4579429790421ca43988297136529e639c911e937734e473b911c8f9f31a43e749b3865648345b8932f15e6073402085a51d0248ac09a8137081a2992465d2b715762f8c574485b8efe46123e7d2c5244919be059865922f60afc43b462da88e3c92110c66f17d907a63e795f68167024411092cd0fa202cc36487350e3e08a4a0c40b38122088439180b303d24b3477587d10c5a30743ff83bb213a1b243a0871f10b608a4ab9485b949a2614a8b47ff8d923bac23183b909123d2c9de94848c5b024411092cd03d239621a0c90d0acd088611081e90ffe0d0442d85230122020c0cd87d7091232345d4932302aa293431693bd2581216e42d87ff016607a482089b30166216c82082210a4607a457c845d18951ffe1a082210ffe122453c47ff8682216c11080b303d241043ff88c18772472a3ffd04111822a3496981b909161ffc76c48c1a082230421587fe918339cc46081ab2082148c76c887303724a642bd8beb10963fec227823926b123068208eeb037210cc546434190b602cc0f4834111822e74ac348c18682216c11080b30122561c3eb8489191a066c7208c2702ae057c1a98a8113750d0642d80b303d20d0242dc2210a4607a4460885b15524b5476c88cb13292eee5908b1d1d4a2c62554c85b118207a45548b9d8fae523c4ca4aa990b6230411080910fae1224646819b1c82309c0ab815f06a601fc540cf2d1775216e460822103d2122442d8a79885e4b4a4e8c381060126ce1dc825a92571adc5ec48c1844207a429180b305ee24ac1dc88c0925708840f480b30a460bdc8e5892a92e70414997492b83d20884059852305ee230622e932e8fff148c40e86790eca54c4702445d820a45d217bc01527c10886048822105ee02ac3e886c908ba122422887751baa10c4393445d844207a404882f701563bac5868b2f163e2d24059904108c606e40d78af908ba2d9c2f98c8f0652279c5658e8b0e66368222ec6c908c62be47759041036a06bc3e8892b0906508440e912d27e658945d5819101b6312a17bc22103d20bdc22e87d70912066c43988c1112e232c40d852b266a3d343ff90b923f1232e24487d701224c8c5d485db149a055479692c09183117411088ca8e6702ec780445d83d202cc22e82f70442096c84e93f70772304a334cec52a9e488a22ec45d0d8608840f4866903562dc4195922b243919a611082f708ba1b0c05981e90fa221cc44b87331fa111760f480b308ba118c04882f70442096c84e93f7077243e46bf80152216350ca2985f3155225ca22ec09105ee0884334845c8d671ecc359445d88ba54ba353c2df2d991176a4b832b15e62aa422e466985ee088405981e91dd61f443648a8110e6427493381af112e1cf438f8b71265e08a4a538f0085ef088417b866903d202cc73987d7091221e446081ab2862020c1988335156e0104b68935928360c5c35385da8cd307a4059822105ee2304334930c91831f5c2448873010626cc40d88c11752176c3b8884f27ea371c18249b389121f5c04184510eea41c45f58dc712df47a49f1466985ee1f5c0f48221091221e4a1888730d9211443ba9083257e37542838d9b0e3e107c3948821139633f45f742f783d2088405982f708c606ac4b786690d861e4c37984171a3621b423186c3035640543c986f320e2103477183188cd3088417b896f0cd221b470896228cd307a473980b305ee118c5b7882113a62f5c110896f035621dc4e88bbd087a19a45ce8a791366120c3ad92d70cf21714abc95d0936726cc2ed85d70a5633b403d4b9d8f5a5632334c0b303d202449018015002e4f7c89e866924bd27460f488770166118c6a18bbd13a229e640d86d10eca230493595f517d527464cd92d693670544a548bab0ee525be0f480b308c606ac739809110f242749fb83b9087a00544b789b3227a19a24b7d25f10361dd44e892be88c73bac3e886c907722a0217bc22108c61f444b786c305ee2dc24b7c1e91ce6118c3e88b6f0166088441089d317ae06ac3d6832b15ea2bcc6de821b14f24cba4b0cdb71c16276a231c221016607a4231909d12c206ac21e896f13671b0c800496f844207a40d580b3077645044958e73012226ca4b0c6c906561d1438f8229243924ae9fc93f30bb5118e0f48878844302cc0f4809104420d04ac387d70912309ca0d941d0bb629340ab815f00c624ac4dd434190b6410422c83b5068225ba110c0b303d2088447b846292571b3c60348f786120ec40cd8f89178d118e11081e908c61f5c2448995184e506c2ed815f1a11118e23183b51969118e11081e904b721e463d8876844302cc0f4825b10b608849af83b508c5216e3eb8c8b10e5118e0cd887926be11641a0c15d1aa64f0c03d876719e1096e18483b103364cc49dc8bc717d6120c0ae85d6844307a46a2822108c61b0c43693c2844335143eb87ad04b607a4739883d0166216c19c885d0b5a2dbc4108111139a274c4e58bd719fa0d041da82211a850d060f4883d0166) (ReplayFast.packedGroup 6 0x19647254bc7957e372c5934bb78d82414a5d4d123220a0d5a5ced4bf00c52aa64ed8da92b4d2a3642a88570f363832540c77b1d1d29064448c2c941b215c3cd8e0893ff0baca6349bf845e31024ddcc2f0fde3bf413c90a28a33146458f49b3968e2d1459a91131c762d324c1cb19166e177c5a149819e322cfc5a585df164125fe32e934a92e7215442983831c111e1e8af878692df014c99449618d921d0ca3648f79afa14f2465c1bb0ced1f3e45489470a123fe42b188b90012109a392c063190e3ae237bcb2116622cfc2ef8d228cfb1cb46c68c5919c119de33b80390cf91a9625b86248cdf19c42bb40c1807203022ffc6590bfe14ea336c82116cd196628585091649046600f8207245634cc00b8119085e4312316c5df077718c41dd45ff9e32177c59f450593022cca08cc03b0232118e1038227049d11463bc903d194911363608e98877727344e589d518c233f44c78dab14a21a2c1fd8a0c85ef39c46cf429780be5b0a12cc50b16810886444885510a606ae30d912c833726849664141995a395c2d18591259a2c8c5a68b3324de2d02098c301245e0384149806281fb177c6e940b38a224662051c86b10da06fa04ac6c3226e1be410b820f258612a40314091a2424d8201cc0910166510c0598659012200e45198a73163e03f43eb8489014645ec43c8b0d08f62d9c4398395106622142268b61165e0d9c4b0850913ce27846ed892302622d6c0d5809515c611445a9938b16de1adc3bc95ef194a206c36e88f303be52c42ed840105ce497409c88a504e20d1c4858258826303f405180b30fae45ec32c808510e621e404183bb110a19b207ec03901fa02cc32c8d9705ee2cbc0488b1f10e621dc3ec87c120820ed41dc819b161a06ac04a8af916ce141457140fd807202cc43f8141161a2d9c0488885163e196407e898308c6112414b87ad0356410404a819315c617fc5978b5b06ce20cc5b08aab14662d4c5b786b70ef257bca098843115e2f5c4f38ca50e0e58ec0ef957c81fb00e457c8221208203f44d98105189503f60598885007221fc0a08b6701fa19640d5822120822c3457c8091163e2cbc04a8ae30a0a21e484e914124ce06bc1948acb02621754ab9881b040e5a4c17f4131965e21fc5b385dd0d42323c09889e701763a2c6d0450583260d9c4198b610f5a17fc5a98b6f1c6a14122ffd48b0d86447a282cb5b10662d845558a7314662d4c5b78779183103f601c80b310fe050457c87d1044219647759141213a1b24820832915961d1438f822906464df44ff80fd15c5088601c80b310fe050432c80810fb221e428281ab15f20ca43928aca828300e469c9586807302cc32c8039192600e40a0862d01661964881822110e61f042ff462d816619646388b82828300e417b814087b7085c37a42f7816619642918f250c5a0bdc0dc897e82830f6c33780b30cb2365c0d580910b5a0504881822110ee005c60d466f87b602cc32c8d3911ee26ea1edc0b30cb2384433788771482066e059860722f636d49fc403981661964442887f0072020c04280a303360eec1ed8b0b16c6232c0d5896113ce32bc410833506622dbc3e78ae087b700e424480a307b6113605986590a4611321edc03907b61bdc3528b81139a31f44b0cb91191e1ddc2ee8f4d10362ea23ffc4f71ddd1a9637b872f0072028c0598659110a21fc1ed86a5035620844e68cbb2992028c05980830cb21f5c23d848910fe2214228925927162c1c617881b03f255142ed46f78072028c0598659110a21fc1ed86a503561f5c23d848916122cac41986f705b22b7c228938b169e206c7868ea48def024458d85090072028c5848833016619640d587d708f621fc44295cd08a24e2c5b788210d6a4602352c0850146020c05986590fae066c1dd93170ffd0f6e05180b30cb2221443f80850106066c1dd88cb035602cc43f80a3010619643eb847b09122214198833515ca2b34228938b1036497c1ed85d301a21a94350813088a3028c05987d70912020c3618c851e9a114437b852b0de249744b748cb81461f5c04280b30cb219b631c87fe814712243eb80b30cb2309ca0d8fff0bb6569ca9d40398166221432c80390892028c33685ff066a587456445ff80325812051c03901460a5e05986590892148c4d9810f05ed028e05986590072112443f829708c606ac46585ff12c21cbc0518815144a4e341dc87ad0632086c3848c591701028e3978973022202cc32c84490d0221742d68331066a028c9af8be3157d028e39783671066142441089cd139631f449a8cfd1722150435a86b70eee028c54f911f1505028e63e8ec518c220cc2848c99014619a24b9c0b30cb211240488d7f07720cd4b0e8abc92c302cc32c844908c62eda2ffc0b30cb221fc14b844908c606ac5ae8b3121f22e049c689d317ae17fc059938d0f5a0ee4048887f1642142439786590e12316c10d841f270225844cd89be8bff1ad435b8b552916547464285290a5617fc37a48cb88920c2419a88ca88c73bac1db8462852f02cc32c8d3911ed00e60598885052e2e0c059887f137619640d580910b5a050429189b307b6122c4b992030fb23b6403c82b116e24cbc128824b0202081c01c49b3816625fe2c58cbc82831a0442e962106562bb45748af5149e283c5438aeb223620cc1b3872f1702)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c1c10f8b2b06260e5464f86c9177d327e5998b25106a2c9c7bf8b130bbe2f1c64f898698970c040588c84843f4ae4444887b0b9a3dfc0988f0707020c4c1ca821f169a2d045678511039223ac59185df0d1a262c521ce8b17991736098801d00364ae443d85cd0a3a3ce2189c131070256c464d421f9efe026419c88eb043e0c041899116843f2fb410f8b351586312c578421f97da087c6384a2586522bba475c0d906010c4e5f68313166a2b0c5a2802b13ea34042b28dbb01d6333c578431397da0ce410f8ac116720ca45778317199d087e41a802b13ea27cc4fc8d011266263c2b1856501d6087c7798b1b199e2baa10fcff50bbe49bcb6785b70b6612fc0a383df11d625142134131a572221c43d88891e0e0e0473b8cf30eee04c43918e8105fe0c0405d80e506b652f41ab87610eba09b43b183951ce6087c1d792fd103a14941f991170cea139410d823f045e139c0a08b5f16722c6c68c8a25168905067bf831314862c8c5a68b410282177c8ff4a4394862cec5a38b1d144b28940154a438f5e27944338b1916862cdc512c9f9131e49ba189cb2d16662794594421f872a07e439183c31e6206e41898823103a14941f98a43043d0c4e0fc89a11d32087ea4a80fd164e2cb45928aed16662ca439596571a7503f6a4a8f7f17da289410f8afd16462d0407e8ace843f087c1894a2595862bc477889b286272c5458e8aeb1de620d43d78a24843f0c4c57785df043e00aa189c329158a2b0456489e50d6e20d492187af0626289274cc5250af53a5e41a87af16753a0673b879319e504c673b813119e539de95c887b1e0e0e0473b91dd1d023a3e1328e0c9d03476caac4e778c1a1732739c07f00fa01ec4054e71962a3684592413187021e640984e6998ba24a48c54e679312261c4998c5d231539863bc8ef49cb718d45344a0d893e14e24b9ca0d12e5396628886451f16399c2b14e4b842a4052720c5030eae11b271dc90d13aa363200ac80b002a4102506cbe5141938d61328e08944b016c3228fd6901728949068f07101538a64468599105938863188dd29c37142c6f88d3a9c23222c30b8cbe9383185c2ab40158032005c00a832b144a2702705c8350c8a1ebc74b885e9c0b165c30b90349bfb1d241524dd788ea16d26dac05d04ca4b62659c8291c4220aa156c58b1965046615690cc807f164c02081050202046401f4da9964617cc5b545758aea06ec9d74da5818a14ea6c0c8352436217a6bfc51b180535f63a18ccf26f251b26adc4e108d9354672d88209353014c0c786cf13513516029818f0d9e1be44d4c4b307d6479c0314787952e00e455942f598fa3184418850b235e210429c828102ea12846b888a700a2236449f89a91a8a032c17a878712693516004809f248934ce4188009013a4cec87884c7898e11d265ec63b0c622bf401c8aee996b3f644fc48cd8b322332645c32f15a115ce02e8628888702cc56243e39f76431c7e183e31a66322c2b9436586ca110a645c523180515ce7dd8c8b218e3f0c6c089dd07c632f42b98cb528d62c8a65ad0851b023f0c7dd83e327ae322c86389dd197a15cc65a863b1622323c4f38e8b1a8932d639d8abf065232d45764d459f76322c8638fc31b0227741f18cbd0ae618bc31d8da1159e02ec1948afd06065694b03830105224b842ea4573969648dc4f38e8b1a66164408b80bb210a5aec18195a52c0e0c0414892e10ae534ce2c88f7e997b0f8c4ee8fc3218e3eec3918d511efd31665b58635167d0f8e4ee90c707c631646a88b1298b30f8c7dd8c591a662c9a62cd0c71f860f8c62c85911665316639d8fbb218e36044ee83e3197a35146308e8b1312279c62c957f1a1e343262cc73b1f76322c8638d8107c632f44178e8b13ce21141af830118b2354639d8d410d9215b440e4c5998c2262462c8bc69a8b3eec64590c71b0227741f18cbd105e34cc6a287230bfe02ec180908506be386c5e34d45a4ea2c02699c591218d331e562914d28a932f62c88b3087c742141f14aa5954a25a262cc0db01a21b246a087bf1eb24ff478143e3976e36044ee8fc319163eec1f18d3318b22bc45a68b1724ea2c1465e89e71a021f8c7fc4cbd9f863eec5a6873b19163b0c3bb91bb0d921efc73089ad198d31665db8fbb19163f0c6c089dd07c634cc2af8cbd22362bf455c882f18b1350e97b92029a730e547584d338abe2b345a58afb03921a344c58d0100ea1f8e0758cce87c7157c18483e32ce234e43f18acf21222c8a3f1c309105e34cc19480970fc63a2c55e89f32392142436a89649a73157c5a68ac3221e30b47788d049a67262c4fa868d0fc6072455c4d09850e0bfa678cf6b16d533b65938b310bc62c92645cc8b197b1cec65ac6c928d915ce66785d50bb215cc26d88ca991742146454c93853a2bea645cd811f76322c57d8e570539322e7dd96bb1b020ca456685f31cae2af263dcc5d1a7531c65778329158131a649985b30d921efc8324c5ba10a2b0a62cc1c90d1a261c62e8c59166634145764c598392046c346898718ba262463e898b1d160f8c6e98a4f141e2a1c5758afd15f6328c7ca9139005a335a625cdbb1a0227d40154c2d964e142458b4c1d8c76335c62190869837404401c8bec983348cc57d4c1386b60d540da91a297db2fb432c8b1297df3edc83c94b497db) (ReplayFast.packedGroup 6 0x22241104cb5996a29a2110c2211ede0a5414449e3a202440c4f180149f1f2b5c7c7863b00722b9a147c6c1042a29e4129828f2295412e06d904aa29708548ad4e7fa43e16da07fc0ff0b7e3b6c03d47a98e9e392a1c4c7a9070e0e246438e7e8f5321fc3d44e7f9c12474a04ac03910fe1892007ce7f0f26484c623800f031e02523d4c85510ae1ea470440d581aa01ea332c6630cc945062968c84a27b138c33b4d0f8e86343a897c01f07ee4b0a332c66500290d0626f81bb00290b461a088f4843308bc39f8eb1199e06e485e93650d9a08bc39f872125ee00541688d312b16112c10c88049db33b645af51298f861f1400a5127994e1be2890c88910a5439e8738840a23b1d1488bc8271056168c449510d8e561ec4abd87ec81fb020c07e510ba98e2da2884cb7116cd441640d90f98ede13743b94f4f8fa63d3a866c0e50601432640d85250a4642c63b7877509561232856d2f91a09420e293852500f541e60de80149443158c2b38631144140c61d6919a9def020c04283c099971d046fb48878eb2221c7078b22910f14bc4438ccb259a4214b244ccb9bf21d6444390f71efe3bda443c759104e221c72b8b22910f22246fc80ad0a5e221c7bf8023210a41e2443cdf9166622245a685090a5e221c5b2875921064b345af8b410bbe3c1c56781c9140a1a345ab898b0e563a2c66585389def14bc85692cd0eb243dc7839030895b16a4020875927e23bdc00e912f010610f4256503196822d342ef852f206142b629790852c92420e84280ad20f35b04829c3e3210a1d646678eb1045e152c0dc8211078246f415f93db0e41332e68086d3110e21ec44486fd20f2414c5b285ad0a5e37e4596901d1e0e03ac7e58ac9063607241ca868d1996050283cc6b710f622247c88e8b0a1614bc29d8401005216b483c9083195a3e8c2d48b11015a40c2841ca7b11e6027c450910905ca2b9c0568b10a0f33a2c285852f0a7602ec55984030052376c2d68cad0b522b3c8188303018a07e42e388ba9f231adc2008403005237cc285883519ba1ebc4e388f32ace217c0f289f3126643c42d980a7098a3e42829c50b1686288c54d8a63168e2d145a6910d0d6e1ebc42f89f513e627dc6ed8df311e624cc74a89c719ba07948298e670b660f7c26288a1129a41e42018474a0f347943bd84749ccf079439586b70bce17ac4dd91491cce1b824ddc72b2c721df44dd505385ba0b9c56d80ad1609399e0f282ef214506ae90981ab051126ce6fc89b29b130cbc56049b38e46188c605884f10f6221c05685dd1efe2fb47839469215a26cc58b8b151cce2af24d9cf7f2082414c5938d89158635ac4ae8c5d12c226ca829d0790672414c4fa8e8b1ad6420c5645053a3e200ac1ca839f227e414c5648eb10f5e2b1a856cbed156e2b6c56c8e678392399c34650a586b60d540da83c2a13b1ebc8f85083906a48044fa89f313f23a2c6808933131e36ac5fc909721e216cc8fd9081ad9e1a2c0a3894b897a252a83cd13f157d41669288d3aa0a72bbc5688ab90a1644fa258ccbb18c212c2820cad9166a44fc56050319682142ca345011876a0ecc00a500b8fb226b27c5c5991f16155c81880d781ae01ea5e5cdb7179601ea782cf05175131be2948c6ea00309b41ad4a898d86523c3c5916d282a1db43b78015276e2a242958bcb2aca06349454ffb8f760e9c4304fe78bc6439c77a4fd995e229745824fd7910a4a3a7e8d35901020aca7ddc5210a3e01ec40d84191da92f565ea8b669f6f1b2c21c85770cba15d62be85750aed3e2e30a93549efb038430c85569edf38249094f6ba2de4eba03ec73900f901fe03f8b369df31b2425592b31df13d4e4208b6a9e9b18d458b4f4b8fa63ce63ea80149e6b14ac794c52900f53c9657785df15e13c367c1885e80ff1cc459d407d8d82489203dc07b00fe01f400a4ef98eb61c72778c7bf00be1e3c40284a51ced3bbe0a885d89db32da4a628ed7845e1cfc6274eb7964617a45a047cb963e17a459e47c98f961f2400a4eada1ba160274cc645167d3a5e2188ce4989f1b246274e8180722c9273bc6c91e0539ce5b38e2d16d1387e59d8b2d15c22b245a38b630c6207242f188311c3d331e5a18b551532331a720cb190e622c726f0cb0105be2bb269bc5a500823902666c79d1999346e2859268996f00ac621805a807f10ac01f4267876e0ee41338014993f24a44f04c9780823f8c0838de1036244ba625c03918961dbc3b692bf00c24aca625c0390f2a1e5c95992bf0ee926b63398671002923ae976900a8ecf217c15488628c3b1d4467445cd992e0052189c6c30f26214c37984b31a350a2642b861d1e55087ea18887509c621da0b3c167026307540c840ad870204c447580ac81fb02141e140ad87023c1c95c888910f6221c09885cd043e312c189839513a202ec05880ad01ca03545d58cf30bba0d6c1448063095212bc40e86b50ece37e407e414190ce3a5c43140fd8dfa3dfc33a8bed193e03f44d6831d1226086c272841f0282158c4b4896d1a0231844998bd713ea1c4438689b30fce39c48c58b64989704c41c08c4a843f087c0988527103a173495c887b11123c1c65b89d1017603545d586c919e62b1c5af8b1b168a2ce42ee81c90a1618d469b4cf599ea14ea144c06105121894679421f8b9a04c495c887b1112)) (q (ReplayFast.packedGroup 6 0x376429585290c4e01ea19ece2516b908ce6d48b4c83970304010922b0d8641c45de807a82fb2dac5b19641046500860be851d1bb200820bec1cb02fa53d401c878b0f264474010427b91263ff20bec1cb00421e4c13d817d1e0e2d9a0bec79300721e2c00b817d056a2da20bec7770f2600f401c8183002e1e2cadb89e118ba1e543cb920b0dfa1b0c2098b0d0082115452e8af9067a05f222ac0390c5e4f2c291845d08a7483c8c544138f2600e400b878b056b224c7cb427b9e0e2b8a0e5c0210f261e2c3cb87950d860cc49058335156e0104983822f02fb483c9ac402180721e4c3c5803d00423d04ae6817d03061ddc0e54233a3c621820e5d4f908a6210a0bec72f09362daa010c78b002e00f43cb86c302fa2d84011851d0826305c838802082fb05f401c8793002e00f43cb92cd01562c7c5b38b69161a2d6c5a48ae30a461ebc2f9836b1c5a161c6ab862f072a2be479e8a152c5905f63cb803d25da147401c879320ee1ddc15a4017a196005a088c4130a3a1b0c5df8c1700f5005e119801701821e2c361811116c248947a04111846600e400b8793007a1ddc15a817d046600e400b87930f1600f40c1913702d204445848b1b16ba2d7c59581cb27ba489cae641cb94562a8c53589cd139631f462e91b50395044601c81830eee1cbc22a827b0222295a22ac039162211545b5427b8e5e114c13d849b9042272c62e857888a747844f3427b8f5e1cbc0b487771086114c5098a8b15fe208442d89d31396389474a8c5d0fda1fbc13d886088a71ddc42087af0e5e3b14229849b0fda47844db44538f5e1cbc0b487770ca61f9c2298d2d21b11f9e50b8c991a3a2082229cbc108a62082329c7af0e5e05a43bb8a1b15262f045c0845393a6272c74a8c5d0fda435c42f8e5310c10ad65b38b69161a57ec5ad41cba1ae216c7628f6d1f8e384a0aac15500f5060e3298a49161d05f6119879724ba00e489b87930f16148c32a85d502fa223c9564017856a005c244875b0306005c3ad82b50f2e497489b86c30396196c95181ed0e6e351c38e843f887e11043554017856a1e5c01e86c308a6005c3ba8dd52545005e15a87d32916005a229c2692865060e0c1801688271474245841311d50ad67d9936f00f508ce36190710f2e4974361823300f614a46db848b0dd63e2c9668735056a50ca119c23308a5189e107922884671e5c01e91370f2a1b0c3138151119a4b3439a881d0ba208cc3e99335263d114e3cb925d226e1b0c60b851d259a1cd422985d709121d6c74e8fc90306168c0f680171a8e072c7aa44538cb6195c2e5823390164c64a19418384664a8a01ec03d193a1c8a01ec03d205e44dc0ab80390306196c32b80152062510401e81830cb6195c89b81570f2e497400a8453206240bc3c9862f1e524422229d1b9282217620c1c039007a18bc89b87950eee114c64e87e716922da458f8dc3105e278462e8bdd0c5e055c4318dfb072a060caba818f024d2f7601c8b692a0e218a3f3cc9d08a600e43c9902f007a18bc89b87772b2e1f9c5ee923b298d2f7601c862f02ae1ddc1af9001238e50bc417886313e631f47618dc317ba324a8e3c62f02ae00e43bb8183298e049c689c82f10c6177468947e7a26e055c1ca8e550f1640bc01e862f0f2600e42298c9d2b2e1ddc8e389e713c227ac6578c5d131e0cc45708ae715b620bc2f988210fce217a8e3c8431e2621246d48b868fcf1f9c34551b99aa64db46134f298eee1d8c1ae835b072a4a0a229d02f0f26547a0c1c1572062005479883af031e0d743b18eef24923ca201ed02f226e055c01c87970f261ddca9c803d0306354c800839506be063c2ea85d70a461224a9a845323723b5657d86af86562d9a229d13702ae060c800818f00721e4c3c587972a7200f444781870d861abc35684531da946e6a20923b279643461958cbc830744dc0ab8c6f0f2e1e4c5e5818300f6014c0c6852b21a140be89b81570f2e1e54916902f20021d8c8dc85db18de14ac03d51b9a26e055c3ca922d200252f479891b9002940be361902f2b3946e6a0d8c8483072f2ca0d84890bb6060c0af806308f201ea8dac5091945462e9d3801492ff162c4bf48139026203c42085310db945862af86810c62462c9e94179817645820b9c17302f21a328cdc7a70836187c25c519996c620c4964918b80722cea849d09313e92ed62db85b302da0f645da5185951a0e0c5f28e0d10a504060809352a2a706f418a4c1f837a307a83fc0df22a532f65788cbd15d9334683f8cd08d3b1b0434e42fd83160a4417e838aa3070ed400a50c98cbe21ca612c0fd219115b68418c250ada26826f6cf191bda358a80cd019159d3b363c083751d9946061978ad8a2f719c49465175941253ea8b8cacd1ad22c828b6d083263243228b1c7d70fb200527ead3f70876366a662ccc510f6221a700cac716722d147ea8ade988308a4620421f8d9237143e88d97037a19dc10f8e0109be366a8abd1631ea2455a7a6cf4d1629459e576851115dd386e2ef8e1aa2b70e7458140b9817201ea8abd1b90cca004a8a6c875037a21ca084cb1105b22b9a01dc1090075096612c8b22a1e743cc59b507f8b221d04219907f09c615d285bc365216e22723cfc7490f3d2f7e2158bdea2971afc49a81e50e193dbe3228a688d4b215c35288548443) (ReplayFast.packedGroup 6 0x25ee1758deb1a19253e3008a291f0518063008b0d111229042ca96308c031e645d5833115a644b49a195848987388457485952c950fd61fa8d0b101a34f4ab643f59a16177441e8a1315161a04407880d1042273465d84c320561b8436e877704fe0fd441a91d31621130e685882113a63a541fd94c90bba20f45098a8b0d02484cb51887f16162c447c18835098605a45d5917289870fd4300877d059225ec3fa87ef129e130a6f1c80f101a34ceab68de29a171ca4398872d16162c24445878d1a1534368f68f830c0e20dc8908d331619312641b8f8323da31245828d0d0c1a14747159493090634ce1988d329c57183428e92ce9a6755e45694d0d975653fcac24c499f0647b441b885d103e1a04624918f1a1a2eac0c588951519343630693c498931834585880d103e0fec9e2877700422c1c398925a976b420c5428da9045643721fec52f07c64b3458181758d02142c8a88b0f160a178c41887e114262a2c1f18b0902ea25746308e8b125226244f38e2b0b661a2c4228841092e12f4140923882eb4544587850b160a178c29c875310621f841fe809913c227ac494898f0b661a2c24f83d9097a101c78484f081332c1c587850b160a178c29c83fb235a20c45098a8b14a62114420828102ea1ddc25080510de624fc36386c5080e427c04c800b1a1a41f45da43fda2a22c3c2858b050bc614e48d6852f10621f845098a8b1f2a10046248541227235c44738d5f00de24cc4c489f31a1a4b6c1fe8e3f162101be28588310b6e16cc699814700de11d2624caff0bd2142c3f089e713c227ac7458d011252263c8d6853907f6100c6b685b70b6602740b68c49160a22e43458147097a13c44a788ec989331249398e87160135b63a98d6d160a31242d18b011d8e19145884d6d8c6a18c45888d6d16013a761098e088a8f151c10780d8978755a46d78bc29c270e8c7094e778f6e4dc2729ce6116150bd663082f52359325e2c98c969c4321fc22ac4552206199443b4e1f95e61cc457b4de98d961b345324ddf8076053405c4da98b1e3f8a6c4c87b10e91a7e019869e9ad3559c77d4bb5804a2ed24ddc04f1375355e41e95b89aa3395c82945ff8a5e17fa6a3c30f2511348635b910c952318ec5484c39a1063ab260bc5f31aa1149641b8ffa878f1f441e344478a4a111a5cfc72b2c7128563df8e768d6714947db45bf8e561aca290c529173d147e28e95a482c71f446f440d98a3e058a03dc0d900f5054e0a9807a829b053403d415982b201ea086c10d00f5033e067807a81a7034c03d40d181a201ea0afc15f00f502de05b807a816302c403d41638a4201ea057c0af00f502d605a807a8133026403d401d803a058a08ac01d0229006e00d81628227006c089452781ce149c339867100f216fa293c0e70a4e15bc2dfc31b142a16fc40e456f877201e2293c1f1085e4dac10a8dde871b2af456091af159907c60738fdf020e0ee41db8f79182e059e61c807a82c310bc2c9857e81cf420c2b7831d03e20c6c9fb80e7226e4412073c56f06360ee4293803907620c748418161271e4fdc2928ee303e2146c1c682ff12fe10bc2bf859301ce059c6908622871b15bc18e908306364fdc1d885270a4a3b8c0f8818b06060e34690c83d11d644122b7c56f2106146c0838ab5020e30de19a8c368adf15bc841851b020e2ad47ae94f497bb08243a8824a91d71e4c89b819d11bb2d9c19a8331159a2b9406d95f29173177cb6547978a16179c24c8e9a80131e4c0ce8b6728a200243c9819d0d5d00263c9819d16ce00240108bbf16961e2c08d8b3f166214445b18b5d0e5e1b4c3cb8b21104226044e689cb13aa3a6c6308cfd131e127c84b84070bfe004481d96cf11ba24e23cbc19d0f2644dc06e8b672be65472376c085010219dc22440098f26008459f819d16ce1e2c3cb8009226d159e06e86191a4100260e781690eee002406e86190b364d3c2ae85210a3e1bb403d833124562b92004c11b16622d8c5ae872f164220844e689d313963a545eb8c5d19fa42745b5832b00123fe407585a50137010409a400995f630f44928c610a221cbc5578a77146e18bc3238a030f5a1ecc774934717320e54587883911d6159c8a588b90012051404d90b70bce14ea475c4210e0a08c417282e71139067601087930f161ddc85989d91ec21a140ce48838eee1e2c3c98021216627647b0819d110625aa0cec981033a2f744758d2d95b2347684f8d8891d7444c4188ae516622efc4754bdd964220c458a419d930206745908b15162e2c4c420863113d6263c84f8dcb157906764c0819d177e21044f38e8b213e2fb429d8bfd1f1e35a455f8f8f1ad218c45604bbf967e2d2c3188b30833b26040ce884115ca2d2c59888eba13e59fa0cec98117da279c745819d15ca427c8b8419d93ce3a2c524898117da23ac29d819d15b6031c84f8ac2833b2fb418489eb131e1a2c275909f13ce3a2c29c89eb131e127c346853b13c224a46809041178e439c2db80112076425c08e8475033a03e4472895094933c1c70f48eba13e0b2a329c5111c41189e42f8a69287917367008b1a8af3501c5b5452ba7462c4a24dcb4b03922b3222ed2410229115688183b90b99104e3ec866483972efc522807a82234eb458d40218f2e00f400b80210396044401141cb8826008601087950396))) (q (q (ReplayFast.packedGroup 6 0x2b9c49e8729223d24f64108c811d3627341b3837718c224cc6b888bb235a239c49e90c107b2101a885cb6b0ef22d5c3bb861c9c6f0cc45b44d8b8606270e9128601a4561b1406845478a8e085c6c544cfa2162254267800f16ad133e8858895099e180459144cf96d22d9439889c3162238dc7d18b4122160bac5a68ab3147629ec41085df0a1627344e989cb13aa3a6c630893317ae263c200853b243a487c40a82df05ce4e7c57e800d113a234c4a388b9099e18c4319923324462e646019226a467206c5a0850b169a177c5598a7b1efe18c43199223173226fc913c2a716bd22e631b88b8a447109426284cb0b65487e5b28b6913862c4471b8fa3169a2d042ef87310a1620844e68c610a76272c67e8933126a1ad435b8b5f243e20746209082a43f2d045a68a3b16663dfc528903b07ca16ca90ec6bb24370b944784e379c6e442a908c8ff040548363a8831293872da444a89c3230a531c19a838106022b3c06d86a495632ac442950fb914e22ec47688a107b24302678d2cb19e221145b54eef9e6a063c0c58eef091602e211bc23721f5482e301815d0cb63572904c0d30ab147868f08b10a4070a440c58062a3ff3cd40af85d92ac22f4a8fec5a921d543ce8798ac515e646c45944b958f062e54aae51f9861e1de49d68ec2a3ef4b2c39181829a23344495251ed89fa105c23751e99b8e021482850eb9b560fec34590eb210d405e4fc898f13ea34047458dab193247ec84b8bf9202e3ec28f3c74d23b31b0c80a8793194e1bcc8288417081a02146e391d8a213398491f89e6813345445b58b2318c231f41978c8f15ce02643918b41235e44248d651e381760c028f0ce4715cd30d62cc8c34a3bb107c24083f8a3b72f3c80051d98ede1dcc26e848ca38f3d9c3ef51a58bd21914716518fac7e2d3a4afc95f2599462e1aa83af075a00528c1c085010219fa8b9c0ef01da2e6a8b8c085010219dca394ec984ce3ac2552caa5210d36267648c1f1b11450e06880b8a243137c764511d80f60c02621ce13188639aa6ffc41f1e3d23de65d8c6111ee1b820d4c0ef03512e565ca8ec2977b2ef46ff510dac822d726ffc51d103a19e45e5815f206217648a18015289637fa884c0bb1d810ad61f182b4a1bb1efc3b74ed9903e1cb476c50c790423634195873116be2bf476b8b6497a72f4ca5e85d50bb242de26d801497a705745e94d558e8a355283bc0cd000e596a838c6430c8e231a837d09d1bea337279cc4750b65336e3a28cda92df354c7ba93ff02ba3ce2310c51d2b0608ec241878f0c16176486a815e842f38341c382168aa31b1c4b742179c1a085c1828e0d042e188464385510df208344b74fc58c623f1400850538efa2ec2820c87310ea0ecc4d6503f8cca3e2a817cb3b18aa44ac5704c25903a420c1368c251ee92ed62668bb49ffb22244b9417f82fe006a7fdc7b32c153f2643a8873076619927e3c8732bee19927dbc5e9191d3ece3a18cda9f17460c43b4f798bd20bd2790c3a31e413d5602084630a061694736846f07d20344aa481329e7b02d405881329e53198483742a78e1a0a9c383433b81a604ca0b9c6310bc605ca0cbc50b12c905ce4e689cb13aa31f467e898f108a0a0449985110aca05cc34695d5126a16dc0cb80a51ae20cec9c44c7b98f62782784c8851ac219944394efb85620052390c73f045e1c8262fcc5f23e1066628885e30332158a774c22f25ee1cf47588ccf037200543e482b11a62074c22588049dc719ac33380148afb2e2c2be4101971615f42bb810502023daa5c5c81b1716420a763c107199d3b161fd8a7c9b07193c6c1401b9d8a06cc00d4ec5a9da06cc00e4aad8d161a3424e8aac9d5b33bc3dc91a49d0f1d140604e6f83be080272fc64b0746218a179c6b7197631f449a8ca505e6210a72ec373235d38ae27787f49adb107c5284cd3818e37b210fccd3043d02666b690c7013135b62d48abb01320f8cb5a411386320c740dc81129a7b19e403d4ca186be0f4a4dcc64113712a363a0852319a120a604c8f0712c259ea1fec7411d6505d63268ca0813305d45468aff259a2c0c3a680990bd2177c5878b0511120c4a04cc3fd0fc205d43a68a8d259a2c0c57f86d31a7a2aec6b68b050392173c5888829131626247458c7d1c5616445808631200a0262715cf5d02e920a654692cd160635b458281750e9a20a441545cf8c6a39742e74d6d8d0a05d269ed09f02e90ff60ba8b0b213e2a349668b0315fe454458785e91ada142c55d8a59160a44fc1fe8ad29a1b397c6d54d0b81d615aa546c9d902e925ee91295f3245625be362807a82eb395c0ba4601951a25bc909417595fe4b34581850b0c022c447c18f07157625ec58285df0c6a072489f868d15a6261c62e81750c4d28a631a85df0a161cac84e89f51d163e4429c497b8c022c242d18c3528b65964587494f8c6217a445b8e608c034b345818aff13de2c3c2f484c32a262c1430088812c2627ac4c78cad105316a42c88abb1cde2c02300c829104e16a42c8875315762c04b0981c90c6240fa2e7cf830c6a189a1fac3f509872c3c0c1803914110fd61fa8b1110fe130a1fac6011f06181c42c897b15a60fd458386c32aaa173a1facf830c0e18048908b0d129e222c624885912f62b4cabc848329e62c0457f8d0b07ea2ddc1fd84fd0971) (ReplayFast.packedGroup 6 0x21141bc877709461de4101852f074a17bc0f082fb004a229c45f88d9121641dc199861c83c30e944928c7d06d620cc1bc88450126128c37385ef004e22fc48582730b5e23fc16c81e112690e961d28c7d0112024c3bb8779040618765a985a18d861872101cc7d0dce02244668a3302422c7c334890511ce20cc1bd8b690b420dac4228093124a246416c820305f614cc06187cb126a0e9c1a248cd8b420e9663e80930ef220cc1bc836b108a2494466820302e24c0413981dd234e2422101c02718fa024c3bc883306d6211425183790dce249416c88a7117e0e9447688ff121624d4101827301520774a4c47cb98fa20cc1bd836b108a024c49282d90a66030c49a8149033e1f2a466cc7d10660dac09088450126128c1bc86e7124a246416c82eb05f60ccc0128177114e22fc45d88ed11b2242c83b8533018624d43e58395074e29eca178eb1238a2d7a1d3c3a70752377463647cbaa82330c4968ddc8b4331f4419836b0112211404984a306f21b9c492891905b216b48d785ef0f96285c52b88a7117e22ec46c890b0b420bec19990768b4331f4419836b108a17bc04984a30dce249416c85a1119904861988120854309d4aa0427390660dac16c834526020a8413a412184e60e540448273072e2be463e883306d604844228039167a17bc04984a30dce28cc5b08379117e242c45388d9235e249448c82d9065e2b2c83b8fdf05f62fc4466c3a5126909ce63e81210112024c5b0877916a61b0c3bb8273124a5504661825502721dbc3eb87d9002a0cbca11932515951ab658e81ad8ef22c62090c331024231f4049877704e622143e08fc71199048663e883306d6211401c808902420cc43e5412198fa20cc1b588450bba09cc4428bf10cbe160c63a86ad035a04848694bf1807202241988b3d0a222cba5dcc6b716512e6e5398a3317352336044892510660b6457c8935072e1ad480495408d3b1b0ca3d45a18b5e145c0ee930084e700e463e883306d6211404483311ef502261398bf118fa024c044951303364cb45dc87791686423c59b43a584fe4d8c0f04273833602245f8827318fa0dac41e8b57012633c43bc8c3516c9066e044827318fa0dac0cd8b41235e2c8a0cdc08918fa20f4a8988cc81132fc41398c7d00720e942d0819b0d3a02245ab469d80723b5c57e83250b522b3a2d0c039074a1d0c2d0882a874b2fc4139803916ae1a7465d8b5f259a1adc28e85a10aa60e9441545a184e61682044c08916c92fc65f8803904e63d74827883d1c8e16862d096469c8f08cc2d39646983f45bc60f4bf19eba09cc63e836b107a2fc45a08cf1235e16645914bf19eba31f4419836b107a544c04988450eee26043618bf10a87150c40e4bb9968e423c59d492d80da0522466c9811c8d09ce4928c7d10660b647b2839d22d21ddcaa08cc304aa23344968273071a395c58d92cd0d6e3f7458a427398fa0dac29791ab065e46bc13992cd071b1b2486e427398fa0dac41e8b3504e60e32496cc7d22d23d94466832f0fc224941ce8cc302e2128c16c8f811e0e481c84648cd98fa45a4492839d198605c47b284a32a820b647c086e7123220cc1b588cd004a027445f88bb1ae2242c46b88e7065e03347db8533029201b46ee8934919b0bec197802703ba315445f8ba524211b9e48c8c7d10660dac16c808b011a1b9c54783311556403c7b2839d22d22ee43bb83d30bba2a9c4968ba518ba2a7c46686c301760bec0fc909aa01f2acc3c39513211e2a6a5dcc6e7151e0cc4555883d10ba1d541978e2914fe168465948cd97722a4c66b802b1536233454b4fdd8b5e24d2748c779099d1b9e63e8e470bd22a5c1988aab0a5e4b3436bc9610dcd078636b81e087bb0f742d9908709260f9426284071fba109a5c2d083201d26f620f91928d3b00e434e8afd137a3a445c2969a9d2300e434e96c0937b00e4966819b137a168c7cb8c57910e224a4dec0390d3a2bf44de92cd07c6066c2d4803923bd26f601c869d15fa00e43aa805713791a7634e8ed7187f395c966469d8eb21a725f5c211060627fe522807a8d3b1a74350c96125991a7601c860d0c065ab22a6d1bb0029042601080390a9a2b9c2ee86c32046084c5f5925d25da2dac08489ff16d1042601c8b23204607e457392cd17e21c8c1fd882902120dac8f089e71d16246c9e88e911a1e2b3a2a6d5f3007230fc5b4874f104e3d74350854d00460f8c34e8892987f085417f803900a6408c36286c717470344a4349ff807227fa51dc73f018113ae27586330d1524f695880b8899f208462b87f484b32da45b28b4d099e09645d18b57187e28ec20c8b23046624f44f38e8b195e14e45c085071bb22d7a49ecb2316d63bd47a98b41101e3a6c3618021127928ee5ab8b6b16d228ec5a64c3f96ae2d345b58b6907f628ee61f89cd18fa28ea61fcb8106624d2251dcef5168228ec36180210de52e8e5b284cf04b22dac5b48b4d0e62431c4e68c7d1dea2d045d18c3f05ee456442481f917fe2b9a61fc233298e0fecaf54ba396d62da486389cd18fa2d3477a8b4119761cc436e91e5101a2d7c7528ba3046509662678b6516d61de45ab86c30f021dfc3bb8b692216096449e8821139a318451d86f307f630fc9e84a3b8e6e030249ec729223e531a12cc23316462d5c5b58ab314762d0496582590662)) (q (ReplayFast.packedGroup 6 0x1de45a140458bf63e4a021c26715560ccc0218c3f152d010e30084ad155e16bc54982671556022c04785ad1062010c54d83a50bc61a3c4c589891d1631f472b8a8f108a44ac2ff835f23c62a0a021c2671556168c1338aab2a262acc021826715561ca43aa808c8087099c5559513156612b4557806500ce01140348043008e0ccc7b68f5d105a38cc446856e8c0329fc1338f07155502360468aa6895b099c5558e57095902362d78a9300ca019c02280690086011c1998f6d011a023c70544ad84ce2aac2568a830c02088454d4601951e099c55584ad150602b419992cd152e454404585df0b9e27bc55944ad84ce2aac19992cd152e2a3c8a885af1526023c175861d018e29fc3008a9b074a49bc4c58d01211212b230ec26715560ccc9668a970b5e2fb45478a93011e0cbc3008a9b0bbe33d4937460194fe099c5208aaa8b5f099c6fc8aaa8adf0c3c5534333866621741338aab0e8615bc2d78a83104e0f8c449826707fa2aaa2d7c2670dae2aaa2b7c33304ce2aac3a190f7153615bc54180ad15160e7441b85af152635f46878a87065229fa2d7c08b011e0e9479f8cd68adf099c555832f1e0e29fa199c26715561d0c5598333200a2aba199cab304ce2aac7e18aa70f0e099c5558ab32a262a6c2f188310e8615bc5478ec91bee2a1c5498653066629fc3bc909f153d15be13389dd1555085e10b855b083644b4182454b910a3c246b087cd207d14ce7dd90348813054c03143a58c6218ec3c3436b885e152c2bb820721050a861ed83a484cf0cac543836b154e14cc55982a115463ac439f826685430cac5438533156600e43c3836b154e0cc4541833514fe0a842d78a931fbe2a141db83b10ade4e3c5458c151fca20e45578981081116be299878706622a0c19a8a7f05422a6c045808f0c621a444c58caf1b1a208454f872901d21804af9453386d62a9c1958a8705422a6c034806700ca011c0458043011e01142998a930c761a444c58caf1dae3db4410872905422a6c045808f0a662a4c31d8691131632bc1988a831b1a495c54f453386562a1c19a8a7f05420e9e2669083192d0dae1958a87066a29fc034806700ca011c021804506d60e9c2d78a92874f14cc1988a8306562a1c1508a9b0116023c31d8691131a0e9c3988a9f0bdf1b0c074453386d60cac54382a1153601a40338065008e022c021808f008a1e1c2f78a930c621a444c58d01002203ac66785328bdf0dac1958a87066a29fc034806700ca011c02180450b5f2a14117853397023db21b5c32b150e0cd453f82a11536022c04789d5131e1a44aea862f0a661e1c2ef863106d514ce1508a9b0116023c4ea898f0d22274c1958a87066a29fc1d3863b0e5e2a4c7638aa2874f3a541d390d888130a8454d95d5131626246578c7d1b1a211454f83a986be31ca150c7dd05420cd453f42a185420cc454143a78f5a1ebc55186c919b50a865da8a93103e01a40338065008e010c02283a910360f6c1d385a501d238cc20487290eae1d144108aa71eda03044e582a1152e3174557909d0a651026020846301a20fb41f9846a87b72dfc10380d887530e941d380bb176a2a4c547850900d2019c0328047008601142d28041075220848e689cd13a60fec6308e951b4217741ed8e3308121d5c3a28aa71eda0a8486c87af155e14ce7108ab288130114023806500ce01a402185a500820f6c719808d011e3d542378aa709fa133c15087772af22aba1edc75123da085491486fa87531ca47aa8aa70e5e1cc45518dd9153d0e9e5478bb515260c0c10882070b4a01048d4813300c603acaa484fd081211bc233872913790e9606f8b7f04224d3a1b5d095151d0d262058552866717cc4d895d4854302340478e9084ff40548ec90272aa909ce1438e0884071b249b441e194be47c452d419f967e3c7c59841779db21cc45b2417183f24eaa090c6c307b503363649020817b46cc34640a98d9e122c86a940f24b902864e98d8c8133018c30a8cb081135adc04440939326278436f90291085022604480930eb2315c41640938112454465940898b3a2d343ac85910b52221c56782332c8e2b9c15a92cd1efe445c6e58099131101b6090806d011238da036cc7d012620cc1b588450946028413f802703c21b9c49282d9073a550466181dd02e222fc4d380a9126a16bc03640a984fe4882036c0a118fa024c13f883306d6211425186e7004e22fc48588a711da249416c904301520524036819f0541028648c82d906d60bec01281e10dce31f44198093108a128c0bb80a10da643a419882d9124a31f47c0812101120e745b440a192320b641b582fb18fa20cc4228177004a02f429980a121da31f4419836b108a024c25181210dce249416c88d311b2239c453910704ee3e045ab8349075216bc0a440bd92320b641b582fb18fa20cc42281770126128c01280890dce24d40668333017a29cc5a9915f2b65033641982d9126a31f4049891906d60bec42281770946080c01281e102420224373892505d609cc5a98a6716ae43a4a1582771f023b5c1a48b4f013a1afc35e88a3114a23b446c890b074e46bc066427398fa20cc1b5884502ee024c25180250dce249416c9107133a229c45f88ed11b2242c83b90430bd21f2a101c1e101120cc45b041e181121b9c492891918fa20cc1b582d90126) (ReplayFast.packedGroup 6 0x417443a58f823f1a192c61521a50c567188b0c846f1d5c23241f196d22c345ad8b5315f21adc0d241e18e8a1b24229419d874a130a01bcb150c622c5a01aca091089000e32e8661002900060018a73006a0004535822f0e8a0674218842d03c200dc52382372a921b3485e4037800600da0f0c001199e29aa0cec00114d61d141178c6a820310cc3a28b8b1741015e3a284330b260402001c00114d6015c52783290005015e0008a6b0e823acc0008a6b0e82015c5258ec9056a02b46a84057800229ac1978003a10a291a000c003000229ca01bc33514e500060008034806719746d440018002296c01b85930066000452d803700ae0286266908280af00dc0008c9714b500ce0008a5b020e00cc4bf8057039a198409a86b1089615fa02bc001062a296a01bc335148d00ce0018a73006600d61958a4e8067015c53b80331496000c0008a5b006a299c5398335148e2a145da84cd273657cc29380d1112a1b146664035800629cc01a80370cf901ae5eb80a080af000c5398035006e19f441e80331496000c539800114b6299c19a832b148e293c0f88bb5112100ce001833114e5005e086831a800b2f3c1369610800700046fc8a5a800300cc01b801714be144402b800114f6000c31095130ad6298c680898b000a21ec4408a7714de178c3958a67213e372c523400580061c6c413400380ae29cc3968a670e5e29bc00b8a5f000229ec0018a7700d61e2c002406b906200dc4428a6314a218c42f1819912d2292c63e83a9108900160018a7700ae1cb4533801714be1c6c0028a5719d240dc35a8215149601ac28890ce80d7005c52f800314ee20c40008a7b0a2200d401b896912da24d40368bd705ae294c3888a4f0f5a390a002c8310abe15542f4896918c231f46d583fb0df608546b18a4a8007015c3968a670e5e29bc0008a7b0e36157c01a803710fa1e7442992b50d6a000c52b855512da2f5c38887ad10e63f8443a8803229a135477d4003a06e084c706400180ae1c6c0008a730e5e1cb45378a670d861e2c1924001806e005c52f8511006619142b5896d17ae34044fa8969126631f441a806b000a000c00089fd033a298c3c38a6f22a229dc2f185b30b6e078477a88450f0a1e0c0b78a3e83c3005c52f8511006600dc322856b1a0227d44b68bd7033a298c3c38a6f22a229dc4b4893318fa27f43aa419d806e005c52f8511006619142b58d0113ea157c0f0871b0f5e36445374057802e297c288871b006a00cc4fe803700ae29cc2b48a770c4215ac4b4896d18fa24cc5eb8ce10e1a1c3c53386b50f5a06743738a7b0f5e29bc3aa8a63111a1c5a3aac0431062178c77a88450b6616dc140849702de43a2373c8312a26298c3b685e326e5188632286310112544c531456980ae29cc2b4915114de005c52f85110abe00cc01b888910f629ec7bf9093213915a600b8a5f0a221c6c01a8033006e0c4c53386b71c05015e00b8a5f0a221b9a00bc05714e6005c531803914f600dc019863b0ad224344ea8d8d14ce0084361871b0649005e02b8a730e3600cc01b862114ae464c3968a67002e1b0c192d11f0649188602b8a73006a00dc865867d14cd0c961988a4a80af00e453d871b0dfa4b3428e80570b32180c1928a6f0eaa29dc18786208eab4b342cc888912bd188681a8a66864b38a496640578dfa4b3401c8a7b0e36298c31d875512da25c46808bd7123e262c4fa878714de454453b8057105e291c66b8395064a293c53481c910521a342ee8bbc864b00e453d803500660c949438a4b0c4220a23c3c035006e1ebc66087108eab00e453d8a630c7600cc01b85688e371c6c3ac8a728e371bf440f80c114be144439486e78fd2433a36bc81b0d8e1b14904424585c20912329c3d91f0d0c460218cfd1ff203d462e91b510c61d9c18890de8c3b2c4c2ef8b268b5f3cd40aa80b8895b08bc7588ccf217a37a4180411196ba0444ad143a5941220e459f414f876a0d541328357029e018c76f81590d9e0ccc0d98f311dd62eac3b688550f8221ec25685af0bba383425983a50636507a1d2c3a5103a20844e68c610a0e14ec05d830106362dc2300c80d0e1116be0a793048adf3e3c56d44ad876a0d5c1aa83331dbe0564367814f17561db4798885510fe21ec3e087ad04ca06cc09c8eeb0072064c59e885916922d6c5b08bab00c61b3c1ea85dd1c1a12cc58f881d21062cbc1d284ad06362be2256c0430c62142c5198a7300c6123c2568b530d6e38bc211856f0b7e36f45cc8c0f126e159423a8969126616d22b7c0430c62142c4cf89a51be63184499898f136e16d47fa8a0308ea357c54044ad8ea21c921d2c7290de62dba199c26d04ca05640a7848100c50a3e040808323164292133cb3b22a22cf2047ce99166102364a8847481171c6c7e84065a10a1d0c36487d100d23ecc046968d011a1f443648fb30072289404695130e861f443648fb30e3e08a403280690072022c0479167197a2bc42f181c90d1a262463e89330b6611c477a877702c5023e194808daa261d0c3e886c91f661c7420f871f04520194034803901162afc5618ac1159a18c40468199156d02365608511083e1d0c4d083e318aa28844b48c7d1cc22b14227828e8117022c56088311599022eb468831144901a638e91211b11019e0308dd480cb1b24841881c808f)))) (q (q (q (ReplayFast.packedGroup 6 0x18c4044803901dd10166c689d5131e274ca86829b093e1014537893897e33e8c7c18b1097a310d476746d788321b5c7464bc38a22444c49a47c58eae13fc2374239aa920c720a5c23902961f143b74bc181ba062479d4bbd8082412c83f4a5396622ca459685051cc23a02218c431067713e4236428b8082294c0318d7b0816093c11395490675093e127828b04a1294e20a84f308dd28967bb88cb0cee06c409a49e58eae3d52002c6d10009268e0c090308f530ebc18d45a38f6a1c5a133c591277d08867458d0114a503be07789611e0e31c2077c2210eb243dc59c822113de08847838ac1103e099c04487af01de264c62e8e79065e20a40568ad881df207c110826701121ebc59a89a3162a3c1c56080ef0bea1ea459b872b0d6e287c1978ad9015a37e4414915b1f062fb47bf8e7913ca49e44f989f705ca0b9c74a88f7123e2332110c9a301de26042d18221134603bc4c0951301122cfc3d48b37061e296459d49a3903e268c65640ef81de395c58a45c798ba341a077c0ef1e0e2b02110c9a1167103be1978ad9177a2cfc0778221166903be1978ad9177a2cfc05680ef1f2e21ec6a88a2481df171c0778681177a2cfc2af89ef1efd03be59c832f15b22ef459f80ad105203bc4fa8c0b10f629a404440ef903e2ef459f82670f522cdc1978ad901de171e6fc8b2481df37cc6808e8b1bb61cac35b8a1f0a1236ac6d08ff91f2a311420080bb017e03140778303117a07e42e34bbd865e2b6429787a9166e32b42d18591166a2c945f68bbd104a2cec5e08b390d6e2f0c8488dcb1f522bbc4c5882907623404724831a97871cac3bc81c9143e18f4a1c898b136e279c3498a67232e44e41bb882c978301945dec32f15b232b42c88b250b462cd43d48b3701123dfc5de8b3907c62cec45bc779116e3b0a5dec32f15b232b42c885a31efe20f4965852f17da2cd43d48b370d6e25946e647a99a3a2b643a687a901120abe4b58881195a0854157845b23212ee605a831a855f08543a7824f04a60abc80947a99e0e2b048c08f0715821d3c3d48b3f10ba4b2c72b86851bee31cc59a89811efe0d7c5d6c1c91c391ea63d48d2c9737365c60f8dc497330cac59e4081810a020433b42ab8a5a19e214bc18d052d079e0f281e705552dc63888901044504be0e69285025d2ace4998968955f4d6c18c4a1980a224fa456caab0fae4f9a269c41908d611bc26988ad22622862556cfbb21852a0e54184749557535c1e04aa78ce24a722b9c0610ae52a8e3bb8802953f081c1814a9b80f6155a54bc84b29a22eaa549d1611659110e59b844315e52a3e2ae85591c1a083406c4a8b81be167c02095e925d604ca543c6cb2b352a0e49b87169503037caf9497b8e9625ea280c501097129fe361912694f7573c5734a779686372c5624a73838a22a2537c70f01e703cc38d49c38b3e1572401c6d10ee5133636286c701a10efe3a889c2851f48b4a5e40c18182147422c848b0d9e41ac9768265281e0a548b240c182ba29bc6ae860d241654e48918039077e2244132828f051a014c1d781b90a3a176c64e8679103a02e4364876501a6030440184cd11890efe0ae8a6f1aba1834a9c803922460994147837d06be482c1d781b9072a177428e8089077e19e405c80d32cea20bc42289e118ba218c65e968f0646341c56d4a6f8a3a06f40dd8bd120d605741ab91230906354c7778062848b0c7418d821b048929ae083950b25d1299e3d98f4694c709b471e4a5f9e6a057c2ec4a5b862a23c252bcb49165e4f2c31880391679294e4c790ea89af135c6ad408d80a20232527c7550e21292e3ee88ec948f2b5c2888ad894833c4458d4a2197722caa122c395048928267798cb694071c3c2b54245a92236f2000c00104890c4600083108087010c5cd49fd808643a24dec001008643ea4ddc001008641c24d8c001202d26be00080431ef1269e000804322e525c60008043233925b600080431559257e00080431ff524b6021800117850bd6000804305e9247e02189ba86cb010c1b249158002010c733490980862a02258c001008612c2482c0010086360247fc043000239623e7c00100861f3a466c00100864522463c0432145230e0008a028cd3010c334428380860a0a45fc0010086245234fc0430d3d22f60218d68917700047d7478980861e22458c001008622c2454c00100863af2453c001273d117e021800108bd0746021800103a1194602180010ca100b600080430059229602180012add228e00080431f792286000915e913b010c6a3413d8002010c09e489b8002010c4d74899808600045d645178002145a446c0431f352226000901a910f00047f4487380863faa419c001203d20b60008f728fd30004452400d800200323eec00111451f2e000889c8f0f00040218fda8eab0004450471b8002226a38bc00100862e62388c0010086231a387c0430002230a37dc001008622a2373c001008622f2039c001008601ca33ec043114d014602180508c43010c45d457f80862f022b5c0431ae115a60008fb08aab000444c4527a2523c0a266c3292031130e0218001105e340c32285e923e2218c3b38e5f115225442618cff210e2a944b484011b01130e02180010d6e19142f4882f0e0210845ca847521ce16cc3c2890f13d600b2229c4e30cfd112e6ab884085d3) (ReplayFast.packedGroup 6 0x14bc78c8779221e288c09d882b19f237dc6a68ac31082491c003817f13ce100447995ef1bb634046528c3d1ff2077c4d3413b95b637e428580c3168e1cac35b8779221e288c0038ba506e649a492382f313ce2784af782db05ba10044cf89b51bb624a43aa81d11a4216dc09d8710822f030c5a38b430ef2443c29781171e3220ac6a685a91586114456d8ce71ad511460618b4716861de429781171e3220ac2c88d4d0b521144578883d1d920ad2228cac3000e443c8d888ab12d1045e061883d007203c401c80890a5e1c8c59380070d423f6457889f51a0246c462d40c38ea637dc06188251699030e75580c3168a045c593852f259a3c640778c2d000e443c5118ac319a62b6c22884c321662d0a228c9f513e634044b28705210d045e061852f259a3aac561852f1e3203bc0038b27221e334c71691f115b60d7c4fa8e8b23c6045a061c0c31f862d32061c45101de14bc6168007164e1f8488783e315b6334c06144518a5e001c01c872301120f8c4148adb0336571a061c373221e288c29780ef1e3237b48d089af1c5a030c1d1839f074225a4732828300b509ee41e96ac830b06140eb419facb2023e0478f071599023e047819f07c658f20cfc08f14b2395c590827b16624b342288b4b18b22604077850b0a2e2d54047875323ee2dac110819f00ea335c0758e070af109ee2c89255011d03c64498fb4811f37e4b5b8e57011e1c8c966845116622d2c3508afb04f62b340788542833f27e44c789f51cae2c840cf868d0b520474566422192d2340463089f51b5614ec2008904833f27d411089f8811f11445b5808f1662067c22880ef16d6395c8fb8d0523e22bec4b0910c848b05641ab419f966211445b589f51a02067c122842316ba25845b642458a2e2d5472b8b211662114407789f51d1617b48fb946516d6023c1868d01033e107c4fc898f13ee3a546ed8b63146e09142bf877d059217fc5ae87410c6e109c4a089531dca1fc427786810bbe1a344498c09093518de7458b311cae2c8428b863716a9091628b8b551cae2c84598845101de27d474585ed23ee51945b5808f061a34040cf89f71d2a376c4a182450bfe109c31bc4011b565adc4c045ff96c62dac51b9641123e41ba2f6c4030bce36aa186c9f3126627d474585eb0a7605b42db4245966211440778b6b13ea340402d80eb13ee023c72b946516c647dc590851716aa28dc2b5811f159a091457d80f511420c34479411f8ad63a2c62180ed11521c5c45087b7074223cc0f388cd023e14f2122c4511cae47dc28b8b55048a42145ae424596c62dacb20872b0489167672f87670e2d15c61138a628ac3313438795768a872bec3a1845116d620a40c1948d1a3e2a444fa841f123a4a1c3648db08a5713bc028895a8a2f3d8428b40238e9a148c01186c119a1145e28b909f159a2edcb1e45178d0a427c598874d08a22d2c24d852b0b3a4b3459086f70a2e262c7458d0d222d14ae2288cb28a2f27644c044518eb237dc3ac8e0f2a262d2c3ac8cf9159a2cc401c8bbf09362c8437b898b1d1634042ff811f1ff10ffe465831a87d721ac43687d7155e0c6a13cc3b11ee9024e36283eb0de500de5498b46800f307c7bf800715321d3c01b82af0add00de60f80ef0126001c54c827913ce39744ec803684f33a2c60f8f7f0126001c54c874f04f23d721ebc181003509e636188830de60fec2a18f191b5600da049cc1f000e2a643a780ef10623dfc41e8ced0d86220c88f86f30ade0fec6b189e71d163d742a1852a800f30fc6078c1f01de20c46058f7f110220f435b8007149215bc3bc872b174a0dcc4f389e913c257bc6ed8df31d2a47946528c510ae207f40498b270c6e1c4438b851704f2227c6078b710e1909e641883d70f960b7447840939be61444323832311e62dc416e888d0e19001e61f8c0f183e03bc4188c0b1efe220404981f9000e32f40bf82790c6211445a34279964e442459640fb81f60c020bfc35f06ce0c0441480fb876233640bf831a800f024c0fc82eb187e303c60f80ef1062302c7bf8881000e18c428886470c86288c5a38779194a03ec4c988af06ea0ddc61989e90b7e210438785ed0ad5024e61f8c0f183e03bc4188c0b1efe220431785610c621444323864314462d1c0498cbd17fe03ee39587790d6e210caf789e713d21c443878ddb11e63a5447e800112a6479465289c907fe09e471540938e561de417586b705fe0c0c049835f031623c442195ef13ce27a43888ddb1d2a23f465280fb1cdd15861758c3f181e1adc3698c1f01de20c46058f7f110220f43178b27165a33b431b863314a61de4395910913ce27a44f08ddb1be63a54491892914ce1c4447e8945000e32f417f830306be062c07d82010016077c77e81dd18ae1eb438585612445315e9a38879105223861ca834281f720f41388da72bf20e42003cc1f01de2c9c319863718163dfc4408b2d0ef230fc607872b0da620f452989e91d2a299c38888fd11c227b445989e71be624746ed91090d6e18bc62b87ad10f20e54003837504f21fd434383d2800f08044e49295000e03ea62bc7091b4e4a5261fcc1f00ca3dfa61ac7431d91307e605883d0072224c61a8cbd187e0f8c60f4c358072302c41e88931cae3b5c0114c1f864615ba2d8cb911a2e279c2d888f2981f2d145958a6f8c76)) (q (ReplayFast.packedGroup 6 0x302c440811701f6279c4f489e113d63a2c6808929131e14ec2db868d178e099c275809d032a04747fc8283158e2b143bc829a81f7045c6058023110237e40cd803901de20c400085f32c2646bc1e4835f01f5045e011803901de045c09d83a9235d04ee3698c0b004622046fc8007007203bc00085f313ce27ac745898f04ce0bcc0bf41178276302c41180231bf2066c01c80ef0a1600042f983c9022e279a1e4c039235e45d41af83b1257633620cdc5a9027505fe418850b0be646bc4f389e113d63a2c494898f0a7216cc275849f07b23eb209dc19b004637e409d8007007203bc41880010be620f41af83c902fe53e49e68cd9027243c44948a4913c239820bfc03902fd0f261af8023000e00e407788310a1600042f983c913120bcc4ae89290b6e04e466c836710510f261af803901de20c463e8933108216cc2db877708e204e466c94f910560bfc3778a7e85e70d7c00380010be60dcc6e588df1b4202ec18090ba83373d740cd427ba10e32647d0926e833700042f98df9000e04ec011803901de46bc4f5898f0336099e6e58c548337008c01c80ef1bf2001c000819b1062142c2f991af13c224a42d989eb131e279c745853909d6127c1ec80c31292234a0cdc023007203bc4188df9000e142c00085f3027620f48d789e1125216dc2d989eb131e279c6808e8b05d62924133848510520ec40cd42679442421c64c926f20660f947d0419b863603ac418850b0be646bc70e89e713c227ac6ed8e8b1a0237cc494898f17ce14e45fc96d3002216cc2db84eb093e0f645108b2b165235240ca8b9f117904ee9958022822f3a2c29c88831355008e08b87e1107a14bc8fb80890002066c077802305d618d42f980cd10c6217c3b38e5f0f5a04ec4c4868d200e0f2438891af11ae030a09dc6350a1617cc63e893312ca3b0c2d986b5249d030e28589e713c227ac7458929131e14ec2db8dcb1fea02740654023800217cc044819b01de18d493a850b022e008c41e852f23ee04ec061916906e627847168c5d12521d9c72f85b30b6e132437388ed01e237b2061c5f30c6a49d441487e11416099c4f989f9131e030a133c86310be0e543d68f750f161d1c6428b93177104ee13380010112066c0778635022e20f429791f70be604ec5058add15be11442a095c12ae215fc3a980890c6a20f429791f704f60bcc3dc859c88a327ac4c78dcb1d562ada09dc0010be602240cd80ef0c6a49d441e852f23ee04ea133c0010be602240cd80ef0c6a49d408b883d0a5e47dc39d82f310c6397c1ca813b04ce1bf401180010be602240cd80ef0c6a142c08b87e115ba11446e5889b130d114631a850b156e3f7c18d8ad701d6088480e42f3811218d441e852f23ee17cc4f989f918fa263c67c8d631b9109ee0448635107a14bc8fb85f310be38b44fc8373131e33e46e44267822e1cec01186c128d9066e011852f0d4104ee31a850b0be645a41b989e713c238b47458c5d12521d9c72f85b30b6e132438b88e9126e03c429f83d91cf5045e0118001022e001c09d819b04f6099c0008023022e001c09d819b04f614bc9668bed011220f48fb85f310be40946b1852f259a279c745902f0f5e427c700427b8a5e4b345f680ef01120c2441e91f71e6e141413d876724c2279c4f08e8b1a02328c817912b1b0642743e7427b8a5e4b34044883d23ee17cc4fa89f31d1631f481791f91361099e297811703364b345f68001107a47dc2f986c31861066e3a0827a827720f415a90b3022e001c00085f3107a14147839019217e000441e85050a5e4b345f680ef000e008c04491f70be650046c98395063603ac80e8221231d045e41e826681e302740b68146819b17cc4fa89f313f23a2c4c78c3b01871a340e489ae8047008c0668f0701850336000852f004620f48fb85f31c72033400080890a5e04ec39180ef0c6a008c41e92e701122fcc08b40cd907a0334078413b80460004044883d0a5e47dc414819b13e604ec179863501de4b343648a8c85e72984044413b8002008c04491ab13ce3a2c297819b13e626244b482eb0eb217cc0038a5d2236505c8fe8aec8047008c41e852f23ee02240008f0702764b3439186c910522a3400382f307c648c2179c5f308a214241798ab914e22b1416f916b13e511465968aed165229743bc95fc85e717cc1948af7116e2bca09dc0ef1e0e1d6400080890be620f415788270276224a157c635156e4164568413b800202240778f0700461d6441e852f23ee0f8c41585910a1617cca4a813b1a7627d44f98d0112ca1adc879413b8a16283c5798aed113a130a011c001011220f429791f70be6427c01182af01de18d409d8ab915a207241d48e1c855f4b345db92308277427c2f986351a7627cc4fc8c7d131e46bc6e5835f18e62ada011c001011214bc061802301de045e17585f322d231ec5d340c385d620f429791f7011200042f98d63065e2e9c4f085c7157d000600080c3022e00e4077813b15b600043a6910f0a5e33e45fe8dec827704ec000874d055d04ee00080c3022f20f47fb40018eb2030c5a1852f107a045c9668b4512fa03bc78c850b02762bc40618b470e561adc3bc910f14462104923926913ce27a4200840305c20b8c0008ddb1be63a5438d89571a4223e427787f50592272209dc0ef0a16030c5a3872b0d6e) (ReplayFast.packedGroup 6 0x19fc89992c68cff03bc59e87df0cfe0edc963467f8fbe0aec04281bd01de2cf433f88ab11420ef2455c0ef167a1f7c1d692c691432a1444047df8cca379c209c0ef167a1d1c1988335167e2b64560838105fe08447049118857b138c45582bd08262d0215ec4530e9e2b6415e800f0f5a03bc59e862f0fbe3c344fa8caf166e1d0c5778eb11b1a2ce2435c74315dd1f7e2298973057b0af444584538e8e2cfa15ec86b09c60af48c184530fbe03bc59e832b066a228215ec0ef167a000c15e832b15de0cd418f8107158122ae15f907891432bbc4508ac08a2b145449a48a1845e4dea243c2bf081306f42718014866709ac1328333002a11f42438408913f1e0c2bf48838a0e2f7c5f6474790920bdc3a388131629209606c8c8906c5204e0778b3d066a0a845604669a1ae1c3c33447478a5e0bdc42480ef167a1d1c59b8215060602ec195833515de2b045da851717da489439491cd07f644423a3c0ef167a22040778b3d258e212417b8bb503fe279459d41ff83fe22bc41242f790920bdc59b821501de2cf44418b15107a2604af982ff01760d7c19a8ac10a2e48943948821190227344078bfa85ef03bc59e86d305ee01fc3a1874715dd0bde0778b3d166a220c58a883d1302212450f8821139a272c4ea8c7d19fa263c1958335191e44e45778ac116060bdc3bc87831676204c42292cb076253dc7ef831b0c5e4224592481386ee0f44028895b01790bde41089cd18fa318465d8c1705ee204c1af81f91439220e42480ef167a2144440c335158121b635b8ead125921462cf8bbd15152126077874d1679099e2cf875704cd20fe10a851701d120ee3778b38904b03bc59e87311a55201e33288968a271d4428947d98ea22ab23e3c87d180203bc59e887d00264f9c43884d50e9e2b6498d8335158221443a9c75710011d3e07783311679004e0098c1527cd1d1e0778b3d0e5a3b5c59c474381de2e620ffc0ef167a1de43988b251042273463e8b91160631843a38659008a287c0ff856b0e9e0d7c1b98ad90e863684ad782f68e870dcc56c80ef167a20844e58c5d13a62f5c2978f19107e1d0c5a08e771c2646d4387474f81de2cf441089cd18fa2e4458189d317ae14bc60b88491e262cd475b87430e9b0cc456c41ff81de2cf441089cd18fa2e4458189d317ae14bcab8913906ea2d0478c91b70e8607fc56c47478bfa45dc8cb474390ba0ec438983191d62199410d873b10f21eb43848dbd0d6a03a43904549807203bc59e8d35007221746308c7d00da2e44b0c8ad90eee1c8410a86c30df257cc40e83fb01761524283853d16291cee5af803916711c8659b803916ad1c366eb883a8e1714f481580ca8def310421990830b011bbe3608fbb10390c5e18b90bc8b9f1dcc3b794d709ba42822ccc0d90aa6155c20a80d700c50d8e06c8a9a85971b245cd411f9e0e2ae42e7811f15ee0f8c645411f9cae16645788f071572173c3778afb03921bdc5768cbd0e86283c575911b05962b447cb80ad10f62ba45f78afd106e44ec62189f513ee27e44fd8d01131e22cc80e8dcb20d23fd46f78f2511520f4cb5f836306ca047c57946f79996173a165c2eb059516662e7819f00022bac2cc89a08b9f395c2e742cb9e0e0b2a2e7cf0715722bac966800115de2bec0cf850b15e23c942e78ad1227e18d46628cbc8b9f2bac9668aef0002067c792875915e23c1c55c81c915f6454441380ad10f6173cb6046ef8002395c57546d78b3e1b5a2a3c41b0a8d1a864038c148c870ed41d980150f9a1e3460a84db0ee20d3442a463791d203c22ffcea70f8e320c39084df27cd171e79d8f010b2603ac0088b2e8b534c6c1c088511b29164642088450a820a0425089fc8af33f7c58945438e1e0dd42b54517899a0c0a228c3a7158d04c6098819e8793321c06e8a8e8557030406e8f2d2b0256b489480632b4e034a133c28b02b600520cdc0db099a1e820cac23b179505fe98990611d3a4052098c1310b3232b2098d513000220f409886d3026b296440c413180021a1458c4121873e2baa08ac2c91d9903ee688802a806300c402d40e5839a040c09a4001ad6e0002032c0cb0fba2362000cdf90001008e3aa8fa680030004011803901de001c07288290be63c1c0328bc71c323eda032cf070002008c01c80ef106203ec03283c901ca04544148131295604844a782df24da2b1a098c1950002008c01c80ef01f60f2400381150da631cc1af817e82432bcc4a78ab8822b3c1cb4a40e5832a008c003803901de142c00085f301ca3c1c08a8bcd0792001c07d8023007203bc00085f312ba31847458cfd1312279c0cd8e6104cd039629780230072065415580e5107a001c31180ef0002427c3a688830d863214799811502421db40318093153a02c40a980830261039601187d90fae00541da852f0072065415580fb000e03bc0008f07022a3cc40728300822b0ce4418850b0be60d7c9168845091e279c4f089eb1d163404494898f0a7614e42d985b7178e42a481d83d9210103960c280e5037e045453244438d162f1c2738da3210d0f264128022875335848bd89ad1f150bce8438bf907ca09ea0cacf070329066e2218b28832b03ec165406580ca008a09dca2d1359045e3e88c031dd63f5484140fb804630d41848023007203bc418850b000217cc6fc80070336))) (q (q (ReplayFast.packedGroup 6 0x2cf444084cd103a02843a38b3f02ce133440e80ef167a069c59a8413167201fc58a87c716762e044e58cfd13a62f5c74a872f0176085c407880d143e2c942968c4501a20fdc31e80eb1ff216641df8b368c7b0c74a85831b07623d443eb9334899b03bc59e81a7166a059c2098b3900fe2c543a38b3f0f8e2cec5c089cb19fa274c5eb8e950176203c3978217101a287c2668b37074e2c9462285990aca03ac18e82270d9e03422ccc5f50be21a0c31e88a90fea1fcc3be887312bd085e0778b3d00fe2c543a38b3f02ce203c29d832b18c22bbc4e684130f8e20843a18b3880ff03bc59e821700fe1d1c59f8e0d0c3e4e6203fc0ef167a01fc10bc0df110101fe2cc8747167e156c1fd821700fe1054abc407f966e059c40680ef167a1ddc352865900fe3032352c7470f1a2cfa10bc55b042e106c37895788a8f15fc727416781de2cf40b3874c8a2b1b445ba4453911a0b7428a416781de2cf444080ef167a4b1c229874f042a2cdc0d385471606059c42e80ef07024d0c180913501761a9444a93410bba1e8c4e68c61074e39c23d1c0ef0f462cf23a7c54716061d1c59f838105fd151e0b380ef167a1d3c56c8747167e0cac19a8aef15821e9c43b8547060603bc59e88210e52362c0778b3d166e01fc6c689971dd22ce243bc0ef167a1d3c56c841100be085459b85471042363403f8b3919723ba23d3c0ef167a1d3c56c8c73166e151c3d1c8211b1a1ca42568b388a8f069c42e89cb18ba29a41d38f7e882344b49a18b9c82cf059c22941a3899a57ca0b3c1a3166e1b0c0778b3d11022d043a78ad903462cdc6398411225a03bc59e8547258e2074073852d02cd104689687a70d8a104417bc2150df105867ef93e7020e19c40b041a381de2cf444080ef167a069c59a87a3162a1d3c56c8b4110ee0bdc4438c17167e068c5818381110516a643e85a880370ec49a18cd900360c6a441c0ef167a0cac17f8aef03f2104caa58b38834721dc3d18b1501de2cf417b81a7166a221c60b8b3f0e9e2b6441089d71166272c67e89d317ae3a544e68c6119762d0450f832b15de104c3e38b3916761adc978954b1a42299c201840103f20c0c05d83a711062c94738921d126a17d446382e705921f2c3fa87170d12068c1e9488781de2cf44438b4085ef2d040778b3d05ee221e3968b3908264b1a298c621119a235c38542f78f4603bc59e81a7166a2c5441089d7116627544c789cb19fa274c5eb89cd18c221dc08d874f15b22d0450f82f706562cfc577841316721adc29888831f2a14e429d893508025a2c04f8381074e2c0c592921d10e25b3c62287cb11a6254c38b80cb0732071c34983d30fd602f2441c50717da2a14083821b04564e3c5c785808a632d040778b3d06562bbc2098b390d6e1d3c56c81a705ee2cfc3d18b35162a20844e689251976272c3bb8a1f0bba17d4679893116062cec48488e710e214c444394a50dc121c647b921d10e121de0778b3d0f462c543a78ad916820d7c3a38b3f06562bbc20982ff06022ce40fc820701761cb46c6954b01a227343bb888318c229d442c48718802229a3d1c59908a61e8c35a881c8f4703bc59e86d316821d3c56c87a300fe0cd4560887118221962438cb7f01be07e410886e11c1a361241dc8591d1e0d52321c7c110fa190c43a481385ba1d523efc59f069105064e58c5d13a62f5c3d7814112ce217c1ca80eb101a35dc18f47438e5e2cea393c26d22091a7e88a934704d626b232cc0ef167a2cec4108b81107601fa2ccc84901de2cf419a83db1581104e2cc80ef167a08bc19a88ab15824f9c43884df0826366c11c4599845e03bc59e874f15b20cd44559327063a3d4456081070fb6104c11c8207278e2dfc29644138d964e1c21b872683ff0e043648c03210608d41368f4f2315069e0d380ef167a07fc3a18aef0f7a22021c3c1f904222ec47048a00834f1d3c56c8747167e03bc59e869f164a16643f081a700fe20844e68c6108260cd456083870f3244b488c441381de2cf434f8b250b321f840d3807f1042272c62e89cd18c22cdc3a38b3f0e9e2b643ef8659143e204c35a838711ee104c8e9840116062d045f8917d21ae384c90e89350e220b9c3aa481381de2cf434f8b250b321f840d3807f1042272c62e89cd18c21d1c59f874f15b2204c1c3c5dd1c1236841c38d8e902703bc59e833515821d3c56c91a9008216643f0832b15de104c5818747167e474c5a08e790f5a1ebc9828bcf1672021c6aa41a78e8e2cfc3a78ad901de2cf434f8659066a2b04af982150a2e02ec06d9225190e1ca437c83fb2399068e0d181a71ff11f7e3ef8747167e21fc5a0841322b51f7e1ca81ff0826456c43b8b408f7b02846d445998e8e2cfc2cc8b3a8d3f204c58a467f8d721a7a2ccc74f11410d2606c83490b3115261c084ac83ff1d1c0ff436381b20d241b143a58df61ef20ffc0ef167a07fc59f833111410af644283a483ff21ac46f8b410cca03bc59e8b3b0fbe19fc15e88d916721cbc48286990d2e21fc59f8549160609e4818826b25263ad459b881b0d9e07fc0578557162924168818b4091bf03bc59e88d9167218bc59d885d1c4a104c5f848138e9e204c56c48d98cfe22aa45bc81b01b208a43a2871e915703bc59e832b1d622bba1ebd18b07ae0d72450d6a315b11f7e0778b3d0006) (ReplayFast.packedGroup 6 0x27e47458df3131e0ad4075831d0636086c1158ef715560f040da82d5103a520c05d833f178e14ec58d8b1d20de2c6219fc07f0bbe260c58d8cdd16390b5640d91f5042237542e78799153a1dd215ac9f51a02016c30e839a843300248f34007ad6e023c4c08df92d6e00040048829191e27ac4c780ab157a0724003868c8147028c8b14135838e29ca034cccb00d208640048f9710f642146a88135157d0866665808f000201a44ee8b1280d3395c034808f0002421415a8c352d3901a600484611cae4214004874100d22af4194811f104e21ec6a840699cae1d04415855f001220a41f1807f10722fb40558a6f0dfa207c2ef821900d2113c4138ee510f602246a8822100b63c3408f8cfb01ea27cc0d28e1b12660f7210cc3e300fe02ac2ef908514de207c5628dcb104e0b541c6406987c601fc3a0855f1cae42145f6881f043201a40b342198156177c3a08a6f0abe5adc11082d5067e08642b143e3a10a395c01c83e301125adc0558a6f0abe002441484dd1ebe13344fa8d011f95137628f8c02856b5adc15a44cd93f2263c4f9892513ea34047458e57007202242d680ab14de0024414811f2d3a000464c85091ff246c48fd8ff5011e069407a867f158a118639a827e871b21ec0b340ad8eee0e32055cdf92d6e02ac8a880ad011d067e534806d13e502aeb5b80ab015a04c64f7808e815b000472b8b16815704c4b5b80ab1fee25f2055c13100125adc40f80ad00fe395c05540ad826200244148089106e5adc1ce940113ea37cc0cf8b47168a2c9c056811b0eb2302cb488cb701d60c7410d8cdd140a2d0a0cfc0ad026b0ca408f4131ad6e02b408d89612d7502b6b5b8fcc8013395c056813502621c8c03f8009023e3a4ca898089073e067c000858d08c104c609880ac826b02b40cf80011ffa544c72b8135015a067c0008e570012047ca898089073e1c8c03f8c03134215b4230c5a714122c4a157c6c904d646ec77c9432815b395c056808f00020abc0048bf52d390abe72b872317da02b44c0808f0012000458b8007023e2c4c6e98f07157902b60568e570e4600241578c0500fe047c2ef8978855f395c05689b3156221ec044872300fe002408f832315b63c1c157445b8a224b442b24443891a4144254855a8827458c8d140099cae00221c9c18f07250fce13c826d22c64ecc18d43bf8a362914a50434f869e02e21cdc9f513f234044c78011178d0dce77a884306e62b6a1a4c2070ae1066620f8198867f0cfc2ef8bc680d31b243e8806885ab20d44c589871a02317478f885f0433107c77241eb87e61c6405a8320823b2d14a8c8b1a80ab207433c802f8d9e1d840a9835a801337e4017883d033e26cc4b08723156232b4411821900aa32148a080090d863b6c05a4055805e3c1c10c8aa101d620f40cf89b312c21c8c0f58ab1195a208c02a80ad22a21c4c03f811d072a266c998835705aa36cc9898be508b611841a486a31016120401d411d811220d4a008cb713ea27e45968b271656263c08e4219805e3c1c41e819f136625840f587231efe2ac4656882300fe01542858089106a02b48a88713063a0c6c10d8395075e500497e81d513ea27cc7458df31266173410c834917562f941cd853b0b6e02ec09c8190873701fc2ef898319ba2d1a1a4c85907064c4c8f58db309e611f422d86a2843320f400486c321ea1bca02ac02f015a361a017c055069200bc1f18218805f023c000834914b22c5c391898100aa2c6450b807f106200bc58d80891e9a0efcae0884522720ddc2bf83fd13f2263c1cd868c87fb38fc2ce43bf93ce27844f58d0118ba263c431868d072a072418d8abd01d6016c2bc434980aa023c00083492a260ff440c4349811e000402a8b19163a1de4391807f1062260442089e71a0237cc1a488931f2e20621a4c08f0002015458c83b11d622c6c35b872b07620c6c0758eb116362a5410d8b170e261c8c03f87090f5a4d1c4d680111625015604780010e4601fc418881f06921a144c08b17108a279c68083bf02ce0ec46fc831b00aa2c4a1dfc08f00021a143918f4d10ba25ac047800106921c8c03f883113022c5c4498e1d073707247558abc869300041af837318e62b5208ec0890bbe18d478387591bee1a345e3811d14522b1219fc5df23e227d44fc8e8b1a02263c6d583fb0885085e1fd84b883d721ec55841a790522c320b3c08916d104f6706834881df4f3c3b9876f214a13748c5407f9092133410b80ef167a01fc58a8747167e059c408880d143e21ac20983032be62ce40fc8301166e1cb41c08d8d0dd2100c58189cd13a6275c200859519762f5c43e8b3b20a6069c1ca833f07360c6c18c80eb043636f40f5813d12bd069e0778b3d034e2cd4266886b08262ce403f8b15042e57cc59b8d8d139a32ec0b3880d0e8e2cfc18181f906020e042ca887d1676414c4eb88b313aa263c4e58cfd13a62f5c74a872d0dd20fec20183bf225a0d7caa58211153e287c19a8ac1074e2c94167863d07a61fac34885990d2518f60e081c5038e3c042bf80eb2a92257c4e786cf225e4772266c2170e8e2cfc0b389d117e1085e0778b3d034e01fc58a8747167e059c40780bb042e2fc42ca8381112a1e3467985dd031a14ec312832b18c212cc57789cd22221e8c59b421781de2cf410b92c6877f1e64896421781de)) (q (ReplayFast.packedGroup 6 0x1cec1fd87d50a41049e36795a7242903f600080390032059c2d68183000a0f74060817709161b3c0ab85c321aa3cb412c86eb04d650cc3ba8b5f0f5a208400fc7770a52122c367880d13a609845eb80630e0e12d483d4019800216b401c8183000a0f74060852909161b3c00f815d02ae20344178b6702562f2c86a87771e5a4664a8280fd139a274c65d8bd70dba0fec1fc8a7d083e00644e3826b28662d7207ec0010072060c00283dd16ce055c09590d51e5a541441040c196aa20bc3904005800203f401c8005018220bc0b38529091617640848b5702ee31bc31786cf0306203c406835d06ae448c13589a900a6497477183f90eda0964599841f0f5a1efc7178b5e81fb00e400280c1105e059c294848b0bb204245ab81770bba31bc3678183101e121c0de877513be09ac59180191d8a3a6a002c03903060634002835706b640041328f3517a60b5409380fc85ab3cd40de81b90bb6567c05c4127800200e40c1800506b609948008f3517a649745c392ed0bba0d5ca5e880f105e059c084825916462d5c3f0817710423a6c4e689d50806318463e898f0a7644e405d80b90372005425d848928ba4b6a002c039024e20bc0b394c7000200e4093882f02ce06340c1837d245a0dfc2418005066a0cac52f8acf15fa49742578c072a920e6c12c41278002063401c818316ce0cd4198832b159a2b9457d82d5024e3cd48a141278072060c0c682d5206200ec00a80fd024d0b566138d53091254d20c6c0010072060c0c6848309121d943b4875b06ba0d6c953922d002a0ebc8f74295800247ba0c6c039030606342ed85d71e6a09b44018053200106360008039030606343d6862f09c646e479a8a5f0bba4974976848706ba0d5c135835f1dc639cc46580b905aa20bc5d18f56831b0994891835b057e0a543b9881b0812176a060c48b0a5203042ec412b8072060c0ab85c9031a057c367812a84c320344e689d319762f5c36e83fb1551063600085c90072060c0ae815716d62d9c13686d1184e200c89484b700a600845b180632aea2d54a82829304c2086c03c93ff1da22d7207ec0c10072060c07e815f0b92309a07ec0010072060c0608b67071a017c0c7818d297a55d480085af002a03f4aa49450871b00e40c1838d04da1b448ed438d800203045b38f35066a2b3416a80b92a925882060c03903061b3c24580c102ae04ae0ae8527000200e40c180c107ba170c1c6852909161b3c2ee880f101a2d9ca82882113a62f5c095925d0c062c8474d83fb1552566c5ae412b800200e45b395051042272c67e8b310a52203c9eb8563083e276c205915c818300041c68b310a52122c36785dd0072060c5b38c6f0c5e04ac06081bd036206ec590833506ae2b344d483f9083e1ccc67f412b98de1b3c00f803903060f8cad389df24ba04ac33b43e3a27a497437580a904ca0a5415f8358871b122c367803903060e34637866b1dc609ac81894270eea014c2098358871b122c36780390306055c0ae83dd0a4e0e321eec15d02ae14a424586cf007a4654a13806308f200521c6c00116c600e424586cf03062dac4068b6716aa541441089cd13a632ec5eb838d13b60fec25986dd00c61ddca07438d883e10e44e38b5c825731bc36780390256195c8e0802113090b560008b6705560344a2842ab8002547a11bcf350bba2ddc6d083fb017608dc63780b8846f3cd43178563083e276c05c412b8f8600045b381832596021419f8f350912176c32b84d50c5e2cc4a478b55024e203c11b8afb071a1b3c3648b5d05aa36344e58cfd0aca36ec0758acd01720aac6a5812a871b4b2c0938c072596049cb00818f046e021479a84890bb6060c6559574846f4b2c0c1823722520ad400a8489184e3cd41c683dd0cae176a1eec001101a060c965823722520ad400a8489184e0e34093833f16622d9c76b8b5d291e2d54396880f27ae0b546c6841f139a272c27c8cbb19fa3d0c2b280eb0736492c4ef87771b3a04aa1cdc00125963cd451d86cf017222440c68f2d10010e360ab8cdf02bd0cfe79a8ee3191a25d4367815e85ab00045b38b3127ae38ec2b14237875e47447c4412b80023cd451d841f13b608dc23480b9025616aa15ac26b075a048a133c00128bd086602087570072140c2d2866501ca1ac4354846f031212cc133862a82634134259913516fe4e6c91692e2823f167c26940ff80721e7443e86d71262365495a818f0d8e189407f8e831bd502ae61b808f800253d2044c9cd18fa45d4b1e95f08013146c40e800901720564489400983e654d4190400783c6177c35b845b126a23d487080f7133e243c20185bf150616ca000c001023e001c7838db8800337e47838e572d6e00244148961259a01fc41c8bed011e0b64055881f000202247bf95ed14d23fcc2ef89f513f20e6c479898f19f61adc2b48bc68003023c72b95ed000204c2047c0071cae2b54000808f13de5adc003856f15ae395c56a80ab001220a40448a6913ea27e4680898f203a03ac66792cd00fe3c1c2ef8dc880d300e403f400780d2395c9668f07000e0ad410c811f00fe02acb5b800910525a742ef850b1bf2302c43d80891efe0694a558a2104421adca3f42b5811e0004b4e4007801220a40348e57259a01fc41c8f0701565adc00391511bf22fb410c8c0b10f602247bf862713ea) (ReplayFast.packedGroup 6 0x268c4d64199800206745b387770256001401c8f7b24d201fc5a48ef513d6263c4f0892913ce340419c8f2d02d21e3c3e08b2f14ae02bc2db8139014e06cc1d88e4319b20d743fd922d0ec206645ad868b0ac612442109080833300045718a57165e2d9c5a48005007201fc0cc871c836700040ce8b670eee04ac00280391ef649a403f8b491dea2cbc4f5898f13ce34047968af901660b5c5658ae301b600045978b4915f202cc5658a57228a171a0cec78d1b2a21f465f819d0f1a190c3e08039031e0e2c14682870d424b643678d4f25dd06763c6887d0c861f049d48855242644b443a84a925810636098939c830700145ae8afb0d4e2d52095c7c10256221443a412b8a96000409587c1110a0af4a18817115ea0cac5ad417180721b246cb81bd0cca01e415b91bf28660fc4858412b8f820af44428fd721921bf409541598eae4632095c503018204263ab80410b4a48f2060c0011d09024e0008e22810b021444286c30f821e2c3b68039274a13ec82881091af200541da9216810b0304042809302120ec41a68b78821337f43e0878b0d861db401c905109b64d5a060c6c30f821e2c3b68039010a1d243c586c30dea47a415240938002024c56580010d864e849f74093800228cc36187c10f161db423886d300721f8401e8519163e042404980c1000a2d9c0578977121e3a2c4f585912745024e3e0878b0d861db43a48039012504263a480390212024e25284d101261232084c593008211b4237842f20a103063c587c110fa4e92057c001007201fc597851114ae00145b38f7b0b6502163c5869c807b1e2c36b40218eae0104512401f8d8a0fb437c4019807201fc0028b21130243c2002c001000a01fc41892cb033a00648b183b5010a00845aa88eb007a007c0578ae516ce5874a1f40b7847e2a52057c81d07da0bda01ec00500fe20c49658019033a458c1da80af063600f2057c005033a4b2c00c9163076a02bc6a98085250a042c01d845c815f00140ce92cb0032458c0d981590002001496580190fae067403f883122c60ed4042802116aa23ac6f2905116ce1be40f6820f064253a2042c81b0da21b3c0ac8e1680d7000433640218002001403f8831259600643e88b5d16ce1f048cc872f033a1eb40108afb152a086c0358dbc804300043574019804200643678bc50ed9006600080af018218bc002807f106202145aa802100322d9c0ce92cb101e2fa44d68b31016e058c3b68b5d103636344e58cfd0aca04240758e8315f50426000807f10622cc45b3880f0aca36ec0758acd01720344a7340b7800a4b2c0ce8021018202bc05b807f10622fa44d68b310cca2e1c317880f0ed6136c828848d0cee232c94d83b50212272c67e8a51083e0c6c57d8dbb159a0104234875701510426000800500fe20c45b3808516aa00844108d8d2a0a2d747749620816f2fa41ae8771076a42da057c001018218bc002807f106202145aa802100322d9c0ce92cb101e04e407e881b0d9e1b240578b5d0e5a02dc33889ad0cbe09ac3b884710886260441093950b6902de000800500fe20c45b3808516aa067400c802101fa1b245ae86cf01822cc405b862f101e38ec2b240fd8ede0ccc3b640b7818206dc0428021003200140ce92cb016e02bc07e8677002a3f2434c83b304d646ec34d86970aae1dc4536838f08ce11941238243058103f60008019015e00140ce80eb00fe20c4060802116ce136c3b8835306a20c6c57d832706022b92060c001000a0674965807f10624d1c76a40858002001403f883116ce06749658085268e5882042c0052596067401086c30ede09ac4d686650eda136c33b83b520a201fc418801906660d5c0428ae506fe44943a480a8810b000403f883106622d9a010c001000a01fc418802111ba44da010c005033a4b2c010801f076202a4042826b07ae0c6a01ec03d15f502a60008875100e21e203bc0011b8a201c77540218002001403f883116aa2d9c0ce92cb003e0c241d893471e122e1c03b8b5d056a400c6c689cb063633f4075802080ef1b2487f403d8002001403f88310d5d00860088b30803f0004002807f10623b5200cc001000a01fc4188b67033a4b2c13c9620800b00e40c1800502ba00640af826d0da2007c3ba8eb50a2a2f6c24495350785007e01c8183000a00640af826d0042172400f88028043000401c8183000a05748949199015216b400c815f105e00f4060802104b201dc368880d296200540b88f66807b05740ab8109007902a60028039030600640af815d02ae04ac07e803d807a37942e880a881fb001409580390306057489480770032057c36881570b5a0304a82802101521ddc3ad85d326da138c4b791c716ba07e4aa540a98da256848e18063002a0eac7b340218072060c00280770032057c13685d11546008203bc00102ce20bc5b340218b5a030401c8183000a057489491990032057c368880d0e620084417882113a6367c5eb81f914c63d9c10d807719ba4ffc5ae40218b5a030401c8183000a057489491990032057c4068b6b275607e4728857127fe0cac462401f804200e40c1800502ba44a400c815f00a658cc76f82930ae2104a00cc0010072060c002815d02ae16b4406848b0a520f74060801902ce2dac0bb80fd0ba620844e68cbb024e1eb4894919904b202a43bc801f0dba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35e00080bd036647ba05ec7e1010a04ac0ce802f015602f40c880d717c106460958085033a00bc05587e1017a588206bc12b010a067401780ab0fc202f401c807f01ae04444e68c7d18a60cac60c414d82562142088cd8d2a5d035e5aa8b071472066464740bd807201fc06b8191130202f40888335074e2b12088c111139a363419a8450822326040028c7d0222323c35b819715fd02f60028a37161e2d2c5aa8b5d16421cb435b850b1d36208411884010806275417382e5074e263c38d849b12a602f206bc33506620e9c55b40ab800200bc0ce812b010a001401c807f0fc22d9c5a98f7b01560a540d9814d01ad06ce3e09347056a26b20a6c00101560a540478a6b1fc902ae0008039025606740428b53005e01fc3f080ab0299064628d8679007229140868d3d01720c6c18081b5272505360008b671ef6001406b851b0b0a19e41b1857325c227fc18040d780022d245868c8f13d6263c4f38e8b13c22d6c35b8a33163e142c52d83a7159622e40228539235a07246e58401018a02fc05e86930c66254c2a3870f0e36095c17281fb043a2322055c017033a04ac3e080390a2a2f24aca908301ae18bc43c9347202210bc94e84f9088e02ac2c0862309ca075453294ed08fa018c916819081af00043e080170a2a420c1d48039025606745b38f7b000a022443c934720220304055c42f0b2615da044c03900fe26b40de826b17d20d7c3b88139108a11c464f85b880b347d405540558a8e1a4a017c7c1007200bc02a8bc90e7e06ea02ac001002e00bc8dd87c10a2a058c364819d025600e474b8d3f0e7a33941e3842d20224144959824510f23bc43d28341036209040e587c50b560344780402f802e058c3e086c90ede00e44048dd500c24acc39f8d40802f04ac01c8791005e005c10f87fb1df2313c6ea8c22802f00bc3bb819d0256021401c807f002e016406b809328a2035c04980550bc6279c6638caf066a0222049c001000a2d9c5868f7b1596295c1b38bac80b3000401c807f010a04ac0ce8777005e005c04983091e5a001408d805914662d245b38b53161a2d6c7bd8b2f14ae01541b386b70a224d4470e89e713c223cc90e8969038a0b9c78e8f85014303e421087dd11c50166050805513ce27ac6808caf131e208402c8f711651016619880590e5a05345834059968a57342f1801101b6348c0758058829b1cb454c8b4315ba0fbc4288b18814300145878b4b16aa2cc45ae8d8d0a221cb435b89cb2a9608c467e81f905b2004457280eb01b63c040c383068127024c0d98b0f166214440c14093800200145b38b5316b63dec59783150d6e14449344017800200bc3bb819d02560214002803900fe005c04980a116ce2d4c5ad80550d6e27840a68a5b0a160a544288b1e829b04ac1d340a1807201fc05081b316aa2d7457d814d2a1a0fec82692fe829b2c3c590850b03050286050881c812700040ce945f000200e403f808502561ddc01780d70126005c79681690fc201542f189e713d627b47458caf131e22cc0a68a3316a62c34565836703920f4c7448b1f0d1a1a4c28588b9008a18cc05e854712a60b14387414d866a2b1c6c68ac481af000493240938f820e5443c86730ce245b400b881c811336345634017805e3cb40ce812b010a00e436886cf002e278c0a680d7019e03544c08093011209720a6c01713c61b44367814d256203020a6cf2d0d9e1b4440d80b90302005c4f18001060247ba00bc7c11e5a206c36886cf029a1d7c3fe80170ce2090a0a6c10b029a048e05c80cf01aa02aa00bc0010ec206743e08015002e2d9cb1083b70245005e00a86cf0da200bc796812b010a08fc1db8016847f00043bb86cf0da2206c11f8b0d15f20a5468b832901aa04e449e8aca847f00e403f8777036701540ccc9e7195e091a02acb911dea2c12017c78f1e5a1ddc0ce812b010a1f0401c807f00aa00bc5e483a903661fec0cc826103771b2411f4199805e1f0479681b300aa0674b10402f80021e3c79681990da21b3c3b0802f02a60d7491683b123dd066602a812b1e5a1e3c3bb819d010a00e403f819903765884130c005048e273465d8c7d10820dcc77a8981147203845a286b70e5a319c36f424786562bcc6c68af48377066402a812b0eee067404287c1007201fc9a383b104f2390c376862f0ff606ec143824713ce3404657831b01d63e141304287833a04ac3bb80550f824d1c37681bb1c861ff43fd808516aa2d74a8683fb08d2010413342619652363468c4247800a21040e5898083770ec41a0831a833301540958777033a1f0401c807f22e21cfc38e8ef9083e309c0cc901125e621e40dd862f0636091c1308f1d261d0986002896918fa2104b1042479302036460141998f823a5a02ac0011e5a1e3c3bb819d025602143e0803900fe2d245b38b531dea279c680805503321ad435b8b5b048e1cf400087c10256295c75f8b2e848f00040428b530f823cb43c7803900aa066435b8b5b0d6a2f241d487fb047f0abc694801480ab000401c807f0a0e144459781b300aa000491691ee833300040ce8b67007201fc3bb812b16923bd44f089291ef61e3c79680050f8249a40cc83a90ffa06cc57c82d715c648b40de8879202208fc3b18243885e139211fc35b027216ec2388c27005e1dd20dec9ad10de3c2a0d9d3470d3e) (ReplayFast.packedGroup 6 0xc9eb0c85dd15aa14cc56e421d89ee0cd455b85a500820a545da8ad70556531c1938f770ffe11b41fd842909b208746139549026602ec0698c9115a90cce14a8f752a9204cc0698f04843b2b4ca7c94fd073a2e442ee87770d521aac10e81c1100a0b0c1e9432d852a0cd455b832d0082169419380e509ae4152196c335156e0a545f19162864f1d5c3a88f3684331d5c0ad888504310c5636286c702190bde397870885eb20dc43142d7800a2d8c19e8194800300042e342d58002295a162c00114b50b060008e86857b000453542598002096215bc0010629010e000804283e300040f842b580022f5212dc00104b50abe000958885270004b1d428780022652133c0012a0d0986000949a848b0004a11424380025132120c001287508fe0009038847700046ac421d8002223a0fdc001169107560008a32837b000444a41bb80022be20d9c00116c106760008890832b00045b341918002225a0a4c001165d04ae0008b1e824f000457140cd80022b2a057c00116b502160008b52805f00045b74019800200bc5a48b67163e17cc00b8167000a0064317863500fe148c04287ad22522f547c4815d072a176c2ea858709061da452692a1293502160008005002e2d245b38b1f005e00640b3863500fe148c320863f0c5e17cc519808513ce27847458923015e2c345ea839d06ce030c0938139191a176c2ea80cd090629340ec806302d204ac38b82990f760a8c00a8b5b06860c540878d24825723a44448149013a14ea093c001161a148c1a28347102e0b9c17282a30a723214021840116a5033629185db18de17542418a4d00c603542d792b1021a0302061c00115c60cbc56583a723dd02be29180cd024e2f2c06180af17ed049e36885151eb209b4a0a815706b6014c99b40af9796030c5268393015d033629181950476293406185db0906560c91680ae8187055c093815e815f3234a5e8c6f05aa0052042c0011692005c0b3863500fe18bc0178b67163e17cc51980051ac6323c4228ae3034e0dd40ca823b151229345a995c1114a0a6419f80151f12057422c82d48033000458f85f3002e059c93a81a7010a341442f88631bf62be43d683952106006404980af091e030c1af95751fbe321403f92bd0a1602f2061c0010be638740e48fdf159502be000886301ae28cc2b58375079a387200cc001024a401c5ad89890d9231f442088450eee0062042c001163e17cc4f989f918fa263c42283d10d1900be0008b4916ce2c7c2f9801702ce28cc00287e1165e295c28480d724ea069c017807f011a0dd4042805f091e120c2b58a1516b6340c04989f513e622747458c7d0b224722049cf210ece1c3a046c5090be6211470e89e713c207240e28e8b1a023174651853b0aca40ec68287670505021600085f31466526c1ba9583072a218c60e89f513f23a2c4c791c9093e1a2c25f8546805f14242f9801702ce1f840668f2110c600bc44d89e1130e22d4422402f800217cc00b816724ea069c3f080cd10c60e548f887ad1bf61d9c2848a331a060ff42618dd111aa2d4c06186c30f16211400cc0fd1ca9005e00087e110ba00e403f808502560674002802f0032005c4c08c1b015e28cc5a48b6716a62d6c5978a57163e023406b80bd07f6024c6d540af90ba306c01c8981000a01fc3f0814d015e2d2c5aa8b3116ba2c841338d8d0eae01041dd414d8052289c5158a1714361cb45bb40af815e2c6c7c68b17162629040a68b18815f02bc5a18b27168a1cb46c686b719022ddc11889cd13a6272c1b3837706ea1004201893317ae33f42b58c4511ce357c23a8088815f02bc54c86310c662cac3968d8d19023a6c4e689d506ee0dd420182f5131e151c73a40af86620cd44d789890d1a1a2c1e8884513ce27840618e8b1252234c9d185b31abe127c1ec8cc8811b000442e8c1b00722604002807f0fc228cc5a48b6716a62d6c5978a57163e02f406b875701264e8c2008191131626246808c7d126630f489c808d015d06460008a330d16372c2738acb135e01044b48d6d08d1024e4ae8c611d1633f44c489e7187a1a2c89c8546811316cc2dd81a12501005e5228093007201fc042812b033a00bc00c8089002e06ec0d98190837700040028b4916ce295ca4d8acb1ef62eb20d9c33103332b942f18ada832f3634ae84017807204ac0ce802f0032005c3e087570082167c0cc81b30eda1b44069819683671d5c0d984a70f8906ce24692b30675066640d91310eda105424684d12d79065e2cf80390aae156420a8bc10c51024e0958851007201fc3e0812b033a021400b8019005e0224049819104ce178c78b4191800a514478b8191066a2afa0c8c5110c620cd45038ac50d6e05366c680bd139a05cc9a84093800200145a48b6714ae3dec4288acb0126072428a8e1d00f63b0206bc377038e387205ec78326a23f9c4c4904481573e1428880a5206623d448785b6811300045ad8331066a2b7c4288ac6803302f40d980d7029a1f0400b80bd0a2a420c0d983a9015600bc0ce812b010a00640c886cf0fee2f4200cc03913022f240029011002a21e45f4862f0272022400c8b5512ee32bc088419189f21f0400b80bd0a2a420c0c8842f0cdd064633880390256067431180bd01ae56543e080170a2a064403180d50659064623e84b9088213920a6c14d0181)) (q (ReplayFast.packedGroup 6 0x13ce2f084f28a3b12640e286890d0e1c5c32985b2807b10944a189470f96577437d4035806a049c14a8e21007900d60938295007a147422a803510de44ca0f4c87d002607a44d6451f8b2e1f6228ec127052a112401a45198bd2142c92944fb904217a45cb44f5824e1a040cc44f38bca22a2273c01715c110d64d6810f021a15dc21a801489cb142c8a391ae898320844e68c61098245e43cb8650893b1fbc24e87f286d7162c001836b00290aee54282bb1fbd138e0e7845b0d55137e00187bc89bb271c6fa909c87db111c25a427b8b4a010423390fd09fa13dc08c931323150886318827a838718ec1f6404b8c8a0882024c04b009105f6002817c8113205c04440d78bf2035a094c4db025106a60e181a8878f00141e340fd8a2a03f226bc87d0bfd1356150885089a701748ca44d18b5a189200ec5ad003913362d6852c891b16b424641658b5a059225bc5ad0ce901fe2ec807e896b174c03f44b38baa01fa257d4cb00fd057e0af807e82ab055403f44a58b8201fa24fc60b00fd126e307807e8923184c03f448b8b9201fa0a8c15100fd055e0ab807e82bb057403f44898b9601fa243c5c500fd120e306807e88ff11fc03f447b8c2201fa23cc66b00fd119632d807e88c3195c03f445d8caa01fa22dc60900fd1166303807e88a3181403f444f8c0601fa223c48900fd110e333807e8883122c03f4431890601fa214cf3500fd1076291807e8827147403f4409907a001479143fd907a001442243f9907a00146b143f1906a23fa13dc5df04f5009601289bc80df17a403743ef8e563e421f6c7af116102f62fb80bc844314441104173906205ca024c049123d05f60be8194811320440444183830606521f1c8350b390f7641890e68253169409443d7906a0ff2186c50b06190a2e2cf828a8353191c0d442bf857e22b21e9c6c318950f460028f52878f2eec09543bba83e04aa0a6cbd9010904ee0a681d48133165c04c40398e96264200dc0390035045e09d811687731cb4aa543b58942194a1d9cb8d134d0eae41a8e5e875300a44664027804e231a1cdc5a50ffd0e4e03094ce871b00a445d438b800650a21b9c73d08610d4e2cf856686a31b247a7415b8eae056a1a3c6c9241d0d165c181b28683187c853417782ee059a19fc6cd18810cf670f81ba86771f9c0ea43339c8204aa196c6c114f10c9eae680ae863f54140ca42c1a98e059a152cb7b024d08de2ca8004841301042d280e5045e010411b4199866200f20bcc0410e8a0c9a0a0d1531fbd03fe2eb807e807b0a5419a8ab703322b5c2b7817901fe010410494c7046e573401e8ae116f640945c08e251dce050441b80eb05822b4c27a831e846f1d1466783271a62350a104c29504122b7c10ec7451d9108260cc8039148e0a5419a8ab715ae05e42b786fd007a2b845c089cb19fa498c2b24199866a2adc0c4c3a7052905e614a822f2b9a086c19a8ab70abe15bc01e8ae116f62e040bc89d3298e2f5c81286011c4905e601c807f052a08bc19a8ab7007a2b8402095cd15b62e044e689cb13aa318467e898f002203ac18d83b92116167c56a85df1b4205e469140ff852a0cc419a8ab702064dfc18f80ff06620a541d78a7b13ea32bcae68331066a2adc01e8b8115c103fe14a8331066a2adc0818cce8123176c03f403d852a1d5c0ad80412b9a0664048803d01ca140c736888b20aa13848e7403d852a0664ae6809101fe531c020875715b60e9c7c78ad7144a00f40c48add032e27344e589d518c233f44c7878d04122b5410e815908de020c3e1840b21161454aa4421d89ce13fc8ea93131dfd08262978899210e43ac03f841f0bba36dc862403d874e2b5c56d8f8f00821d5c5698a7b106e0e744fa89f91a0232bc4c78d8d15ba00f456a8c1d1ff2107c075846d0136139c76940ff8eae056c0209157074e2894009409180821d5c14a85a50b26167c56d8ad715aa0244573803900fe03fc2ef83bb032d02462c98ad70b3e2b5428485a515b615bc14a875702b602440c48add032e1cb444c89cd139601fc6308cfd1ff203ac10486d10d9e057c11b91fe84131e3492587a9002906263c680410eae1b0c80a82a50f3e082420693131322552442c80cf031204b2048c78d10ba164c56b859f15aa16942b7875714f627d46808caf1ff2065c07586c3202a1e7c8ec82090122264406785ae83330aac00b94c7033216942c9859f15b60cb456b4199843a005ca63829503322b4c19d8a7b073a01fc317802b1cb62b5c3de8ada843b005ca6382ab052a1d5c0ad95cd13ea08746578adb074e065c56b878b0dae0cb67318ad48333005ca6382ab000a01043ab8295065a2b6c1d38ad7144a3e3c7318d9319ae2b543d68395078a0f341998e1d0d9e066499c807e865b005ca6382950eae056c0208bb501ca140c736832d15ae4154a02842909b2137c1998c27072a3cf40158fff00fd0cee01c82950eae056c020833b14f618bc82e856f01ca140c736905508de10a426c847b291e50b420e433b85560014ae689f513e608746578c7d15b653ec2f985dd032e14cc56a4327845e355412791bd1d6100d61968295066a2adc155803900fe005c332934716f62b84a7c85a51d3e2b4c01a8fb7064d08761968295066a2adc4fa89f313f63a2c6578c7d116601042d280e520aa087400b8b7b1041) (ReplayFast.packedGroup 6 0x7b441a84b70a22075c4f98933041a037426d420da30a1774706884f0b6e099409c835a840b1e3419490ad019a1ad411d859f1b6a145409e41d7806646140de878d03da20d41e088631bf60e54133883b26624c4c1c2884f0fbe04f420a84ff03ae153c2ad40dd8b3e0d2c2ab931301ba17e20f6c483230a06f43c6885901a64c4a0a0c5770af610e49e392b0825300cc1e0819881c71b3c240876c81a710c403f808f8b96057489440338c3e3884708803280bb2b5c3228a7a8067187c02e808f0b06146c01981411fc5023e1e08623011d017630f86170782165c02e881b01b2038c20c855d041a034c1a983c92c52018c2a284fd03da466c18c81292a69038e02e80d90826141c30f83c101c6059c0d981270292021441a8645040a09740d382d902f216d4057425d810a0f040d9861f0c5627d46ed8179005e02bc26e906f0d6e107c10d8a6304f607e476e42058c52038e1e0805d01b2104c30f930b01c6034c1608597189219140bc802f0c4e27d46ed832700820ac44cd80e5066207e477b82bf295e35d456e40e380ba0f0406982c126160f0406c84130b2e187c41a86451bf609b44fa8ddb02f200bc2b88041064e07e407287130662005456e8d752209034e02e80d90226187a02ec6170c3e165c1e089c10aa6102c02e80e3011e037406980410132081415840e38782017430b85970aa6102c4e08e050582038c06e80d30132300c9828bab0da2098c17e85cf03ed038e1e08c4904ba300c902864501c5097662489c10782418c30b84b3180618bc071c62713ea32bc12e405d8c2e165c4e080e300b918ae32288351bf518a61e0808e8c4b129c9894623878230da2a7c859070a4c4c831854f21de40c4351847d002a0e0e1d781be81c746141a58a9726290176831805d03160e0c071813c80bb4c14800805d0279187e1e082948c2708740174611957e2aec7b78ace81db03b41f8460f96ca0e74585460d957e00ac567460b96ca00ac5964609a3e2217c31a8b268c0f1cb45ab45f990ae17e442c46058a2220d40f5864523111806300868a8c07204440b85ba8c0318c431a8b3283d731dc0158b2682cb0f840f540098b0a291469e94a3021a10bc00480b902ca15ea2ffc82500c5162628d85888bf332e40de45f781be10544e143db863a20721e0c5f72c56383418e83c101c2018c1a0962b1c1a0c741e08a8b022627fa1e0c3010ab61054896431d8a3603641ed8113844e044a158c22713360c7412481b905620f022fbc4d5018117d686882d48bc3018c7068557031621622edc40b150d17663a58bb28baf06542d78b4a84971d5c12545d5a63a01ea2e9c6d10d9e44722e8c4310ee517362f48d1a8b97055c2e48f5902bd172622086cf0ed9171e367815f06b5001e21180068b8b4c2403f4599a84e379400a842908ca12d2269c44709a637942cc45a38f6e168a2d3c6c90fa6169a21dc43b0ed9170e3b69415087710c403140f78cba10ec1a885770452420a07ac0f701ea010a2e0c5110bbe3fe429d80eb0e6516e635b80ae8b6b1adc3d78fce8b5f142c41085df1ac916b6020875112b116ae020875109ee169479d8f771e35169e223876c8b3b055c259459988b610a42cac44708c212d22c9c4310969164638d89088b1b1eb40fa457382ae01fa08fc7510dde010408f456f88421c6a2b6d31306ad14a622c85288ad30854a1a456782be12ca2b1d21b114d116e228845b00c5152e22c8cf2857b0af47f245339b9607ea297c1fb0256177c28580af03aa052416a829321c2078c4bb88f121e2257429d840702da2862296c5b320fa1a32190c6c10e72149c31c822f17121bcc3ed83e918524f9c01d83208a5310a425a45278d8e35ba291cdcf0a71144e28982948127317465180928a43205c40886351cfe217a27acf2119521c5a273c381219a326a26dc32f0199110e0ea8717008615fc0fe836887d711e42218014876f17d46d24165836e05921a5c59f196107160e381c5140509a61a1834b06ca050c38b423d88421004552421f926624d487882e5114504b64e689cb18c233f46d08565017603ac181831d047a04b20b1c3e102c507be05f83a882c7005c21389ad03de058c10f87bd04d21de40d98287866a2b22134d06d0109087e0c889e283df1ddc0f5c9e307d626b443c934727ce07ac40d910521061db46e3826308fa018ca2c957883d721e49f38679103a1b3c086842f0b01058e4d68017084e058c04187d7268e0a1c0f5821f0eee4414841826303de375454291f4843f0654019945083d7146c0b8c6790715058e9f391cb0029025636686cb2a92333a03bc777084e1b243e8876f00ee49ec1db906704d207ac60140778eee1f44364801700ee019c72183b101fa326c0c840678d921f443b78163002e01a410f8191103a0fdc04a93e7091a019c18c40958d921f443b7816309b64d5c23e93ed257e55e40e5805d012901de3bb86c90fa21dbc0b1801702e24e343328077002a4d1c9f692bf1b8e3422213c4e7006a109c56e87d10c720a5225fc34700ed109e21381270e6213d456d80351042273463e8295045e3ac418e8a9503724f9c569934d27062e44572442789ea2b6c01a877902e22b92079c51111f223f438789bb0aca425c07941718fa221fc9c181711b8903e625f8511084e250c4a3893711ca03e48198fc10b69))) (q (q (ReplayFast.packedGroup 6 0x36c02d8245824e07f6197824502f20332077c127006604ac2848085036607548f883c9005e02bc35b832f048a03342d2804101ca03bc25d864d2b22108c1578015134a4e144868d0a81df47c412285a5008203941248323079200bc22c91d70d0200cc077899f19c6337420f821b16e209ec0ec838f085214a403f857308c2057c5d586cf2a4903be8eb91f119762464077881103f909262d2845905324a5c00a862f09ee111c27183ed0a522eac39341fd973e0c8c039870f04ba240c4a9804d06e2032427782fb03f207f42b88223085233746f989b70fe60b0c1e5824910ce08ac31783ed002903be73b80ee85d312741fa425d8e2e1c3c2bf890908064792077c717126e1c4435b85091976267449a84530136100451a88d080b70e1c01980db0256052428480850366075419c82eb04ba0fcc41a864513ea34046f980ef005e02bc66e8fb90b6a079418582e9014a016a077c97307021b24077884b22321d142568418870f036c0d987ad0f5e02bc3648387024e0fc666d8244870f036c0a487ad03661ebc05783c90d9236d4704838713ee3a544f9893313ea34047458645006604ac284808503aa0ce43408381260a05a424a83f1147a4464066449587021ca488c85490833033420ac32903750fc641a87b70f6a168c38788e90732100c2f3849501e214fa1c3c0af0d9200ac66d826681b71064ae88419070e036c1f88ea3139a274c4e58e9517ae4c3462e8c6119761cc434080330a120cec8f891d70792153c4068de3186e0c9c14a87072b22337420f8415043640ac1fd827a8ab713f42abc4310971153e62e91d70a12318439891b510c239dc1cf80730e1e1c4448189530872013481584ef08021fb436a89350a96026c66e8ade8a970794111441981b600cc1f989f5195e2084394802f0656152419e43f384ba20d443083952662382420c43878066565c0198b131632036c1f8838104ba152c8f886b713ea376c1c382fe81b70fc406d83f32ba23a8c4e58c5d0f5e0c9c39887b70f6a1ebc19c83c90756168c49b930d01db0eac410802b0c8a27344e5839f18c224cc67e80ec87e700ccacb40db87e21ebc019838104ba25cc41a80db16522d3c32286c901de212c1f993c90e52152488c932e81b70fc43d7825d106a1cc406d8cf301de3824364933116560e5432293c881b71cc40198bab1a5e0e0419a830101b618341ca84e68a9700cc58d833506562af41048aea87e70e5420c43f19e820fc412e854f07e509761c084590a960974982875d02ae0d6a1f8c03327ca2d4458e87ad04ba20d41f8854f83a600ba12ec38108b2152c982879b02ae0974a5e8f3108c200521f8cb2d1042272c67e8e6518ba27344998c610702384c2a78b590f761adc38b893707e21ddc2ab43f1965a0ce4679854b0bba191430585ed01560fc22abce451b3d153e37e83c9074a0e843054545976a2b22267c4cf05920802279cb0b09bb4c0c41044d98802293a1aec32b158a0ae60bc833c83a70d1419a820915910406219858b02020cfc3a2866100061acc2be81d329da043415c91a306b90fce5968c5f10410e664a9839881df0e046798e3501dd07fe364838103fe2074612908304da304a1e4c6c908b20fcc1e4846508c236d415e8015070a055ca5e44b788b2083421895788907213418043118a120c4220cc3812232139a1e4c7d50fa610641e4443b915224243f744399212230a20cc465002903b61a987cf01da3fe220ac8c311521df41fac52b0fe50fce22c86c9079236d412e43c98faa1f4c00a815d01fe10c43ad931487830cd41958ac5176a2bca1d9c83707e90e66484834a86a7142c7f8434b89de22a43fa43418c9e384c53483f485fb20dc70942bf976a2af215ecbab08750ac641985a284bb116412e843108824c4c031812902ae400212ecc270a51090622c8858841b117422c841d096907ce7ef84e683db39ac066413d89b203fa094c4290acd00ce01987930b41026e16d88128067026c00b861f025202140f680af0d6e0f0404d8427027a069c1b082d900d220e401981fb03aa00bc0d9832f019a0af40a482d50a2224d447a88f311de267c4da890f124e22bc7578205173e07cc1cc82a70f66577412084211856228a0f9c6b70a2224d44cf81f2840b20e40a18fa483e720b40f9877b121215fc387895f0846338a0f9c6b711ea243c49a89b5133e436c69087f509e622a424985b283db026c3e886c9116e20720e2c25511c104f61e0809b027a036414a83b107e504f604d83c10252109c14a832f152a0ec440e80cd03e6167c998813c8363299c1d941898d1a1a2c27584ed038903760e385e51a45026e1e082c101ba0f04019809b0826146c06c8199024e02140d38149073a0b641979243019a1adc057874504520c8c62781790375026e01983c10252049c04d832f0312033204dc3c10252049c06e81a706c20e7441b82d90066021416a814914d20cbc4f980cd124a090409c809b24861adc60180ae8137167c241807f0966111c33b88cb0362026a0ebc4410bb503761e082c101ba00cc84c80d90826141c40d83c1106a06640938085230a37ec13681bd13e61e3410289331bca43e40dd84712a6a16f409c8d5281bb0f0416083c1006603741a08585262646140de878d0bc2099414a918b077e335206ec03302520f04093814905aa) (ReplayFast.packedGroup 6 0x17743024241a426124423d912d1e55080608c8003037a096401982412aa60804139c1ff03310806589863b0401090601987ad0d920cac66d8aea830f061c4fa8caf066a208419582b91591061e0018259030e39e4585824103fe515c36489be848309640de80370403217c11b8198830f1eb40c38345040208d45c28286830f1eb401986c9000600dc59683451d521eb458e8821139633f4843841f045e3d220bfc73906250466001833506562b0c0bc8af0819f2d1c5c08b4480bb0e0442a40038066000c0bf805d02ce04ac0c396a3010a049c13980cf01b65a8c09381a705b20e741d980af0d6e1e344458149052627d4120811880bb017400196a30581065e3968ac480bb000c0bf827b2432061cb5181971396317408c833105d201720c3c78d1116061a15fc40107521d5445185eb137643c2156c15b09bd0a66594872d16550a2628585eb2ced065e0cb8326830f214c0c38458848320d432288690f5a140c3a94187ad461e3444592190d86311c42982411bd6061c704427b800609ce3c687bf0d921dbc120c88b197e09cc144420da53e2b720c3c29121f21dcc6a2848c82ff000cb5182948233222c22c8cbe819f4864001408ba44a0a5202dd55b096501360ae84650965000e001805b0f261b0c02680f7024e1d441978527202a1bcc0668213081a169402087252a92033c099404d8006016c045804d01ee0b041989025054a34bcaa840f78ea2392a045c0f700050136045804c81ef1b0c3c987511d7205fa076d1790a55022e36187930e6e113480a8417081a329c9ae848c809b11643c9804d04821b0c39b844d202a54446538187180610a4244843f1b31016e0018295107e0302026c4fd082e155a001c681006601342af858b011603b40ea8167036604ac042805b0612000c05787af0d6e036c09380f7023220d428581a704f639e206dc32f176a033202dc0ed010a00cc09581b302ce013414a80c101b6015c5d580af096e016c3d786b7106a142c15b8f9d29b103b6076804d0b1600cc1e0833506560a6417480f7041a2ed4567420d857e142c00182ad0d6e022c2af86810f5e04641d982f71cf227d44f989f71bb637cc47989331d2a33ac10642f7976a2aea174cbb5186d0ab65da8ac685330cac02683c101da022c2af868100662bf414a80c115d6283c06d805717562bd425b87af0d6e20d4285805b29b22ba413dc9f513e627dc6ed8df311e624cc74a820d938e3374173891500920944106864b028643c2128c8350c9213142d9420d85ce0b945b8803d058e0f7c174813f0c05016e1c08cf300b60bfa0e9c41d08ba15da07bc41d08ba08342bd84412941000e07b81d30faa000a100c4331e91074e07b9377055903de36480f682d313dc236411983e60ebc1d6801512fe041c1b540f78866366c833908300062e82076c04d068a0cd42a2408b8b161ca401784330d9203dc5c58574809b00cc026816716462d945ab8c1b0e6220844e682c1066a0cac5678afd0b4a05e4020841116be186c27e87990d6e23dc1fd84b908ce120423e843c80b70844704404d8d0200cc02d83b3009a04ac0a481a70a1203b473c89f501160c240d98e7913ee3a544fa8df31bb627cc04281d501de00bc05786b719ba3ee40249591126a3eac17282e70e361fa447c8953120608041118c2f058e14d2077c6c90e8a51b2045c08500660adc14a80c111e6036c2d280410d6a1adc5d580af0e8a03bc3b78773071e11ac87c808a81df021c128825304223752076c04d029202140d9805b0f5a1ebc3da87b7015e1b2407689f519b603ba07ac0d1060503be36483f1024e2474019812b0a12069c1d982b70376030406d88f300821d1496c86bb0d72021c07a825104364a1a076c1b30f5e02bc36487ad034e0e74015845907e2049c1248cdb01b746a4060404d80b6036c1d9804d291221844fa8caf10420cd41ae802e809b00cc026802f09e603b426e8b0081db00cc69783b32aa639e41a088611cee05d4284882116120e7c03989cd13a61adc4818bd705ee152c49a404d809a0cd41958abf04122bb2026c0ed07661a04aa98e790682217c4308b0b142619341d087310e1e20844a989cd13a6318474a8439009a13bc1e587f281b7036cb1f8b4f0d921eb45a78cdb17b1036e02d80db005e4c8441089cb18ba00cc823882113a63a544e68cbb1396142419d83b30d020d0431386450c9a116407787af0f6e168c47d8331064e0cd408c8ac702d240ac2088bab07f6156a077c50916162d6490e87bb0d6e1c5c49a893705ce22343e5840111a228c4a8640db8f5a016c36480db0656336c57640db81b603b64fa8caf01da208206dc0db01db1cc40e940db86821bf41d9803301b619140158a690ece183c57f87b50b4624dc07640db86620d0401980db0b4623ec3db87b508b20cec36486fd0f5a1a040778821139a274c4e58cbb1d2a33f419a832b0f9e04640b4824904bb30dc0bc829482331c3c4a989090696100c26081190dc909265d582bd00c255e208cc6dd0d76133a077c033066a0cac55e817915d5036e36487ad0656336c57b405b81b606cc0428149070e016c09380ef13ea376c6f98249005e02bc35b8ce319ba107c10d83230376049c0428033065e0334020827b02320fec1c786e10dba07e43bb8a630ee61b3c11c41ed8256052428481ec8493)) (q (ReplayFast.packedGroup 6 0x4466ef867681ff107464240a18102003c08880a10529033e001819881431d2413f4081801e000c019808102ce04ac042811d03fa069c41b839d0142049c16c832f019a033c76b80af05ea1adc4fa83a70525033e0408003023a0284093832f019a18bc16a841d21690286040800f023a07f40d38309010a059c3c687e1000600cc10d80af0d6e033c07f805f091e11ec21880a1083a061c03f83eb246a512418d40a1873a0bd44fc898f13ea02bc41b812b03f607540a482930a12307468182e705ca1084006895b09e226e434881c90141033e08c80ce81430bd44fa8d01015e20dc09581fb03aa05241498509183a159417382e5014103fe07f800e823b047414a4111801e1e340ff800f0f1a023c9899001085205dc0888cab04d6171c9534111a6260d64132811110b105de3c6808f2626576c0de411d810206ec133808502ce003c3c68003030a06fc05781a70d6e20dc07f847b086221641af811910c606944f985070b89046631782d5083a061a07fc78d019f44b4abc849117390206001819901022d5c00780cf1dae2d7c35b817710420cd40bf8acf0c5e03fc2084081801e033c0fe800300660204a44819903fa0e7457f878d04362c2439686b71b1a27344e98bd7066a2aec208811908f610c49f488f709fe085a040c0030332047400780cf03fa1e340018335010220dc1008ac50822018423d843101fe18bc9e4872902b601040fa8463225210a40db807e840320dc120800f0f1a1cb46c693c9139618bc62e8e790f5a0804248847b109e2e72040c1fd0f1a2c1c55d872d1b1a10444e989cb00c210c407f8bd718ba18bc08c88670102163208ec0030332003c06781fd000600cc10d8b09106e0cd4563841101fe18bc43189f5074e056c680811d1bce3efa07fc43108f61e3410080ff225206d4b0e421b8f1a1efc3648c030eda12242438201aaf2017c0c3881b049107f63c6808f03fa07fe23d843101a6379421441fda0624c4c800835706b610a41d78265002a018c22384910ae506f60c384b30223124403140cfa98a000c0cc800f037e033c41b9496819f061400781bf2a5e27c44e689cb18ba29840018033001e06140df83bb17de2f84a97949712561e34317863b2ac613d406789350a0e061c89695790922018c1088b72819f23541758815102e0b7c17382e51bc22bcc50787cb083a04443968401030e2734815957918c206f406741bf8f1a023c1c08cf306b6124423d956a830b003c3c680030f7e1b242d3914f0b921dbc218912d2af21244252848b057a170c131828504be0ef4182801501a229940c281be83e7263c45c41ef8be228320f3c5df0c6a20d463b83d7075623a405281e593124cf2052c50b18c202920e1c50b18ee177c6f841bd8bba124423d85390a76018c13881ee82ff272c67e89d317ae27340198b2316ae003c19a832b159e2bf476b841116be1cb408c8c1b166623dc84383fb083e1d5c020905e8233107402482bb07d5033e630893505ce1c2a052c9330a7603c487840539e4224d42b080a50d2207241414049950a041c10d95e70b01003e00181bd241a003c06780af00a600cc09581b3000607ec0ea8259010a00bc0bf8119106a177c285885f0b6a27d44f989f70a42029c6ed8e8b1be60fbc4998e9519ba271c29f85b3185601240f2825102da0f7c51f41198232003c00181bd0482030a0bfc119019e00bc0078085015e014c019812b0366000c0fd81bd04b218bc31a863f0c82090420e812702fe069c0c381c3092216720e1d313000606f4795418788f6164a0bfc6b7106e0e7473c82d906c227d44f989f711e6376c48d8df3124a3a54286850f173e33741a18c2b053e110a08cc00f019e02bc0428033025606cc00181fb03aa06f412c814905aa28a412081272402070c6808df30646407466e81bb01d63452067c003037a05fc00782450dfa014c0078085006606cc00181fb037a096490982370482177431a80cf13f2263c29980cd00ae04ac28581fb0c6a27cc49985b321e227d474589f9131e34044fb81d502920c341a988b90c023c7c346853909d640cc45483e50a3a3a8447983a103cd033e001800f03f609640de82410c6a47c4432814903fe069a029c00f0366000c12c87af00a6049c0fe80ae80a7003c0d9800304b21ebc05786c90f5a00cc09581fb037a484c11b82410bba142c31a80cf13e627e4499898f0b6614cc23880cd0eda2eac0299342819f090431a823703661ebc0578d3b037634e4431400f800606f40078003033204640178003037a09640198241019e061c8238e7c830f484c2ee82371042272c4ea8c5d131e401c18540cf800606f41208237023209640198fef019e272c62e86091cf221845828395073e07cc5784119800606f408c800f801e066208cc11913ea32bc07782fa8233000c12c82011cf209ec08c8273160d046610081190626061a13dc00304b2080408c8187037a0c4c59491f104f50c4e00181bd04b21cc473e827b84820662100c1190402061c3648003037a09643d687b504f63aa40cc830b904227344999213046e09042ee8f211cb618d42d790f10c6e0f8a13dc2fb04f6000c3d681190d920cac0cc8003037a096461282411cb62ba217dc82105ef0cac19e42b99932286a13dc9cd1266000c12c8119037a0cac576913b15d2066490982410702) (ReplayFast.packedGroup 6 0x8c0d382b71072001c1264023800601a401983810046053c88c830105fe1ddc8b1829709a2081c07180d08047003c0578085000601a4019812b03f6177c285838100460c0417f802f00cb02ec0fc853b133230ba02ec00f029202040fd800300d200cc09585df0a1606ec16a8dd3019a01043a2927d0fa21b240f083470e3e35cc041842d01ea207407f8dc7266a1dbc255848c804716a4001400f800601a4019800f00461e4c6428165099a00deaf98215003e02c2011c00300d2032c285800f0712008c13f872917c2177c74d83fb042a3fb2011c00f07022de2007c00300d200cc040801700ca003c5a18b190a1601742ef89cd18c214ec05d80b50066000c00b80650102003c58c805d13aa263c0348b430bbe142c59486311a46033c53b400f80ca000c00b8069001e008c285805d139a318429d80bb006e02d64f1848302c900de05a8023000601a4285800f002e0194040805d139a27544c789cb13a62f5c74a809d0612019c017803701f200f62858839243a13ac6308539080214ec61d835319fa24cc45c80d50d6e229c49a82e70f961c5c4af82a70876037401e40f98a162734630853b13aa263c4e58cfd160218c46918fc5038204b455d40d5965618c4528801124de3f1407c403793aa263c01b8b2d050e1a34067c1c1025902d6011800300d2142c007801700ca020402e89cd18c214ec05d89d317ae3a544e582eb168e1cc405a89e3022e058c0b28b450772213461040b5800601a42859113013a2c1490e8017168e318429c84010a7630ec1a98cfd12662c9c0338b450d6e31145e188a705ce1d544a684750b6616ec323816d0731008e0078065013a0204001801705d601a442e8033162e2c741998aff104227344e589d51266263c011814b13c5008e2758cfd1072285c60d8b13243a18c45288cf70d1616cc0a284ed07be008a007c0650102000c17580690bba484c06785df001e045c0b1816502322d12007c0810006005c03480cf0bbe2d1c398803300ca017404e8b050a16444c4e5921d19fa274c5eb89cd18c232ec51185e70bd60bac30e8067168a1adc6228bc305ce0cd4438853111f2254c484800f20a5019e00186ed013a01a401987d10d92300c03384cd0f3609bc3ba83f7016a333a067c5dd2426019400182eb10ba00cc067850718363934601867902c605943678b1b077221345d580d51841033e0198081000601a40328b170bca177490982eb019e052e08b816302ca2c6c08cc3b9109a3912067c065013a00cc57f80810006005c1998821139601a441c921d19fa274c5eb89cd163a2c5c50b8b130c62294400880cf163629046228421126a10141738590819f01a43f1801080cb2f6408c808105d600cc067941f0006005c034850b17c20bec4e689d3139627546308bd719fa263c61d85390a7622e4200832b15ee0cf457484eb10724874032855f023a2bd435b893505ce1f2c01e895f19c504763e88f0e80cb32f457683351fea40ec03241198196000c00b80690a16033c1c082fb139a31845e640ff8702000c0a781e0819f032c001808100d2177c5f040cb8066507a04ec00300660e041d8801b09cd0206001887f0355017630988208073254c007c4ef099d000e0198003001e00e402e8081019e07ec09585df02ce032c04280ff106a18d472d809d034d03fe361850b0f1a27d4745853907f61d2c379409d8d861e3442f88630f5a0e5404e80a08197142c0b38835024e07ec0ea80cb034e396c16c8ed713e616e449a40cb8bbe20d431a833901fe27cc4fc81f3019503fe19c85df106a18d41d5886303ca032e6308bf90195033e04080ce8197318428585390802267452580a4814303f42b6409d8d861e7a040c0810142021401c8033014204ac2858167106a000c0fd85df0c6a0bac07f81a71cb632d44fa89f313f20c347458933131e14ec29c8f9521e216cc2998401013a12f423a80cb11b6254207fc03900660284095850b000607ec2ef8167070239a44ae8bcc8143017401c800f000600cc0508b23169a0cd463c8ed7159e2d5c5af8d8d00821d5c1d3862d1665028602e8039001e1f840018033014203c463c80fe81e3142c41a86350bbe03c41ce8e5b196a070c4f98499126616cc1ec84bd08ea2ebc27840f18bbe18d42858835023227d44f989f91d1624cc4c781ef0a7614e42d990f111721a2c1ec894b01e104662ef86350a1620d41d58c770ece217c0f383cd074a132429640ff807200cc001800f00ba0284285833516862b0c76b8411168a1cb435b8d8d139a272c47b8cfd07f61d5c02083a709fe2c9c6ff846881431e340508c791dae2c646c68b1a8143272c62e89cd126620d458b8c771cb60e5457f8cf31936177409c833519ee15e455e405d852a0174040cc79001d017601c800f0f1a000c019829500ba20e405081fb02ce04ac04281bb0c6a177c72d850b034a02044f940a1a98a507c285883906562bc457988990c6a177c72d8af518d227ca040c9330d6a08ec83285b280bb00e4001803300ba07ec0b3812b0376069c2ef850b1a760e0452189f480bb525c007878d00ba33cc1c08039000600cc0608b7306020a5c10384d101a212a436780e3142a052c3fc90b88073003c0018081014203fc0fe86c30f1a1d2c29390150de610a43cf8ca70426103401c84470922055442c81bd2406)))) (q (q (q (ReplayFast.packedGroup 6 0x912003c19900ca023c003800106623cda047c295041230da040c00510d90196000808100ca0062046c001000a059c0fd819505aa02340a440818332019600b80a3016202bc0958127010a059c14a80650102141c284850b0292162c22e8fe309b5020614a812b024e023c00080050d6e23c44f08195018e020436c8f64818f001405d80c7019a16940208d37055a04cc20f814901d60b42047c001000a065409586b711e2245c4f08993024e023c04082610db6210a047c0010d6e065417c86e10a6e45a2032c0010a0602bc35b812b032a205c16c82db05ba0bbc17882ed034e033c39480650f0a318c1fd832f019a1694156839b02b101960008005015e059c28186b7032a075403287770f061b6406d853d029225747458d03065e31744f3802d019a130c8b488630b4a34dc0ac808f0bba18bc09e4065800a01944f388470bfa0ea463140659bb63a2c37180650a75033e000800505da0bc417782dd05b6205c35b812b032a319406783a90f0a40f40e840cf8002001440b82f1019e065206ec79108b503562fd8b94819f0dec2fe8d66819700143dd95be8163565c00b80b0819317a409d80a0816f055c796808e80b7107422e858b0a06016c35540b186622b7457380a3041a2b7c05880b585d20a52050c0a1104102c6000800515ca282c56b800f1042340c4e689d31396318463e8bd718ba33f4aaf8d83125a1e141dc827d1085028e76b8294814326bc4e6409d88ba10742bd4081800a438a039c4b5088204a2032c5fd07510016000800480c3052428881fb1fa604aa011c6c900461d1421984791ed5013e41a8608806710741f5801e8047107419f86c90dee07846e0810b0882024200fc3ed0966057400a40138826075a007cad50a122b5a001c50b1e5d000600180170066003c09580610da6000c000842700d220f4009807303f6177c3c986c300ca007c0d3883905b20d8404e8969131226d4011804f04ee0cbc06683a702920b5434681c1079a02d47b4404f801e06cc41e80330006000403086d3002601cc3c986c300ca07ec00f809d12d226244da8023059209c402780690256177c2758427034e0204057832f019a0e9c0a482d50dda0284528868d127224ec1e6870f12be032c12b8703119d028600780030002109c0198069025606cc009807303f60194057801f034e02744b48989107a018436987930d8626d4011832f019a09c402782d91072177c285814905aa1bb452881e3080e032c37f90e0804701a4213812b03f6069c011836105b220e42ef81b30a160754050878909da128424b869524de1a2c29c81c103920524317895d019a278c0838923125216ec09c80a30ede071443c40a1825607ec0d382d91072177c0d981d5065e03340508189074e0b52011c3610bbe071c14480c9027e008a050c0af03f606cc16387b314ce1fc41d384ed029214bc37f8a50813b000c0008427001e004c03981fb003e069c034883900c21e4c019812b0bbe142c63089330a7244ac1fd80cd14fe11c48c385b30b5a0b5200fc0610d861e4c00183b1266202741c28725000602dc00f409d99b2053c8b180fc810322e41028923130d01ce7108002803f01847f686c30f26000c1d8881d003e2ee476f86251bc9019603080030f260c82030c003002e003c0428065000601a4030803302560004213885d107a06cc0178295065e033403989691312267c1d381fb0bbe13ac45c80af00ce1adc28581d502920b5411e92010d1a07042e080b512c625dc4578b9f00a219f445e8951015640cc41c870c80e7003c0018001084e0cbc066803300d2021403081fb00ca06cc0178295015e1adc09585df0a1632ec6308b9f05122fe429c853b09620ea4178877703b224d441c81a707620c6c081954922c61b3c07180a080cf1dec2018ebb06a50196001800f0002109c14a832f019a135c0bc406180063884009c0010529003e0008003000f0cc4213400181ee001c00180690066003c095850b05d6021404081fb0bbe00040f4811702c600bc05789e302ca213400940239d1605ea009c30100ca0bfa000c00300d200cc007812b010207ec2ef8085000e157c28581d50376004c05786b7002e06cc0178023034e0adc41c839711de4384479893511e222bc5eb84030802249c497898b12d225742df88b909d614ec37d80730e2e09a405d80c1128e242c1b28001084a09d40e08ce30fca30ba011c0130102008c060401380060474003c0f7001e00cc09580850292000c034808103f6177c16a8067015e1adc11e8007013a069c41c850b03aa004c0d986130dda02c4066841100c2123c3cc80cf1fea1a3427580cb0382242405a8d5f12ee3ce2067c8390bbe142c175898b1312261c7458d01126621c429d80ab1d5e3e62065c00300d2069c41c80330256177c28581d50d1a13ac0e08135016a25dc4db85b30fde11c42c640b59d1634042e040b18d6e177c11e88390a16148c6e58403131626244c689871a02087c74a921d00220b3c3be81b08027000c034803310fa004c3ab931b052e134465c84ff10021f349f383fe80cf001c040806680bb198c33293e72265001e0078149000601a4019812b0a1606ec04081fb05aa177c6e980cd000e1e4c1968512800f003c0428149010207ec0018069006604ac2ef850b03760b546e980cd00ba02bc35b80170366) (ReplayFast.packedGroup 6 0xcbc0738da90199029600780870cbe31d4087851b089205c204dc00f066200d2043c00f003e05fc4f1400f852a003c0b3801f036602bc3d78241024e064419780cd0332036c0a4809b0e5201042d291ed01ca02944f08c5d1cf206740d3839505be04dc0e780630426094c04391f2814b06140958261234a007c0d9812703aa04640528777016a1b0c4f9806d034e134c08482b301f9026e00780db029206640958167003e06cc05787af024e07540c281150136279c4f489e11d163a5462e82ef23ae06740ba83cb0e1e12742b585fd20e5036e007812701b606420ccc00f033e064204dc00f030a02bc00f81b302ce04540a487af061e098409381d503fe0a5c0528621016a27d448d8df31f72026c13486bf117d02d617791d702ea1c5a007c2c1055606640c8801f016a0c9c1988ad714160a945709025001e2b54410811503b227344e58c7d18ba0a5c0168f628333064400f83310a3e09fa0c8c295003e09640cc81b3015e1ebc0fd8241030a09840938191025601d419785f3019a161c1ca8fde83230c2400f81b3015e1ebc0fd818504c2049c19780cd047e064471641cd8be60bd2030c12b029214440fd818500c201b4242896913120882030c2d5029204ac285818503f6178c0ea91c900c25b4c5fc81cd26a20f744b4898909260bcc1ec825f05b60e320e6c77f0f02014449f84070016425c5598024837b114436187950862134c2cc419f803e147c12041918bba178c209905682d7131c03741599dea04742f48b1682230e541a540d9883a11746d440c386b22732052c1e9052e09442bf404d809a165400a40a386ca00440b58d2280432c1c7298b04803f028c00b8021024e007c26d4021986e007e061801f039a030c00f8295000e166c0468757051618640ac401f8332049c26d80c30332061400f826101b201d200fc0c3033202bc042800705aa05240fd8167024e07540c282950b3e056c010819f034e02944f98c7d07f217742f18413003d029635b82950fc20c1494b8191037a09cc38b8711072a0f3408880a50bc614444f389e113d6075c494898f0136065434784730685030e14a80c30702036c0934381816a030e0cc80c286f7089c5ee42cf98fa3d6c8bf8080845b178c58b41ef875e472a0d2cd11034907363a485030b4a023469b804109c247b4a028063039e16aa0d8cf29021e0ebc1669082824b08b452a4109a062005423281cd02060e0a046c503021101d6046812a80a70494630814b04920b1c03a81b1210e06940f7870500a5096e24d806281b31d2c3c58c850a4e0362101c49b093e018a0f3c015086e080a0acc5030eae01040ac828b1eee51e20d0c1a10329063e88090412022402c12d411181b203e405b82cf22460d5c031818f003e01fc2208447022102960f395c1081215fa002c0050149014e0028052857f001415f4379800a1732188c00506210dc60028562812700140494365800a33da000c0010bad0866000821886c3000425f435d800a13921acc0050a310d4e00284fa8557000415542d780020b5a1a5c00527910d1e000919e8033000400c40d7800a035a05ec005017902ae00280aa830700040c140a9800202a21a1c0050ac105d60028174858b0014162433f800a16c219ec00114a50cce002921c804b00140124323800a112a190c0052abd0c7e0028970862700147564125800a0492186c0051b050c2e0028c42860b001479042f98002443217ac005190108ce000823285e3001470942ef800a39da176c00523690ba6000901882fb00040be42df80023c1215ac00105690b76002914a85a300041e84231800a08c2167c00117510b260028e24858f0004a3242bd8002306215dc0010a090ab60008c92853f0014a6c4297800a216a149c001078d096e000825a8513000418f42858002231213fc0011e6d09f600092e084f7000440c4277800225f2139c0051bf509c60028eca84d70014af74269800a0a4a131c0052c25097e00290e484af00044e24251800a0dea126c0012965092600093d684870004776406b800201aa120c001048508ee00094ea846f0014a00421f800251c210dc0012901085e000940a841b00148604075800201d2100c00524d107fe002854083fb001492341f5800a328a0f9c0051d4907a6002837883cf001488341e5800a43c20f1c00522d507660028d0283af001447941d1800a23c20e3c005126907160028a608387001471341bf800a335a0dec00519dd06de0028d048363001468341ab800228da0d2c00510bd06760028860832b00142d94191800a218a0c4c0010339061e0008afa830b00040ca417f800206420bdc001159905de0008b2082db00045b1416580022d720aec0011695053e0008b6a82970004598413f800a0d0a09ec001072104d600087aa825b00045aa411d800a210208cc0051085045e0008b0e82171e1444f40ff80022d5477a8b4281f3127c3c780d281ef0fac07ac447012103ae1d8913281c700143c2884304fa1b7a067c005102e0b9c6c1888d0df61c5c78f89510f9611dc1f340c78b4e1532058c04d03c1023e220877480cb001467e8c5d0a2219148f88ca31b061d9c1d24007800201940038085011e090c01781b3000200140ca812b00d217a405786b70ef2049c923884113ce376c7458ca508be00040ca8069235a04aa047c00700ca)) (q (ReplayFast.packedGroup 6 0x5b40a581650d6e019c4e689d3139632ec630893317ae33f41998c45024a5434617829b080203cc1b88038824b007c35b823105ce01a4033877d089214c400a902b09ee0fec15f8467083e0a9a08cc007004e00f410c821d005e0a8408d80691042047c4e68c7d04c605c42f481ac807b009c034821d016a184c41089cd13a6272c4ea8c7d1d2a2f5c4c78021007a05b208acb1b0e5a2c62081ce9b00520282071c159104102d600b8026814b001c06790291b3d02761af80ce804f001c2f78027018202940778049866a0ba2013c007107e009c0c380a5068a0bdc0a68779019e0cac15e4027814a05e4003883f015a02941a3802f04f601245da82bb06760274013814e809302b4052802f068e0964410839d139a274c4e5834b18fa2f5c62e862f009208da056c4d5000d027641089cb19fa31744e98bd7139a32ec284809d025a02d40b2409d98fa02740564049814a09647ef8395033a0be40818257083a0124b1f40cf904231fc08c40b58d6e033a013c01f0a1200bc41089d317ae273463e8c611976272c19080ad16be2d5c5b28ca50d6e01140718333004d02b60178cbb19d6317463e82ed05fa19a45ac81d316a1029605a80a5015a0304073c00723523cb409740ad816a531405280070e7e061c060805710a201042fa812524fa54540e2826f13e631f40568322816b3b5c052c007016a2fbca628115014a042463c832b048e2ba457a8a0f15da2bcc88d8aeb139a274c4e586b701cd042600382a1018102960038187298a2fbc06085f5038a0d2c4f9872918fa04240528323042a145ca994115800e061c06081150b1e05443a582150a2e447c83a819b060e1e843bb835f04fa073c0aa923a82a3045406081870422163c340855f066a1f84195824715d22bd45078af315d627344e989cb18fa26bc5eb8c5d191e2e4420e845d1b5e39e418f85dd0eee1eb40c985950966054491a8ee084230a840034115830e04240868114830f0cac0c3411586560af457a8af3055a1cb417a4109800e214406040b5800e02d4084833513ca05ea084c007016a084408a8217040a521c084872d18f241b2084c007104227344e989cb17ae317463c833518c2042463e8abb157e2b1455e836d0425085e00389e50169084e1908341010104560038211016a2ed4109874b022a31cc10a95f3156a15a418a8217049a062c1158c3900c617642229514842702d45da8205042602d45da82110fc2016c10dc821139a32ec6758335021d084600380b5054225ec102821104271cb48364211800e02d415081cd042220844e58c5d066a1842108c44f03d1081619a8ac683d3001c18e859706c63df4113820701320b4c12541cd800e0c742c18f291efa026c17f813d05a6092c113822b071502d600380b502ca053c10d833502f60734124834b0e5a20fc09641cd816a0cd41d3817a832f0cd40cb8ac6816b07a40e680b5021a029605289e713c2340462e806d043e4f64065c72d0e024ed2052c0a50e5a56d205ac0071042273463e80a5040a02d463c95b4816b20844e68c7d0646318408489d5131e272c67e8c5d13a62f5c65d86b70f0a1e0c0658313016a0b3c5938b17185a033e0678230840b2c441198c8e839b07a41d3810d066a2b1c55d8ac515862af41b3872d039907a6003897b00c2049c19a8ac7159e2aec5628ac3157e0e74396863b069506360c6800683af001c1b5897e83a70db404041c789f21f0c402417182e204720cfc3db000d06662f4822c82ab18bc95541518b920544a57815483231de41214183800e10a410391f482e317a422b412f800e140c39e85a5008234dc93e8373085a05c4068812e82eb001c30a85f700c505c63e4933f0029056663f815882d3001c2cb8113063a2fac7be8098826f3254003403d825a0594397815d022e01a409381770a16177c0c1830902c200f2093c851000d047e51780a11639008613180210bc62d1cb0c8b42808f011c5a34115a742001a087c0a1157901e64bf8078821b31e400341098572285a081cf6318ee3fba07ec007083a068c40e40e79976071c62e8cfd019f0ccc39686b717ae5644173830d1a66149426c80ce81bb001c2cb8362813b17f41b783fc80b7036404e80dd00b5027620e858b1e52074c04e9129085e10aca57810c816b0c8c582823b114a25b2052cb452c12568a04dc0070422081c30a85fe80db181c5af4061800e146c522881d0cf234f42e9810d17d602e40c0813c803f0bac003c01f000e0914003801f04b900d620e8c028047015c0114007800e0a52007c17f031d001e007803500d2007c04d8185036602bc00381490a220cbc06680e7034e0b64043806d010a1ca4020811f2da204ac72e89e71d16018422a85a501ca0294331869b247902968b1844910f200541e9816880db003c01a809b065e033407381a705b202bc00f81b3030a098403480b502560d7472e85e90d7a1afc4f389e11d16246c4918205014a2fe40c2801f036601b44da8da70d7e1af40ea871b0aaa0da42b5877f14ce09c42748042814b0b643d987b1014a40b402140e7803e036e1d880eb063602a40819162816b026c0078035065e0334034800702921444057801f036606140d382d9010e047c04240a5830a1ec44af8043120e051413a9300810f1adcb0c81d113c1001e04d800f006a029400380870cbe) (ReplayFast.packedGroup 6 0xaec13d833b1042033c4e689d318c23a545eb917701161c8439d8d2106ea0f3c07687f48117019c41089cd18fa0a5c01e80cf18c245dc4e58cfd18ba14241768081861a0bbc2a1406d80ce00f4023800916ca28bc5ac8b2d1042033c4e689d313960d7c1ba837717ae31740dc82f101022d42033c009035a00ba02ec0090236047a01ec1ad007901360138067004100f6013800904221ab401e804d00d2031c023811b0191013601e8009011500f6004802700420844356804d007a0ec4075805d26ae014c00a403d80121ab4023811b05763d14322803d0ef20b245a7404d808e009c004802100d20aec41089cd18c201342ee845108b6368408380bb02f5013604f84290e26013202bc09d0371011e0d6805701b20024017806d0146011c06fc0df1d3e047206fc5e90775036602380a300da002401780d38012046c08f80c78ef22f62036c02700da0082051c0270b1e117420e81410012009c06c806901170cac1424047804e008406f832501a6058a013c027020a1b0402381270146031c07187290115031e01380c7020b002405182f70012049c02381990146046c08f81f317b1011e013807d008d031e3bb8158808f028c0048047018e04744f38caf05f5031e004806904b2049c05193c104860a7439880c70e2a3a8c4e585f518ba070c19d834b06220482063c035004d011e004806904b200840938027008e031c09d816f083a0414806416f824e002414980a31cc64c3a09dc1912781032e6ec8429019608d407a81f7069a0c62063c777018d028e013800902f1009e0d6812702de06640138009005e208409d80e3139a272c4ea804718fa24cc67e898f014505be03481ad00120964093802704f609dc73182ba8147002401083390bc60cf477a836501460ff4318851102de23b41408195092e19f20f5c777019d063e0278020804f06b4013418d9bca0342013c00902fe00840c68027031e0664004802f04b209dc31a834b078a0bd2013c00900d20cac1d382848013005c01340078012001a0e9c5d3000d073e2ea8006838b0c7400340778b12001a00fc01f00ed04c609880068347068c00341b998e6001a00dc01b000d06b641f8006833b0d8c003419b9a7a001a0c5cb7d000d01f603e800683132a04003417ba72e001a0bad049000d05a62a8800682c744d4003415d93ca001a03dc07b000d0346068800682b73df40034159865a001a01fc03f000d0556af9800682a30e4c003414da44a001a074c0e9000d04f68578006825f46a40034125ab2a001a091d5bb000d0466a5f8006822f0c0c0034115a4fa001a083d22d000d040e917800681c3038400340df81be001a07ac2ff000d03ce00f833681e30c0400340d386fa001a065c20f000d02d610a8006814b081c0034027800e20fc0134079800e113c20994ee80db2a147ef810703de01e2033c00716fe44d4148837f02e9014e1d7961c809f001c06f84130b3e57a42ac849b093e102c03192a90416057c1c94027800e013c01389e5030d013e01380530259009e0138067009e001c3ab85030b4a010423783fb01ce279415081150bd242ac63089cd048d013e00382a101ce27943f0811b1042273465d8ceb135e507a013c067004e53143f0811b009e02945ec806d00ae02d43f080f0816b288c5938af1135e19144f981b680db1cb4a97404f800e21440cc811b014a142c0814027800e019c42881990fc2046c18480b5074e009c09d80c9135e0a644b489f300da000c0f5804f0c8a0c3473282a901961f3a033c02100ce04b403f8053830e001c0ae885102ee053c3f080b5074e0594124872d1b1a0d2c4e689cb13aa0e8462e8cfd131e014a033c02100ce01fe0039595016e024422d842900fe0134218828e816b1cfc7588ccf012a0c5a048c007016e02d201bc8211396317401080b7085200dc1ad94bd06ae0e5465583c31ec602440dc87ad01a5027e1a480068073008405b90310071019e03394c500ce1d5c0c48007004202dc05a8021016e10a404f835b297a0d5c65583c3012206e43b480d38ed611043b181230b8502d613690010da248b43c785d0814b001c428941e80cf001c428875700821f841d38ed702b6118c214802700ce0294303873a814b062401080b7013e0d5c1ca83af002a44a427c84471002024403f87770c5e344a04fc00700420d7c91684ff004202dc3c7843101a6200404885dd0f5a18bc7164067803e046c41089cd1976318463e8ceb00722ccc5ab823318360b44190878503c636840228621013e19ea01cc037004202dc1ab8395075e0d2c00a862f01e900de003802106be48b417a878f0bba034a013cb2316322c5c08a8b131636208431d89cd139627541a5956918ba263c1e683a307420d0c3484021800e00e40608021042a57cc639824d031604f4146837b006e3212010c0f3007241b405a8021050e1cc43bc80668043007c07980b5007241b401380c100d20874309820510421adc4e680a518fa058c0b4802081e700e4072c33502f5019e013806700d10286003831d154e4f9c4cd9133086a0c6a01ec33b014100e6003883f0072061c0138069016a0bdc1a2814d0ef200f410880679d3e05c201ec007030e009c034885101c500e6003801f007a0a840138069176a000c02e86810236087402082190b4a00bc07281190356045c096817700d6))) (q (q (ReplayFast.packedGroup 6 0x146c01b83bf148a19e403d80b902a6001a01dc03b006e08442c785030eae34dc020812f08de00fc2158f2d071e0634099403b800200ec00c4009800200dc0048018807704c403b40398042543c5c840378076030400080af010a00e401d803d025600dc0d38045008e18bc00085030eae01242ee845b056a1e441698dac8093060c2ca84b5096611045508913036a0b342574047804200040138149015e1adc0b38a6924ee49d44fa87850f0617f468082690ad6421c17382e50add01160008039015e021401e805b006d00f601080010256059c0d383670d6e0d742f4850b235e0b9c17282b524ea279c3dc87bb0c963a2c5088042807700040108027007204ac01b8167034e0e741b380af010a1adc01d81490a12057415b82c503e209a44f0864f0c9a249c4fa8b9103fe04fc14f810b05461c5a01dc001004200e40958037034e0d9c05780850d6e2ed42c782b706ba107422e85030eae34dc020846f07d20e3c6a584b4807300840008037034e059c01c803b02921444322927503e217740f4403b806e08440e680c0807300dc209844f0cf2037201bc001003200040138021034e059c0fd839d06ce02143f08127019a0724060806102920b540df927724ea035c4fc89fb09461e142bf898f116624444aa8070804f00040ea4021830a000600080ef004d000ea5e8357195612ca000c00100061ca4361814c802b075c00a4001800600040cb40038006000407240038042000c00080b500b23212010c003004202d40aa81b9020605a41af841b03d61be201ac429027a09b41128035020e429201ac6c30f2a1742018c107006100ce24f847f096900c61ab835502ae55aa001c00101ca000400180ef018100a636480a504524c42013c001018100960e28c0280173a24007851b21a61b3c0cd40098a3603e405b8107297a0d6c019826504b5000e00180690012142c2f480210672208417a8e9b139a0ddc1ba802918c231f449991ad023a1284028867d12a223b410683d902d50026004803a8007000402480010012009c41089cd197633ac4ea898f139633f463e8c6100421f8401d800300fe024401c8037169a306c5ab8b5f159e2ccc1198afd039236fc1db9139008a0152001c0011042273465d8ceb13a62f5c4998c7d18c2272c0108339000617a48d691af0062043c0ff83750a72047405f84a1004a27f4028867d00160b740f1895111da01bc26580348073002400081830072521a013c001004e012201dc00126e9009e01387e10012000410d403588ea0222013c021000202dc060841d03de40c407b8014801300240008021265e005c04f819f076203ac367831b015200ec8b1400980020024024401d8826027c08c80f103a601cc07081cf1e62018c2078a7d01ba19da004c0090042049400e80270c2a033c1af80f101c2073c7968063081e12042804027804e033c0fc835f01e9009e41089cd197631f477a80ff185e2d1200ec001003a1de4836401d8002007400b8286803f37040a8400f802e003a00ec001009200740008021024a007c060906d040a1e0c35b8335140e2afc0138ac302e6208200fc0010042007c0604031965601945af40278c2a07a200fc51b013e20741df86cf03a60c6c0cd834e803b0004024800988260084000807f024a03e405b810700c60d5c070849b2d490006004801d00020a2403e8066800300740c381ad006a0074096800902da01a40a7801f0296063c163806b13a6272c0fa8bd718ba0bbc17887111202008404f8001045e014c38981e7047100060008309003a002417c81651b7a0ee40ed8222800300740048021007a006c0a78001029601ac32289cb069633f40184001803a00f4013818902ee05545da80bb000100f601381a3004205d407e80cb003a01a40a7800900420b5c0de8248804f009c01ac01d0042002400d814f006a052c322804705ad00d65da83a6804f0074034814f001202b40bb812d061205b40d5801f02960b1c03589d313962f5c62e82ed05e20bbc388870f1202242481586d502f2074417c81650a9636f200fc069003a002401a8fdf02ca0e540be401d807a007c394801d0d82053200ec01d003e002417b401f80ae007c013804d01bd009e00f80570012008400d804d004e0d4c5914027804200f40298095004e05d402f91370101009e02b80270c8a00f4023c1111d61009e02b804d00ba011c5948b130bd207ca00fc03d0eee056402b8021001200f400f80270eee3d1403680d2804f1ddc01e815900ae01e4322801f004e1de4579839f069501e604e801f8eee00f40048021003e0254029807901163d1203cc021007a014c04a877700f2022e0ba8081a3763d2c793801480f3008401e8053009a0254013877900ae011c00486ad16523d2c41086450185009e02b802704220172036c6c90fa214540e54057807a002403e801d05ee0074013807900d201b402b808b298a027419d88210a12033c4e689cb18c231f462e8cfd05da45dc14b8080813b011c987408b803a009c03c941e80db007401e807d018e015e0048345003b00f4104802680370ec418d961d22c609e405495492062006c0c0801c807b019c01e80270422022c06f805700d9022e02b8009004201b406d8057004e0844033803d00120d4c13d405780ce00f402b406d80d201b4013821100ce00f402386810012) (ReplayFast.packedGroup 5 0x27a44f0826b1bb637cc74a8923185e348409f81dd0f0d001e00386c301d1001e0028021003200041208069015e021435b8779005e002400381490a2200440668015025617a41bc811d03fa279c4f484011bb63a2c6808df3053630bc6d08a3d188a077c05f8042802b001401080010032090400480070022044c06680690292144405780850d6e1de42cb81c502b6037404c809b0bba04640918117023a08041af81a700f6279c4f489ed05ce0b9413581a907aa37cc74a8d2100850046002802100020064013824100d2002400381490a2202bc04286b70ef200bc184811b003608440d38171025600e44f0840106e22484079400787c2058400388c1002900260028021000200641208069015e021435b8779005e0c240fd85e31cc2279c4f489eb1a0237cc74a898f14ce00b40a482d50012348400896cf0156046c141402d800a00040bf89e30481007600c80211cc23c540594019800a00040d94017a1563a2c4f3811c800b001400b80c0800b006407380048033000400e801880570084000812b03f617cc0b3814905aa01d445a81be80070004133841302ce00ac0af800280570084209835f020e48ec31780330251007600080ad019a105400bced7000b005c002400980020b540fd8dcb0199001e2c280a0800b04340108027000200b404280070292059c00e8645025617a400c80af0a0600dc19c86b70eae00148d291f1034a0d7c1ba837713ea27cc3bb87830cfa34041348933268a23b40f28139014e0d5c0a3819303da05741e140058002008404280070292059c00e8645005a04ac2f48511006e0ce405786b70f5a1ee43dd803b019a0c2c025823d0dce1bec78f88ed12a21c0400280d513e611d401583dd0f0a002201dc001000e05240b3801d0c8a00b43ab8019006e05740468d37008204bc2d281bb04ce020c1cd83e91e5a3d640db8d27038e03444fd81c1058603c44598ca0805b0004003801d006e02bc00080850002059c3f08125005a084430a80dd013e0302016c0010042009c0a486450a2207ec05e85e303b2035c01683a10f764a5c2c389f906ea151c7cf402d804214440ec85e30c8a02f40169351131227ccb67834323a900b601080270f0a25b42b58093130d007601b801d000201fc00c401d800200dc003804f019a104c19481bb024603e412d841301f2041c00e4009804e00841d185e90a1600b438b89e713c2042c7458929018a14fc1da8194800f001c01d8037007a0494004403d8182162c0d88713002900262c1851b0c2a056c2a98f2d00c6129c6f2819c800f0004010803b019a059c0fd80090bc618d400390590375001e00080090032)) (q (ReplayFast.packedGroup 4 0x49dc0a1814505620cfa006c0ef000d002e0038001055e3ac2001c007000203bc0b38267001603040038001001203bc0148003025610a401181bb0e8a059c020800d13c227ac62e898f036e00ac31785a500e6114422d8031049e585c9d8400d804200040038029085200246e1811d03f617740584003800e004c03d815f00060544101400b803200840008007000a03bc01181bb0e8a021400486c9034e0adcb0c836724fe49dc4f087ad05aa248c194813f019a0954020812f0eea023c5e7876f022a10c4068817b0269002600c8021000e00043bb877902b20212003c02100020024361800b02561d4409b818b0eee0fec00380690bd2005a003c0190042000400486c3001604ac00380af02ce099c3d7905b24fe17a40d380351039002e004800703120302004c005004e00040108019000e06ec0578085048200bc3bc86b700d2002409585e906f207f408e82e305c2100420189e713d227840068df31d2a0a6c49489511a42010c23a80210bd2142c0d0933a801300240038109000a0084000824100d205242888007037607ec16a81270bc6374c0664009800200141208009000e146c007800b148a19e463a861503364ac400f4009800a00040108019004e090403480850ef200bc00381bb015e069c15b961906ce0e5c68b808713ce) (q (ReplayFast.packedGroup 2 0x4ac95289e118ba003400581bb1c2a45540fd81010291003e0008167000600340038001004235fc0a48645001606ec0148085001202b4066801d03f603742ee80968017001c010800100123ac4117802500160e54095835101f60522006c001034e000c0428167001200340dd82b700420064013927f1a2e) (ReplayFast.packedGroup 1 0x380050002000c3e886c919b606ec3a28f0f03c20b2c041836102fe0ca40d780cd00821694b0d4003800e01f40108001000e059c0018009001e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467448 : (runProg 6 (evenMask 217) (s2467448,get4 s2467448 0) p2467448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h64 h84 h89 h100 h117 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467448 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2906,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z866 u20 20),Z3900,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1701,Z2353⟩,⟨⟨(R u71 Z311 71),Z3295,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z3980,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u117 Z1884 117),Z2435⟩,⟨⟨Z504,Z3501,Z504,Z504⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z4080,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,Z2051,Z2600⟩,⟨⟨(R u70 Z667 70),Z3752,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1514,(R Z2222 u123 123),Z2768⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,Z3922,Z916,Z916⟩,Z1760,Z2374⟩,⟨⟨(R u1 Z377 1),Z3321,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1124 7),Z4002,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1924 6),Z2473⟩,⟨⟨Z554,Z3581,Z554,Z554⟩,⟨(R (R Z1374 u89 89) u123 123),Z4121,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u121 Z2100 121),Z2643⟩,⟨⟨(R u7 Z701 7),Z3787,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1543 32),Z2265,Z2792⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z3179 u58 58) u64 64),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z983 84),Z3940,(R u84 Z983 84),(R u84 Z983 84)⟩,(R u100 Z1827 100),Z2392⟩,⟨⟨Z428,Z3380,Z428,Z428⟩,⟨Z1158,Z4023,Z1158,Z1158⟩,(R u7 Z1967 7),(R u121 Z2516 121)⟩,⟨⟨Z592,Z3642,Z592,Z592⟩,⟨Z1449,Z4139,Z1449,Z1449⟩,(R (R Z2143 u44 44) u58 58),(R u100 Z2681 100)⟩,⟨⟨Z739,Z3837,Z739,Z739⟩,(R Z1584 u96 96),Z2304,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3233 u59 59) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z3962,Z1035,Z1035⟩,(R u100 Z1843 100),Z2415⟩,⟨⟨Z466,Z3425,Z466,Z466⟩,⟨(R u57 Z1231 57),Z4059,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z2003 71),(R Z2565 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3710,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u32 Z1482 32),Z4162,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2181,(R u117 Z2733 117)⟩,⟨⟨(R u1 Z802 1),Z3873,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1655 1),Z2331,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2910,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z875 84),Z3904,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u100 Z1720 100),Z2359⟩,⟨⟨Z315,Z3302,Z315,Z315⟩,⟨(R u70 Z1093 70),Z3986,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u117 Z1892 117),Z2450⟩,⟨⟨Z512,Z3521,Z512,Z512⟩,⟨Z1322,Z4084,Z1322,Z1322⟩,(R u57 Z2067 57),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3759,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1526,Z2253,(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z928 84),Z3926,(R u84 Z928 84),(R u84 Z928 84)⟩,(R u100 Z1773 100),Z2379⟩,⟨⟨(R u1 Z386 1),Z3328,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1130 7),Z4008,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1940 70),Z2482⟩,⟨⟨Z564,Z3596,Z564,Z564⟩,⟨(R u32 (R u28 Z1381 28) 32),Z4125,(R u32 (R u28 Z1381 28) 32),(R u32 (R u28 Z1381 28) 32)⟩,(R u121 Z2107 121),Z2647⟩,⟨⟨Z709,Z3817,Z709,Z709⟩,Z1550,(R u100 Z2269 100),Z2797⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3184 u58 58) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R (R u84 Z998 84) u92 92),Z3944,(R (R u84 Z998 84) u92 92),(R (R u84 Z998 84) u92 92)⟩,(R u100 Z1831 100),Z2396⟩,⟨⟨Z440,Z3386,Z440,Z440⟩,⟨(R u32 Z1178 32),Z4028,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u7 Z1974 7),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R Z602 u5 5),Z3661,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1453,Z4144,Z1453,Z1453⟩,Z2152,(R u100 Z2685 100)⟩,⟨⟨(R u32 Z758 32),Z3854,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1590 32),Z2311,Z2838⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3237 u59 59),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u117 Z1043 117),Z3966,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u100 Z1848 100),Z2420⟩,⟨⟨Z472,Z3443,Z472,Z472⟩,⟨Z1237,Z4063,Z1237,Z1237⟩,Z2014,Z2571⟩,⟨⟨Z633,Z3718,Z633,Z633⟩,⟨Z1487,Z4166,Z1487,Z1487⟩,(R (R Z2195 u44 44) u59 59),(R u117 Z2742 117)⟩,⟨⟨(R u1 Z811 1),Z3877,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u65 Z1670 65),Z2335,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2925 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z882 84),Z3910,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1725,Z2363⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3313 u96 96),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z3994,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1909 6),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z521,Z3546,Z521,Z521⟩,⟨Z1334,Z4089,Z1334,Z1334⟩,(R u57 Z2076 57),(R Z2620 u59 59)⟩,⟨⟨Z682,Z3763,Z682,Z682⟩,(R Z1531 u96 96),(R u100 Z2257 100),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3111 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z3932,Z935,Z935⟩,(R u100 Z1778 100),Z2383⟩,⟨⟨(R u65 Z403 65),Z3337,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1144 71),Z4012,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1947 70),Z2486⟩,⟨⟨(R Z576 u92 92),Z3619,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨(R u32 (R u28 Z1388 28) 32),Z4130,(R u32 (R u28 Z1388 28) 32),(R u32 (R u28 Z1388 28) 32)⟩,Z2122,Z2658⟩,⟨⟨(R u71 Z721 71),Z3825,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1573,Z2289,Z2812⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3204,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R u84 Z1002 84) u92 92),Z3950,(R (R u84 Z1002 84) u92 92),(R (R u84 Z1002 84) u92 92)⟩,(R u100 Z1835 100),Z2404⟩,⟨⟨Z450,Z3410,Z450,Z450⟩,⟨(R u84 Z1196 84),Z4048,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R u71 Z1988 71),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z610,Z3670,Z610,Z610⟩,⟨Z1462,Z4149,Z1462,Z1462⟩,Z2161,(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨(R Z786 u96 96),Z3861,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 (R u28 Z1599 28) 32),Z2320,(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3257,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,Z3972,Z1057,Z1057⟩,Z1852,Z2425⟩,⟨⟨Z484,Z3467,Z484,Z484⟩,⟨(R u28 Z1272 28),Z4069,(R u28 Z1272 28),(R u28 Z1272 28)⟩,(R Z2034 u36 36),Z2586⟩,⟨⟨(R u6 Z642 6),Z3724,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1493 32),Z2201,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3881,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1679 65),Z2340,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z3918,Z896,Z896⟩,(R u100 Z1733 100),Z2368⟩,⟨⟨Z368,Z3317,Z368,Z368⟩,⟨Z1110,Z3998,Z1110,Z1110⟩,(R u6 Z1918 6),Z2467⟩,⟨⟨Z526,Z3564,Z526,Z526⟩,⟨(R (R (R Z1370 u89 89) u92 92) u123 123),Z4116,(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R (R Z1370 u89 89) u92 92) u123 123)⟩,(R u57 Z2083 57),Z2630⟩,⟨⟨(R u7 Z694 7),Z3780,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1536 32),Z2261,(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3124 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z3936,Z950,Z950⟩,Z1786,Z2387⟩,⟨⟨(R Z417 u89 89),Z3373,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R u71 Z1152 71),Z4017,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1952,(R u57 Z2496 57)⟩,⟨⟨Z580,Z3632,Z580,Z580⟩,⟨Z1428,Z4134,Z1428,Z1428⟩,(R (R Z2138 u44 44) u58 58),(R u84 Z2677 84)⟩,⟨⟨(R u71 Z729 71),Z3829,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1579,Z2300,Z2823⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3209 u122 122) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3958,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1839 100),Z2411⟩,⟨⟨Z457,Z3417,Z457,Z457⟩,⟨(R u57 Z1223 57),Z4054,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1997 71),Z2553⟩,⟨⟨Z618,Z3692,Z618,Z618⟩,⟨(R Z1478 u125 125),Z4154,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2167 u122 122),(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨Z792,Z3866,Z792,Z792⟩,(R u1 Z1647 1),(R Z2327 u125 125),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3263 u123 123) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z3976,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1879,Z2431⟩,⟨⟨Z495,Z3488,Z495,Z495⟩,⟨(R u28 Z1283 28),Z4074,(R u28 Z1283 28),(R u28 Z1283 28)⟩,(R u100 Z2043 100),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3739,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1499,Z2218,Z2764⟩,⟨⟨Z845,Z3885,Z845,Z845⟩,Z1687,Z2345,Z2894⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2907,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z868 u20 20),Z3901,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1710,Z2356⟩,⟨⟨(R u71 Z312 71),Z3296,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z3983,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u117 Z1886 117),Z2437⟩,⟨⟨Z506,Z3505,Z506,Z506⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z4081,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,(R u100 Z2054 100),Z2604⟩,⟨⟨(R u70 Z668 70),Z3756,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1516,Z2250,Z2770⟩⟩,⟨⟨⟨Z35,Z3095,Z35,Z35⟩,⟨(R Z919 u20 20),Z3923,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1763,Z2376⟩,⟨⟨(R u1 Z379 1),Z3323,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1126 7),Z4003,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1925 6),Z2475⟩,⟨⟨Z555,Z3589,Z555,Z555⟩,⟨(R u32 (R u28 Z1376 28) 32),Z4122,(R u32 (R u28 Z1376 28) 32),(R u32 (R u28 Z1376 28) 32)⟩,(R u121 Z2102 121),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3789,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1544 32),(R u100 Z2266 100),Z2793⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3180 u58 58) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z987 84),Z3941,(R u84 Z987 84),(R u84 Z987 84)⟩,(R u100 Z1828 100),Z2393⟩,⟨⟨Z431,Z3382,Z431,Z431⟩,⟨Z1163,Z4024,Z1163,Z1163⟩,(R u7 Z1968 7),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z596,Z3644,Z596,Z596⟩,⟨Z1450,Z4140,Z1450,Z1450⟩,Z2145,(R u84 Z2682 84)⟩,⟨⟨(R u32 Z745 32),Z3839,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1585 u96 96),Z2306,(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3234 u59 59) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u117 Z1037 117),Z3963,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u100 Z1844 100),Z2416⟩,⟨⟨Z468,Z3427,Z468,Z468⟩,⟨(R u57 Z1232 57),Z4060,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z2004 71),(R Z2566 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3712,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u32 Z1483 32),Z4163,(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R (R Z2191 u44 44) u59 59),(R u117 Z2736 117)⟩,⟨⟨(R u1 Z804 1),Z3874,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1656 1),Z2332,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2911,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z3907,Z876,Z876⟩,(R u100 Z1721 100),Z2360⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3304,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z3987,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u117 Z1895 117),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z513,Z3524,Z513,Z513⟩,⟨(R u28 Z1324 28),Z4086,(R u28 Z1324 28),(R u28 Z1324 28)⟩,(R u57 Z2070 57),Z2617⟩,⟨⟨(R u70 Z676 70),Z3760,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1528 u96 96),(R u100 Z2254 100),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z929 84),Z3927,(R u84 Z929 84),(R u84 Z929 84)⟩,(R u100 Z1774 100),Z2380⟩,⟨⟨Z391,Z3331,Z391,Z391⟩,⟨Z1132,Z4009,Z1132,Z1132⟩,(R u70 Z1941 70),Z2483⟩,⟨⟨Z568,Z3613,Z568,Z568⟩,⟨(R u32 (R u28 Z1382 28) 32),Z4126,(R u32 (R u28 Z1382 28) 32),(R u32 (R u28 Z1382 28) 32)⟩,(R u121 Z2109 121),Z2648⟩,⟨⟨(R u71 Z714 71),Z3818,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1553,Z2272,Z2805⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3198,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R u84 Z999 84) u92 92),Z3947,(R (R u84 Z999 84) u92 92),(R (R u84 Z999 84) u92 92)⟩,(R u100 Z1832 100),Z2398⟩,⟨⟨Z442,Z3388,Z442,Z442⟩,⟨(R Z1186 u20 20),Z4029,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u7 Z1976 7),(R u121 Z2528 121)⟩,⟨⟨(R Z604 u5 5),Z3663,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1454,Z4145,Z1454,Z1454⟩,Z2154,(R u84 Z2686 84)⟩,⟨⟨Z769,Z3858,Z769,Z769⟩,(R u32 (R u28 Z1592 28) 32),Z2313,Z2839⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3245,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u117 Z1045 117),Z3967,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u100 Z1849 100),Z2421⟩,⟨⟨Z474,Z3445,Z474,Z474⟩,⟨Z1269,Z4066,Z1269,Z1269⟩,Z2019,Z2573⟩,⟨⟨(R u6 Z635 6),Z3719,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1488,Z4167,Z1488,Z1488⟩,(R Z2196 u59 59),(R u117 Z2745 117)⟩,⟨⟨Z814,Z3878,Z814,Z814⟩,(R u65 Z1673 65),Z2336,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2926 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z884 84),Z3911,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1727,Z2365⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3314 u96 96),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z3995,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1912 6),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z522,Z3550,Z522,Z522⟩,⟨Z1336,Z4113,Z1336,Z1336⟩,(R u57 Z2078 57),Z2623⟩,⟨⟨Z686,Z3775,Z686,Z686⟩,(R Z1533 u96 96),(R u100 Z2258 100),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3112 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,Z3933,Z937,Z937⟩,(R u100 Z1780 100),Z2384⟩,⟨⟨(R u65 Z405 65),Z3339,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4013,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1949 70),Z2487⟩,⟨⟨(R Z577 u92 92),Z3620,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨(R u28 Z1391 28),Z4131,(R u28 Z1391 28),(R u28 Z1391 28)⟩,Z2124,Z2674⟩,⟨⟨(R u71 Z723 71),Z3826,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1575,Z2297,Z2813⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3205 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R u84 Z1003 84) u92 92),Z3951,(R (R u84 Z1003 84) u92 92),(R (R u84 Z1003 84) u92 92)⟩,(R u100 Z1836 100),Z2406⟩,⟨⟨Z451,Z3412,Z451,Z451⟩,⟨(R u84 Z1202 84),Z4049,(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R u71 Z1991 71),Z2541⟩,⟨⟨Z612,Z3689,Z612,Z612⟩,⟨Z1468,Z4150,Z1468,Z1468⟩,(R Z2164 u122 122),(R u100 Z2690 100)⟩,⟨⟨(R Z789 u96 96),Z3862,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R u32 Z1611 32) u64 64),(R Z2323 u125 125),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),Z3973,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1857,Z2427⟩,⟨⟨Z487,Z3477,Z487,Z487⟩,⟨Z1274,Z4070,Z1274,Z1274⟩,(R u100 Z2038 100),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3733,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1494 32),Z2203,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u65 Z834 65),Z3882,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1681 65),Z2341,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2942 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3919,Z898,Z898⟩,Z1736,Z2369⟩,⟨⟨(R u1 Z370 1),Z3318,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z3999,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1920 6),Z2469⟩,⟨⟨Z527,Z3566,Z527,Z527⟩,⟨(R (R (R Z1371 u89 89) u92 92) u123 123),Z4117,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R (R Z1371 u89 89) u92 92) u123 123)⟩,(R u121 Z2093 121),Z2639⟩,⟨⟨(R u7 Z695 7),Z3782,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1537 32),Z2262,(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3129 u53 53),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z978 84),Z3937,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1789,Z2388⟩,⟨⟨Z421,Z3375,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4018,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1958,(R u57 Z2497 57)⟩,⟨⟨Z584,Z3633,Z584,Z584⟩,⟨Z1434,Z4136,Z1434,Z1434⟩,(R (R Z2140 u44 44) u58 58),Z2678⟩,⟨⟨(R u71 Z730 71),Z3830,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1581 u96 96),Z2301,Z2824⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3210 u122 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3959,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u100 Z1840 100),Z2412⟩,⟨⟨Z459,Z3420,Z459,Z459⟩,⟨(R u57 Z1225 57),Z4055,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1999 71),Z2560⟩,⟨⟨Z619,Z3696,Z619,Z619⟩,⟨(R (R Z1479 u89 89) u125 125),Z4155,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2168 u122 122),(R u117 Z2729 117)⟩,⟨⟨(R u1 Z795 1),Z3867,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1649 1),(R Z2328 u125 125),Z2849⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3291,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z3977,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1880,Z2432⟩,⟨⟨Z496,Z3489,Z496,Z496⟩,⟨(R Z1294 u58 58),Z4075,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2045,(R Z2593 u122 122)⟩,⟨⟨Z656,Z3746,Z656,Z656⟩,Z1500,(R Z2219 u123 123),Z2765⟩,⟨⟨Z852,Z3886,Z852,Z852⟩,Z1693,Z2346,Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2908,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z872 84),Z3902,(R u84 Z872 84),(R u84 Z872 84)⟩,(R Z1715 u36 36),Z2357⟩,⟨⟨(R u71 Z313 71),Z3298,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z3984,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1889,Z2439⟩,⟨⟨Z507,Z3517,Z507,Z507⟩,⟨(R (R Z1320 u89 89) u122 122),Z4082,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2061,Z2606⟩,⟨⟨(R u70 Z670 70),Z3757,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1517,(R u100 Z2251 100),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3099 u122 122) u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z925 84),Z3924,(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1768 u36 36),Z2377⟩,⟨⟨(R u1 Z382 1),Z3325,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1127 7),Z4004,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1935 70),Z2477⟩,⟨⟨Z557,Z3591,Z557,Z557⟩,⟨(R u28 Z1378 28),Z4123,(R u28 Z1378 28),(R u28 Z1378 28)⟩,(R u121 Z2104 121),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z704 7),Z3791,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1547,(R u100 Z2267 100),Z2794⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3181 u58 58) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z989 84),Z3942,(R u84 Z989 84),(R u84 Z989 84)⟩,(R u100 Z1829 100),Z2394⟩,⟨⟨Z434,Z3384,Z434,Z434⟩,⟨(R u32 Z1165 32),Z4025,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R u7 Z1971 7),(R u121 Z2522 121)⟩,⟨⟨Z599,Z3645,Z599,Z599⟩,⟨Z1451,Z4141,Z1451,Z1451⟩,Z2148,(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨(R u32 Z749 32),Z3840,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 (R u28 Z1588 28) 32),Z2307,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3235 u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u117 Z1039 117),Z3964,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u100 Z1846 100),Z2418⟩,⟨⟨Z469,Z3430,Z469,Z469⟩,⟨(R u57 Z1234 57),Z4061,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2005,(R Z2567 u58 58)⟩,⟨⟨(R Z630 u69 69),Z3713,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u32 Z1484 32),Z4164,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R (R Z2193 u44 44) u59 59),(R u117 Z2738 117)⟩,⟨⟨(R u1 Z806 1),Z3875,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1659 1),Z2333,Z2863⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2923 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z3908,Z878,Z878⟩,(R u100 Z1722 100),Z2361⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3307,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z3988,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1900 u69 69),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z516,Z3538,Z516,Z516⟩,⟨(R u28 Z1325 28),Z4087,(R u28 Z1325 28),(R u28 Z1325 28)⟩,(R u57 Z2072 57),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3761,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1529 u96 96),Z2255,(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3104 u92 92) u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z931 84),Z3928,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u100 Z1775 100),Z2381⟩,⟨⟨(R u65 Z396 65),Z3333,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z4010,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1944 70),Z2484⟩,⟨⟨(R Z574 u92 92),Z3614,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R u28 Z1385 28),Z4128,(R u28 Z1385 28),(R u28 Z1385 28)⟩,Z2112,Z2649⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1571,Z2276,Z2806⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3199,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z1000 84),Z3948,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u100 Z1833 100),Z2399⟩,⟨⟨Z443,Z3390,Z443,Z443⟩,⟨(R u84 Z1190 84),Z4030,(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R u7 Z1977 7),(R u121 Z2529 121)⟩,⟨⟨Z607,Z3665,Z607,Z607⟩,⟨Z1456,Z4146,Z1456,Z1456⟩,Z2156,(R u100 Z2687 100)⟩,⟨⟨Z772,Z3859,Z772,Z772⟩,(R u32 (R u28 Z1593 28) 32),Z2315,Z2840⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3246,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u117 Z1048 117),Z3968,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u100 Z1850 100),Z2422⟩,⟨⟨Z478,Z3446,Z478,Z478⟩,⟨(R u28 Z1270 28),Z4067,(R u28 Z1270 28),(R u28 Z1270 28)⟩,Z2025,Z2579⟩,⟨⟨(R u6 Z638 6),Z3721,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1490,Z2198,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3879,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1675 65),Z2337,(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2927 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z886 84),Z3912,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u100 Z1730 100),Z2366⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3315 u96 96),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z3996,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1914 6),Z2462⟩,⟨⟨Z524,Z3559,Z524,Z524⟩,⟨(R Z1348 u59 59),Z4114,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2080 57),Z2624⟩,⟨⟨(R u7 Z688 7),Z3776,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1534,Z2259,(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3117 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z939,Z3934,Z939,Z939⟩,Z1783,Z2385⟩,⟨⟨(R u65 Z409 65),Z3341,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1148 71),Z4014,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1950 70),Z2488⟩,⟨⟨(R Z578 u92 92),Z3623,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R u32 (R u28 Z1394 28) 32),Z4132,(R u32 (R u28 Z1394 28) 32),(R u32 (R u28 Z1394 28) 32)⟩,Z2126,Z2675⟩,⟨⟨(R u71 Z726 71),Z3827,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1576,Z2298,Z2814⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3206 u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z3952,Z1004,Z1004⟩,(R u100 Z1837 100),Z2409⟩,⟨⟨Z453,Z3413,Z453,Z453⟩,⟨(R Z1213 u96 96),Z4052,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u71 Z1993 71),Z2547⟩,⟨⟨Z613,Z3690,Z613,Z613⟩,⟨(R (R Z1476 u89 89) u125 125),Z4151,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2165,(R u84 Z2691 84)⟩,⟨⟨(R Z790 u96 96),Z3863,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1640,(R Z2325 u125 125),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3259 u123 123) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z3974,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1875 u5 5) u53 53),Z2429⟩,⟨⟨Z490,Z3479,Z490,Z490⟩,⟨Z1275,Z4071,Z1275,Z1275⟩,Z2040,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3735,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1496 32),Z2214,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u65 Z837 65),Z3883,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1682 65),Z2342,(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z3920,Z911,Z911⟩,Z1744,Z2371⟩,⟨⟨(R u1 Z373 1),Z3319,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4000,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1921 6),Z2470⟩,⟨⟨Z528,Z3575,Z528,Z528⟩,⟨(R (R (R Z1372 u89 89) u92 92) u123 123),Z4119,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R (R Z1372 u89 89) u92 92) u123 123)⟩,(R u121 Z2096 121),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3784,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1538 32),(R u100 Z2263 100),Z2790⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3158,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z980 84),Z3938,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1798,Z2389⟩,⟨⟨Z424,Z3376,Z424,Z424⟩,⟨(R u71 Z1155 71),Z4021,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1962 7),(R u57 Z2502 57)⟩,⟨⟨Z586,Z3635,Z586,Z586⟩,⟨Z1440,Z4137,Z1440,Z1440⟩,(R (R Z2141 u44 44) u58 58),(R u100 Z2679 100)⟩,⟨⟨(R u71 Z732 71),Z3833,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1582 u96 96),Z2302,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3211,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z3960,Z1032,Z1032⟩,(R u100 Z1841 100),Z2413⟩,⟨⟨Z460,Z3422,Z460,Z460⟩,⟨(R u57 Z1226 57),Z4056,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z2000 71),(R Z2562 u58 58)⟩,⟨⟨Z622,Z3707,Z622,Z622⟩,⟨(R (R Z1480 u89 89) u125 125),Z4156,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2169 u122 122),(R u117 Z2730 117)⟩,⟨⟨(R u1 Z798 1),Z3868,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1650 1),Z2329,Z2850⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3292,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z3978,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u117 Z1881 117),Z2433⟩,⟨⟨Z501,Z3491,Z501,Z501⟩,⟨Z1312,Z4076,Z1312,Z1312⟩,(R u100 Z2048 100),Z2594⟩,⟨⟨(R u70 Z661 70),Z3749,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1512,(R Z2220 u123 123),Z2766⟩,⟨⟨Z854,Z3895,Z854,Z854⟩,Z1698,Z2348,Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2909,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z873 84),Z3903,(R u84 Z873 84),(R u84 Z873 84)⟩,(R Z1716 u36 36),Z2358⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3301,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z3985,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u117 Z1890 117),Z2444⟩,⟨⟨Z510,Z3519,Z510,Z510⟩,⟨(R (R Z1321 u92 92) u122 122),Z4083,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,Z2064,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3758,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1525,Z2252,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z926 84),Z3925,(R u84 Z926 84),(R u84 Z926 84)⟩,(R Z1769 u36 36),Z2378⟩,⟨⟨(R u1 Z385 1),Z3327,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1129 7),Z4007,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1938 70),Z2480⟩,⟨⟨Z562,Z3593,Z562,Z562⟩,⟨(R u28 Z1379 28),Z4124,(R u28 Z1379 28),(R u28 Z1379 28)⟩,(R u121 Z2106 121),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3816,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1549,Z2268,Z2796⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3183 u58 58),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z996 84),Z3943,(R u84 Z996 84),(R u84 Z996 84)⟩,(R u100 Z1830 100),Z2395⟩,⟨⟨Z437,Z3385,Z437,Z437⟩,⟨(R u32 Z1172 32),Z4026,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u7 Z1973 7),(R u121 Z2523 121)⟩,⟨⟨(R Z601 u5 5),Z3651,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1452,Z4143,Z1452,Z1452⟩,Z2150,Z2684⟩,⟨⟨(R u32 Z755 32),Z3841,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1589 32),Z2309,Z2837⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3236 u59 59) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z3965,Z1041,Z1041⟩,(R u100 Z1847 100),Z2419⟩,⟨⟨Z471,Z3441,Z471,Z471⟩,⟨(R u57 Z1235 57),Z4062,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2011,Z2570⟩,⟨⟨(R Z632 u69 69),Z3716,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u32 Z1485 32),Z4165,(R u32 Z1485 32),(R u32 Z1485 32)⟩,(R (R Z2194 u44 44) u59 59),(R u117 Z2739 117)⟩,⟨⟨(R u1 Z809 1),Z3876,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1661,Z2334,Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2924 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,Z3909,Z880,Z880⟩,Z1724,Z2362⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3312 u96 96),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z3993,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1905,(R Z2459 u64 64)⟩,⟨⟨Z519,Z3540,Z519,Z519⟩,⟨Z1333,Z4088,Z1333,Z1333⟩,(R u57 Z2074 57),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3762,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1530 u96 96),Z2256,(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3106 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z933 84),Z3931,(R u84 Z933 84),(R u84 Z933 84)⟩,(R u100 Z1777 100),Z2382⟩,⟨⟨(R u65 Z399 65),Z3335,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z4011,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1946 70),Z2485⟩,⟨⟨Z575,Z3616,Z575,Z575⟩,⟨(R u32 (R u28 Z1387 28) 32),Z4129,(R u32 (R u28 Z1387 28) 32),(R u32 (R u28 Z1387 28) 32)⟩,Z2117,Z2652⟩,⟨⟨(R u71 Z720 71),Z3824,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1572,Z2283,Z2811⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3200,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R u84 Z1001 84) u92 92),Z3949,(R (R u84 Z1001 84) u92 92),(R (R u84 Z1001 84) u92 92)⟩,(R u100 Z1834 100),Z2401⟩,⟨⟨Z448,Z3403,Z448,Z448⟩,⟨Z1193,Z4031,Z1193,Z1193⟩,(R u7 Z1978 7),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z609,Z3666,Z609,Z609⟩,⟨Z1457,Z4147,Z1457,Z1457⟩,Z2158,(R u84 Z2688 84)⟩,⟨⟨Z778,Z3860,Z778,Z778⟩,(R u32 (R u28 Z1598 28) 32),Z2317,Z2841⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3247,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z3971,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1851 100),Z2424⟩,⟨⟨Z481,Z3454,Z481,Z481⟩,⟨(R u28 Z1271 28),Z4068,(R u28 Z1271 28),(R u28 Z1271 28)⟩,(R Z2033 u36 36),Z2583⟩,⟨⟨(R u6 Z641 6),Z3722,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1491,Z2200,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3880,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1676 65),Z2339,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2928 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z3917,Z889,Z889⟩,(R u100 Z1731 100),Z2367⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3316 u96 96),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z3997,Z1105,Z1105⟩,(R u6 Z1915 6),Z2464⟩,⟨⟨Z525,Z3563,Z525,Z525⟩,⟨Z1365,Z4115,Z1365,Z1365⟩,(R u57 Z2081 57),Z2626⟩,⟨⟨(R u7 Z691 7),Z3778,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1535 32),(R u100 Z2260 100),(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3118 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,Z3935,Z942,Z942⟩,Z1784,Z2386⟩,⟨⟨(R u65 Z412 65),Z3372,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1150 71),Z4016,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1951 70),(R u57 Z2490 57)⟩,⟨⟨(R Z579 u92 92),Z3627,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R u28 (R Z1399 u20 20) 28),Z4133,(R u28 (R Z1399 u20 20) 28),(R u28 (R Z1399 u20 20) 28)⟩,Z2135,(R u100 Z2676 100)⟩,⟨⟨(R u71 Z727 71),Z3828,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1578,Z2299,Z2815⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3207 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1006,Z3957,Z1006,Z1006⟩,(R u100 Z1838 100),Z2410⟩,⟨⟨Z454,Z3415,Z454,Z454⟩,⟨(R u57 Z1220 57),Z4053,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z1994 71),Z2548⟩,⟨⟨Z616,Z3691,Z616,Z616⟩,⟨(R (R Z1477 u89 89) u125 125),Z4152,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2166 u122 122),(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨(R Z791 u96 96),Z3864,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u1 Z1644 1),(R Z2326 u125 125),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3260 u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z3975,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1876 u5 5) u53 53),Z2430⟩,⟨⟨Z493,Z3481,Z493,Z493⟩,⟨Z1277,Z4073,Z1277,Z1277⟩,(R u100 Z2042 100),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3737,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1497 32),(R Z2217 u123 123),Z2753⟩,⟨⟨(R Z840 u89 89),Z3884,(R Z840 u89 89),(R Z840 u89 89)⟩,(R u65 Z1684 65),Z2343,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z3921,Z913,Z913⟩,Z1746,Z2372⟩,⟨⟨(R u1 Z376 1),Z3320,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1122 7),Z4001,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1923 6),Z2471⟩,⟨⟨(R u28 Z530 28),Z3579,(R u28 Z530 28),(R u28 Z530 28)⟩,⟨(R (R Z1373 u92 92) u123 123),Z4120,(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,(R u121 Z2098 121),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3786,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1541 32),(R u100 Z2264 100),Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3168,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z981 84),Z3939,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u100 Z1826 100),Z2390⟩,⟨⟨Z425,Z3378,Z425,Z425⟩,⟨(R u71 Z1156 71),Z4022,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1965 7),(R u57 Z2503 57)⟩,⟨⟨Z590,Z3641,Z590,Z590⟩,⟨Z1443,Z4138,Z1443,Z1443⟩,(R Z2142 u58 58),(R u84 Z2680 84)⟩,⟨⟨Z735,Z3835,Z735,Z735⟩,(R Z1583 u96 96),Z2303,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3232 u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u117 Z1034 117),Z3961,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u100 Z1842 100),Z2414⟩,⟨⟨Z463,Z3424,Z463,Z463⟩,⟨(R u57 Z1229 57),Z4057,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z2002 71),(R Z2563 u58 58)⟩,⟨⟨Z625,Z3708,Z625,Z625⟩,⟨Z1481,Z4157,Z1481,Z1481⟩,Z2170,(R u117 Z2732 117)⟩,⟨⟨(R u1 Z800 1),Z3870,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1653 1),Z2330,Z2857⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3293,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),Z3979,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1883,Z2434⟩,⟨⟨Z503,Z3495,Z503,Z503⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z4079,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,(R u100 Z2049 100),Z2597⟩,⟨⟨(R u70 Z664 70),Z3750,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1513,(R Z2221 u123 123),Z2767⟩,⟨⟨Z863,Z3896,Z863,Z863⟩,Z1699,Z2351,Z2900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467448 ok2467448)
