import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2474097 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16912449553) (lf 286725) (lf 286725)) (lf 26940786647049) (lf 16040714439) (lf 17249067257)) (node (node (lf 1302673) (lf 138554169589866) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 8523604059) (lf 3506473)) (node (lf 12282159251) (lf 4094074909) (lf 109412288176133265261609002) (lf 3309923)) (node (lf 12819095703) (lf 117111747289283) (lf 202317522141232) (lf 12214902838))) (node (node (node (lf 1597603) (lf 11274879016) (lf 1597603) (lf 1597603)) (lf 3020251171) (lf 5704933397) (lf 3383707)) (node (lf 1319057) (lf 33538661720085) (lf 193520355377184) (lf 3522869)) (node (lf 6789122479188201341064) (lf 8523341871) (lf 68726792478821) (lf 3375473)) (node (lf 2886000675) (lf 1477224663142154308) (lf 25233924214) (lf 17046741118))) (node (node (node (lf 1237127) (lf 139650057355316) (lf 1237127) (lf 1237127)) (lf 4094009381) (lf 16711885013) (lf 3391763)) (node (lf 1220629) (lf 11437512784544503480342) (lf 1603340847750348836) (lf 3342661)) (node (lf 1286173) (lf 17248542897) (lf 139104127639757) (lf 3506553)) (node (lf 55528894308389) (lf 129207314784459) (lf 8255266907) (lf 14630469639))) (node (node (node (lf 1286277) (lf 119860995244116) (lf 1286277) (lf 1286277)) (lf 4228259887) (lf 745557) (lf 3277083)) (node (lf 117108525703317) (lf 136901614280873) (lf 130857454583974) (lf 3539279)) (node (lf 2214846491) (lf 6644359235) (lf 69826438324303) (lf 3506559)) (node (lf 30239321546787) (lf 13758980293) (lf 69826975227967) (lf 12080021521)))) (node (node (node (node (lf 286739) (lf 92369177608216) (lf 286739) (lf 286739)) (lf 1333091880732491784) (lf 5436448841) (lf 3187075)) (node (node (lf 1433735) (lf 139654889193596) (lf 1433735) (lf 1433735)) (lf 11215841098488869093392) (lf 69825364451407) (lf 3244331)) (node (lf 18143619768341) (lf 68723570810909) (lf 109412288176132714901618730) (lf 3424613)) (node (lf 1318945) (lf 954875284410613892) (lf 974931) (lf 14228168788))) (node (node (node (lf 172037) (lf 128654135607336) (lf 172037) (lf 172037)) (lf 10994736874783114616866) (lf 119311307415701) (lf 3195149)) (node (lf 1812111379) (lf 1387141674136010772) (lf 7181459523) (lf 3473719)) (node (lf 7969822190145161576584) (lf 11732696719070564040734) (lf 68726792478765) (lf 3482023)) (node (lf 11208532131) (lf 1477224663142154248) (lf 136904835801273) (lf 10200743943))) (node (node (node (lf 79790579942186610048679940) (lf 125356540198966) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686315) (lf 136354006204568) (lf 3162391)) (node (lf 29139004497941) (lf 105015642742935) (lf 130307497435301) (lf 3342663)) (node (lf 270365) (lf 855787295642878112) (lf 1135037413930598604) (lf 3375485)) (node (lf 99517145063587) (lf 129207314768067) (lf 8389500989) (lf 15704342535))) (node (node (node (lf 1679517) (lf 138552693194836) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 8389353549) (lf 3457315)) (node (lf 7822122132367603810436) (lf 16711622809) (lf 16712016041) (lf 3391829)) (node (lf 2080595991) (lf 111063963566275) (lf 16040943823) (lf 1106053)) (node (lf 10846928735012479320070) (lf 6376005711) (lf 14093884496544902398014) (lf 589841)))) (node (node (node (node (lf 1204357) (lf 119856968712216) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 6107603027) (lf 3260675)) (node (lf 1695919) (lf 797232803100295312) (lf 140202699612367) (lf 3178801)) (node (lf 1261025489527685140) (lf 16980091053) (lf 130857723322538) (lf 3391851)) (node (lf 10805829789) (lf 1026937276964839556) (lf 1666398940256026706) (lf 15301910628))) (node (node (node (lf 1220741) (lf 100067638165556) (lf 1220741) (lf 1220741)) (lf 1417261) (lf 14295793812) (lf 3326221)) (node (lf 5570256915) (lf 12148056213) (lf 59930162520133) (lf 3506491)) (node (lf 6107127827) (lf 17114325167) (lf 8389501005) (lf 3391859)) (node (lf 1368227) (lf 58829979623499) (lf 136904768684216) (lf 12080021511))) (node (node (node (lf 237585) (lf 139650191573046) (lf 237585) (lf 237585)) (lf 11879686309) (lf 6107586635) (lf 3408153)) (node (lf 83418980732527781374738436) (lf 12416639129) (lf 129757741613220) (lf 3457353)) (node (lf 10805813403) (lf 1153025970560958624) (lf 9298226494919463764140) (lf 3473789)) (node (lf 99517413531813) (lf 1679437) (lf 140754468831420) (lf 16912449543))) (node (node (node (lf 385041) (lf 136354072559706) (lf 385041) (lf 385041)) (lf 12819243183) (lf 696349) (lf 3162407)) (node (lf 30238247673875) (lf 8254906429) (lf 61030211084387) (lf 3178845)) (node (lf 6375858207) (lf 55531042021443) (lf 17114718415) (lf 1187973)) (node (lf 11745419427) (lf 6375989319) (lf 141304358887615) (lf 14630469649)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 8560118005452542083208) (lf 6107586579) (lf 3449251)) (node (lf 270353) (lf 1499299) (lf 1144036915530023070) (lf 3391797)) (node (lf 88520954929301) (lf 1564735) (lf 7315742821) (lf 3162479)) (node (lf 1335331) (lf 1468216364241534982) (lf 2039929) (lf 16644087928))) (node (node (node (lf 188423) (lf 125356405981236) (lf 188423) (lf 188423)) (lf 7315234859) (lf 14899937478) (lf 3260687)) (node (lf 1220755) (lf 1396149973036613654) (lf 1603340847750594628) (lf 3547567)) (node (lf 120407060603027) (lf 1144019320927797406) (lf 110016824868412175078228012) (lf 3408249)) (node (lf 55528088969251) (lf 12175328513094859710530) (lf 1024123) (lf 589831))) (node (node (node (lf 9887797121271134814212) (lf 15704342600) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 122060489179290) (lf 3522841)) (node (lf 117108257235091) (lf 136901614297241) (lf 16040648871) (lf 3195211)) (node (lf 12684894365) (lf 5033730115) (lf 7449960527) (lf 3383707)) (node (lf 6641602578041397330052) (lf 663629) (lf 2089087) (lf 10200743953))) (node (node (node (lf 647175) (lf 136354743648356) (lf 647175) (lf 647175)) (lf 16040452267) (lf 8389304349) (lf 3375401)) (node (lf 10268893331) (lf 1414197357230506010) (lf 59930564976683) (lf 3440993)) (node (lf 14966595743) (lf 55531042086981) (lf 202317522370640) (lf 11275378728)) (node (lf 1384489) (lf 13893198023) (lf 140754602934462) (lf 15704342545))))) (node (node (node (node (node (lf 155655) (lf 16912621692) (lf 155655) (lf 155655)) (lf 1333091880732508196) (lf 16040845519) (lf 17249050873)) (node (node (lf 1433745) (lf 139653681234026) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 6376087583) (lf 3522857)) (node (lf 12282224791) (lf 8389107765) (lf 109411845445267746617638954) (lf 3342691)) (node (lf 14966579351) (lf 125907840311491) (lf 202317387923504) (lf 589829))) (node (node (node (lf 873787397950718084) (lf 116559507521576) (lf 873787397950718084) (lf 873787397950718084)) (lf 7181017131) (lf 46734814781461) (lf 3211529)) (node (lf 1450129) (lf 169328817643556) (lf 7181475939) (lf 3359031)) (node (lf 7969714099905612644488) (lf 8523341855) (lf 59930565189709) (lf 3408241)) (node (lf 6644097059) (lf 12101424440460528091144) (lf 3080313) (lf 139271))) (node (node (node (lf 1368199) (lf 12214403126) (lf 1368199) (lf 1368199)) (lf 7315234853) (lf 14564368537) (lf 3195157)) (node (lf 29138736029715) (lf 12416639143) (lf 130307766132933) (lf 3162439)) (node (lf 1946378261) (lf 17248542881) (lf 139104127639725) (lf 3539321)) (node (lf 55528894341157) (lf 120410416439491) (lf 1007723) (lf 14630838362))) (node (node (node (lf 1417349) (lf 125358553464916) (lf 1417349) (lf 1417349)) (lf 7449485359) (lf 745549) (lf 3178785)) (node (lf 117110136316053) (lf 136901614280857) (lf 15973531814) (lf 3162451)) (node (lf 2214846487) (lf 13356277955) (lf 69826438324271) (lf 3539327)) (node (lf 30239724216359) (lf 15906480331) (lf 69826438225983) (lf 12080783412)))) (node (node (node (node (lf 548883) (lf 98966247473176) (lf 548883) (lf 548883)) (lf 97318121824421) (lf 5436448841) (lf 3195139)) (node (lf 1695879) (lf 11879702701) (lf 14967070927) (lf 3260715)) (node (lf 13745439023113) (lf 12685058221) (lf 131407546245323) (lf 3457381)) (node (lf 2214846489) (lf 1026932878448541828) (lf 1007715) (lf 14630469637))) (node (node (node (lf 303109) (lf 136350717116456) (lf 303109) (lf 303109)) (lf 129204361732267) (lf 14497259716) (lf 3244301)) (node (lf 5570207763) (lf 1387141674136010772) (lf 7181459491) (lf 3359035)) (node (lf 7969822190145161560200) (lf 12819292335) (lf 8389501029) (lf 3506545)) (node (lf 11476967587) (lf 1477224663142137864) (lf 140754200363224) (lf 10201653272))) (node (node (node (lf 79791760533807327459983364) (lf 128655075131446) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11611234469) (lf 1794139) (lf 3211543)) (node (lf 46731190542357) (lf 855785096552431766) (lf 129757943210180) (lf 3375433)) (node (lf 4093878293) (lf 1153025970829459632) (lf 1135037413930598572) (lf 3391869)) (node (lf 125905424130211) (lf 981897982156300482) (lf 1711436586065690684) (lf 15704580202))) (node (node (node (lf 1679533) (lf 139652204838996) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 8389353501) (lf 3178789)) (node (lf 7822230218758660702340) (lf 136901614182553) (lf 136904835899561) (lf 3424597)) (node (lf 4228112411) (lf 1613893) (lf 16040943791) (lf 139269)) (node (lf 11342766243) (lf 7449747535) (lf 14093884496544365527102) (lf 1187912)))) (node (node (node (node (lf 1335429) (lf 125354526933016) (lf 1335429) (lf 1335429)) (lf 128105521225897) (lf 5704933443) (lf 3293443)) (node (lf 927837191354318982) (lf 1499317) (lf 140202699612319) (lf 3211569)) (node (lf 1261021641035644936) (lf 16980091037) (lf 129758144315562) (lf 3441003)) (node (lf 10805829785) (lf 1630279) (lf 8523817079) (lf 15704342533))) (node (node (node (lf 1351813) (lf 12080185396) (lf 1351813) (lf 1351813)) (lf 3288703019) (lf 14967054535) (lf 3162383)) (node (lf 10109185061857406386195) (lf 103915996881045) (lf 59930162520101) (lf 3522875)) (node (lf 10404368998033204142098) (lf 17114325151) (lf 8389500973) (lf 3424627)) (node (lf 1400995) (lf 58829174300739) (lf 8523849851) (lf 12080701492))) (node (node (node (lf 368657) (lf 14227767368) (lf 368657) (lf 368657)) (lf 15906250925) (lf 6107586587) (lf 3424537)) (node (lf 83418980840616371454885892) (lf 16711622839) (lf 16040927431) (lf 3490121)) (node (lf 10537361557) (lf 1153024871049330848) (lf 1135037413527748780) (lf 3506557)) (node (lf 125905692598437) (lf 5167996997) (lf 17181941948) (lf 16912539772))) (node (node (node (lf 647185) (lf 138553095848026) (lf 647185) (lf 647185)) (lf 16040468655) (lf 1024077) (lf 3211559)) (node (lf 30238650343447) (lf 1414164371881672730) (lf 61030211084331) (lf 3342685)) (node (lf 10805829787) (lf 46734412161093) (lf 17114718383) (lf 10200743941)) (node (lf 12282290339) (lf 7449731143) (lf 141304358756543) (lf 14630920282)))) (node (node (node (node (lf 1597575) (lf 139648178307096) (lf 1597575) (lf 1597575)) (lf 8560118009301034123400) (lf 12470404363979179180050) (lf 3482023)) (node (lf 401425) (lf 1499283) (lf 778321) (lf 3424565)) (node (lf 101715094462613) (lf 4228309039) (lf 8389501035) (lf 3211631)) (node (lf 2617548835) (lf 13893165251) (lf 25233924214) (lf 16912449541))) (node (node (node (lf 319495) (lf 128654940913716) (lf 319495) (lf 319495)) (lf 3288703013) (lf 14899937430) (lf 3293455)) (node (lf 10403111059) (lf 1396180759832092710) (lf 1603340847750594596) (lf 3178821)) (node (lf 120407194820755) (lf 12819341497) (lf 139104127639781) (lf 3424633)) (node (lf 55528894275619) (lf 12175328519691929477186) (lf 8523833451) (lf 1105992))) (node (node (node (lf 1286289) (lf 16643981384) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 14899962010) (lf 3162395)) (node (lf 117108525670547) (lf 12416622761) (lf 15973810374) (lf 3244363)) (node (lf 12684861589) (lf 5570601027) (lf 7449960495) (lf 3408255)) (node (lf 8412526037914533249156) (lf 630853) (lf 69827243663423) (lf 10201735192))) (node (node (node (lf 385055) (lf 138553766936676) (lf 385055) (lf 385055)) (lf 12819226791) (lf 12839492371139302883356) (lf 3408169)) (node (lf 100615985504407) (lf 1414197357364723738) (lf 61030076801067) (lf 3490145)) (node (lf 10671579287) (lf 97926090784102505085681668) (lf 202317522370608) (lf 12080021509)) (node (lf 26940786663461) (lf 14966972619) (lf 140203706269886) (lf 15704662122))))) (node (node (node (node (node (lf 286727) (lf 17046683665) (lf 286727) (lf 286727)) (lf 1333088032240467976) (lf 5436465225) (lf 141304291885304)) (node (node (lf 1695889) (lf 138555109113976) (lf 1695889) (lf 1695889)) (lf 3288719401) (lf 8523604047) (lf 3162411)) (node (lf 6715326495144419672198) (lf 8389107757) (lf 109412288176133265261412394) (lf 3375461)) (node (lf 14966841503) (lf 125908377182403) (lf 1007735) (lf 1089608))) (node (node (node (lf 1089541) (lf 119858042454056) (lf 1089541) (lf 1089541)) (lf 7181033515) (lf 5704818709) (lf 3227913)) (node (lf 1204243) (lf 169328817643540) (lf 6778806339) (lf 3408183)) (node (lf 7969822190145161576596) (lf 69823216672815) (lf 59930565189677) (lf 3441009)) (node (lf 6644129827) (lf 12101424440460528091144) (lf 141303956185305) (lf 1187847))) (node (node (node (lf 1630343) (lf 116560447045686) (lf 1630343) (lf 1630343)) (lf 7315365933) (lf 16711884953) (lf 3227925)) (node (lf 46730922074131) (lf 12819292311) (lf 130307766132901) (lf 3211591)) (node (lf 4093878299) (lf 17248526521) (lf 139104127590605) (lf 3187075)) (node (lf 88253503491431971867082756) (lf 129206509461699) (lf 1007707) (lf 15301640199))) (node (node (node (lf 1679493) (lf 128657088397396) (lf 1679493) (lf 1679493)) (lf 4228243499) (lf 1024091) (lf 3211553)) (node (lf 117110136348821) (lf 12416524441) (lf 16712016101) (lf 3195219)) (node (lf 4228128799) (lf 13624713411) (lf 13503584176538449985582) (lf 1105925)) (node (lf 10846892702916925472774) (lf 15906480325) (lf 14093884496544902529118) (lf 12214255633)))) (node (node (node (node (lf 548899) (lf 100065759117336) (lf 548899) (lf 548899)) (lf 101716168335525) (lf 663629) (lf 3219847)) (node (lf 1433759) (lf 11879702697) (lf 17114587355) (lf 3309867)) (node (lf 18143619768329) (lf 12685058205) (lf 130307900137643) (lf 3506533)) (node (lf 2214830105) (lf 1026937276495052932) (lf 1007699) (lf 14630821978))) (node (node (node (lf 565253) (lf 138549740404776) (lf 565253) (lf 565253)) (lf 129204361715875) (lf 14497259668) (lf 3260685)) (node (lf 1812127763) (lf 12416622741) (lf 13060772240729089523746) (lf 3391803)) (node (lf 1269787) (lf 12819292319) (lf 7315693645) (lf 3539313)) (node (lf 1351843) (lf 1663051) (lf 140754200363192) (lf 11274616839))) (node (node (node (lf 684626317392527492) (lf 136351656640566) (lf 684626317392527492) (lf 684626317392527492)) (lf 12684992683) (lf 6376087635) (lf 3227927)) (node (lf 46732801155093) (lf 12416639157) (lf 129757943210148) (lf 3408201)) (node (lf 237589) (lf 1153025970829459616) (lf 1067481769849749676) (lf 3416479)) (node (lf 125905692565667) (lf 1053955576194228418) (lf 141304224653501) (lf 16643981319))) (node (node (node (lf 918828892453732484) (lf 125358956118106) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449600047) (lf 696397) (lf 3227941)) (node (lf 7822230220957683957892) (lf 4228358187) (lf 136355080077480) (lf 3490133)) (node (lf 4228112407) (lf 46734143692867) (lf 140203773485263) (lf 1187845)) (node (lf 11745435815) (lf 6375989323) (lf 14093884494345342271550) (lf 14227767313)))) (node (node (node (node (lf 1597573) (lf 128653061865496) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 5704933395) (lf 3350935)) (node (lf 1187857) (lf 1482915) (lf 17114587343) (lf 3309873)) (node (lf 1261025489527685128) (lf 139100905971869) (lf 130857655943338) (lf 3457387)) (node (lf 10805813401) (lf 43435608825923) (lf 8121147447) (lf 15704563818))) (node (node (node (lf 1613957) (lf 116560312827956) (lf 1613957) (lf 1613957)) (lf 3020251173) (lf 14564253847) (lf 3211535)) (node (lf 10134659219) (lf 846777897163456660) (lf 55531981545509) (lf 3309887)) (node (lf 87421711769747) (lf 140200551833775) (lf 68726792429645) (lf 3252619)) (node (lf 1351717) (lf 58829979639883) (lf 8389615723) (lf 12214255623))) (node (node (node (lf 630801) (lf 14630469704) (lf 630801) (lf 630801)) (lf 12684992677) (lf 104576584825607806998102042) (lf 3473689)) (node (lf 86321931657363) (lf 101717107875993) (lf 16040927399) (lf 3539273)) (node (lf 12684861595) (lf 1597507) (lf 1957999) (lf 3539325)) (node (lf 125906229469349) (lf 630859) (lf 16980476092) (lf 17046683655))) (node (node (node (lf 253959) (lf 139652607492186) (lf 253959) (lf 253959)) (lf 11745452199) (lf 1024029) (lf 3227943)) (node (lf 10256524826167014998022) (lf 1414197357364871210) (lf 59930565173323) (lf 3318163)) (node (lf 10805829783) (lf 55530505183301) (lf 1144045712696787118) (lf 10201636888)) (node (lf 12282355879) (lf 7449862223) (lf 140754603065566) (lf 15301640209)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 1744981) (lf 3514795)) (node (lf 663569) (lf 100067639050386) (lf 778273) (lf 3473717)) (node (lf 119307817394325) (lf 4228309023) (lf 7315742797) (lf 3285391)) (node (lf 2885984291) (lf 1630403) (lf 25233924214) (lf 16912523388))) (node (node (node (lf 581639) (lf 136351522422836) (lf 581639) (lf 581639)) (lf 4094042157) (lf 14497136790) (lf 3326223)) (node (lf 1237139) (lf 1396180759832092694) (lf 1603336999258325028) (lf 3195205)) (node (lf 86871888846994) (lf 17248542909) (lf 130307900350669) (lf 3449251)) (node (lf 29140078370853) (lf 120410416455883) (lf 8523833435) (lf 14227767303))) (node (node (node (lf 1417361) (lf 16912449608) (lf 1417361) (lf 1417361)) (lf 1433647) (lf 122060489179290) (lf 3195163)) (node (lf 117110136283283) (lf 12416622745) (lf 15973810342) (lf 3342667)) (node (lf 846764701413228692) (lf 6644342851) (lf 8523735119) (lf 3441023)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 69827243532351) (lf 11274616849))) (node (node (node (lf 647199) (lf 139653278580836) (lf 647199) (lf 647199)) (lf 16040452263) (lf 1826911) (lf 3424553)) (node (lf 10671562903) (lf 1548349) (lf 58830516477995) (lf 3514795)) (node (lf 12819095707) (lf 97926681079912863791333380) (lf 1657385143260282928) (lf 12080685108)) (node (lf 22542605918217) (lf 16040714443) (lf 141304359002361) (lf 16643981329))))) (node (node (node (node (node (lf 548871) (lf 17046839422) (lf 548871) (lf 548871)) (lf 1333091880732508168) (lf 663631) (lf 3162371)) (node (node (lf 1302663) (lf 139654620758136) (lf 1302663) (lf 1302663)) (lf 3288703017) (lf 8523603999) (lf 3195179)) (node (lf 1253401) (lf 68723570810925) (lf 109412288167125515646877738) (lf 3391845)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 974947) (lf 14227767301))) (node (node (node (lf 73733) (lf 125355600674856) (lf 73733) (lf 73733)) (lf 7181000739) (lf 1531270608053633044) (lf 3178765)) (node (lf 1543675923) (lf 169328347742228) (lf 6778806307) (lf 3424567)) (node (lf 7969822186296669536392) (lf 69823216672799) (lf 68726792478797) (lf 3457393)) (node (lf 10699552938607316860963) (lf 1477220814650114056) (lf 141303956185273) (lf 1187975))) (node (node (node (lf 40134926082057) (lf 119858981978166) (lf 40134926082057) (lf 40134926082057)) (lf 90673421238059478307651620) (lf 136903762026649) (lf 3277077)) (node (lf 46732801122323) (lf 12282290327) (lf 128108474179749) (lf 3227975)) (node (lf 237595) (lf 17248428193) (lf 139104127590573) (lf 3219847)) (node (lf 88255274378863047984037892) (lf 129207314800843) (lf 2072701) (lf 15301927012))) (node (node (node (lf 1417373) (lf 136353669906516) (lf 1417373) (lf 1417373)) (lf 7449468971) (lf 745501) (lf 3277089)) (node (lf 6641530511650192507012) (lf 16711622825) (lf 15638241449) (lf 3227987)) (node (lf 6375612447) (lf 13624729795) (lf 17114718443) (lf 1089543)) (node (lf 10846928735012546469894) (lf 1695823) (lf 14093884496544902529086) (lf 12215001142)))) (node (node (node (node (lf 9518817198302440767492) (lf 116558433779736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121808009) (lf 663625) (lf 3227907)) (node (lf 1695903) (lf 11879686313) (lf 14967070879) (lf 3457325)) (node (lf 18143619751945) (lf 16980091061) (lf 130857723322570) (lf 3539301)) (node (lf 10625473221738958618640) (lf 8412670172895966150788) (lf 811091) (lf 15301640197))) (node (node (node (lf 1122437) (lf 139649252048936) (lf 1122437) (lf 1122437)) (lf 95669055742114) (lf 118761551593620) (lf 3293453)) (node (lf 5570224147) (lf 12685058197) (lf 1876069) (lf 3440955)) (node (lf 6107144219) (lf 17114325175) (lf 7315693613) (lf 3359091)) (node (lf 11476983971) (lf 58829040083011) (lf 140754200232120) (lf 11275395112))) (node (node (node (lf 756683911430455428) (lf 138550679928886) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218155) (lf 6376087627) (lf 3277079)) (node (lf 46732801187861) (lf 12416639145) (lf 127558718357668) (lf 3424585)) (node (lf 499741) (lf 1153025970829394080) (lf 1135037413930401964) (lf 3441021)) (node (lf 125906229436579) (lf 1053962173398221003) (lf 17181941996) (lf 16644104312))) (node (node (node (lf 253969) (lf 128657491050586) (lf 253969) (lf 253969)) (lf 11879702695) (lf 1024085) (lf 3309861)) (node (lf 1237015) (lf 4228358171) (lf 1925227) (lf 3391835)) (node (lf 6375596055) (lf 55530236715075) (lf 140203773485231) (lf 1089553)) (node (lf 12282306727) (lf 7449731147) (lf 141304358887647) (lf 14228267092)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 6107586627) (lf 3416479)) (node (lf 139273) (lf 1482899) (lf 17114587295) (lf 3375413)) (node (lf 1261025489527668744) (lf 1135011022027194524) (lf 1941613) (lf 3309933)) (node (lf 725166411895472272) (lf 1468213065706651654) (lf 8523800631) (lf 16643981317))) (node (node (node (lf 73735) (lf 119858847760436) (lf 73735) (lf 73735)) (lf 4094009387) (lf 14966907031) (lf 3244303)) (node (lf 10403094675) (lf 1499191) (lf 59930162274341) (lf 3350935)) (node (lf 120407194837147) (lf 140200551833759) (lf 68726792429613) (lf 3375481)) (node (lf 29139809902627) (lf 12175256455500821782594) (lf 8389615707) (lf 12214919222))) (node (node (node (lf 368669) (lf 15301640264) (lf 368669) (lf 368669)) (lf 15906218149) (lf 14899962058) (lf 3490073)) (node (lf 99516071190675) (lf 136901614297257) (lf 15637995687) (lf 3162443)) (node (lf 10805813397) (lf 4765294659) (lf 8523735147) (lf 3359103)) (node (lf 125906229502117) (lf 7315497035) (lf 140754468831420) (lf 17046757502))) (node (node (node (lf 385031) (lf 128658162139236) (lf 385031) (lf 385031)) (lf 12819226795) (lf 8389304397) (lf 3309863)) (node (lf 10256632915856606773254) (lf 1414197357364871194) (lf 59930565173291) (lf 3408225)) (node (lf 12819112095) (lf 55531042054213) (lf 7449976913) (lf 11274616837)) (node (lf 6715398561535624495238) (lf 100949364644900102929465414) (lf 140754603065534) (lf 15302008932)))) (node (node (node (node (lf 1597587) (lf 100066832859176) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 5704933445) (lf 3547567)) (node (lf 1187977) (lf 1482805) (lf 663585) (lf 3506485)) (node (lf 119309428007061) (lf 8523341879) (lf 7315742765) (lf 3342703)) (node (lf 6644080675) (lf 1695943) (lf 25233924214) (lf 17046683653))) (node (node (node (lf 1122439) (lf 138550545711156) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 14899789974) (lf 3358995)) (node (lf 1269907) (lf 1396180759362191382) (lf 13134568224772871192612) (lf 3227973)) (node (lf 119857371898002) (lf 17248542905) (lf 130307900350637) (lf 3473785)) (node (lf 55528357437477) (lf 120410282221763) (lf 1040507) (lf 14228185172))) (node (node (node (lf 1679505) (lf 17046683720) (lf 1679505) (lf 1679505)) (lf 3288719399) (lf 14698496154) (lf 3244315)) (node (lf 99516339658901) (lf 16711622837) (lf 15570878630) (lf 3457359)) (node (lf 1302559) (lf 5570617411) (lf 8523735087) (lf 3473791)) (node (lf 1368103) (lf 893005) (lf 69826975227999) (lf 11275477032))) (node (node (node (lf 9961593105864873607174) (lf 136355146301546) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 6376087631) (lf 3457321)) (node (lf 12282175639) (lf 4094074925) (lf 109412288176133265261609034) (lf 3195235)) (node (lf 14966579355) (lf 97926681115943859833552900) (lf 1657385143260282928) (lf 12214255621)) (node (lf 26940786663433) (lf 14966972615) (lf 17249067261) (lf 16644186232))))))
set_option maxRecDepth 524288 in
private def p2474097 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181c08987e701e2003a4f4c46f0fdd279e22187eb13961fba4f2c413082a22a24f1c1c50fbe07043f184af061e017c02e854d0ba9278614a829700452766251852306f212e2074c05b0ee20ad414b80e88cd71c1c3fd84a313b219aa4efc4410fdd27762fe85ce838b06d4051809f038a1ffc4edc4e905ce08724ecc4410fd60ddc3f749d785761a9c30c875d0bcd07160e287fb0e0e1a8e251866b8a3212e20e2c1b50ff6028c04f81c50fce07bc310c2cf0429071625b81f90e0e16542cd873b0c321c940e287eb081e18842c1460b8e8e182a310c23b0b2a166c39d86190e4a12dc25187a5012a272c20787ef0af2110c2ac855b0fb603cc03f86330c121a4414441c58b2a166c3a0861d0cae1cec30c87250e6e1884351870709460afc25b81f90f4a1db404a819b0fd6272c1ba840f0fde160c2bc84430476098c3ed81e50ce21824313866b00b20714064818d022122ce459807e93ab142428083d7076d274e06482a493a314644e549cf88fa116a4e6c62700b1272e1bb84b89133226431449c98606172a456c6091159271e06682a4938b161c0e089c11387243c25d49c1819a26fe0e082a68daf1d1436b438f86ca0f841c749bd817a04124ddc2cf137307bc10d491f8626247a4dbc5f50bf20ccc46049b58b9e15142a3806d13670c4c2e949b1808e045a4d7c44110d526b6240887093570cbc2fc47838b26166a34cc7830d3126a6221843c933f267c21348db91b61dfa4d3c28f043926962ca89208da31ca436849a3923a17924d0c1df09c5267e2d189150e712676222899985d216ba4cbc2e30b5d265622285ae92e7242c3a44971888a16c23c1c74d0cf512fe25f87970f0600ac014896d854e246e34c88fd8c2e239e39c85a291b700ac014859512351e0e3c1899487d70fa41f54783897e1e5c4af89730e7d18f618f85e88c2b01fc30a863c8ecb0c0c17b470b881e128230dc98f0bc912fe077861b11fa12fc47e88da8dd325b41d5461b8eca239c25fc4410f0e1e0c374876d005a00ac014802508de1e6c2e985cf05fa0c3c18983110a2e1dec03682ab0a8a109c34e878f0b1e186c38584be8dd31ba430b86cd12e123ce34d82f70c321aba473c76501de236a24fc49f0755236e46d861b0d3a239a46dc43d072600b401388da8ecb1d9422087870c0611bc3cd4765932e03bc301879b133218043cf86030f361db43b288cf087a0ffc232878b091e024c18f877f03ea23ca4cbc0ef0c0618043cd879f132e11044cc499b88fa10fa4cbc783132e26662378786932f103c016802b0052009c467843d08fa0e4c1d186cb0d9a188430b87570d3217a42cb82a7132b1dfc149877a93270c3c2e946838e86081430fc61f0d052646272878e8cfb1cf433e498f92161c12489c4e91225263624285ec9317225434d498983de13724c3c96b0cf5261624a89838ae217d24c0c02b0052009c08b82ab12ff25d4328427b84f6024a4bec6190df125ee242897989420fae1f585e492ef0b7c2d749758e9a1a624b9c61b0da21e0c4b8c02d004e2422473c02b0052239c2d7495592aa1a5a4b7c2df127925b6366896b8e9a1c1a4b4c59f022e259e3a089658dfa195a4b1c6190e75196e3a2865a92c3186439d859c92bf16542cf495d86320aea4adc07f026618d432ec7470cb9256647483aa92af167c48685e892ab18843ab85e885670acc268467f8c3619fa4a9c54700d92546300894f89d2253617385ac929719743a3864a92930b3c16549478e7225163a6874a9287139426d494192161a5a49fc4410b6124f622085ae9277110417385b09273110449bc4e50b61249e3518621124d24d616f85ac9267229434b49318c0216b2497c4810bd124b623e843a92571a6430b867b040924a6167832f059523fe47f867e924f19e41024925891e10fa491c55509b9248639c859e8d43187c350491f862201b248ec90d0b3d246e2d087390e9a1a6415346ed8c3a1bb248cc6030b5d23f6300860311f9245e37686fd0d3d24563a686e892270b842d84911854e12f4487c8b70d39243639b890b8eb21d5a484c40f0755241e25e88bd0b41241639d873d0e49240e246843e92031b4447fc7290e7d23f63cf85b30f3523ee3b2802511f30a6c14c80228ceb1cd433a48f785a616b247ac2f50d57188435548f38eda1d9416982cb065a0cac04948f18bfe173a477c02b00520a9a476c60311d70b4c2d748e98da61a02473c2df11cb0a9c3bd48e38882238627285aa91bf15742f346d38c3a1b4a46ec6d10c361cfc2d146c78e6a1b1a46dc6d1074e1e0a46cc5a1117722ec34c48d7861e0d4a345c71d0d15235618182a291a70ddc25e48d18a6214cc02c48cf888210ea466c1090579232e36b87450d75232626784cd07ca0e22460c4011181231e2b984010125231625185190a01230e2c985e6918309fc04948bf87c6173a45ec70711771d3439c489b9136003a45cc1b509a122de30d870a916b185c34c82a4916718d4458c0590c1b183431448af8c12031c456c607001d22ae1e485129153003c02c86070e8a189a453c737114b1d6435148a38a86150403648a1878e227e2488456913b165c18f85e6913701fc30587470c69226630688978c6a01fa44ac6190e9d224e1b2850e912303fc21e488f83de137a446c13d002201b2445c031016e054c09e808100d9) (q (ReplayFast.packedGroup 6 0x1bd63dd80228ddf1ecc01146e78f56008a372c7c700451b8e3d780228dc31f0c01146b78f4e008a044c0890045021e0438022808b011401140438086008a045c08b00450106020802280b31adc02c407f8dea01fa007c6f5001d18b638e862c8c271c7430946118e3a184231dc7350c75183e39a860e8cdb1cd4336464d8e6a1932322c7350c89189639a8624895b1d1c256441b8e8e106a36cc7470db11a1e3a386868c871d1c321463f8e8a18fa342c7450d0919c63a286708c931d1432445918e7a164236fc74d0e6102ce3a680b28d731d3437746ad8e9a1ab2347c7590d1d18c63ac86308d671ae435946598d72196231cc7290c71091e3948246834f1ca40d345918e661642347c72f0b2112b637f84ac8cd31c0c25646418e0212b220dc6e5083518fe371841a8c771b9c20d43f78dc20fda31cc6df07ed091e3478246834f19a40d340b38c8202ca318c63f016501fe31d807e8c5b18e403f40598c620162315c62b00b1184e3168058801f184c00746118c22003a307c60f001d186e2dd861a92f7164c4bd4a3b8b2628ea522c01b148926de02289b6953b165c54e494d89d62532463c045118d03d601c80f4831f02640c740d180520342069c02901a522762df889c8513026c14441c78056071a07bc03901ed079601d81e483cf00ec0f341e9807607a21ccc03d07310e5e01e839686fb00b41be437b805a0dea1bfc02d06fd012e013804a8093009c0244a118b66230a46bc60311ad27e62228a10937b13a44fc438d808226f2027c035071900fe01f804e81cf00c407340eb806203aa076c03101d90a460518290809b00fc02641978142065a460c04511810416020810483ef010c0fb4389806a0e221c5c03507150e4601a839083bb00cc0ee41db8066076a0ecc03303b129ee0508a7a950f00c45434a5b87c2296a1c7c035071d2a9e27585b0954b0f1c22b4aa3873e138a3a5c3c70ad2143a38ac7290e291c463a5859e8d37077c1c984de83a7074c10e46358e7a1a6a314c74d0e210c262d984750ac201fc31a87470c520c24294852700b11d2e3a5873891a3030c08848998b6615742af88d1153a226418446338c6601fa468c5b3153a11d44684aa187520eac1ab837e8613172c184830708e6016254fc26d04d60aea54ec3271537121c2f448d19132234254cc0c906120a9254bc14d054918be02c86f50c5d2a562da8a938a36172a548c46510c129de53b857894a3294415f46938b66172a305c60b001d183614480590c1a1a4a35fc7350d7d2a3e130825f05752a3617e8a8b81820a9235ec7470d792a2628c8864950f02dc0a980ec950b1554541c39309b51d2e3a6874b0b952a062b385fa94ff15542fd4a3b890228ea53ec48d0bf529ee0b98151032d29e617e85ca94ef172c4a287228a97077c07782ca8a931524035854a8d871d143614a7589761304252837a94e70c7c17b4a7180d2019c2a64a6f8ba629b622d845704b2055445f806c9433286444e4a6b8b0a29a62cf88bb054523264648a67806a133a398c7310b2109ee021827a94cb00c401a842e92ff25fc1524a63888210b2530c181087d297e0aa845e94bb261c10246338e8a18ca52dc36507992966018803508611c663a2871894af17f42fa46eb8e7a1baa384c73d0e11194e39e8652947b180451e4a558c0216ba529c31f05791b3e39e86ce943f0c6450f4a5181de10fa527c5bb0bcd2936040805b149702fc09e4a4992020e8247cc7710f4e23e2523c08100b60a6c09e4a45803e0e74082843e948715542bc49e18ee21e9c4f04a4186720d2251fc5ff147b159c2fa4a3b8b7a268a51cca1f087527d605180a106320c7c4fa8350946f03bc4674a3583d613724a3c9470b45282616d8a089467155c50c8a0494631d7c2c087278e521c9a517c40f074128b611785129457103c514c5790c321c92513c1d509ce133a4edc56713b5289628c89ee91af028c05082df11ad288e27384ca8c6f18dc03f4a21928e166a37ec5ff13551bee37e86fa943f03bc15e4a158142027c17184471429287630080a301420cbc16983508be7028c05083490be60d4a50dc0810f4e046c05a8104943315e43abc7570eb21c8250bc31905fa0d2250ac0e30255284e1ce843c9423028404f80ff05b204a239dc6f90c33186439d85a2941703045054a0f81de10f2506c32f0bed282e1b5842e932f11144cb4a0983aa0872503c91d140b16ec4fb4a03819a0a9a353c73d0d4d28060e082a3121e234a4ffc0ff05a204a24fec22f0a2927ee02e8771035a07624bec97d0e7524ce49982bc93f3028c04f82d7137127de2ab85e48c37128c28c85570c3612ea4fac2d30fcd27ce0b784a093e3062c25047078f061ffa30bc59f0e72185c38384ba93b7276c07487fb13df128c25d48fd897623f438349db8a321fea0e2c40f0fd503a60e287ff036a028c04f80e90fc607044ed87de81d30b7c222844101d21fbc1878656912b225438449ed89d21f7a4f5c40f0af1279e2078582838b23f40e249e38146027c0f782148cd70dd425c465788de200a313c36b0861187628b85d48c1316d429085ca8c0f0e741b441c5838a1f7c33587ff03821f8c0dc81bf0e0e1fec25187a50eda02544f188030a4212e41b589e70fb627a43f5804706ea0dbc23a85a300b21d04313861d0862182432b80c10526) (ReplayFast.packedGroup 6 0x2bf60e084a30b3a1ce439b896b12ea242c25d8afd0545148e2918b01090221b443884a303821104505872310aa146459ec40f0aae15e259dc4410b552c062918b011673070430d4b0190f21104580875d0ebe1d8431a86a70e4e1bec42b85af081e155c2c082d313322124409831f05760af40fd84a102120a9a291c41d15c6281c240886d0f161fc425181c10b3a1ce44b589750dbe12ec25e82a3054e02ac291852506b60c0431f89cc9667091c4208889105e21f4599888715de0704251851909761c3c3508b37854e2cd60608a62941725ac4ba84bd14160a9a599c87d105e07042ce873912d625d41518aef05fa128c598c4bb165f145c2eb4b2d88862c8e07f843a848f091c4718b2d0902121c2428825106e21cc4388b1310de1fc43e0878b095e107442a859f0e721cfc4ba87270da2103c2ab8b22965b091c4718ae3110e222443a8841162611fc24188831657167c39c873f12ea1c9c3688b29964e20bc42f88050faa1e7c257841d081e2c8c58dc55b0c2a1b2458d4b278952105c36f4b1b87322c6a591c5810af20a1c142851d0c661aec4e68aa1060227de10082a2848f238c4fb88871112210458988750b3a1d0437d873f0da21c9c4178883048e20143ea879f10be103c233846309422c6c1c984df09b609f42aa85750b020f9c2018287050a10e44e684430c66062c40d4b1b90be103c1d08aab06d6110c2154247900a1e7c257841d0b3a217c39c873f081e25d4368846708c62c6c221881b008e2c8c360805905fe06f414382230a3e091a4fbc8e313ee20b44428873083a2b8c5934aa995522062593c79b10021f44257859d10ba1cfc39b8741081e1b4448586fb08ce128451d85e90abe157419186330cc61aec0c78047164527de4fb883d1626281c41d4b0b854606d426649f7961627dc3ae875f12c61c9c533859b0ffe216c57c8557081e15e428b8b2b099527de5858ae30bd21794582855509b613741c989f7161a2bac20781f30b361cfc36883a106d62c8626784cb04ae07624fbcae313ed2c2e5908b0b164e1d744b1859b15f12c9e582859b0e7225d458dcb1b08592c2e5938b2114ca2b8c5858b290eba1d7c4b187270b361ffc42d840f0aae15e428b842b1657175c1c3891e965313bc2f48ab7063203fc168843d09ae0b2a590c44316422c2c593ca0710e12c2e5938b0b10552c9e257841d140a1d743af87610d9e258c39386fb0b362ba43cb881710b6011c2078557164615e423384630d82147c02c4b2585fe06f41514af388ce22c40de8af29647118c5504b21895e1074589887f0f2621bc4148859163a20542cd8a3b008e1cfc2ae84630da20ea41d58aa106ae0e6436186ba963f0b4c4214b1d881e216258dc42b0182130c1528b1985fa175a58bc63d11ee213a58aca0510c92c4e29d85ce961f03cc0ef81e1161d2c4618f82bd057603cc07881df161f078c30784dd09be18dc2aa8393076a101431c4b0d90b21e143f58ae09617155c51d4b098d0a22b42548228960f0e141b44b05940a2be2581c2850b012c063c88aff8fee2b84502887695fb17a42f285610a4614941808afb86460c844594af98f321ffc570887e8c23184432342d9888e0b642d74131826222a24ccc44713312bde40a87db0eea2b8257ac6450c552bce2338463139a0bfc1514af1850606241a84aef8f42201c570888295db103c1d44aeb863e212c3c087e715c12ba604e809909412b9e3f9801b002e00643704ae58f161f043f8882510e207042cf8ad90e712b8e2df85c510e92b862e785d30626228a56fc64d0c6d2b7628b85ce95b7063c309866695b325d436f82a70546129425380cf018e0bfc456846d13991b6e30786da95af25ec23688b295ab11944384ad3892a125c00d4ad1881a101c4594acf8b36164c2ca8850959b011c1044acb88ca21d2564c179032d2b1e0f884e2958b213431e8886958702441fd8ac18a2a093c1174abf87fe0fec1b44abd808a010421e4abb88ca21ba559cab31573220c290887c956f18f4502884a956b05fc09e4ab391062abc43e4ab18a4212e2557c4a30971299e0198a66955b1d3c3a486cf12162aac31e881f101a2aa4421463d8b2e18f2555c81b105e217c554c40f008e0ea201fc09f007d1f5e28d852b10ed1f4e3cc87ff00d91f3e1c283c90862143c127845f0a7a222a3e5c01100260a723ddc7bb0a561f1e232886c8f8716e43dd472f8a1e0fec39747bf806a0e143d347bb8b960c0c3dbc465106d09261488253049214423d9c4650dc11d161b283810e891ebe27684dc8f570c0c2dc852b0e6a262c2e547a7853a010402182ca8ed3117c3a2875980d204f23a6c03300620ad23a3c0450086138a3a2c50f049e154a397c72f0a221cc4268473d8a221334398c1b30e611cd60e088d48e670e2c215424f8a1e093c28a473184960762397c893070e0f2c28740238f12008a394c7810e511c763ce871c8e071e6438147018f421c0237fc7950dfd1bd63c286f48ddf1df437746e78eea1b9a372c7910dc91b8e3bc86e28dc31e3437040938ee2024a35bc7710d6d00fe017803e809b00bc026404b812e012a024c0970091012e01b804a809300dc02440938ed2024a00dc01b0125006600c8092802f005c04940238f7e008a394c7b700451c763e980228e071f3c01147018fae008a37fc7cb0045))) (q (q (ReplayFast.packedGroup 6 0x21ec434882d0b3a1cdc48585e906420c8c2f2873912ea2c943a086fb0e7e1b4439386ad089620043e88b5d16aa0a8c15281b7029a28145b08b638aba225a5b0c65d0d0e08a417c8b5f815204ca5aac5e906420c8c17e830116a92d762aa81b5054e030450288810e621444264843096ab17a418c85e50aba1e6c40087d10896225c31988b10cc62d74268851716aa0624206834f0506160a5aec36b16aa21740c78b3188122c1602383aa95fb22142ce8737121618f442785e50aaa1e6c40087d115fa220414c829b0e3a0f241278515045e07d457fc39d09c5233646687a1100e20bc44385d305fa2d6c57bc9b510f923364668b3094df14b42068578919b23342e985cf04b20bf452c8af715fe11f4537845b08ae017c04287ff11162d6c21887f70a76296a57fc8cd0ba60bf42e78a59160a2d6c57f89b50a7628143fd4aff94b22bfa5adc1c114d12d5e0e084c095ef174c17e8a590eba18d44b082a30ffe26d40e08878919b20ac48e8a590fbe29b423e8ae115ed1946123865110d220b444488cd08fa121c24284411676233c2d780ef16ae2d6c272887a96b716bc3cd88010fa207044cc82d31032213c18f889d057a1a944ba8a0b054e129425380c30c162d662af889696af1d7435382d314a6213a466c8cd16ae21ea58bc4e5162d2d5e4718868919b20b4466886896ab1e6c4008b5389420f64379c0590de611ea466c1c1088226642d7881905a6213c31e831f10ba1d743b0840f0c6a1a9c37d84a1119a0a9a328c651100e2d464aa886a8ca31944598cb311045256e133895a96631fbc3c48b31169f11f4536c5d314da173a598c7890fde2cc44da886296631e243f781c10c362cc2328c5d30b9e09644aa805f14c6194444589ce92ab174c2e7825914b229bc4aa853b0a8a01b40aa815b08be10c452fc3fb14b525562e985cf04b22964537895502b601b445f845f016e2ad24aac25914b210c41f2838b00da0d9452f465184b20bf452c844114c610ac060815b07ca01b415289f512a9091e1238651106a118441b4b4d86ee20ca5a5c4ab0c16225c190856311852d262ab889c8ca3091c3288b2f90d62c3e230887495cb070456c4651848e2b8c5758651161e1204243848510c21e2c3e087f110e62b94436859f0e721cdc4ba890b165e225c5a3cb25162711c423688b0961f2bac587859f0e6e242c2308ae510da21cc5898a0510dd2b962cf873912ea25ac2cc81c115ca2d0615384238b1e108c25e4b0f95d621a42ce873712162d045878862968b118c4584b4196262c52587c7bd0fda1e1c3c487ef15fa2cc2328c65113cb21a43f9c46110e519465718b0f0fe61204243848510c21e2c3e087f110e219444368b2f112e18cc35e88e110222794066849d08e211b44e682ff037a0aac34b869f0d1e1bb44b2842713620d741be49e589022792597c3210bce158c589886e93cb1fc43e0878b093a1084238846d1222279440888e1888a23824f2c2a70d3e21544b289b0922306dc0de89e48cab1b4432a46519222120424e8b2f03821fc43e0878b019a2b6432889b110a924462c781c10842107c4884b37921e0a9a3f9cb410f1a1fcc5028b36968311843f78789166213bc58a4b0f961e219c588c46110e12c3e3ae8b0f09022184588886d09ca194c2d584451022215459fc0cd093a26c2587cb0f10c22c4443687f10f821e2c3ae86350dd623842228811019a0a9c15281b5036e06f4180846d139a2ccc2138b3986d613942674b33882610544564b118fe61e3458884a3166d2cbe4ce8810962307043ae875b0dbe18d438484bd08460a9a587cb2f161e11844318b1310c92c3e599844508c21d7431a88ef0ec21bec574875b164e1a9c3af88630f7a203c4298b0f0b2212ac27288f716222112587c7bd0ec21bec574875d0d4e1d7c20c84e511ee211418f82bd161e0aea599c5ab08c213944314b2f967207043ae863505460bf4597875d0c6a0a9c47787610df61d6c2c78b41088a2ba459980cd167d2d062c7875d0c6a0a9c477875b0b5e2ccc06682e90fb22cfe3d48ad896671fbc3c48b3195c22192597c75d0e122cc257bca0510512bae4128461104528de253860e8a4711f451b4247848e2b8c599852310721df43f1883f106e2bac570883a95d7120440e8aeb140e20f2579c4190c1d2bae24087e10f621dec22085af140a1d743ad875f0d4e186c0dc899905a6202c418831f057a0aec59380ef01e603c40f1860f087a18dc1c983b50ac218e420788328a472ccc1238ae30a462cfc5758b45168207042ce873912ea1d0437d89650e6e242c39f867f0bd218f418c832306422bdc4398b2f10021f4415182fd11de110c40c885d159a0a0c1a7818912f6128444b863308122bca597c975161b0a9c060842c95ef07044ba82a305fa0a9c597844315d22c3457b8047159a030c102828300760d3c0c4897b022a18dc32680f6965f25d415380c112d610bc1b58b2f09812bae5758b4590f61fdc3c88ae110ed2bae5758b4189021e343f98873166f2b844374aeb83822b8c5758885088216bc169884f0c7a1d7431a8b3695d72be457181c1088216bc5a0875b0bd20b4c5754b4386ae0e625a0c975166d2cfe291882d0fbe1de4580cae11051148e59982470a46209c4128481104228ce28c840f1465148e59982470a4621cc43d84811671) (ReplayFast.packedGroup 6 0x20bc57b8887100e1e844da89b3133a173c43e881b0a2e228c0e080cd11060a9c25189c295ef201c40287d50f3e1e842cf873916ea2bda56cc29905361c023e9c64103e610fc24583d68c8307cc1cf83d680eb126c1d0405780ea2b6432080570b3e1ce439f87370e8225d433f890b0df623bc4668b25054e03343e98b5116fe2b9456bc323064221de43b818f15ad2b962cf873912ea2c94477873712161cfc33f88c30bd2121c2428b8916f11f4e4ba88ef04a62dd401b803b0409094e04b809b0411015e5c2831906460c7c190864115ca1f4c2f2855d0c822c043fe87cd089618cc129869d0d2e19fc35587fd0f9a225c32e807f0cee18dc3cb8b7900ae0bfc5c58413082a04cc307822105f12e2e34784a703d20a1c101425384a621323e9c47d0fa529b60f482028fa71ffc3cc8a6c84a71ff43cb88cd164a0a8c15389cd05fa03341e8881705a20d341a581950fa6094c2e74b858c822b942f485e708fa12142438b849713098c1358202970b1ff43e6879708e211b422d812d170a1a5c35582f705f60bfc5c3c26711652e163fe87cd0f2e2e0e5928b8196262d62572cb010ffa1f343cb875d0eb61c2431a8b4115c9190601581c1036e06f4580859f0e721cdc3a0891512ea242c37d88cd16a22dfc5bd8b7d06460c8456b8877031e03345bc856108da2444317835d8dbe109c1ae864096ff1d9c3d289b50f892df62cf8737121617a424284870bce1ce44ba88cd0d5a24540de81b7038200ac2368b13122218bc44b86df0ac6099c320835d05ea0a842134b518ede02544da87f496031e643ff89b510f12b663ee87df0eee1de43d6882b136a209c2cf873912d625d456c87ad0eee1f745a88b0116f7167c39b890b0bca179c243848506422de6589889696eb25d44b581c115b32d0456c4b4b8f9a1ff45a58697114a1aac15e8adf015a0bda5a5c8cd054a031c3e687fd15be2d2c3524adf857a2a7c56f80f496971ab417b895b05e927e61b584d090ef2c4c33246518fce27e43ed40758ca201d45a5887708fa178c5ba4b77949a116a5bac5d305fa0a8c34b86ab16e927d627288f690ef173c43b8b7713ea174c2f482fd0eba18d41514b778b9e145c2e982fd05461a7445b8b7715c22dbc3c24b7789761304251837710b12dd617b8b73825a116a5b7c37709812d2e0e085cf10ef2c2443b87f70a76155c3fd4b098f2214ec2ab879490ef26cc4da88a30f03155c43b407580ea11f43c08b090bce27d42e7851716961a743938a6d0022004c00a89eb0de92db617482d310192c263ae863516951e0603a848708fa194401581c1037a2db42f3889d13ea1e0416985af0b9e174c17e8b09019a0a9434e869f0e4e25945368011002600545b7818d13621bd2584cb09136a11143ba4b7189ca1e425b6c651037a07040158075090e11f43ae875b0ebe18d43568727119a173c5b78b6d0ba60bf422d812d13ea0bda5b7c5170ece1dbc5b34b55933a1dd203ac6510bca1d7431a8b2516aa01d45a54b09933a204a03ac3230bca01ec03a806f0eba18d459288cd11de1d6c35681b70ba60bf415282f5018e11b421089cd161216425aac6510bca1d7431a88cd16aa27d45a585e50eba18d447787610df61d7c39381c1036e173c57485d305fa0a945b680c708da10843b38791139a164429d88ad09521e525aac44b0ca217943ae875b0d5a18d446688ef0ba60bf415182a505ee07040db80c70266197c3308b6f0f4a1fdc30785cf16aa14ec3fd4b6f83821d7431a88cd11de1d7c3938b6f0eba18d446688ef0ede11b43094b6f96da173a3c0c8490f0226d25b6c517136a1f143fa8b678af615e41428ad096cb070425d4b55882612a42c846518fbe1de45a7865116031de43ef8557160119462f2875d0c6a194417f82a316a31de43ef81c3136a209a328c5e50eba18d4466865116970a8c57ec2fd0ba5233618080cf054919463af87270eba1eb43bc87770fbe1f744da8827037629bc4e68b330b22128c5804143848e050c2df880716a222220a1c2470ca223340a1888887af006c00b804282872bf4085c869105a22145aa8485090e11f42ce873912ea2c9439b88a50e7e1b4433f86ad07ae178c0858301054a050c17b410b8aaa25d4416879b10021f444348b4b054e2d9442782bd05762a7c05381df112e190c45884e301a221741c9810b16cd2d962aa8b6510d1106e20d86de96971554416879b10021f445a5884f05762a7c0ef81fd112e22c4271885d07262d9e20483a89697155c5b643d7905a2214434859d0e7225d45928737121618a4356844b0f3620043e885e7113a0c844278897165a20641eb82a3054a06dc06180c916c2182c45883af0952147427f43d7913a213c4348b2d103220043e885e70642225c416888512ea2c94314879b06020bbc17688b116ce0a9c0618b6d07ae12a45a54b67913a213c44282a116ce2db6440829905361c745b5c3c916d30e745834b67913a213c314879b0f3a20043e883d70b1e12a45a580a5016603bc21f8299073a01121ebc50107ae14225aac485090e11f441688850b3a1ce44ba8b250e6e229439f867f10f607045ad830116aa15542f18b65109e0aec0ef87ae96cb217459682990536206438e8047073a2d764d0820496ab1cdc485873f0e4e1e6c40087d10bce0c8444b8a6f11612bf6416888515fa)) (q (ReplayFast.packedGroup 6 0x198e06082a88c7322c45a688968a4f06f415444058cca225c0c7840509410ebe07f89a905960a6414d842b06c6010a1d1c47d16590c26002831f06121fb45c887e486130c7c18c844b0cc6194c33e86b1061200e401b803b0f6a0454169818906a20a0c1034309860618d415280c315320a8c0db8b2511de0c8419183090ea21d2438a86ab12160ebc2f28473172e273417c8685074618ca1d7c32106460c0c24285e30c6e225c30788b116c20ebc29384a909fd0c261818635054a030c54c80c1164a0a8c47783210646172c2398b97139a2e54319848506120be4359876309f315742f243098c6a23bc54c8473139a18cc2428685036e13dc1148591061213e41af85e50ebe18e42028a6310a51ac622587bf08ea1ac43a986fb0e92242c31a8b2511de0c841918979169b12141f5847315b612824bcc635164a23bc44b847311611ac61818635054606dc1528b2511de0c8419184750b9611cc5cb89cd1162184c34286650c8e063c0688003015618cc2c8848509ee0be435886b30df61d8c4bc44f789ee08a2331c44b0d5e1d3c3ae83950d2e1a7c4b28663169a00e401b87bd166a044a5a6c02708e60c0c2e58475089623445a640278052009c25f8112969b1794225855d16992e4622088ea969b0c84191862d112e19845d048d186420c7c1918485093a18b444b89810cc2193c458823905f204cc5c888d08cc7198c3dfc7bd13321ea2331c44b072a1a5c3a784730606172c23a875d0d5e0c8419186630f7e2d342f28b9f174226643b94ba188e60c0c2e5847506420c8c4588309047214dc17c81330162002400584ad0d1d2e7e4ce880e8f7f0c84191830308fa121444b8b9f133a1dca3a1c84512aa203a1cac74f060623bc1528b9d0182298c3de4005800a1d3c31a89630d9e0e521d1c56104510e5623a84730729001623a847309e6001431a86cf12c60e5627988ef164a0c0c15280c111620c84191859f10ce1f3444b842d08620dac42d84050e86030c0238b95072a0e8a3a1c8670886205a279c3030ffa1fb404b809d0b3e1ce439f89750da20a94060843106d608c61d587e8800b1efc0028029004e12fc477869f12ca044a002c7bf0eba1abc23983030b9611d41908323089608c401c8005006e1f342cf87390e8225d44b28b25172e045431782f9093a1a342f284f3045108c62258b9d0d421d0c3ae86af0606172c28b847308ea0c8418f83230b3e219c3cc884d174217942aa830910fe2e8c118853710f21f3c2888299053602241174ba38eba17945ccc32106462e625d0c32106460c0c23e8485112e2e7e458823916e60be25cec75d0d5e11cc23a832106460c0c1518b25172e06dc458862f05f2225c346848504520c242f247bf88e611d43df88170f521dcc47dc321064623ea5cac2a3164a06dc45448fb8b3e1ce44ba8b251162225c2428b4c8f7f0c7c18c830311f62e543e687bd0f6a2d6c16884430f8a0a6414d87bf085523ee3cb87870efe2d6c221878f11f62e6e1c2842a973322c45b14b97964a0a9430980a90cc204ca5cac31f06062e5c191832108ea198c3ae86af0606172c28b84730632112c07f8b950bca2d342aa830911622c9411c85370d420be43a181330b3e0294433879910fe21e422182d10a221f3c55e81af05952e5e42688450b3e110c39c8975151610b25a6c75d0df219945a68896972b0c84191847d090a2cb444b886711622d3e46c8b248cc71d7437c86610cb618b43318485169b0fac0c784a091eb2c9411c88f50d2d2c8e27d8228962f033c1544955888a2c8a30dc8cd054a031c099424788de015e123805710821f8c41f861b12aa20d230dc83f0c362d3c41c85bf162e17a43ae87090fc61df42e78ae10a2e20ec2518b4d09712dee2ab883a969f1f8c3be89b48c3716fc3f087b10fc61dec3be881d064626d42e78ae11072145c41d8557162e179430d875f037e1c9c2388b66962f1df43f18b4e95e3098c1358207008e20ca56bc2bd1061080e11c82f88287129c252860a80af050c02b882d11122b5c40c8b7b110a03342df879b10021f4410182a50d2e1aac4858af1038206f443d8b17090e1214589889706420bd413385e69727104c20a860a95e303345bd888504060a9434f89650d2e242c34e867f0b7e2bc42f4849d136221725c8c0ad01ed2bc618c831f109e0b4c42e804713622bc4104454b8d3e259434e86d1019a011c1bb849f893e26c2101c0cd0602080c0e0887b0a96070443d84e5036a16fc3cd88010fa210745c48b910bce1d74375842706d6133a5c8c555171f250c5c6c39d11912e2623689108a970c7c4fa884e84070334153869f12ca1a5c48588a50d3a19fc17f82fd0b7e1e6c40087d1040617a42f38487090a152c4278a9f16f1152e169885d008e26c4104818905060d4a101c319063e213c169834b069a0a0c0c482030a9604425bdc0cd0b7e1e6c40087d10b421ce44ba8b25054e2df45bd832306422e162ae8b7896ff06bc1174b518d2e25d448585e908fa111421d8af7160303fc4274ad7905a2b5c4ce888495ef1a943ad892d857a17a4077892c95af1e6c400859f0e7225d459285bf0fa2041c4e18ae506420c8c39b890b0e821bec46688769387167c39c8975164a23343a086fb0e6e242c2df8ad716f9015e0a1824700ae16fc2e18aee93670e24268405780ae) (ReplayFast.packedGroup 6 0x1d6c35389450d5a18a42398475172220c418f82391162273432d868511b20af415d80f301e205a40f081e305ee0bec45688970b9208a42548561076613fa5c8cb9110692c0e2af8b028cab0c8c19088968237001c02b85b9108211bc41a8af102362e7a1f5c3eb07e60ea208dc47d093a126c22088cf14c610e42d7842b01de03041c9811b06d6202c41981110caa0e825cfc63d088223ac4184af1800e2104578875d12c62e763c1883c970f0cac5094af1800e20f402b85b910821f843d8877b103a2e1c2cf87390e7e251433f8af10bd211d4191832108e62e7442085b909f12bc640e859f0e7e19fc39c86ad128a1f843d8877b090e12142398475173e179c5788897116208e618285cb04720bd25cfc7e10f621dec1908b9d912e22c418285cb047e090c5668832970f202c41e846f106a1df45b1863d0bd220c418c82d1075d2d8e23e8443165a20c418f859f0e6e229451c4b5f88fa255259ac955088a2bdc4184a138fc6005c00d80190ddd26b62988b6691b32674405400780ae001c46c8aca92f303fc14c829b14261e9a46cc00700ae2364470c4651049236600380570b72236423a84650f161f043f887150f0621c447086970d42242c3aa89790bd1238623287f10f821e2c23a82470e6a21b44708811153217a43ad894511692366123831f0c1211945c888468c13119424fc8710c121fc43e0878b11b20c245ce42d98e9e1d244b1890b0b3626b42f4424788de2a42003c247000e21ac41788050f3e112c02b83030b72127c23a8a21110e2cd434b869f0d42229435589650eaa0bdc17a85cb047211cc309866102d20af442882d91036217c02381150226062c5af416982d202b40994b3590d62884598c88715eb0c0c4ad4a2191b20c0c1528b250b7211d4402879f08e6258431586af0c8a0bdc2cf885f172e02a43a0816902c203444b280470229127e1238007093e015a4c0cb3110bd127e435882f09ee221c181895b0d3a1a7c368896510d6267440d89af093d25fe0b681650229127e216842b01820dac42f8047093d256e59a82a4926705ac5cb44f794420c0c2dc84750b9611cc46c830310d6258435788050faa1e7c2dc82a3164a0a940db862b0c5e0304322868d08620dac2cf885f0e721cfc36884f701a22e5402383a706c20d7c36f44f7815202ac17c86df04ca13da34cc14705ed08260de8b25047e1a6410446098e9e0c264b18782800f091c22580570b720c240038609104523d600c86e28c131ddc3ee830308ea23d42f4875d0eb618d44a286ad05460a9417b82f5046a067405484730c5618bc309866d0d1a19840e381330c1201ec11448f588ea1eb43ee8303090e121447a874f0e9218d4355890b054a0bdc17a85e70152256a47ac485090e11f423a87ad0eee1f7418185cb08e6126c345859f10561104531842b087203041b58393054a208434e86d107411a2e39c873712ea1ab448582a305ea179c1218b86800f16e4003465f855202a4068463b80321c0a2c8c84d0746205a003caf508960c0c23a84f3116a1d3c3a486350d56242c47782a3164a0a9439a82f705ea179c2f481b70152099c24381330cbe1984322868b01a208a427d85910c76001c54c88e30fe922d623a83030b9611cc47a80030bd21d743ad87610c6a1ab437d88ef05460bdc17a81b715d212fe3178ba080070c0c4bf84bf00061f942208a6315ee030445a44bf897e23bc499877e8007121c18185cb11ea11cc23a89790c26000c01c87b50cc20af409986a50d5a0bda4bfc49d08fa0c0c4c08b63012e2cb453188cf0fb20304077897f02292d8e24e848708fa0c0c2e588f508e611d44bc8613000600e401b8661165a04cc3d482f7022a194c35744f388960c0c5cf84f30e9e1d2431a89630d56242c47782a3164a0a9417b82f50bce17a40db80a904ce121c099865f0cc2191434580d1045213ec2c8863b000e2a642d087fc89e7112c18185cb08e623d42798b6317452e865cb868d17412d8e5b188db0f2d2e7e2258303056e2e7c3a787490ca618d4355890b11de0a8c59282a505ee0bd42f385e9036e02a413384870266197c33086450c9a1a2c06880f7045213ec2c8863b000e2a6404c809702292e7e22583030b9611cc47a84f3173e2e8e2f4875d0eb618d435688ef05460bdc17a89cd036e2e5c3428ba180f6146c1144b9f860611f424e8b6313032604596877296c71c544bc859f0f992bd657a8762969b1fb43c3844b06062d342f4875d0eb618d435386ad057a0bdc0b48473172d2d363de87ed0f0e112c4bc8a99128a203c2228af695eb1ef43f6878708960c0c5cf8475153217a43ae875b0ca618d435682f708e62e5c0b48161022a011c4294a99890a121c18189790e9e1d2431a86ab12160a9417b82f50bce030c4ad4979890a121c18185cb08e623d445888970abe179c3ae875b0c6a1ab45cb82f68f7f2bd406847638fda1e1c22588670f061c5618187390e6e25d4356890b08ea0bdc2f48473090e2e5a184c24700ae16e418f83091046207c38a8b9110551c5622586b0875f110c1d746b18f5a1ddc3ee832106460c0c358859f0e721cdc3a0894512ea1ab4485896508ea172c1518473048623444588b630bc91ac63d687770fba0c0c2cf87390e6e1d044a2897512161bec23a85cb054611cc12186388613091c02b85b90611)))) (q (q (q (ReplayFast.packedGroup 6 0x36110859f0e7225d44e988ef0e7e1c9c3568485090e120423e85bf001a1f743d6882508b604b441080f70bce0bec17b823704ce0bf444b807f0baa22c434a851708120a242c140f78f5a1f7424284870642178c03f8695081e15e42c0823f05110036110859f0e7225d44e988ef0e82259439f86d10cfe1214243848100ee16fc5a780f70bce00343e087f10abe2b4431b86c710aa0696023847a801b1ab423e85bf08b604b417d82f7001a026404b81170542094a006c267090a121c240841d0aae190c44b86870452002400681a5083511ee1d48b43075503de5a7859f0e7225d44e988ef0e7e1b443938485090e120420e831f01ee11ec3e0865511621034479447b93a623bc30d40f78b3e1d044b2809900aa025c08b811508f6030c378864901ed186e2f18321063e121424386430caa2b445b3861b11620f7458288428c8700f4342461b88fa116c52c85e3090a121c32a8b671162145c1e8861b0baa1fac48f461b820e011c204856187520eac1c9836b087e10c4080815301cd12b652c842b085a116c22b80c102a602dc09e836507c20a94047808105fa0f3445185d4844301dc0038605090a121c240847d0b7e08843e087f1104a204459684430b3e211c21687390e6e0c7c44e80c112ea229456f82bd054e2a7c004800b015e070444b86df0aae12b2110c47d0b7e116c22b812d0ac2167c11087390fb225d43568b2d08861f94215842d14e60f84060888b05fa0a9c2ea81c10a8e1fd22b0c47d08b604b422b8a590b7e1f7c404859f165a110c39c881f085610b43568a7306ca0f8407080d905fa04f42ea808f11460f32110c47d0b3e1cdc45282210b3e1ce44ba8a9711de1cfc39386ad169e11f422d812d09361214243841d0b7e23cc2f382fb04ce225c32186870aae08a400481b701a20a9a110c03900761ea415f811b965a1ed203cc91f0c3901de110807715d616fc2f485e5023601e43c387ed0f7a219c43085a1169e1ce44ba855d13a62d1432a407988c221c4238846d00f1046e2df85e90bca046c3c387ed0f7a219c430855d0f06195439c8975164a119c5a2411b8b7e17a4230847108da1e2c3e087f110e2167c4b188fa80ef1204242878b0f821fc4412886110e201dc5a7811b16261952110c5bf000e112c3db85e90bca0c8c19082210fba1ddc3d6882b1046157444b865d1626168445d82ff0b3e0a8c30d8739046a1ab417c42218b7e17a419083230bca203c11088690fde1e243c387ed0f7a219c2d08b4f0e722c544b589750aba274c44b88b107a20f7c1ed891f06ba2d5c431435d8a761752110c5bf0bd20c8419185e50c7a112c238846d00f222143cb87cd0ffa28142ae887f112e18dc32e8b130cea0bfc0de8287164a1a7434b867f0d56088417c8133001229b2110c7cd0f2e155410f82210a222e4c29d8b8b10f101e606685bf0bd20c8419185e50b422d3c39c8741122a25d437d88ef054e2ba40e081b7172218bc03c856112220d72407c5bf0bd20c6431e88770fde1e2440789c310892a5e1808a9691a3063c56884a090ef16fc2f4863d08e221dc4268ae5102d21de2df85e906420c8c18c863d169e167c39c874112ea1bec4778ae910ee1d9c3d287b513861ea23dbc5bf08fa121c24287b70fba1ddc3d6882b1046116c09688d110121684066873912ea1ab415282ff162619544b485e691a31eb43bb87dd090a121c2df88d10bce25a44b086ae92d30bec17b823704ce2de2468c31f15e2207a3dbc49b090a121c23e85bf0f6e234443487870fda1ef44338b4f0b3e1ce439f845b12d625d43568727025a274c47985e705f615542ab855f043e219444b86871162144411483db0a7606dc0d284bd10c523ce2f186550af20f7c45848d1893a0334468809712d21ff2468c485090e11f422585bf00ee1e5c3e6845b025a23442f3855f112e2c4c17f88f31649234603b87cd0f2e11b4238849b090a16fc2f1865516260bfc592869d0d2e1a7c14387270d562594468857e8f6f1214243847d0b7e1edc3f787890fda1ef4433880f169e167c39c873708b61ab4452812d150e2e9c422831f113a0aec54f82fb0aae078444b868704511ede24d847d08961edc5a580970ffa1f942cf831f0e7e1cdc36888a5057a03bc5d64b8187260ea25a5c485090e16fc5d187970f9a213418f889d16960bfc5c04ba3890a2d3c2cf87390e6e25d445288ef16262e8c18f87b50ca91ede24d847d1752167c3db873f012e1f6436880ff175b10fc5d5c39307521fa25d4c7990ffe205c22d8a87174f00fc5d2c0ff05a204841a187d295cb1ffc3cc8ae48f6f121423e8b4f0b3e1ce44ba88ef16262e9408d803d0f6d2e9632a87670f5203fc22b843f05320a6c1b3804480ef12142438b91064201da5d1c11b007200ec16087b48237167c39c897511de046a5d0c1b7054d2df629d84d093a70c044e94077819a121424385bf0b422e4439c807712ea2df41534b9f889210ea5c8c0cd0b422d3c39c874112ea25944778b79007200dc0894af18ef21f7c572c31913870b443e9c0ff05960a6414d81f50f4e1f4c1ce892491b3087c28847b78b3e1ce439f89750da223bc08d8685806e2bb43dc411b8b7e270c57240578b3e22ec466400780ae001c08d87b687670c243ae411b800e015c2dc884108de1f843d8877b103a112c578811b0eba) (ReplayFast.packedGroup 6 0x274c59288b08c8f0a9c15180a70602034432384630c251a660c588b28af70e4c0e08b5c895b0014256868b0e2a1d743ad875f0c6a1a9c36787270ec6206422382e90af6213c15e80ef0b6200fc2728127101e21ea2bdc6ad0f362004225841d0b7e1edc2bd885d081e15e439783010d311ede22385b10f3a15542ab888109ca0a6c14c87470e8a10aa3b1c4410ec51da61c984388ec710ac1b5824f10b91c563cd88010fa216fc2f485e711be11f424384410e2a2064596884f15ee2d443568b2505d216c42af855709ca225c43d86870382282c15384a7028608a405482fa8e2b16fc22085e908fa10e4467839301de0e7442e80bd008e103c1d4871d0d960a6445286b1857a213a345c0050c06001a2bdc2870b02103c42e452785fe149a256c007000a12b43af87270eba1b3c31a831f0c06057c225857b0587206418f884f10061e74161457b90021f4459288ef064610744e9857b0e5e2d9a2bdc8010fa20c841918ad10aba1954458857b10b912b618f85bf0d1612b423e8603109e255440c468b863e16fc256868588fa041c304ca6304ce116a279c3f9079912b62f285550c06213c502888105360a6438e849f8f9e0f243b483b38d0a115a0afc2d3001b180c4274005801a00140af820388de219a0afc82b04062b52002c3b3001a001447087ad0eee1f742df844b0d6217a446f84870f0616fc23a83030e7225142e584730d150016006846f0b7e057c00284650ec62182002c5bf048e11bc002415f801a16fc0af84810406127c3c1878b0fe21c52101c475083a16fc00284f282bf10742df85e9000a182203cc4d10e62144a006c079001a24744338b11000e003403c891d10562214433875d0c6a23340af8203102e11f43fe87cd0f2e1e64256884c8f3312142438635164a1a9c18f82bb03c62de2256c0ff05360a6421f83a5873a1c0a0afc82b10ce1d7431a88cd0406205c433882b0eba18d44668b250ffa1ffc3cc87970ec21bec353803f10b6103c58984a10cca063c0af832302c60af442682d10fa62e941958a8708b6122c14d829900361c0a101c7fd0f9a1e5c3af87270eba18d437580cd054e06d40e0887902460dac26885170a76216c59e887e82472e242134079801a1d7436785bf024611f424087b71056221443880790406116c083826708620dac42d824f881e2c120bcc4430959048e006824f0f6e23cc40b879910561d7c393875d0d9e1a9c31a8007088600fc42d840f137e213418f82bb057a03bc21d843d07260ffc24c81790246030415381b5038207ec0fe88790b060e944fcc51713f126fe22182d101fe186c1a1812891f721fc251887891e720ac3ae8635164a274c43887fd0f2e216c43bc41d0eba1b3c31a8047081e118c582862b06d61afc2188aa1101f03044df47b7923a0032127c00d0eba258c127859d1109093e006875d0d9e1a9c31a891d1056093c40b87b7109a0c7c15e82bb01de216c2078443135210b4215839301820dac1d281fd054d1ede006891d049e102440b472f87be1bca127c00d123a1ff43e687971056112c20e87610df61d7c393875d0d9e1a9c31a87090eb6274c592824f109a0c7c15e82bb01e6078c568885b160a0f6c379424f9056296422586ad049e2c944e987fd0f9a1ffc3cb841d0b7e1edc3978b670a2e175417e891f05ee0f445cb47b78ffa1e5c3d7c18b16a5093e52c85550aae093c43f472f8ffa1f343ff8797083a0c8c37983d107b60f7c48f8b6716ae17542ab88790a7621fa204c443085a03642158a5901fe10f41b1829900890926205851d0af108865ad8b5705fa187203bc3a916862c12006c077001a088444285bf158a179400385e9140a21fc3cc85550632092414d829908121d1a124c24f05360a641248746849f0a6c14c824f0e8d1bc62df863d109e1e742f483190c350b0e18c87d28443088430280068443003403b822105851a160bf845e8587001c2df85e9140a20a42f2863d103e155418c82c30b7e179431e881f0aaa0a6c14c86e308130e7421f82c709c50b0e204829b05321b8c124cac3073a126426d84e3011a05e41618249069213b42e6872e88130a6c14c86e3049f0f243e78515049e08bc0fa87ae844301dc2df800d0bd20c6431e84090b3a1ce43a089750df623bc59282210ece1ea43da864985a2186e221897884432ba41104591831e18b433343eb808e0faa2bdc3db160910262d0873912ea23bc3a086fb0e7e1b445a785bf0bca17a4502855d0c862964574897513a625ac19083230caa2b4445883d107b60f7c5828b570812215a2b0c0ef0225106e3ec8b2d0fc9046e08d87a888131fac42c891f06b9099e0a980b701cd08862df85e50aba17a419083230c5a2a5c33388d0801b01dc2df847d09020034415888510e21e643ff845708b601e42f3855710fe0f041e4891f0baa0d74451838b02a610c2101c48110e211f42c88817088612b4085c97515ed01e623e848110e2116c09687fd0f9a121424385bf063e0c842f186550b22213403c82ff050e2c9434e86970e4e1aac101857a80f31ff43e687ff0f321e5c085869d0d3e1c9c4b28079019206344d8885a80f322c45b383d100f1042e083845b0ffa1f343ff87990f2e274c4588ad107a2216c48f80470baa145c5b387250d9e1582006c48100ee10742df800d021621ca07bc1c110f5)) (q (ReplayFast.packedGroup 6 0xe07b8003000a11bc4114005800603dc002810b0b7e11943d687770fba046c2f488df0bce11f4243855f088210e44678637073a03bc33a80bd0dc6066414c81e5103e0b0444c89450d49046e3bb87dd06061d743ad8635128a1ab423a85cb05ee0bd411c84730a3614ac31586130c5e19b4330868d023604cc00480a9038e0aa208dc07b0452298c0ce86628217001400180f706060c7c40f82d3023620241d1810a8237000c00280f7020e046c23e84810c12209208dc31f103e0b4c181810b863e207c190832306321eb43bb87dd0b8e16fc239847508ca2094085875b0ebe251439385cb0a662bec3b1862f0aba1a54144858082171de42f28a050aaa20a414d8299093e1e9a001c0f7000a000c085846f02360e5423e85bf08ca21843a1847516990e5618185bf0bd21d743ad8635128a1ab435884750b960bdc17a823906e611cc23782470a2e087c31586450a3614ac43288631156144c1e089b3036a197a08dc5bf08ca046c2f4846f06e616fc23a84650f0e1ef454c411b86e611d4181875d0eb618d44a286ad0d62235459285cb05ee0bd40db8473097d042e18f810b08fa046c237874282370dcc1d7811a82bf262c152411b88ea178c242847308de126c3c383948217042c08d83730e92242c3a78635164a057c1d7c46f0f790dce23787ec82bf11d42df85e5060618d435884731731046e1908323060616fc23a85cb08e611bc3c387ed0f7a14cc57d86130aba199c2f287610df62342085c32106460c0c2df847502161d3c3a486350d56242c35888d5054a2c942f281b7019a1fb43de8a050aba195457d846916c1042e2df847506420c0c2e5847308de11943c387ed0f7a146c2998afb0c5e157434685e50eba1d6c31a86ad11aa24cc3784003800a03dc18185bf02be11f424080030882046c4088b2d085a211c060831f02160a9208dc4810fe21f043c58485090e16fc23a8a990bc60ebc32a874f0ea218d43938715164a26b2001c48709020c0c2df868506e6046c00184750e9e1d2431a86a70d560a9415e82f7015203d44a5816882372db4220847d0236106c2428487060616fc2398475085a030431c85e70eba18d41524639860616fc2af88970b621cf42e5874f0e921d4c31a890b0df61ac429386388e7b14cc295899111610dce220847d063e2db408d83728d6300a401582a8895b14c42bc4373863e0c6453284ad093611d4239847d0836178c242865515f60dcc3584651813616021cac65515f61c541b9c2870a661a74393857e82bf03dc00285bf06e6057c1ca86510eb625143dd84651022111c49b46518b7e17a431e800501ee0dcc0af8395063211943c68811108e111c4bc43af88ea1f0c23984650a661e2c3f88afa872b0ba4232881082bf0c0c1ca85bf083a17a42f2855d02be082623287c082bf057c3298635004e11943f8820882bf11940af4373800a03dc22583730ca21d6c4a2873d0b7e112c45a85bf06320c7c1d74763813a2b4239ec5bf16da0c7c45a46518b7e17a431e831916da19443b387a50f521f4c3da46518b7e18f45b685e9063217942ae84410ca229941d7874f0c6a1cf43ec87d30fc91cf618c865508ea1ac2378c2f9036e08a2358ca6508e610b425680c10a4e22c21d7c4410b62299418185cb0a56139440983af109112b63bf83af0ee51016574859109410dce00280f706060dcc1cac75d0c6a256a1b9c00501ee16fc31e83730f6a1eac1698441126e1f121b9c00501ee112c2df85e50aaa18f408383030f560dcc55b884909ca250c1c9873d0a2e2ab42e543738b7e17942ae87ab0bd21074169815f0ca618d4013820912721fd2161c4e510ad082632a84730e29057e19083230b7e11d418186f90e9e2ba42e58633072a11cc299869f139a259401340f7800a001c07b8603105903de002800701ee180c43487f30f3620043e8815f0eba194c104885d167e20645af8799109d08263b086fb0ebe1c9c3ad86ad0eba1a9c3cd88010fa2082440c82e9058600fc42e840f08da16042508471050a0a1c0c488b1080a0c8c0b18445025203fc35842c390321e6c40087d10b7e15542ae855f0aae2204161803f10ba103c23684a108e206242c8816105ee0bec17f821f088a18bc28a81290d1a0f2407c822903321c72104c75d0c6a1bac3cd88010fa203344e982a7036a07040918b3910f5057e3cd88010fa216fc0af8487090a082440c8b5f109e0c7c44e8b511705082624284870f3620043e885bf0412179c2af88970c2a1b2442e840f06e61b344ba8b4686e7011c2564209890a1e6c40087d10bc6195442e840f06e5057e401879b0f3a20043e885bf0bd218f418c884f02be217410487d310311a2e07f84450251191e20785808af713945c744ad960a0ea41b6839886e70dcc20787250b020a1c5894209881e011c2df85e50aba195410483738c6a1b3c38a837316090826207872516260a1c104858281ef12b434588730f3a001420e80070af6206422382e90de21d7431a86a7007e26fc2d8884f063e139407b88190f36200459282a70c8e030415e8b01024d1bc600284ad0d1621cc2bd881905d21204378457b8f3620042bd875d0c6a274c592887710b915ee240879b10021f4420e85bf0bd2179419183210aaa157430a86550d822174023840f08c61c5434e867f0da20ea42bd8aa08e2b) (ReplayFast.packedGroup 6 0x1b4448589651066011c20783a9160a0d5c1b583db06fe1af421880c1022e12742f485e507d61952002c003000a20bc02587ab10f9012e4178057110e0c0c2dc807b0d3a1a8436887550b9611bc4358517100e1e84085881b088e10b421580d901c20e141c3870100da0734025410b88de20bc4d7846f10d6042c215407b80f6048e237886a80f720bc598805788de119427b8a20800b000c00388890c060012025c4e509990016001882f100a1f543cf8887000a21ac2ce873912d625d4025887d03822dd4153858b084a12f2025c0031112001402588870b3a1cdc39f86d10e4e1ce43568975122a015c4354075881a0f742bc4057905e11f42578057169e222440388050faa1e7c3d080750b862b8c441853b06ba0bf448f83d1078218bc289850f08ba1c5c10f8555025a14e4179817116cd01d64178057169e20143ea879f00f601d44418123054a0bf42ea4075900e20143ea879f0f420d7417e891f05460a941e881b5018e24445ca84d10d1e0d841b5807510bd01ee41788050faa1e7c28b853b110601ec091c0c7084207f4255868e80f7220c25788050faa1e7c153812308da126c589841f0c5615e42c186c50d1e1afc1fa820109520df41cc83a88097000c003882f110e21ac2ce87370e7224544ba873f0e4e1d044b286fb00961ab402b8b4f100e1e84230807b10ea0bf42e68311123e0a8c15281b7018e08842e188830782144c287845708be09e40bf848b003208ba110c8050faa1e7c0fe88830782144c22f821f025a0be203dc35d1106170c3568975122a015c5a788050faa1e7c2ea851700f6031c0fe84ab08421b7a0fec46d084218ac34781e98952183a03dc5c300ae2d3c40287d50f3e0a9c091841f0d1e2c4c332885f081e12842bc818f09f605940b082fa809712bc02b8b4f100a1f543cf80cd138e0a9c17e8123083e11b41ae862b11061afc2e185d50d1e145c254837d081e26c42bc818b0ab2156c5c84005800622244178887000a012c03d847d0006221c2ce8737114a07a440d8443165a28e442841e98006221c001882f0b3a1cfc368810b020e11f439c89750862030413382a505fa0d7444185c308b621d423f84831655012e0028003110e012c2ce873912ea1cfc36887370006206c452882f0f42001c221842d085603041b5803f10be0a9c4df840f075621440fe82ba8097000c41788871112012c03dc87d0b3a1ce44ba81c1054e03044b5807a82f31a8c441404b8006221c417859d0e7e1b4439c89750216012c17e82a5018210c2025c003105e221c2ce873f0da21ce44ba89d3164a1d0437d872700961e7c402841d0e7e1b4439c897513a612bc42f840f08c6011c08dc62b0d7e2a82025c82f0216041c444841d100a1e7c43a843106ba175413388830a2e151422d845f07f60f341aa87af105e20143ea879f16ce156458d40058006221c417859d0e6e229439f86d10e4e1ce44ba88050faa012c0b8800505460a94060843106d6217c20783ab0742042c10081fd07e21604136807f0c5a1ad43278329057e029c07a410b86d6093c42f40058006221c002804a80f7189c110400585e20c0417e8171000620bc2ce873912ea001440d807b10fa070415380c101ef110c216407b85e20bf40b8859d0e7225d439f86d10e4e22241ae888300f6206c23e888902f221d2002c003105e167439c8975164a25ac39b841d100a1f543cf800510fa070411c82a708c61134061862b0d1e129451b4005800620bc2ce873912ea2c9439f86d10e4e22241ae8883000a01ee23f8b288097000c417859d0e7225d402582a3036e2d6c43e82a5164a1d0437d87370e7e1b4439386b90d5a1074402879f152e01ec07b85c508c618ac31786450d1a034420c80a90d1e0be422a826509fa08a207bc41d1112201c402879f0f421cbc37983d107b2247c085857880f725d44178a97054a2c9440287d50f3e041c06180050b8a118c5ca84170d1e0d84555404b800603dc18082fd105e167439c8975164a1cfc33f872712d61cdc20e8889100a1f543cf82a90096220c1ae85d510fa145c0e08a6f044215e425d862b081e129435f837a80970bb417782f1060218a41ca846302362c9c31584510c4a19d434784ab09ea183c5b3857900f60c740b6840f03d218c402582a104090e5639786f307aa1412154c00301ee0bbc178830105fa20bc2ce873912ea2c943a086fb0e6e1cfc39386b912d61074402879f021621f40e082a70472118c31580590c8a1b74068800b08321a3c22a84a307de0ee211cc72f0de60f6c5ab410b84da206c18c8889100a1f543cf87a106ba220c2ac810b08c622c444b831d0c922142085c81b0632222420e8807100a1f543cf87a10e5e1bcc1e883d90baa160c2a3828300da06541a482d1080a0c7442840f785da0bbc178830105fa20bc2ce873912ea2c943a086fb12ca1cdc39f86d10e4e25ac444841d100a1e7c07b84630c561c5435f810b10fa070411c85d50a2e15e42078a748473107441788050faa1e7c1368239112e05944bf84a1008e15dc53a4239820e0fcc555410b900a1e7c231862b0faa0d744418b270216046c228868f095613d43078b67018605b4318411b8c521ae422a858f0a11042e40287d504da156444b897f008e217a07bc3010b3a1ce44ba8b250e7e1b44002c41d100a1e7c37983db1301))) (q (q (ReplayFast.packedGroup 6 0xa34140400b802a004c008800b0067182438e400b802a004c008800b0e5200cc04986fc8067004400a801300161ca433482930dde1e840018011002a004c0058729059e151c38185a30e7e1c9c031802f006607bc10c821509ce0a0c14687910f0a08bc20785830b02145c28c85550a221bfa049c011002a004c00587290cd2151c38185a30e6e242c14986ef08fa024c3d080030b7e17942f482cf0aaa0c640f784e3086e0b2a049c011002a004c0058729052617fc04946698526005400980110a8e1c0c2c987a10bfe1bf4049c663092e12542fb8573012503164e786e0801700540098011001603c43ba80c50046110c53240c5818a00540098011056e11bc38e85db8aa2174a01ac31f0f41002e00a80130022151c38185950d621a1439b88a5057a09a400586f5002a004c00886850e72245452c8789082a0ddc213846f018e1c744c9877c8017005400980110d0a1ce401a80310f0a103c34c803500661e4426885170632005400980110a8e1c0c2ca800b00121dbc3b3841509ea15542fb87a1064e15742ab85db0c2a19a436f46b194b21e24062c0c50f420054009801108de17fc38e40c5802a004c00880350062031434cc4310045031600a80130022151c38185950d0a1cdc4858739122a0adc2ec86050aa2105406284270baa1a6428b8b090f220d743ca84f509362812062c0c7018a1aae3be877505ba1d3234cc015002600441bb86f48d170c9454f88c28d0b005400980110a8e168c3814663865e1f2a32fc015002600442a3859d0e0519560e086168ca306040904649819a246c152460994b2182231cc6190eb9183e19885f68a8f183c3be86390e9a151c3c4801500260044187846f0e3918e630782df0ef918c625284a71159183e0088013002a183c38e86030c61152e0e0854b054d18c631885ab002a004400984450dce16b42a3878914ce1e44066860f0e3a18e43248779053e0b5c14e46498f0a0ebe0e083ae8c632dc43c285470f122d54066801100260054307871d0c7218c41d7c37711a60a9c2c783ae8c731c3c3508afd054916be17585ae8c63070427487788c37111417485b08c1f151c304c46f0f1117362b48ac087f70fec22f40fb806200bc0c980fb02411686018802f0596048413e8193012515460098011061e0a722a3c44114c914e60e189ee8a1314fc29e806c89fb01a4033855089ef245421344f58af224142ce44bf83aa133224fc96b0e450dee1e9837a88d30c1c29b85ca88bb129c36f442582f60412134c2bd04d20afa210c1ef05ae086220fc0c30549106e00c801b008110661b5842a8463027404b8230880b070458643ef8b4222ec1524235833a08d411443eb833e071a1eec52b0b050f66295857887ab1acc3aa43d186c60e2a1dcc1c114490ebe48b842687471a8c4c78a04872b1c9c2bc4361806e00ec3e281c104090d5e04e8650864316fc19083298abe179a179c54512a50bc612981c10fe901de1808b1680af2c9446682a7115e2732003c04b00f6001442085bf0fc21ec43bd881d000e015c23e8487090a20cc20782f100ee18cc30a82a10d921d3c4a286cf034a2cd440540778abe0a1403b42f1881e1214243847d0b7e1f843d8877b063e0c842f188310c662554405804705421d3c3a886cf0e4e2c141d4857906d60e4c28b852b087220e42d284ca854309b4150405780f6001402588410b7e1f843bd881d1066103c01f80570bd21d743ad875f0d9e2514393826d05e615e4298852b10720bc440582e9088a24da179c5bf0bd21d6c4a2826d0ec21bec3ae86a71066103c3f087b10ef6157c2ae812710160ba440587e10f62128423a81890b221a2c0b18ad6824f103c23984a108ea1a6202bc0051082207403d804b106600fc20785bf0fc21dec3be8319063e20c416980570bca1d743ad875f0d9e2514393826d0af214c429582f1024e202a178c40f008e2c141d4835708ea11bc177c37f0d7e18aa02bc00510820c7c418832106460c6440e807b009620cc01f840f0fc21ec43be855d0c2a1b24178880b008e0bbc02b874e85e30b4c093c44501fe1a2c093861b032a0a6c07642ef8b7e09b419087b10fc20c8c2ae86330ef60a82176c2870b050aa623a8afa854311d423989cc84db0c140fec5330b9506de12185ca80f70014003883f0c06012a03bca310bcd015e367807680970014420804b03fa20f441a881d0b361cdc48588a50e7e1b4439c86ad0b7e1f843d8877b00ae11f42408487090a20dc03d880b036e230c2ab883b101616fc3f087b10ef6115c1e3826d10620af456f80ad12d109b63f1877d05a21f4c1968b86836f1f8c3be8319063e270c418407b881e041c02384490ed20ea202bc40f0b361d0437d873712161cfc33f87270b7e11b42f485e508e2015c2ae8afb050e2b3412185828097001441e881d009607f42cd873712161cfc36884ed081e01ec2078841020e011c58283a906d60e4c136847d090206da136c5bf0bca155426d424f885608e61b2822187c20e2a0fec005106501ee002859b0e821bec39b890b10161ec4420807b00ad06de41b810b88b6099c218404b800a20f442087b1103a012c40588330b3e1cdc3a0890b0df601ec207805680f700145b1884080af16fc2f485e509420c8c190855d02921012025c4af083a21042df87e10f62167c39f87370e82) (ReplayFast.packedGroup 6 0x1dba32cc4af0856017c1c58363010210f4149838c8ac3245c3f784af00b6017c4a58733085a24cc3018561100614ac04280830102284c02f84af0e66028404f805b14c61e7406080e706d627fc46187df03822cdc5ab45618fd6103c02f84af122e1fbc4a582df142a16c43ed84e90fbe011c531879d01820dac1c58b05073a1b5421e86590ac1252e48b89de924f249c15f4933933225dc0734733803e1cca48fc05b00be298c220879d133a25dc1c5891d803e039a48bc6570c06253c3ef80850106020446b8a130bb2028c050891706a60bf43f580070b0e280248bc2e90fb603143f54911916a116a479c52f139922d6040805b116a23be041805d045d23462af85809187017c3ce844114c60e2c1b1843d143600ca45dc0c1054a038c3f14745870a1d1245ac01d027922be27285ac9153157c1928a1091470f244f04899928e172a1f4c3e907ea15e2446c3c908ad21de273888e901f164c34c47f386ee241a3e9c0f3031604523e7c9dd1005127e20783770af2127c25c47cb81c610b23e1c1eb042d1eee27385528f6f0c4c3a147af8a3213fa110c89304411c7e30a871e84c3098419447a784fe0ce404785748f43123c09d845a8f3b11042154799882e2bca3cac41100250c563a183150ba51e460f684dc8f1b14d433547898bfe2614307877d0f0f125c3c2c3330bf1183e2ff85730c1d1dfe23a847304da18323bec7e70032005c00d87288ef30a5c14a86fd05262b041f1836506ce138c0fb8a270aa500b6016802b09811dd625982a28ee3167445e86a28edf0c7c44e82bb0aaa26821fdc3fb08b51b9e3ed80190036005c373433b85fa0c64051809f06760cbc3f382a30b2a0aec0da81c103be08543ef45a18386168220dc56709b5002e005841a85e7002c179450980161422320c00b0c810f5e00583d68ed3002c570408980160222043c00b010d010600580408ecf002c3d3408b8016022a021c00b0085011600580448e9b002c4da47478016247a036c00b00d91d0e00588a2868b002c021804509be1cbc3a383450e9a111c2d287550ba610c40ad87428eab0f941c54395872a1cfa3a6c00b0e060d1428b8043008a168c39f87270dea103c52184e28e8f002c1a28043008a1d1c21884c309bd1d1e00583450a8a1bc4045853b079a1adc179808702a6056c22f85d30bfe12623a1c2af01cd1c5e0058716868b17541a285ce8e7b0f841e5424d849a08ba397c00b15791c5e2208abc868b002c187833d068a1e9a38ac15502791b8614986e08dfb002c3a346f180160104022843e8d0b155434246e3849608ba370c00b132617fc30187030e521c042df8593008201142ce87371216266c31e46ab80161aaa0abc157069d1ac62ca8a688d57022404585750e8d1a3e2b384e28d0b1b842ce46698aaa138a331c2fb0cbf06840f2464f837e06e4454462d8ace17da2edc5cb0b1612ea2d0c469060e29aa2a8c9750e69152e247843a8a8f18141a6442186de129425e441583be08621dbc6030b590c9e2748420864714ac0fe416782ca059c2f442b789c610dc2fd41fd8b72172a0f1c4150dbd057e33681c681f719d40f240cb8aae293a062c0cd0a9501960af85ca80c7165c19382bd02de17a2030c30703f900d62cb832701e60af2019c4e90b6100961ac83b6802b124c22b40138b3a1a3c39b401184e60a42005c011002a004c0058729006619a4012877500220054009800b0e520a4c01980350f4203fc03082d10dfa198c20185a080c3004400a801300161ca414980330bfe198c2fb4035804a1dd452c87890d0a1cdc4858015002600442a3870300161ca4149877100c6018403285d9000e16fc16a80fb111a00d451d80c50bc900d600880150026002c39486850e6e242c01785bf06420a4c37785d9000e1ce44ba896b0aaa157435886f1131100be2df802e804b29643c486850e6e242c39c8975002a004c008800b0e520a4c3778033019a274c15382a505fa09042ea85d30cd217fc3d085bf004a00be1918a9a804b004400a801300161ca42df86850e6e242c19085170e7225d44b585470e060a4c37780330ece00943b184f50aba1ac4584400b802a004c00885470e06165432f8737114a00d415e87710066176c077843f03c61e8400581630726032c15d890b0e7e1b4415b802f021a2bb43c241e38bfe26da005c015002600442a387030b2a197c39b88a5006a0af43a086fb1216078c3c282b7081e27cc00542b78aba26320f1c1070bb6005400980110a8e1c0c2ca865f0e6e229401a82bd01de10ec52c84488017005400980110a8e1c0c2ca865f0e6e229401a82bd0e7e1c9c005876f0ece03d456f864f0f0a18b42078031951e1602017c7750ede1d9c018802f0312164409081e305ca1de2065c14f00660adc0098015002215442a387030b2a197c3a089650e7225d40a48a590f12032c152877d0e9a0b6c16e86e30dce045c02387848197033c06586aa8de3139c3c846e18e6e1b76485889c8d6b17fc2fc46b18ede1d9c44b863300161dbc3b380250d62050c297852d0d1e27345c980cf0d6706ec15346b180161d9c01281430d1e12ec0dd8b928bb7005400980110a8e1c0c23e85950cbe1cdc48585db0f4200d434cc5bf0bd100d62ed80348c1312341e545db8c120adc2ed80328c1317fc019c01500260044019409383da)) (q (ReplayFast.packedGroup 6 0x25d445284f881d317fc4c940a58fd604ac3ff80a504d21f7c02381fb01d214ac0a6880283f709a43ef8005100e180405180a101060204042862d06a21fec16f8a13038229741dc40e982561ffc13487df000a201c50e87e70c02029405180a10632053440185b903f60ab43f182df12ee0d4c17e85cb0e9e1c2433e86cf13b603a2134c00512a2201a074c14d095e017402f8553000a201c09587ff0c02103c0528083008e0ab410283a90fc60e4c4bb84e301d22dfc28841fb8b72103c3d280950eda1a7434b8635116e1c9c452874f13ce15e415d82b908ea098c2c380f108e61dfc25d84b906de193a0a6c005100e04ac3ff80a50106020404288d712a2284c3ef8047038224ac156412b881e02940028807025617fc2d187390e7e1cdc4ba8727114a07ec2bc85550bee0c64197814c83f702140418081000a201c2ff89931426145c28c85d70ff60cec316414d8fce165415d412b895e16640a684ed0146027c02e81fb0fce07bc09541fb84d21fec2578599029a13b40fc88030a56103c2ca895f0ee213d439f83750ab61c9c0fd858284d312bc2cc814d09da200c295840f000a201c13587e70b2a257c39f872709ea160c131826884d7159c0f7832f056e24a2134c4ef0a56103c05280050b2a257c39f87370e821b4445289650df609a41d483f30fa60cfa134c4ef081e167c15f414d900614ac257805d00be154c2078005100e02142d1873f0e4e1b442bc85830aaa098c26d839307520e8402383750fbe26243f3859503f605343fd41fb812a1db4025823b08ea1832052c1df080a137413487e70fd612bc20784230e4a07ec3ff84ed0b2a168c0fc873912d602943fd8519009613d42c185db047609ac0f28671083f1a4414440a583be0014403840509c6021402f80a50a2e0536287851106ce0f2c2468910814b1fac20781df080a138c1c982690fce07ec3ff85a30e7e1b441d0837506de1ce44ba896b095e137427681f90b2a108c39287a5012a1db427a858304d605340c6839d0bb6079433988b10c1608f4052841f0d6e0a543f145db894e066c25d433f8f4a02542b0414d800a1fac13487e7081e108c37c872503f61ffc0ef8807080a138c1c985a30e7e1b441d484ef0b2a13d4135859f07420dd43a089650e7225ac25784dd09da1d3c051809f012a1db4250811108fa0fa40a685f50bf6159419f85ff0e36085440188b1036a0c142ed459f8f4a0254079810d09420fa42b0c71f0ac913e600288070106020404285ff0c5a264c2e9833b142507ee21187250fd6103c0ef840509c60e4c26e84e90fbe011c1d486cd12d607ec00288070a2e14ac3e741fb800a201c0ef84dd09d21f7c3f5840f095e160c0fd8b6f0c02247c3f744238fd6103c0ef840509c60e4c26e86cf12c60ea42d1804713da1ffa202c005100e09a43f584af0aaa159c3fd840f094614642bc87250e12258c20289d10b461f7c3f788c30ffd1016251840f0e121b3c4b189d1160a168c3f7836b0f3a1ffa134c7eb03be001440381070106020402d808504d20a4c47c829b1426039c06282ad0fde1a742168431116e276c1b184e2855b070400288070e6a0a8c40182fd0bfe174a134c1df095e028c04f805d0fbe04ae149829903ba1882025c4a30a32185a002c5610ffe02140418081055a284c2c985d9000a15843ff85930b3e1cdc485812b00961f6c39c8975010a020c04082ad1426274c01785bf03f2229435687a5012a09a43f3831f0c7a227415e82bb09022a7c44b86370cba19d40b4866284d315843ff85930b3e1cdc485812b005e02140418081055a284c02587db0e7225d44b584af0f4a025402e876d059e278c0da81dd0fd60a9c21081990642030c44d412b8b7e04a624284f8809716fc042808301020ab450981290fde041c2cf87410df61cdc452890b0e7225d44b585610ffe164c3d280950eda012c3f38a9d02560b943ef81c1054e033c06384230dbe050c325866501ea063c134897b112d04ae2b087ff010a020c04082ad1426167c39b88a50e7225d42c980a30142027c09581b503821f7c10a81df05760afc18c80ef06922a34090404b855a15843ff85930bb212bc050809f00ba016c16880ff024203b400e804b03ba278a094c443025104ae05180a1013e1ac415382fd01820d2450f81208253167c39b88a50e7225d4042808301020ab450985610ffe164c050809f13fe1f9c09482e5080a1f7a094c0a30142027c094812b01de22ec50b82bc855b15843ff859312420ab430ec2930fcd0ab632b82ad10061fec29084a30c3a1fbc4b585610ffe164c30b84b901d2106232bc5610ffe164c2cd87371216195c2aa889c8caf02040418085055a200c2328ae70cae145445a845e8cb3007c09e4657855a200c0408083010a11944518ae68c3b0ab432b459f8ac21c1a156c30f0baa15843ff8593055a1fbc050830f014618741a4859f0e6e242c16687e705b61f7c3d280950eda19640df889d005e0c845c246598a2e15843ff8593055a1fbc2cf873912d62dbc3f5461d8bb2020c040861c855b0c3c2ec80a30142020c04082ad05ba0d2430ec29306710ab618785d90c3a0dac156461d8ac21ffc2c985d90b361cdc39c896b0cb20c3c30e84c1036a1b54156c0a30142020c040843105260ab452046d5914a242c1878429056a0b344f087e706c6) (ReplayFast.packedGroup 6 0x134202ec91b0545016e18f82ba800b027c00287f700ba017c03d80850712016c20284c30a9e020e3018b3a80b7021404a80050fee01ec27284cd00b6020630185ce80b7028c05080830102017402d89e111f206b40ec82e7062e2902042c07b013e020c02e802106ca02140a686031006039c28d8a2d0ff5021604f8363012a01ec00287f70106021420280bc829b008400287f700f6017427285ad099a0b7c4a781d8817b15d44a1409580f6027c05e801f00420d9450e805d00be23bc04a84050a9e03a414e409591e2144c04a40bd80f600143fb8601013e016c02f838913c202f426188f1029a16a421680b9126502f604f805f16760e2204ac8030ff6146c073407b813e00143fb807b0fc602541c289e0812b02544f48802812b025405e87fe812b1ffc4038309100e1ffc2c9807b0fc6103c3c1873712c6242c04a880301ce14c42998550812b00143fb830f06ba108a03dc7ff053e025440180bd100e1e0c39b890b100602f440383090b26020c02e842305c61554288822f067e01ea171c7371216200c05e88070b26201c44e807b05c61f9a184c517080a1fec20787830aae0e5205ec0050fee027c1b588f1098602f42aa840f0b461cfc3688a83074102f628b8a2a812b1ffc05e80e70a2e027c1b5840f0a361fec20d859b0e7e1b441d08393012a1554288808300ba2dfc2714095881e027c1b580e70a2e146c3fd841b0b361cfc36883a107561c9c39c89750a6614c404a876d0b9211d431785810d2a0c244fb82888837021402f85950fce0cbc2b385fb0a1e224c3044309872600143fb82850fbe139c20d40bd8ffe039c3d280950eda201c2c985b30b361cfc39b89630e4e242c23a840f0a6214cc09484f9139a121c319826111a1027e18480050fee017402f84cb0a2e10143fd854f0b3e1ffc04f85a30e7e1c9c27a409f800a1fdc18484cb0b3e1ffc2078517099e06d4050809f010602040428a130b461ce439f89750e4e15e42aa84db09ba0e740d486b71642083405e80b9024210c43ed8a030fdd167e3ce87ef000a1fdc18484cb080a133c0da8083010202142cf8a130bae26f43f38951100e15d426e820d0b621fec2ab84450fb6033415386dd0d2d175e00287f713f6133a2cfc05d00be00143fb83090996101446b854e89eb2cf40748806880b00143fb85170a761012184c0050fee0c2427287fe86131864184440581ce200a184c4050eba145c27a88030a361fec2998531081e1d7427a8803000a1fdc041805d09a215444038567061214422a8c0830102021427c847d09022ddc57344f98eba16cc09485930df21e9404a876d08ea12842f288b102ce2d62094c593025113d600287f70b8e23c4403859308460d7418784e700f5108e47888070106020402d808500be1fec502848108fa2b9c22d84570cb20f32202c7250d5e103c0418081010a039c2bc88030aaa10143fd8557100e17fc2d185f50bee174c39c848d06320cbc2e182fd15ce0bdc3f382f508a6165427d86de880b00143fb808300ba14ec28884d1061306ac11742e3800a1fdc051809f09ce26ea15cc5b9128e2722156c5b906060192073c0e713d10716171897081cf0ab400287f7038a007c1c28a2700b610ac218844301cd07161568309057207bc3f3833f0d6e00143fb84e708461ffc2ca8405038a136a211c0b914c51016156830905720e4c0f787e7067e1adc3f5895f0e7e1b4420783a106d602e421842b9867e1adc3f580050fee139c2e3805d00be137426f85670726153c20784cb06d60ae43ff8a490b450ae615c85ef16750cfe00287f709ce028c04f81cb0f850c2640385b3055a020c0408085067e284c202801f00420a744e489bd0e9e0c243ff440591f229343f385970b66020c040808513920c7c3a4846512162b9c4e785e8867f00143fb89e1070a289a15cca63016a233a156c0050fee171c02e805f055a0ae447c8299148e0a4c1c2845f03b20f242a784d08573020c040808508ca2b9a156c2ad0ffe1f9c2ca81c50b720ae20e2c555038a13d215cc08306760ab43ff87df0fce16542ce8737114a1cfc368872709c60e4c3f582b9081e279c1d481ff057e05b415d433b836207da15cc2ad0ffe1f7c3f385950b3a1ce44a285cb08ea1cdc452873f0e4e1e9404a876d04da2d9c54f87df055a1ffc3f385950b3a1cfc393809508ea1e943b68b6708e622c40408083010a119457388970ab21fec526830308be228c3f142ad88820ab215bc1df12450ab600287f7126e00143fb84e5055a18042d542ad85be0b4c3f3880704d7165c003412b85d224da052c60113310016002880702561804052426985d600ca052c12b014a1f6c174812b014a26543ed41fb921e0a8a095c005100e04ac2ff80a50fb6020c0408085100607ec509826905ca1eac3ef4269810a020c04081fb1426200c29587ff000a201c05180a100ba016c18b85b9060609a41a441fb900614ac3ff80a50fb6001440380830102021416e81fb0b361ce44a285b90b96119417e8ae70be62dda0fdc5950c3904ae3ff80a50fb6001440380a3014204ac401852b03f60b741a983510b720bf4134c32f0b961f9c3a7859512c107ee04280830102284c40180a50fb6053417282d10fbe1f9c2a889a4829b028c050805d00b60c5c1a9412b895e1ffc02e805f0b9e15342d187390e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba2447c0150b2e2132403c51911011f0e00a887d0ee2220a3c4c7890f85200e13f82770a211f0e3e188888e0b1c1445b890b0e7e17a43ffc59d110d1fae010838900d20f843f587fb830a05f422c47eb803a04f422f47e7885a1f7e0a9813c87f7023c04887df0fce023c00e849108ae0fec1fc813d02a61faa3fbc87b0d4622023f5c7eb08591fbe0d884e28fd7240c221829907191f9e01087e7077a0e223f3c091011e227c3efc29906711f6e36a85d48b3f21fc43c859f11091f0e2d985bb11011e262d985b5110519c641f831d88de20d2160c59705810c6e18d831d112d185e0ea82db0569165600c87c28b270054295861687df0fec52d845e80eb005421880c107dd005603a85950fbe213c2c988510ce21f9c3c483331502212c28d88430b0e16143ed85fb08ca1c8c2aa88470c5213fc1d680148fb7103c1998a7f0af11e262c988510ce21f9c3ed88450efa0e7c3c4884f087e10e4221809f08ca0fec42347e7892a125c3be47e3852a0a5c02247df8b261e2442847db8b2621443c4846f109d1f4e0f580ea8f9f136c27184e703ed1ebe27381cb11911dbe14b829503791da60e882b48e9b10e421d839f01fa002a383c4430f9519c62ca80750b2621443c4884f00ea16542c988510ae619c453e8465108d19c62c9859500ea0cc4428413189ce1372097c12f026117c6071842e8bdf125c3b743378b0e2d9219ac29b05320d1203ac07503cf046c24b849503ce17bc04a81f3853607d414c81bd09c5079e14d8a0d0236123424a84970aaa15cc38381f30b461cfc39386f5081e1ecc2bc8add0a71046e14d89ab03ce17ec08d8299037a10fa0f3c335066e17c40f98571012a022c0f382c909c513de18182e307aa0bda1cdc299010d0df647885d306260bca163c0ff05a20b2a124c3031525079e1cd801a80cb033403241bd873a01120a0c519093d046e081874c81d7139c26f40b3873e0cb419587ae80eb02cc20e8593100a0a4c420879f01d6206c08d81bd00ea217c0f785a3105e1ce439f840f008e1a0c4ba86d10756274c1ed8140837b164c56c839d06aa0a4c420881b083a20143cf8103058e137c27185550f4a220c42f85a30e721cfc20789750e4e1b442bc89d30492147c28c862b10fa1afc273837f160a20ba08dc59315b20e741498841016603ac40d841d100a1e7c2ca81df09c6155403a81030f4a220c42f85a30e721cfc20789750e4e1b442bc858113a6092428f851904be273431586710d7e079c0238aa080eb164c56c839d09c6155426f82990526210405980eb10361074402879f0b3210fc42f87cf0b46252439c873f081e20bc27689750e4e1b445828047095e274c5928075023505060de81c1023503b6363862a81d703fc3ed89a88167164c0598ad9073a03ac40d80ff05a210fc42f847d0fa600fc20781210b4606243a086fb094103ae2c98ad9073a0d544358805052621043cf85990b12041c06680eb105e168c39c891512ea109c4e088cd164a0f6c31586bf06fa1da42248a0e81d70a4c2c98841019a2b641ce8589111e217c27385a310fa1ce41bb84f681670a6c060859310d60a4c07580ed01fe050442f840f016610fc3edc39d15b102ce2c981070faa201414988410f3e162423e87d3105e168c39c8741122a25d437d842717422c9423684a116260db44e68665115a063c0b1816101651f4e07f81ef12920a6456c8aff0f9f0614201827f0f87005c00d87008edb07e43b647b7820210fa3d7c0190ae11e962b58569001519b6336862a8eff0f243104571873a0e7c00b804483e707cc00c857115451dbe24a807a8c8307d4320843e8edb16642764769808e168c4b381128d07011c34185a28e9b15c42b9800a87370e6c383843e842f06c40d682168e930a5c14a8700861b09bc148430b861a0c2c0364747888210e23a1c3b9121e1cd2399c6030e351c7e28b89ea845b08b400c43b1876222ca002c0050f6d0bce00282f28a1300142844641800a190238dc0050ed100660028018802f001400b401b800a006a383c00515a51b8e002874c8dbb00144db46d5800a1d1a35bc005118d0136002804c8d5f0014460406d800a01b2339c0050e8510be221842e8c77001400d863a8cc700143318497092a005a331c005092e125400c8ad30e0519661f284308caf096412b82b48c9f001400d88f48c970ff422b40b5816a041231ec27d03ed16de31e88890b6e21d231ec5b30b7a21ca310c5130a1e09e4117461d84ee08ba18ac005062a173a30cc4e909b918262b985fa817705ec05d45f389ce001a205c40b06ea0e822ebc3930d1d16b625180128b531d6c44e42c1863e0b022cfc4a3156102ee05d813c8a4b00142fc85250be916461bb8a2e8017001400b800a8adf0e3c22b456d892a15b42fa45518ade17da29cc0050032006c00b871c8a4b060446044f984fa01ee002807a854316e4150441b83f2106a001c29f000513d62928538884b165c3b7442383f2001a20dc5d9000d101614f80068007176400143d78b7e2ada1cac0990b210dee25187ae84db16e4136433f8b822c9a184c40315850b8e2dc89c884f7128c4e8424d8b7e18f20a6c5bf14e5039e1ac837a817b09d45bf40a383660932050c1ab0dc5027e05d8424812b001400b801b00321bf2042c00504f501ee00c83d6800b00143f5405f83b2) (q (ReplayFast.packedGroup 6 0x17ca008c04f06ca007c008845f07661c542ea4011891a013c1b2845f0766048c00f8ab502a2019c38a83630022181410940118c0a0d3c008830d09c5127e2518557093d167e41a81c1104516761d9874b128e006a2cdc3ff0806138a1fdc6e3105907a60f4863685f3155c444413d88de2192027c2f9027a013c11c839b88820e3e478842c809f013c17cc4e502790b1647883ef14b60a2e04780b682ab117c1d98a4a827b167c490828b0baa04f4273830f0e22221c003888f07360552005c07b00160b2a145c59b027a24842cf812305f20fec1c78605070e0c2c162821305160fba162c8d10fd60dac38182c510fe216c442884d081e155c2ce42c58b461cdc48583d708fa0b12381c887105e217c383840f10362b3c377c9011609167628d8a1887f7139c46888bb000e0b1423e83d70eba1d7c4b187270b3a21fc42d88d711090b1614a83fa82ab0b140aa87728d0b000c41d44c78da61caa162c29905360222115c17b087d04f6490859f098e1bbc17c874b058a0e1c2cd84e70e9608ac45e8737121622943428511121e025413a813d11f2138c22d843308591a162b584d30efa10942ca422b91a20a5c14a87490fc61bf438186850e5104f64a5806d045604f22cdc59f12420be42cd454782a2292a145c0b701ee29ea109c54704260d3a12dc0e1085908ae115828b04b52556020804312911bbe490859f05f22344273874b058a0e1c1858006858b230c1d982c485f324842cf84e705260a6414d82f9002a1c0a17ccad905320a6c00186ee82d70be4099c2f502d604ca11fc581047e15e24a9c2f905ee099411449118b722442490c921024612345404921824624820abc15b02ad252e0338139011208ba162c8c3058a251c00c46fd812a2b1c37e48f9928e0f044878511045623e24a3c50f04f2144a48fc89d1091167e2cf891e92671d6c126492b8276021a1cdc29b073524a629582e28b3f1d2c11c838b0b3e143c22f80690ad605fc09e4895912a0b8a490c48d1241248e2b981ed09c524862fd891b08ad247e2cf83ef02fe0e2c0348a4a92370ff452d4917802a268a488c30305f1243e116851091f301b411780db011123c622b880308bd227e18f8844900705fc05b47fb863e213a371c1c1107d04f600b813c8b9f146c425459b871e0cf614a8297010d0c2630186e284ef21ac00188348443023c11042498616185a110c0910671055614c829b011504b6301899c824708842e783870fb608842e7838504ee227c0918803025a0c2400b83190e3a16e40aa84e5002e18ec00a824882ab173c44f8123044209dc1c2848d025b200c18c845b08ae0cf4096813d078e019c0aa861d0baa144438e85550b72166c19c87010526284c3b286ad0eb6284427287028b370cf4020859a8b9f048c40182770b9e0614184801b0589173e0918277111a0b1219ecaa5002d0b1646182c50711088619e8123113e167c2e78017080608822e7c2770246227c11c845f027a019c310459b808a240a110c2210a1d0cf64018122858b01ac31042498e0211f44ab870282470cf416284e5058a048c1c287fb0fd6173c13b83190b360ce44688089052e092423e88f10ffe17a43ad89450b3a224e43f8885112620f23ffc8d10ffd0926162812304ee0e143fd85cf0b360ce404482970122296c4688319049211622cdc5cf0b360cac1c285cf0ee6022c2b887b682470b14272812291eb10fc21c8445013d22f646888bc91e31fac39c8737128a242c2f485f39112210438282e2871f23442f9412384ee1fec1c783fb08fa23443f583190246222444288ef8fce24341eb412391a2048c2f4875d0ebe258c3938acf10fe216c46bc51b1679092609684e70491234600a888f110d0e3e16284e50ff6173c13b859b071d1dce2ba80948b3711f419587eb0632122c00d80170a7218ec14986ef060600543b9859a84931fac12484f79112000c41f424989ee09242cd87390d5a1d94463cb7b10810e3e162827706561fec1c748c387c20d941c444f790fe20f428d84f6871f1fac2e7831909ce15c43db843f071e0b2422c84e3052604b42aa8249118322244428759905a005420d42498eb2092445ec59b1147221c001883c84931ce439b89451216179c441824910811d6600a87590a3621fa3fdc277091a0fea3b9c7390e6e251448585cb0bd21c12388c015000d009e01387728e0b146c44145cf811e296c3fd43fb88b6115c05f838f94b60d9404542c5858a0cf62ea833d0b9d0b161c7889f04ee1c1416283391146227c1fd8a63016e0fba1fdc47d058a0dac18c8711111e0fea45ac1bd08791c464438179117a2b3a162c2c5113e0cac38842c58656227c2b882c5087d1c4645a832b0fd6122c220801b002e14e41498a130dca18ec37f8303002a148438848b5891615c4005843c9147024452d84568eb3005427b883c8e0b12342cfc23908ad0fee3c487050eb217a43ae89630b3a167a1c7c38f02fa0fea1c7c8a3071e22d422c48bb90d611bc44448b5830a122c00d804e8fbf16fc2e1888282f305e443e40b7816e1f7a451c08d071e0fec22f47eb8b72170c44047e7802a166a3accab311110fee0278391003e1d6213bc3fb0fd6227c00c827704fe14443f38a5b08ae10cc563489f830a226e0be845a8fcf00743f383ee9127146c17148078fae201c43d46e9808e) (ReplayFast.packedGroup 6 0x23f439f874106d61c9c37d842b10be110c20783751036128450c8583031a062c2ac823b11650666435898b10f906062ab891681f3139c25f408d8036005c00c86fe80af123402b8a3d091a015c07c808d09ca272422b408d80ae124c02b8601011a182424689830bea155451840f980ae12342fe85f9113603e40468057091a295c2b385550bfa260c304801706a2252a07cc057091a295c2fe85f911361ada02bc48d01f2182402b88a10c76066448181811501066607c8057091a2a041cf898881f306641b6848d0c9629f4304832f01f21fbc3e740f9891a06641b689ad077a192c1e180f886db0e7c0ccc0570c1218ec0cc810312060a6414d83a48333015c24686090c76226c53e855510fe02340cc887906da27cc481436d913629f404684d3073a116c46487e30276268a0ccc08d10ce050442d4057891a015c325896900ae2284246836d120603bc0cc87eb0922015c3258a7d0632023430487cf052a19c42d187390e6e1d9445289ab109d124602b88a100ae1234325836d135a0f0c1de80f98872240c046844901f2138c47c84db03d613b21b6c39f00ad066602b85ff0921015e246860900ae22e41998a8080af079c246808d0c1222e4492848d0c1222e444d86b5011a26f453e855507260e743f1845b0ce204ec0de819900ae11bc440405788de0054400879b0fa2213c42e87e7081e1ce439f8737145225d439386d1114a147428f88cd0b020e841d48a8f06da183410080568d6b123435a4925924a27ce21c80fd089122e600b89f283ef09b445c41af835e07da2d6c0150b5926f6046886910ca123428d8609137a0ccc2fd85550e2a28a251bc1ef026128c600b894a945f07ac2004a2d86ee267a512c85b06ee21e24a5c9bd0036006437a894b02821bfa304c48d0c1128861c9859086a313944f443178782143a12cc4e90f2105661a58351061609640ac8316943f04543ec4a1d8fc20bc43ee48cb8a5620b2282c0b90689140e281850481cf039c465802492ff2204251887a92bf18cc150495b8bfe1c6a0b5c21f02d5056e0ad825483a70a3c0e941cd839a13320b9c17302410956179806d0baa0954266422b81c60ad2085c90107550236046848d02162a04450845b12be05f450d86ae811b042c246808d08ae116c48d897f017e256c0de822a811b042c53e848d08ae116c046895f02fa025450d83f88217123422b845b0472256c3d0817b124a10ec1ce804508860a5408545038b16140a4e4c3f914b6132c4e489e092ff00840d6897f07c6134250dc4c30021023622b8091011a296c4ad404b9102012c43d46098662182250cc5191451285e0f68130942b08e428a44918922260a3c2c5490021124e30084930f091e462b587908713232459081d900d60e22507c3f906ce27a2381c703002128362b585148283128c0a043ff87fe100c26d4a018aae2312381c3e50e0509be139826f09b909e613a827909b927fe2ab88588f031e0443e46af93d2021435784dc93f7010c02284de93ef180c4a749f380360064378427d89be136c13e857493df13a40f684de93db155c43249e989be13e426d43f987fa0fe426d440189ba100426f49e3809a08724f0c9df09960f8c03649df899e095c26542eb85d62a9a4eec6f5137a14d43738a13018a252a4edc7930f921fe445949d18f1e1f143fa88b2939f20fc501881892e30bac4b8439187ca0e424e4c06900ce153a4e1c4d1002213324e0c5b90b7e22224dfc87d0a76220a2a8c3310aa126f600b801b13791bd600b801b00321bd24dec019004526ee00f8021053926de442899b10f124be00a892e8b3b0f242ce49b58b2e2bda009c01500251e5600a8794936716fc50c41f38ae607ca4d8c0150005241e00a890688370a7c20d400b8116002a3d7c0210f5d24be2de892e935b123422b404b802a012a3b8c0150ee11fce00a87f28cab005432a49ab802a0af20e8c28f03a126a62cb8a52917b0d0c4c9454787a622f2012c3d3004905ce0b985468e7b0d9439e49a58a761332054c0a912a5268e0d6829c933714ec265899b09991cb61f1854c8c3f187c39649a1839e23224cdc8c31323251c0508512882b06d420a498f90c620d43d58822931b0b7c52a491f923e21f24c5c37710bd252e00b894a820b007c082498986620ccc31d498183ae13424bfc3fd07990ace218877305e60acc2ea47658d5a2dcc3b2497b88020ff41b4808a92f3092c4554969865e17ea0e4c2db03920ad24b3c331066614e24b0c28f06911d2e2dc874a92bf116c218817d016d256e22d80b70861252e00c801b0dc9248609e8880808303e4020490f8b7e1b7a349c0bb087d14de4b5897516821b7a0e8c2db03a20852154c2a90a6e0c1434948f981160f323bfc0210efd193e02483aa8a6b005c327437986f214d425c48bd87da009245cc47908ee27323e5c0df05690b364ba894505c6235428b88b88017021c04482cd00151dce07284308e970c0c17a472b88de214a31dc0170c75191e323885e8e2b103c429470389ca0e421cdc27904ea138a186c30d107d013e22387ca8023013c1b28011073613941c8806902a90546403815087370d941cd46e392d61c8c4f5449f8916123c00d434f880615d2186c85d10d220b443d80c51031084e237884482a3220442e8869093e21ea008c04f00220d9422b4123928a))) (q (q (ReplayFast.packedGroup 6 0x135c2698215051a1de20acc297052a0d14073c1bd06d1010e27384e9052e0a4c14a82db0616010c2a48a710a9a171c1a2835f051e038c02681d109ae13541b4815902ee0f3c073869308b505de0478221032e0d220acc0570bfe0f3c55f85f480870c2c2748297052a0b6c00280e501c619cc036804d051e07440f684d700860da41e2800b02b218141998a8115920d220acc35302ee0562050c00505620a54072867301c6037416d89fb09b202841b144d987ca0d8e036820b809a269a050c79100d60f8c3bc836909b2013410c40058a821e44002865905b6195c1248552800b150416d853b0ce6001415a81c9052e0d14050843106c6285426f8569041613e40c8815d02fa0d222a0c2db0a8217b4370895b0ce6001414982b502ba08441a4817d0671150627382db0cae15ac0f6863b0a82138c1e884308bdb17b400585690dc200140e48297068a0f1456046e189ce0b6c32b863b8cb2154a2f6c2db032219641af45eb8b46221a2cac3c70916115a2b6c60111ed154631c824c8a2b06ec00486b30546052c3df40bd817a145229cc29b053206f229ac03900760afc3da409589d2000a046c2df123101160728672804717b42c285ea80370bcc26287ca803318042a8856d0f0e1b9a00bca8910c5002e00c801b002e008c38e800b0b2a011437a86fd0aaa1b9c31d85ff081e2b7451440238036002c2ca80170032015c3d9400b8dce18ec0118535002a006c00c8017011a0c6420d831f1426002c394408d8dce18ec04685390fce1cdc48585b30de1023601185350dce18ec00a801b0032005c370841b142501e629d807880471b9c31d80230b2a1f9c39b890b012a1df4046889c812b1b9c31d80230b2a006c00c801712aa0c642df86f0811b155404a407b8ce61752011c6e500ae2b9c00c801b002e011403d868f011a1704373863b0f2a008c3d983450e391b9600c801b002e011403d868f09be023427384a30dc9028e05185128dcf006400b801b008a01ec38b80230e5e111437a86e7081e226c3be88a106a213a4372853506ee1ba4582808d0d961a3c45c890b0b2a11f412648a1802e006400d89fa91370a4c39784450032006c00b8717008a27ec1a884e913b91cbe00d801700321cba378c0150036006400b85e908fa1bc243bc437030627a23f7c3ff13d2060c21e47eb8b2e000a176c51f05d91ba61bb840f0dd209ea332c293052a0e340de86648fc7250c31ec63d09bd1dfe43b839d09ce0a6c14c89fa82c3058443a476990a2015c423420d92860e74272857b035208341c447659596222237fc213109d1bce3ae86a713511b6e55c88888d9321741bb887a8d6f0fcc11f46b58902211a332c1830871191e30186468a47148c4d440b5887a10e40c180b48c9716ec2de886e8c8f13a459d40b5816a10b230ac52d11e518260e6806c89271c444434491848e2792246c46110d10f6e25586de87871e0448f43bd86ce0e961fc83cc82330b9406f811907470c2c4b0806c871f07b4146821a86bf0c2c3b4806c86b7030c153432f861e180c2e842ef85ce00ca162c4410f3a08e41c742b385c620da0d8c2e3106106360d8840109ba15ac28583b3003105b64bc877e82c310ac162842c81cf015c46880e7110a05b44338057110e234423e887f140a1d8437d875f0e4e1d6c356875d0c6a155c426885b110e1ff43cb840f094215e411f84710a2e2c4c2ea866505fa0c3c41e814d138e05840c7416d88fa05b443f418180ae122c219827c82db107402b8887140a1d8437d875f0e4e155c3fe879708960634207885a81cf11f402b88d101ce2224503888081cf05b4073847d00ae23440c08851140e212a0c0c05711a20ef423e818100ae217a0c0c05711a21f9c39b890b03020f5c18787e70e821bec5748737114a1cfc393888310d6103c23684710942175428b85790b0615642ad82b305061f543cf81070316013431989cd050e20bc2738a0885671f540b1839483031f9c39b890b11a20f5c3f387410df62ba439b88a50e7e1c9c39c897511a21e7c3ea888310d62104207846d08e212840c08647047e2a3c30681f90e2106060b18a9f0ab20e543198649140609044e6416382ca058c15e416d88fa015c0b687891102015c0c0888882db0cbc0b6418d8af212840a482ee82db015c42880e70566210444188050faa1e7c20e84af08fa234422587ff0e721cfc39b87410e4e1b4445286fb10be103c2508149091e122c2ca825d05de15e42c185550ab205b40c684a90fbe1b7a0c6c4a1031a0e841c9839909c61b240ef861502ca0aea0b6c40f094205242bc85830ab20d6c1d0839306be138c1cc81df0d920aec15f816d0c290d6e1ad818c8567015c15983850e910bbe28e851f0de5063620e836b031a08f403a418d87b60bba073c18d10fe015c44388790b76234423e8a050eb6128c3e687970896039c43381e30aae16ec502875b0c5223141bd875f0e4e1d743848519094615e41d184bb080e0dc4012819d0db5039e43c887f00ae221c468847d089610742dd8557140a1d6c314837b0ebe1c9c28c8579080e103c07383a2831b06341d243bd88fa23ba1d2c3a5065f015c23e832e874b015c1b6c5a30e7225ac0bcc19902f1063623e818d00ae0cbe46888ee831b11f402b888310fa123c245859504ba14642518057100a1f543cf87e70ee2) (ReplayFast.packedGroup 6 0xd461bb858f120e272c0e181bb16660f7c4e6434f802a1a2a0b6c08f068205b4266431d8a4a1d1a15cc4470b610a6e0dd829b08b90ab623e84370cd2179214ec0c7054d0a6e2c6858f0a6d09e633b81e484df0b8c1ea874a84070f942a741e98a06141c2ad855903d106f60218430831b060c3d241878bfa17da045c021011504fe2cb89d68273159c28740dd8e660202021c0dd008504d609a80428203040402140d581aa010a06cc0d9008502fe05f8042817302e4021413784a2007e149877f003d036e416868310b902f6066899e816725d44da406580ae019429d88bb16d61d22047c06506720f24446839d093e0e6c5064065811e01945b583410a1213940c6829d01b6298a047c05700ca2dac1a088d1000e14fc29e853b0f76063429f806516d6142409f80430272036c22d842d08661e844f4406580ae14ec4e085170572023c0598885107a219c40b830300c902ce04780570a7614fc28b84e5017a04dc0c3829b01660b4c14c8767037a2234247835083e30b8c18e41878406061c0f88006830f21ac40d81871081080e44484f70b2e213a09bc53f09ca02f428482590dce04dc247845a83e3165c1094187819a0ab2047c2b90a76023c1018884811f061c29f84e5011e02f435786e704f209bc50681f107920e2205ec3c70ad202f42004187857214ec1a78187110904fe1e3813e869f11bc0c38866857314ec33880570a76166415c88c10efe222400a89c10ff6213c3f38737121622942f382bb0aaa0d1e0ef81308573145c15c434185360a6402143278272010a0adc15b10810bae3e987ce85af139c04384be8593001407c429784721d143aa850e851b17f42d5427d869e0202139c021073a1f8a128c4450a72224210dc6af08020ffc10d40b381660cb426f817b04370b2432041dd830a1aba0c3c44505d6023c09d859504b2002a0aac6290a4213fc1d681548277022407ec4e91275035e2238268811f111407e854a8113037c00e401f89d20b5c14c804d064e26e412881dc803b023c27482e701ae04ec4f1801f003a02240ee806b00ce0f340aa413b811e122c1cf87b70275035e173828d129e0d1c1a080d6827723d422d40d7811e13a402b829b0066060406b827d001610d409d818681af0e7c1fc88f508b1023e02b80d7004213a40de83cf13de137c0f7808e81af010c02b84e9145e07ac26e857504e60134173821a811313a4489818100ae0a5c044802109d215bc06b43b3852a0eca1e8c86b1106206c42f887d0dd220ba184c86b0e2a21144f689b281030c24040860314e2174c36a88bf02a90f3e1ce84da86930d2402b87de878b192c44185c110e902562cb8094802f005c2bc434f934a0d3c4cd8441035a1414216434f8a76132c1c2899a834306844ea408f869e15d40478a44869f17bc1a743b385260a5c0de821487630ed41d843a3890221821c5c96f106d0d8e44f886a86bf21b442a8825106e20440628860869b17dc0c285f48693170c2e2886e868b1e0c4be870a867b155c4d942158c7a136a0e2c2950429039e16f8931038a013419e81d5144e0e3c073857b11860d3c22b433d8042268219cc295052e010a148c481140909c6301894c842b0a5c3108365008507361a6835304e20a420adc85f095e13bc20e8339105e056c28b89bf111210ac171836b0e9e1b3c207812b160a206a0adc4cb070e0734444842d02b60d720e6c3030b7213340da8339054618d43a7842d0b96073403380b90429073626684cb053e07340ec4339883a0b9c4d78aa685631cf41fe851081a7045408b80a701a507362e387650a2e00442e381cd0562054c22f81ad099a08e20e6c51700221b6c1f78387039a222a158c5170022007421482150a5621f2140c5691545095e1cf83ff0e8d04ae4358447025508562158b9b070e142430487008423125c005420f81b6010a105c48712bd05d60ba815c83e3002c0f8822d0ad60a020e8c43d10ee10e20e4c81b0aae20520bdc3ff13d104fe048856913f90486240824c82330a540738087000a1242073c4e904b20a5c021808b07920eca06fc4e912e100b6016878e814315a42b5800a810f0b6c1878087014219cc2a1819501be0ad40e48293052e010c07385ff02ba04641a4861d02fa0ce409f83c9141904661468211041e022c0bd812081cf0d4c1a6828d0422083c328808a81430b6c1878005132617fc05086570c2e07243968391052e039c04440d7837a136c4bd827c8143001404380df05e60e4406b82950086264c2ff82db014206f41b483e30746046408e843c8143035c14987a7044206f427180a10109065e26e84010ae9021e0438005089205de14b8665052a22d20acc461108d02860c28a608117002c50785cc81130a5414b86aa810f13a4022c6031269010e0438088800b0b6c14a8297000a27ec0508043008a0e141f284fd06be038c15884d8808b010c00280a1144e1522021c00501420a5c14a89fb05b6010c5138a71011615341af825701c60112045c3e302b10116105854c80870b6c1c283e514e215341af825701c61362002c29305b6139c02183e507a2022c0028a7106be038c21480b4800b0114002408b89ce0f941c585490f761d1400284d501c601340e84043852e0a54021806b07c610c407182b1009a05640bb8369067a02260458089001505de273854905b6)) (q (ReplayFast.packedGroup 6 0xdac1d589750a6614c428b88050f3e0e140ab811f0c4611d44584157836a011c41784bf11aa210208fc04903f20ce424940e3910e217c2d1873f0da2103c43e88890a6614c428b88050f3e17243b288bb08de11d42ce862b0996134421886bf09ce06d45508341105e214402386b11036038c420406580ca217a08ec7e7120a160a032c87d117606243b2842b08622224239847508de181444388050f3e103c3f387390e7e251439386d113ce27ac131855502ae01ac03287890b960bf411e860d0c5607e435f8aa1008e206c08f811d03990196032831682af221c444887d08561f9c39f872713ce103c218847308ea11bc0d580650b3a055a0d5c283110e1f9c39f86d10e72251443e8889100a1e7c0d5878909ce172c41782fd047a18ac35f8aa1008e206c08f811d06a506ae26589df0a9d0626443836b0eca286c42f840f0fce1cfc39386d113d62a141d0415791121f9c39f872713ce0a0c3a086fb0e72251403289c30a2206ac125861d00da055c193845b08fa1c2c0c4815d138229e20c3c0e505e5056e203855914310556412841b106d04ee158851282571d3c38483368107020c09580dd165d04ae04188ba8193039c49b4083825612bc220893701060b7c064412b8f3a298c11c808311e21ccc3b240c990fa13940ad408d8a22144c1fe83ca810702340408082811b220c444851b011a1d44393801113d6217a05ac51b13d5020e5878082811b02d44358083011a206c064812b0276217c417840f008e004444188890a3627ac39286cf07520e4c1d5836b10d613944e484cf160e073c0de413b89d624ea095c0b5010617ca064c883016a020c444886b00220d2443e846510ea04ec417885f0946146c4f587250e461c241dc8aaf10820dac3b98154811b220c05a80831112146c4358011011a20bc42f89eb0e4a1c24064887d0772013c42040c9816a04aa046c0b501ae21aa041c08110ea21ac402879f0faa220c0088349010613a4272882f10be21f420785190c06266440d8047011a1c4c392837b0afa0a0c1428287024621041dc870d12ca1b4c06483a901de0e4c4d7843c8247180c16f830f069622f41a9408d905e1c241dc8841135e023205ac41d04322c3a042c0c10c4d011626781a91641004605a8011008a048c16f82e7010a2cec30086030f02222442087ab105d021609182e90022011417382df016a155413983d106be0214232830c8247004449f83b7016a0832022c0110c361554008804512860e4c05a8187167624fc30082df05ce217c40d882f081e011c1d481230d99061e2aa8011008a137405a8187041b24c445d418785be0832022c4dd0c060edc0228b3b0419021614685fd14ae061c1a689850866021209ec2df126102d600880b5027a27b40e4c2e9057104f62ab841d027902d62ec8557016a220417688c703921be437b86cf128a0b8c2ab80b51102155428b87d70aee06b44a1836b07260e844ff41c98aae02d449085d905da231c0e48557016a220422c882909121eac3c044898bb2231c2ab8829016a22043fc87930f9215742af85550692250c1c989ff163a011c1d486cd128a11d40308127090e11cc4ed4459802224ea176c01105be24fc1764307850e14cc4f342ed8aae04f649080b581020b8405a846113d902d60418011816a155c00880b5027a1104476884b0b2e1104274808d0d090b862ab886e827b02d44f680b5002202042ab846110dd02d60088555016a295c096c60f042103b620783b90e1a1c3c36986a1160a069459280ec816b02d4008808110ea11844d788ec816b220c272878109d20044040887508c221ac42f840f105e110409e884107721c34369812d103602d40238b80827b1104046401189ca0bb4170855705da1394440854900221e7409e42ed85da2aec44042ed89ca13a4183887312fe217417c8559081e1184434838b0e4a029440c882d10f620043cd82ed0882263441f83fb0772282c38786cd0d422c140d280ed93a60dd4076438b905a21ec38483b9061220fa183c4e911c20c1c30084e508ca21b43a1838b09210c26220898c860f155c56542e181021524008879d04e7015c10cc0811175084e272827283e3015c07341ad89ca132a073c441088a0c1c00e846f0611007e495845a803b171c123801d1176007c109831f0b2e0134073813d0a36032c4b981f081cf091c2748259065a116c4dd80bf035a07ac1738218803b13a402682e1071e039c196801d086f223419c43098b8e22ec1098597048e001c1b4813d0a360c221b4c33907660f241ce870306d10c1e2208445003e0a4c23785c71176091c2d98835060e0c0c272816d027a1c544f6851b14ed0c1e237898e836f16ec2ab837a82270c1c0db82a281a315e42c1823b04c61832054c0d1001202a2064c113022a03240c583b08833106458244358b7a15742448916885325d446a43f9870a134202fc06b0a8a017a162ca01110106fe0df82c50bb21c4441e41bf8e9e258c5ce85d9037e09ac41841bf84a2202c3a986fb0ea21c9c3a787091072207429585d90fc21ec43bd80070b0e20cc25d89eb037e157c2ae85df024d0b1641c852b08ca07c4162883687df11f43a343d592d612e41b5879c8423125410843cd802a255a042c08509c10cb6247848b00150cae195832d00150e7e24085508713273430a81c30981) (ReplayFast.packedGroup 6 0x1443fe84e905ce24fc1b94053808a1f7402887fd09d20edc02287dd00a20b9c3fe40518fce1cdc45280710aaa01cc00a80510fca014c0ef805b100901ce02980450fba07b40ef80510fca00544ae80530bde17ea037c43100ab0e1419c40538fd2025c04e87e70e7e1b445c0805308fa1f9c39f86d10e82259402a87f5008a03ac3ee40558fd2025c04c809d00aa0ea43f683930872110c037843e80e31f9c482835680df03bc50f40518fce014439f4055812e02741bb810b0fcd014639386d100a20d5a029c099013a1cec25040518aaa01143ee8097013a07bc0a34045814e1f8405587fd00a601cc02a807100a201bc02289db0136027407387e702be1cfc0da87270da2160c4fc82308157029c3f0805300e60154038805100de01144ed809b013a004407384e5023e094c0da84cf099a0dac28b8231098e15f2053c0a701561ff4027816b0fd902ae14987e500a601cc02a807100a201bc02289db01c62004055831f01d22012055c0150136027418780ab0ba2145c08e40ab8bfe20142ab8112814f0a4c3f2805300e60154038805100de01144ed80a70156200430187fd002a17fc4028557063e044e065875706ad02ae05382930fca014c039805500e20144037804513b6026c04e80ab0022146c2bf87211216227430088048157014c039805500e20144037804513b602ac3fe40a780a601cc02a807100a201bc02289db014e1ff44c98112814f1f64022801106720d5414f805300e60154038805100de276c3d1809b012e02643b5809d05be22bc4e887e90a3204ec2be81b90e4a1c24329827b022e045406980a70c2105ae4ce860308de200209dc05300e60154038805100de276c04d809d04a619f439280110a3215f208fc61f06ad044e055880081cf01cc038806f00aa014402989d105e2261c1dc40e380a601cc02a807100a201bc02289db0157026c04e851b02390116089880101c6011405587fd0fce1d0437d8ae908fa119421b87f081570b7c09e80e70b6101160898801013601cc038806f00aa014404e8053008a27442958583022620043f0811f0e45011602287e102262004071809b013a133428b80610e46160a022c7e103f201cc038806f00aa014402981b5008a27440ed81a902262004071809b013a14ac0af813b0ff901163f081f90e6202ac0da81131002038c04d809d02be1ff40d680450a2e04ee26e85550afe055c39140ab8992044c40081f90276015c05588ab06821fac3f2415f8fce23fc129411382261ccc3fe411381c6026c04b87e70e7e1c9c33f8357056e081a071c15f0ffa014c02a806f00e201cc02880e313a207e408987e1143a19ec4ba87350e662002089c15f0ffa014c02a806f00e201cc02880e313a2026c04b809d0226077c103867d0e4a1ccc1ee880082271fa404b809d02d61a0433e86d30e4a0ea41c9811282d7057c3fe805300aa01bc038807300a2038c4e8825305261f940b58339031a1b3c392819d1002174c2d28132833b026c04e83dc831b1fa404b809d04620ea425b839309c61a3c0418555136505ae3f482af02d608c41b5837708621fb20b5c2fd0d9a251418783231001057e071876c828f2eac2714133873a138c21c818d0879038e07184e50ffa026c04b87e70e7e1c9c33f820703be044e334835681c71fa427283930ffa025c04e88dd075102c6130828880cb020c03240ab8106171c03240a991ce01864ba8303054602ac225815700c2005456a406181561ab44a28303011a2a542dc806105c60f7c08f846b005618bc34680a908a619bc14f86df0846038a055c94502ae02342e382e30a2e0a7c058842308520a7c2e3894502ae023417185170a5616e418180b100c22a5435680aa816300544688871112616741a040ab8156051c48880a9033a057c34440ab80562514171852b0b720c0c1ef8061152a047c35686130c5e073c330866f0d1a1b7c0e380a90162067409940a98b720c0c17b891104ca08d2046c94505c6146c02b846508ea07743e385c7092221bc054878b128a16e418182e307be145c08f86ad12ea235415282cd048602ac1c38385139a023432d816a8153077402b89450b720c0c3e3846508ea1e2c0ab8ad5002a171c248841d05c60f7c08f86ad12ea1b7c46a82a5059a044c0e7836b0c5e18ac42a868d0c8a1f9c20786ef015108062078aa083bb251449441cf848619b407141bd8c5a28f40d5c3ff03b9063e1738aa682af055c4ba8af483131bcc126415788de2514494894506060b8c28b897510c61394585411f823e030423787ed02ae298c3fe411f92ea047a0abc97506062a2c23787ed08620dac3f3873f0da208c208fc3030549038e25983ea81a3020c249407d8602254a032c0650bd61d0437d873f0e4e1ce44ba894512d622242958887100a1e7c3ea885f081e27ac071884108ea01f42c986550f1a034203ec52b13ce098c2c584a300c211cc4e686130c1a1c643188667038215941ad807d07d2063c38540e39112019429585eb0e7e1c9c443885f13d6279c1318739128a1b444b584af100a1e7c071858b0b9611d4239823d0c1a07e427683b281c7098c20788890a5620143cf859309721e3411d836f08ea0a8430686c304020ea41f9839880cb019443e85170eca270c45d888900ca1c14443885f0b461ce43b2887d01c6286c39f86d1081e)))) (q (q (q (ReplayFast.packedGroup 6 0x7c4168819018a040200fc0d70922035c0a8804d011e02242ca825900160cb406b808f011203b444487fb09d2213c2cb886905ce223419c81ad0eba22742aa861903d6007a0a8c445026704cc0a88269105905460a881f901da22244278597080905460fc80d7011e04060768101111104ce40c82ef10ba023c43d80d710d203b4444882d018a040641f815106d2124206bc0fd02da14e4076808f01ae05b414982d3127e110440c885d081e21ec21c843d03060a640808181001612640fa842b02661e120c0c82d008e166c55f81df06d62564115416d81ae2174207882d088220640768889109e05b40828393046d041621c843d030604120b6c1c7109d04f614a804281af035c128884f009e071a047c18f02da1dfc076888903021fec427859709ca25c402687af138221a42cc894f027a0b9c0e9838f045e06b43ae85e703d2023c0f841ad909e18d435389cf082a0aea0c0c18f092105b6272861b10ba20b42078819008e05b439386d115520eac1c9836b128606b42aa871e82db063c272875f09220834427816d13920602106c0ed111216642cb889d09ee0da40f4418189ca0b4c2d8816d0302115a0c7c85d0882063c272893f03920b4c42780ed105a1104444825703a20e4c11a8aa8838f03b41358888835f09d40d74105820a0ce2076c019002222041a4821d10ba083440c81c712a220b443d8057011a1e6c1c5871306f60ed4220898d01da20fa115c82d07f6081210ec0570921083602b80a50921071e02b808d091a13943008b3a819f031c06781c6801f003c13c4203881e27ac26383aa83f70b7411541b38682234206cc443041a1754215842d0daa0e041f080d90366144a043c30f010e17520eac53b09960e1c36a835c816b07044b6408d816a006405a820310e617f457e808d10da075405a820310e603a441b81fb1049080e05a8019002221bc046886d0406094c4304203816a080c1848836840721bc046886d0a5607544128895077107ee43781c103f60ee205ac08d10da0874439852b0106075441280b5106e055409582b2816b2154041821d10e6080c430840f011a21b429581d5104a1e2c220804f1022011c131894507aa09b423a858708e6025c05a842b06d60eac36586cf12161c9401789eb04e315740534263808e103c36686f70e460ea44f5830716060e4c1f983ef024d087610188610c061ccc437801112de0754412808d10da20dc12d88548407087410182630c060c52131c08d10da21bc008825382822152125ca210849080e04181d50406092a10ec41d0921080e149883710aa0754412808d10da0314128881083ab27dc07e8490837b0c94194413d85be180c27581d512e2013410e828f144e12fc08c8202816b2c0c3ab8320811b0234301849109ca110404686010106063c2d882df05a6092a046c85504c6139409e883704a621cc0de808d0e4621bc00880b484a7098c4a6825284c7020c131894d09ca24d400342638b2e27d4423425389ca183c2b6833b04a5096e28c86e30771094e27284df04221b72125c8470b2e0552112c5ff0c1e261433189890bf106761128223033908de02383a9046b1b2c48588a50463148c126421980b21b02109c31d119d083612d86728123024419d840084171b64053420981ca2604036420783060e320f9c1f3042107de1e9837e83e3155428881e98022155c43f41dd88aa076e0a184670131073e4a082aa838f02ac0404045808a2b6a01bc037008a0d420dcc045071103b602280ec8353011401b81e8833b011401b83b08323011430a418d808a14520b5c037008a082a0b4c045006e15820afc04503ed055e022860c829b011401b82a8828f011401b831a825f00dc022812e828b00dc3184143806e1e6209dc0450541049e01b8045024d04d601b8b92823f00dc5994117808a2c4a08ac0370285044e022803716f1042e022803715f5039e01b839481c700dc3b140af806e011456f400f806e003a056c0370c1502ae01b88ac814f00dc0228896813b00dc02286368137011401b863280ff00dc022807e80b3011402c4099808a18aa04bc0451161020602289cc80e721141d1824c80e316fc00a85e5113a1ad201ec045006e1ab400a889d049a0c7c4d4834f00c60fd456f807f015e02b434686df029a0bec11b8b2280770bd417d814502d100e60c8820f026a057201bc03700e21f3201bc081129e025c3d487b900e61f1401b803d0f5a00e422087bd06ee03141d387b10d9a25ac13d87c906d211843e0403981021ee403987c5012e1ea44bb87b106c219ec4b580390f6a0b4c49e87bd019a0eba01cc0730f721f1404b87a906c219e4452867b038200ec01c80c5057e1ef42c38a0a812f02043dc80730f8a00ec01b803904a211144cb87b50f6216bc3d68361038219ec493899912d6161c46987bc8103180c3dc87d100e61f1429586430d9e1c9423789eb0f7a155400882970f3901ce03982d309ca00ec01b80810fa209c43d68213012e2cec46481b50c8623a410240978102180c3e84081841201cc16f84e504fa1f443da80570faa165c3d8853502ae1a92039c03b007201cc3e080570faa02043da82c10d521b44321408189ca01cc3e0893702da07c404087d080e7139449f84610f7901c62d189010c85014e2dc85c510e50146108874c808b014c40080450fba) (ReplayFast.packedGroup 6 0x13e0068878803f0034276401d88ca20fa00cc00d041e03542244017801a2214440887b10d21b243b8401180a6015c4e0400d801a0044220804f02ed004604a8599002202bc02b803308ca05b2008c715001a004400f80dd02460a4c14180730ebe1c9c2c18517065d004654880110ebe1c9c00680190116235c4324011801a022c008889d026d0036052801902be020c00e80dd0c0627dc01980070b2e003416988af081e118441a882310c6167c04487250e36004400b40898e1218d419b82a30a2e2c6200ec01f014a057c04480df00390226052801f08de20d40af808304ee208c2cb800d02560224431415f80ae057c0b6c12d003d057e052824681eb086455040a58882029400f864711da003407a812d825a05b2052c0a501fb015c2328032814b020c052801901fa001c2cb800d04a206fc03086cd081e057c0958181102504ae494852b0255060622084190031057e00c840f00c21c8c37b85c70eee202441383d91196157c2ef85e10aba09bc2c18233024d029627288e30c02020c49c893b05a609ac00640198032214c04ac46f003e037423080328033110404a8a5505ce208400c88590c022cec4c680a5025a084a052c833003e1d0c161409582be020c04a82df127e110427480a502ed05ae242816a82bf020c04a8597026f0a4c00640959066057c301801f030224fc04a800d09ca04dc42b87ab10410606419815f0c06007c030875b0d4a08c458f415f90661104475893d001a0b9c3f540a5814a013c0034155825e05520acc0570065055623181dc820b10e4103843c820714040ce84fe81eb09ac04140e380c21a92057c083110d00f62c6858b13960ddc3f98243017a070408b8623081e193a004c01511be00f400480ae811b163c25a899e80e3175417e8074806701c44398033106e0184082407181ea04b443a808d10e200cc00a815501ea04b443a8071011a21c407182e10202057a071c0f5025a0234438887500e20562022c0e3008a128207ac16d10ea01c4046887102be0234438803302da21d400a80070efe2154081886c80e311f40b68875011a21c4019801510aa01c443680f5108e001c081c08d10e2040443782e1081e286207ac08d10e200cc41b847d0fce1cdc452890b0e721ab40b68875090a121c00a85bf00060c7c02d89a9069e07e4053809d0cba19d4056c65f007501c623e80ad011a21c43f38737121603d40b68875011a21c4019801502aa01c427381d505c103d623e816d10ea02344388033002a1dfc0aa40ad811a21c4019847d02da21d400a8861020621bc1e2818110da02b4423877f000d02b6430808d10e200cc41b87e70e6e2294485873912ea1214243878b069e029c04e864d01ea12ac2548113015a031c14e8241054903d636c88610c5225d4242848708fa023443880150f16078c36f8413026a060c08380f5057a0afc2f181a0830721840198837011a21c400a8811173e280c077819b057d0606430808d10e200cc41b87e70e7225d44b580150f16128c42a88cd006e243a0b6c5ff0c1e0612081c47d011a21c40198837002a28fc43a8103108e04040014103806620dc04688710fce1cdc452890b0e7e1b4400a88750006227402d84250aaa077c1c9813110aa1644436410183de0a0419589490682040c3d28afe81d317fc1be40ab881a12b2019c0e9092200cc43780e910e6023443882930fce1d0437d8737114a1cfc33f8739128a211c00a878b083a05b42b3833906aa1d14029813b0be22bfc1ce88551022077c08082bf150203c423e82110c7e02ac38589230dbe0434412819f040905b607488730526211c43a85b702d903a6149808d10e203a442385a30e6e229448588750ede1092099c529060a2262019c1810266060c0198875042217fc0c2c5f90666260c0054033811a21c43b78181002a1e2c439851b006604cc39c873f0e6e1d0443a8491128a1c9c45286fb04221c1c54a843f102203bc42a89eb13ce15642ad823d0276049c15e81710135060e0468871030200543c5818510e6060c28d803303be1cfc39b847508e61c9c45281ed10aa209418389eb012e15640a382ba830b060409980e910e9060e3b78181026621d42b984e283030a4c423416d863e023443880150f16154416c87e7090a1cdc48588a5069e05aa0afc551108d034e02380d282b32b8c48b415184fe0614201800a8267023443881198f0624345a441058e7200ca080c08d10e200544ae408f8642023a07dc0fb013903b62ed82ba81c3055c2c04033811a1f9c438400d801a2114237884f01ba0562006c033103e038441880ed001a1eac424400d9086038407688310066207c006880d008e1394207844104ae07441c983a900c21b32076c8310066207c421884f0c061c6c425801104b6238c42440e1801a11043b78104806713a449d884508de27dc427400d801a111c07080ed0b4e00cc07081011062003405280ed0b4e111c48c884f103e1394424852b080a04ac0d84101809e0032076c1c9001903864cc800d85d22654422846f0019035e216842b01c20e1c12a40c98b462212047c09b02bd01fe03f869481170da408c859d0671022627282d30ada032200fc0d70922035c047801f011203b4128830c811302241a081ef09d20964446808b030606ac4a440ed8526007e0998445011e21ec42e80d710d2)) (q (ReplayFast.packedGroup 6 0x20c44058035016d012602e82fd06b900960248293004a012400a824e804b032401288131072218c3f3873712161e3c00a85bf064200bc09481aa804b032402f87e70e6e242c39c8015069204a4190802f014e1b6401280150fce1cdc485802f02520c8405386d90e7225d401481ef119a06ac10e8814804b005441d8243004907be43289ed147600920d5c64905fe044a064c015000e16fc02481ef059e03243f3873712160d0400a82ad15fe155451d817c80bf012400a8101000d012602f8849063e16fc02481070fce0f3439c8737090e242c4528009123d017e0ae805e830f1f9c39b890b0b7e229439c8107153a06aa0aec08704a9017e02487e70e721cdc4ba890b0052017c1a481b10902048412c8119136207e4107884b119a0872090c443030d017e3f387390e6e242c4ba8029002a0574090805f10622114190802f0252044c17f81c30545048600a80070fce04840fc85bf041f1f9c39c8737114a242c35680150252018e0de8063014e027432e86750159048639b890b024106ae18f80091139057606c804880ff103c03f40498092095438840ad8b7e016c4d4831f015901260438048819b071c3034049809206ac3f38737114a242c39c897512d6020c00a85bf04c200bc05b88491062203442180cd145a233401b40b78b7e1cdc4858551113a0c7c23e8246812702fc05c81e30066057409e850d0a160d0c04940a1890206c2024c20f010e168c39b890b009202dc0be820d03a610cc09e80a10736024a024c5a30e6e242c39c8975035610d41cf88491062203423189d30092042c0e182ff00b90836215842d04720832107cacf03f2005439c873f0e6e18a4393890b03620f0c024848100fe083c58e426186c624b44224259802a18e412c41199076046441840c7818e109a0dcc377145a031e0dc80c70289096643283630195083e50281b708fa083a12bc91d068105a654f8168811b033c04682a684ab007c1d940bb88fe02ea129c46110d508764b5821d0946005414d811f0dbd09460418438843b276410e424f82a2001a123c7390e6e242c45289a9001203bc083818e805714ec288850f0e62230c5be4029805200ac47241ab83561dea0a0c07302820222012c62912d61a8c01281b684870a4441d421d89ea02020f9c21d0681050e273899a8223007c26e40c3818603c4088407d828604bc344807d0131046e0f9811a8443119c25080970175086e296866a82fb086c0f181eb0886099c0be421b849e07aa0c3c1870859081e0198a5f03c5061e1068207085501be0c3806e82eb027c0ba838c82a7288c1c387da8177120c053406980d601a4339822e812303a42a28387144604aa024c015125e012436a83130b7e17a423e81eb03c60f8405d4049901e24bc2ea847d03d6078c1f1821b00920884179815308620d9452d891b098606b419a80908443078c0f58a71047202ee21580bb0861086e03d835d02a605f611c8430816f0c642ec80150b7e17a423e81eb03c605f405b843107c208e436a835d0baa296c261821b044108de3f78438846b264410682b484671344461820c82ff00cc0f5817f149508c603085a8845f07440df8621006607ac0bf800a845b157c138422b837a2a7413885e483a315a40e840d78886139c06b4225881e0cf2005c00b045a283210ec1c7006508564f5808883ef15cc50b41d183a2143a0e4c35d03d606fc36a407f890e12142ee85e30b0208fc130807f016101de23e81b080bf17142df876880930d9c2794003800602bc0fa819d0115000e0e480730006015c28b846f01160c3c2ea4003853e01240fb804f039201cc2ec8517000605b4237808b0baa0a640cf86d50706017a024c5d903ee013c024877f02d9012606a851703ee07240e780cb0eba18d402784e7099a06d4265851d0a3e03e402b807301ba01dc04c862501aa032c3ae8635036a01cc0fc8a0300920354065836b01121d743678908832f07bc0cb41cf809e1dfc18f80a48393072406a85bb03ee013c28b81e9042a120402785d505fa0c3c18886d500ae0e1c26584d109ce06d40ec80210bb210c40cf80c1039e179210ac5d505fa0c3c36a8057070e10c426880c1041a06d40ea8335014a073c5a44213881205b2107c3ad03d507260fa808a827b074c0e4800a817702ec221843f04ce0e7409e420d83d6200c019420794be296c14581e283ef12bc06a8519009d036e06d881883eb146c06a41f18b8216b20f6c44d0e1500760ac812d003906b650b81ac8067117c01941eb88ae00ca0f1c45b00650776193803283ab0efc01941d3891e00ca0e8c3c7006507262458032838f0f2401941bf878200ca0c6c021073a0852081c5c102050006000818c829b11cc0a641338b6a04ca0d9c0110589036e06d808a8097012c04541b182ee0f5a067c029019d06b651b82ea82c305640b0405b8b2e016a0a8c2d502a106ae46d80dc83430d640fb415181fe03260f782cb06820e7457f8151087d003600680c8833f00340d9419d801a08920c7c00d173d061600688fa830700345124181801a26da0bbc00d111d05b600688d082bf00343ff4137801a2302095c00d1145048e0068af881bf003441540dd801a1e5a06ac00d10fd0296006884c812b0034302408b801a2212044c00d10b5020e006844880e700344334057801a20f2029c00d102d) (ReplayFast.packedGroup 6 0xa4c0b640038032005400780df01ba161c2c28057005612bc019841d01d202bc10980530112006c2078047000603540f4857904061c9439186350c52274c59284ff03420f4c10c40338032005403980570b12161c2c2812d02da02bc00d800301aa07a40448b3d0e4a1c8c375862909fe14041d6822704460d041aa860706d6109c23680ce8057006400a8057009e003c06f812d015e006c0f480d504b6022200cc02b061e00dc1ae8019025a02bc01980a50006008c06a403782ba00ae00c819d005500ce096829300570064095800f810e04b400c80af0056003c3bf8176801f00ac3bf802b0032006c02b800f09ce006403980a5015e03542dd87af08c200dc1728039073a02e405f804103c610cc0198207024a06544f040398032029425780af01aa16ec0f480eb03be073c09f403780e6014c0418237171a06d4501831f0165003e01580d70056013427380190112103c05280af003607a406a800300ae02440078b490ebe1c9c2bf8283042e26ec05f83a50065003e00c80530112103c05281f903d2035400180dd090228143ae875b0ebe0c7c0c486350d4e18a419f8727057603c407989d30afe097c08181a3001d00ae00c80af003607a406a804f02820064027801b030a02bc06a85bb03d2000c0158177011227ac39287230e1218a455784ff06d60eb4303834080570064057801b01aa00640278089146611f4240817c80470894044401b8032171c00d8023095e00dc01c803f005606042b484d506560b1a01fc023006e006400d8039025601cc29d8461033e0e740e38947027a094201cc06f05320764033831100f5008e00d801900ae00dc01c80490b12161c00c807301be013c0e0802305a203fc0448183007e234c230870d0dda109c060817303e5008e2c3801900e6070427780af01ba014c4e280c508c2280c296852f0d3a1a5c34f86a108e2045c04088b70e4e242c37d86c50dae12f41b883970776008c243848509362c0c089402380ba008c085840707ed01762bb89f10459012600c812a807300dc00d801900ae03640958587066a0e7406f8053009e0704044801f008e137c0ef82050cf625ac4ba84bd010a0a9a01bc019003605b4095401b8202006c00c8057006e139c3c88039027a072201cc46100e500de00c80a502da01cc05780dd009e02240c185bf006e25ac4ba829b006a23342c7811f032212e201bc6a50d9a1d6c125403592d6245436f846d08e2031a00dc01901b20404052816d00a6012402784ef024602bc02b808900d2120449986b912ea25ac00c80af090216f420780dd0036163c20b821b049a06243b086fb0942042422882a5054e1acc12081548037006405784810b7a037436f818908ce03c40a28115032208ac3ae875f0d4e1c9c01a822d13d500660968019052600dc01c80190036017403b801880bb00e402e8018807300dc12a8018806f021c00cc01901a200e43bf803680730054003803700322104038803900be214427387af1376232405f81b503c61ac40e982fd0baa00cc0bd8545077901c6038803900be0064221816080730064129803901a101c600a80070032210440d85a30e7225d401b803910d6280c0da84e701062e3411b4039806e054c01b84e70032217c28b82f314560c4c2aa81ad142e0f3c51a80390ae1017e00c80d1006e01240a14037803200dc2d1873912d6017c0bc403780e200dc00c887d108201d444184a30a3219540a8882e80eb0364038c0191082206c2d1873900e225d44e9807880e30064420803700be1f0c1b58071086229c412b405f803200dc08080d0806f0064420885102be1ce439b88a5006e1f0c1b6887d11060dac4b583b90a3225d43cf807510be0dd40a78024807b118c0ed81f0806f006443e805f01b221ac420815f0e7e1b4439c897512d61e7c466885f007a00dc009846d0371017e00c80d10032206c420815f0e7225d44e9805f00f321ac39c896b10fa1e7c0cc885f006e02f202fc01900be13bc5778069841a01a436a817d0baa01ec09e84331376024c2b58ac680bf0064420815f0e6e229439c897510a2118443580d1003207e443e84630f3e217c23380250a2e17540388239128e028a012c40f002a28ac08e8a9f02ae070c11e82a28033009400c805f00f2006e16e830f0766006c2ea407980be0b5c012405f802a001c04f8015000e028403c805f004a1f9c39b890b036211f427387af03c607ac46189e113760772050c02500f200540a1800680f3017c01280790242006203cc04906ba1b541c381bf00f1017e00a800700be006408385bd0902028448b405f80be050c012405f8e2200640a880250092017a050c55f0aba27fc1a283cd02ca0524073409f8efe009200cc0190526005400380250032027c00a80070202006204fc04d059e139c1c7819680df14ec1fc8340803301bc00c80778ede020c082406f804a017400c405f8c72028202ec30f00de175200cc711004a0b5c00c40498a76054a00cc0490fce1cdc48580a1003200942738049023200943f387371216017c0da873912ea0a8c15382fd01821754179817500b9017e2678207013e017603b818e8033009427380490b461cdc485805d0396054c17984c9085610c44dd801880bb13342678545070a0e940d8847d090207aa024c0250a76139c0a989a5036a01243f38737114a))) (q (q (ReplayFast.packedGroup 6 0xb243f3873712161ce44a2841d02b2019401081fd05fa053c01580330986131421881fb0526039428481b1090e11cc24e8485060a1d044b280270e6e242c0014033800200b414a800100aa0004164800d08620634021402b800200b414a8032800702640408645013600ac2b180028043000402980210671014e28b8033806610c40008043041207545b4402d81fa00b2001c00310b220540698828805b014c3eb87e70e7225ac4a2802d0e6e242c00a8065001a06c4190816a80b30784114405388ca000402980590722033419c40598002001412a40538002014c12a405786720002029c00105b600de029830b006e0ce2029c06b045d011602c83a8806f00040e3823480670154000402b9422227408581331095004e0358509037e1882004c737114a242c39c831f00122272007c001061601b40eb800104660ad2006c2930001001e383800080070a7c000c0010066000402b800f000600f400c803d00c21c8c37b86cd02da1dfc06f84af015e037420e821300a6022423a840f008e0c1c5818007015603d2003c5df0aba049a001c001025600040078057015e00f43bf80a5046200f42aa813103be038c02d4001801a05640158001095e001c01b803f009a0054022803500061ce439f87370e821c9c36888a512ca1bec230804f003a103c233803100260044034804708c6016610086bb0d82026c35b8058802700540ac8461003a00c402789750bb201340fc81f70422017423f809d0cea1b1c23d8013021a043c15f82a703360792009c47f002a00c431480c303da113c2318013044208fc0b484fb09e2020c03d405d802a0074018815908ce118c02e870a80632a7c018405d83f20074026805d07ce01d454080490ab208fc070405d895e027405386bf012e080411f810d0aaa0d1c15f4045801a05640038037005600fc000801d081e0114028c4610051011600e85a30e6e229439f86d10e4e1ce40ac84af009a005420e844300a209740fb83310022011423e80bb150210ec21c86bd009203bc1c9833f057e0e841d4837f03fe14742c140458b461d0437d8737114a1ce44ba8107002a118c385846702c603dc02280c10a4d00360328007005600fc000801500de00d4001873f0e6e1c9c368890b114a018c006805d013a026c3638691003a103c0d2847b002201f42aa813103be0afc15d810d00fe0d12037c0650056001c0c3803e8057046c00380010efe01ba003c02b002a001c03280010efe02a43bd88310fce1ce439b89451216017403188a9013604ea03ec23f00fa1602027c48303161c2c00e403381fa00f2007c001009e015c01e852b015e24a403087ab0e9e1a94391875b01be1c24007810103d20852007c0af007a14ac0b680a5005e0c84019400d801e06f2004c00f0011000e001800c8107003c1ed40658006019203ec00f016100ee007803a80f7003c0d44013801e004a03cc0030dfd01de001897e8097000c02540758006259a039c003124101c6001880680df000c09b406980062aa2031c00f0251017e00786de80bb003c54e404d80061e6a024c003110101060018094807f000c427403d8006022a01bc003107d00d600188188053000c43440258006222200ec00310b9006e00782f4802f000c43d4011800620b2000c0030002006c00b801c8003006c00e87e70e72018400187e70e7225d40148737114a1cfc368801b003a056400a8011006a07e401b80010236217442780390726102c233802480731a3c49181df04222942000c00f0006159c27787e70e821bec39f86d10e721ab44ba8159083a145c296852f027214441d6821f02362174427840f0072163c20b81ed00fa1b440dd86b30002069c08781df0bae0ea201cc00f0d721ab44ba801508ba004c25284b30eea12c415383a10296055409783f1012e051c17d403780061f9c39c896b02b2201c4bf8881097613d40dd803c806b000c3f3873912d61cfc368801b003a004441683fb006a2d5c1b580b50182007c2178040806b000c4b5801d105a0ee444085670a2e14440f381af022100ae054801c8037000c00d802b006a00dc00a87e70e721cdc4b58629121600fc01c8003001e07e43f38737121604a445287390d5a00540808063109d0106001885d105a036c34d8aa8807f000c43d88810fee06cc0db8a05019609941f6854702e2082a01cc0030eb100de232800f0006006c00a879b10f61f9c51d843509021ce439b82f90abe25d448588a511021c440fc885d068a119c2318167013606440808025109d00d6054801a8067003c18f805b11be03b407d402b8152222200dc84110721f9c39c8737128a242c001800f107e1dec00a832102d604a40a686988023000c008808b003311bc039401180360044001802a8023004400c8032802311840ac800f00060054019800d0e720a6c39b890b0f3601940948011109e2a740de80a7026a1b2401a4011802200ce001846f107d006e001801a802f02a443d40118fce1ce4030800f000600543f38739053625d44b5801710ba1b240808010803720d4054886880331f9c39c8975128a168400d8029003100ae237887a8033003c3f38739002a0a6c00c401b894e129423b808c8033003c3f38739128a11a44b5847906f2020408f80128023000c41683fb075e2d5c21082a307be0914067400f8022000e00c8003025a) (ReplayFast.packedGroup 4 0x2c006803f083a00742d187410df61cdc452873f0da21c9c2578159009a0054003840f006a00c42338047009e118c022400f8002000c004800b02b203e451383e506d6003c0148411133e0304124400f85920002005c00104aa000c004801d001a00fc0fc80170fce1d0437d8737114a1cfc393873902b20054007805f081e07b4018816300160124038804b02b6160c04d823b083d002e0058000801f000400a807700171dbc01c40098006003431c8001007e00943b785a3114e1092001c0fd00061f9c39b88a512161cfc39387390d5a251400a806508ca002428b81fd0e560c141908b3d001a01e4126889d00b626a418f83e902de027411686750cba1a1c05680590075002600187e708ca01943a089650e6e2294485873f0e4e1ce43568945005a0054006800900f20c845a4824d135201cc1f4816f0016026c013813a8013003403280030fce1d044b2873712161ce44a280150012009c00781b10b9e00bc242889d011e27b2007c0030fce0034032873712161ce435685c90035002600680030fce1194032873712161ce4356802d002a041c00585cf005e0022005c00105ba03e4020806500360bf40058067032a0732005c00103a20b7407c800f00d6004c0df81cd0326002a00dc079113a0c7c2aa88d90035000e2328001005a)) (q (ReplayFast.packedGroup 2 0x400180d4800b0004005800303e900060058465000e001402b8001019a071c261800900ce05fa003c005003e0004002c00508ca002a002c005000600640054005800e0012005c003007900061d9800080130714000400785b60002002c001000a00da001c0090006001c0288158800f000c00780110012) (ReplayFast.packedGroup 0 0x5846502b2000c0008005015e003401180a48003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474097 : (runProg 6 (evenMask 217) (s2474097,get4 s2474097 0) p2474097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h32 h44 h46 h48 h52 h56 h58 h64 h96 h100 h105 h107 h112 h113 h115 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u110 := (R u46 Z2329 46)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2474097 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4011,(R u1 Z6 1),(R u1 Z6 1)⟩,Z963,(R u71 Z2003 71),(R u96 Z3297 96)⟩,⟨⟨(R u71 Z301 71),Z4160,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1158,(R u48 Z2385 48),Z3514⟩,⟨(R u107 Z516 107),(R u29 Z1487 29),Z2722,Z3773⟩,⟨(R u71 Z729 71),Z1724,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3910⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4036 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u29 Z1009 29),(R u46 Z2124 46),Z3341⟩,⟨(R u71 (R u70 Z343 70) 71),Z1286,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3570⟩,⟨Z574,(R u29 Z1549 29),Z2758,Z3826⟩,⟨(R u1 Z804 1),(R (R Z1820 u44 44) u52 52),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4062,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1074 6),(R u107 Z2252 107),Z3403⟩,⟨Z421,(R Z1348 u25 25),(R (R Z2567 u52 52) u58 58),Z3641⟩,⟨Z633,(R u96 Z1622 96),Z2787,Z3863⟩,⟨Z860,Z1886,(R u57 Z3122 57),Z3961⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4114,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1118 7),(R u48 (R u46 Z2330 46) 48),Z3446⟩,⟨Z460,Z1416,(R (R u115 Z2645 115) u123 123),Z3688⟩,⟨(R u7 Z688 7),(R u1 Z1656 1),Z2820,Z3885⟩,⟨Z900,(R u70 Z1938 70),Z3229,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4015,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z977 u28 28) u52 52),(R u48 Z2022 48),Z3318⟩,⟨⟨(R u71 Z309 71),Z4167,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1184 u32 32),Z2396,Z3521⟩,⟨Z528,Z1500,Z2726,Z3778⟩,⟨Z739,(R Z1741 u100 100),(R u57 Z2921 57),Z3918⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4043,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1027 u5 5),Z2158,Z3373⟩,⟨(R u1 Z373 1),(R (R Z1294 u25 25) u58 58),(R u57 Z2505 57),Z3577⟩,⟨Z578,(R Z1559 u32 32),Z2762,Z3830⟩,⟨(R u65 Z821 65),(R (R Z1824 u44 44) u52 52),Z3098,Z3943⟩⟩,⟨⟨⟨Z162,Z4070,Z162,Z162⟩,(R u70 Z1086 70),(R (R Z2275 u100 100) u112 112),Z3422⟩,⟨Z433,Z1365,Z2586,Z3651⟩,⟨(R u46 (R u6 Z648 6) 46),(R u96 Z1634 96),(R Z2800 u120 120),Z3873⟩,⟨Z873,Z1895,(R u46 Z3178 46),Z3969⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4121,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),(R u46 Z2337 46),Z3483⟩,⟨Z469,(R u96 Z1420 96),(R u115 Z2682 115),Z3708⟩,⟨(R u7 Z697 7),(R (R Z1687 u105 105) u113 113),(R u115 Z2844 115),Z3898⟩,⟨(R Z924 u51 51),(R u7 Z1967 7),(R Z3234 u64 64),(R Z3991 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4023,(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,(R u57 Z2070 57),Z3323⟩,⟨(R u71 Z313 71),(R Z1212 u120 120),Z2422,Z3545⟩,⟨(R (R Z550 u28 28) u44 44),(R u96 Z1522 96),(R (R Z2748 u113 113) u125 125),Z3803⟩,⟨(R u96 Z768 96),(R Z1745 u100 100),(R (R u57 (R Z2929 u25 25) 57) u58 58),Z3926⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4048,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1057,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3380⟩,⟨(R u1 Z386 1),(R u89 Z1303 89),Z2547,Z3595⟩,⟨(R u29 Z599 29),(R u96 Z1569 96),(R u56 Z2767 56),Z3835⟩,⟨(R u89 (R u65 Z832 65) 89),Z1860,(R (R Z3102 u122 122) u123 123),Z3947⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4076,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1095 70),(R u46 Z2281 46),Z3433⟩,⟨Z443,(R u96 Z1407 96),(R (R Z2592 u113 113) u122 122),Z3656⟩,⟨(R u70 Z661 70),(R u96 Z1638 96),Z2804,Z3877⟩,⟨Z882,Z1905,(R (R Z3206 u122 122) u125 125),Z3975⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4137,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1144 71),(R u48 (R u46 Z2342 46) 48),Z3498⟩,⟨Z477,(R u29 Z1432 29),Z2701,Z3742⟩,⟨(R u7 Z706 7),Z1701,(R u115 Z2849 115),Z3902⟩,⟨(R u115 Z937 115),(R u7 Z1976 7),Z3246,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R u57 Z2083 57),Z3333⟩,⟨(R u7 (R u6 Z317 6) 7),(R u121 (R u89 Z1257 89) 121),(R Z2432 u112 112),Z3564⟩,⟨Z554,Z1534,(R u56 Z2754 56),Z3818⟩,⟨Z792,(R (R Z1772 u43 43) u51 51),Z3052,Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1067 6),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3386⟩,⟨(R u89 (R u65 Z402 65) 89),(R (R Z1343 u25 25) u28 28),(R (R Z2562 u52 52) u58 58),Z3620⟩,⟨Z613,(R Z1586 u93 93),Z2778,Z3859⟩,⟨Z849,(R Z1875 u5 5),(R u57 (R u29 Z3112 29) 57),(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4108 u100 100),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R (R Z2324 u105 105) u110 110),Z3439⟩,⟨Z451,Z1411,(R u115 Z2639 115),Z3663⟩,⟨(R u70 Z673 70),(R u1 Z1647 1),(R u56 Z2809 56),Z3881⟩,⟨Z892,(R u46 (R u6 Z1920 6) 46),Z3211,Z3979⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4150,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1152 71),(R u46 Z2348 46),Z3508⟩,⟨(R u107 Z504 107),(R u29 (R Z1453 u25 25) 29),Z2710,Z3760⟩,⟨(R u71 Z721 71),Z1710,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3906⟩,⟨Z951,(R u71 Z1997 71),(R (R Z3260 u123 123) u125 125),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4012,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z973 u28 28) u52 52),(R u71 Z2004 71),(R u96 Z3303 96)⟩,⟨⟨(R u71 Z302 71),Z4161,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1163,(R u48 Z2386 48),Z3515⟩,⟨(R u107 Z519 107),(R u29 Z1488 29),Z2723,Z3774⟩,⟨(R u71 Z730 71),Z1725,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u29 Z1013 29),Z2126,Z3352⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z1291 u25 25) u28 28) u58 58),(R u57 Z2493 57),Z3572⟩,⟨Z575,(R u29 Z1550 29),Z2759,Z3827⟩,⟨(R u1 Z808 1),(R Z1821 u44 44),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4065 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1076 6),(R u107 Z2253 107),Z3413⟩,⟨Z424,(R u89 Z1350 89),Z2579,Z3642⟩,⟨(R u6 Z638 6),(R u96 Z1623 96),Z2788,Z3864⟩,⟨Z863,Z1889,(R u57 (R u29 Z3123 29) 57),Z3962⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4116,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1120 7),(R u48 (R u46 Z2331 46) 48),Z3469⟩,⟨Z463,Z1417,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3697⟩,⟨(R u7 Z691 7),(R u65 Z1670 65),Z2821,Z3886⟩,⟨Z903,(R u70 Z1941 70),Z3231,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4016,(R u1 Z16 1),(R u1 Z16 1)⟩,Z978,(R u56 Z2023 56),Z3319⟩,⟨(R u71 Z310 71),(R u96 Z1191 96),(R u107 Z2419 107),Z3522⟩,⟨Z529,(R u96 Z1518 96),Z2729,Z3780⟩,⟨(R u48 Z746 48),(R Z1742 u100 100),(R u57 Z2923 57),Z3921⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4045,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1034,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3375⟩,⟨(R u1 Z377 1),(R (R Z1295 u28 28) u58 58),(R u57 Z2506 57),Z3589⟩,⟨Z579,(R u96 Z1565 96),(R u56 Z2764 56),Z3831⟩,⟨(R u65 Z824 65),(R (R Z1825 u44 44) u52 52),(R (R Z3099 u122 122) u123 123),Z3944⟩⟩,⟨⟨⟨Z163,Z4072,Z163,Z163⟩,(R u70 Z1089 70),Z2276,Z3424⟩,⟨Z434,(R Z1373 u123 123),(R (R Z2588 u113 113) u122 122),Z3652⟩,⟨(R u6 Z650 6),(R u96 Z1635 96),(R Z2801 u120 120),Z3874⟩,⟨Z875,(R Z1900 u69 69),(R (R Z3180 u58 58) u64 64),Z3970⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4122,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),(R u46 Z2339 46),Z3488⟩,⟨Z471,Z1421,Z2688,Z3710⟩,⟨(R u7 Z700 7),Z1693,(R u115 Z2845 115),Z3899⟩,⟨(R u115 Z928 115),(R u7 Z1968 7),(R Z3235 u64 64),(R Z3992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,Z995,(R u57 Z2072 57),Z3325⟩,⟨(R u71 (R Z314 u69 69) 71),(R u121 (R u89 Z1246 89) 121),Z2424,Z3546⟩,⟨(R (R Z551 u28 28) u44 44),(R u96 Z1523 96),(R (R Z2751 u113 113) u125 125),Z3805⟩,⟨(R u96 Z771 96),Z1746,(R u57 Z3000 57),Z3929⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4051 u100 100),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1060 6),(R u107 Z2201 107),Z3382⟩,⟨(R Z391 u25 25),Z1312,Z2548,Z3596⟩,⟨(R Z602 u5 5),(R u96 Z1570 96),(R u56 Z2768 56),Z3837⟩,⟨(R u89 (R u65 Z835 65) 89),Z1864,(R u57 Z3106 57),Z3948⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4102 u100 100),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1099 70),(R u46 Z2283 46),Z3434⟩,⟨Z446,(R u96 Z1408 96),(R u115 Z2626 115),Z3658⟩,⟨(R u70 Z664 70),(R u96 Z1639 96),(R Z2805 u120 120),Z3878⟩,⟨Z884,(R u6 Z1912 6),(R (R (R Z3207 u110 110) u122 122) u125 125),Z3976⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4138,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1146 71),(R u48 (R u46 Z2343 46) 48),Z3500⟩,⟨Z480,(R u29 (R Z1449 u25 25) 29),Z2704,Z3749⟩,⟨(R u71 Z714 71),Z1704,(R u115 Z2850 115),Z3903⟩,⟨(R u115 Z939 115),(R u7 Z1977 7),Z3247,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4031,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1002,(R Z2086 u43 43),Z3335⟩,⟨(R u7 (R u6 Z318 6) 7),(R u121 (R u89 Z1258 89) 121),(R u48 (R u46 Z2437 46) 48),Z3566⟩,⟨Z556,(R u29 Z1545 29),(R u56 Z2755 56),Z3820⟩,⟨(R u1 Z795 1),(R u115 Z1784 115),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4058,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1069 6),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3388⟩,⟨(R u65 Z405 65),(R (R Z1344 u25 25) u28 28),(R (R Z2563 u52 52) u58 58),Z3632⟩,⟨Z619,(R u96 Z1614 96),Z2784,Z3860⟩,⟨Z854,(R Z1877 u5 5),(R u57 Z3116 57),(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4110 u100 100),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3441⟩,⟨Z454,(R u96 Z1412 96),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3665⟩,⟨(R u70 Z676 70),(R u1 Z1649 1),(R u56 Z2810 56),Z3882⟩,⟨Z895,(R u46 (R u6 Z1923 6) 46),Z3226,Z3980⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4151,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1153 71),(R u46 Z2354 46),Z3509⟩,⟨Z506,(R u29 (R Z1454 u25 25) 29),Z2713,Z3762⟩,⟨(R u71 Z723 71),Z1715,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3907⟩,⟨Z952,(R u71 Z1999 71),(R (R Z3263 u123 123) u125 125),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4013,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z975 u28 28) u52 52),(R u48 Z2016 48),(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u71 Z303 71),Z4165,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u56 Z1170 56),(R u48 Z2390 48),Z3517⟩,⟨Z521,(R u29 Z1490 29),Z2724,Z3775⟩,⟨(R u71 Z732 71),Z1727,(R u57 Z2919 57),(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z35,Z4039,Z35,Z35⟩,(R u29 Z1019 29),(R u46 Z2135 46),Z3353⟩,⟨Z368,(R (R (R Z1292 u25 25) u28 28) u58 58),(R u57 Z2496 57),Z3574⟩,⟨Z576,Z1552,Z2760,Z3828⟩,⟨(R u1 Z811 1),(R Z1822 u52 52),Z3095,Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4066,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1077 6),(R u107 Z2259 107),Z3415⟩,⟨Z425,(R u89 Z1360 89),Z2580,Z3644⟩,⟨(R u6 Z641 6),(R u96 Z1626 96),Z2796,Z3866⟩,⟨Z866,Z1890,(R u57 (R u29 Z3124 29) 57),Z3965⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4118,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1124 7),(R u48 (R u46 Z2332 46) 48),Z3470⟩,⟨Z466,(R u96 Z1418 96),(R u115 Z2675 115),Z3699⟩,⟨(R u7 Z694 7),(R u65 Z1673 65),(R Z2832 u51 51),Z3896⟩,⟨(R Z921 u51 51),(R u70 Z1950 70),(R Z3232 u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4017,(R u1 Z17 1),(R u1 Z17 1)⟩,Z979,(R u56 (R u48 Z2025 48) 56),Z3320⟩,⟨(R u71 Z311 71),(R u96 Z1194 96),(R u107 Z2420 107),Z3524⟩,⟨Z532,(R u96 Z1519 96),Z2736,Z3782⟩,⟨(R u48 Z752 48),(R Z1743 u100 100),(R u57 Z2924 57),Z3922⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4046,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1043,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3376⟩,⟨(R u1 Z379 1),(R u89 Z1298 89),(R Z2511 u51 51),Z3591⟩,⟨Z580,(R u96 Z1566 96),(R u56 Z2765 56),Z3832⟩,⟨(R u89 (R u65 Z826 65) 89),Z1852,(R (R Z3100 u122 122) u123 123),Z3945⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4074,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1091 70),(R u46 Z2277 46),Z3425⟩,⟨Z437,(R u96 Z1402 96),(R (R Z2589 u113 113) u122 122),Z3653⟩,⟨(R u46 (R u6 Z651 6) 46),(R u96 Z1636 96),(R Z2802 u120 120),Z3875⟩,⟨Z878,(R Z1901 u69 69),Z3199,Z3973⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4133,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1130 7),(R u48 (R u46 Z2340 46) 48),Z3491⟩,⟨Z472,(R u29 Z1430 29),(R (R Z2699 u100 100) u120 120),Z3713⟩,⟨(R u7 Z703 7),Z1695,Z2846,Z3900⟩,⟨(R u115 Z931 115),(R u7 Z1973 7),(R Z3236 u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,Z998,(R u57 Z2074 57),Z3328⟩,⟨Z315,(R u121 (R u89 Z1251 89) 121),(R u107 Z2425 107),Z3550⟩,⟨(R (R Z552 u28 28) u44 44),Z1526,(R (R Z2752 u113 113) u125 125),Z3806⟩,⟨(R u96 Z777 96),Z1747,(R u57 Z3003 57),Z3930⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4052,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1063 6),(R u107 Z2205 107),Z3384⟩,⟨(R u65 Z396 65),(R Z1321 u122 122),Z2551,Z3611⟩,⟨Z607,Z1578,Z2770,Z3854⟩,⟨Z845,Z1866,(R u57 Z3110 57),Z3949⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4104 u100 100),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1100 70),Z2302,Z3436⟩,⟨Z448,Z1409,(R u115 Z2627 115),Z3660⟩,⟨(R u70 Z667 70),Z1640,Z2806,Z3879⟩,⟨Z886,(R u46 (R u6 Z1914 6) 46),(R (R (R Z3209 u110 110) u122 122) u125 125),Z3977⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4139,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1148 71),(R u48 (R u46 Z2345 46) 48),Z3501⟩,⟨(R Z496 u43 43),(R u29 (R Z1450 u25 25) 29),Z2706,Z3756⟩,⟨(R u71 Z717 71),Z1705,(R Z2856 u120 120),Z3904⟩,⟨(R u115 Z942 115),(R u7 Z1978 7),(R (R Z3258 u123 123) u125 125),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,Z2117,Z3337⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R u89 Z1263 89) u93 93),(R u48 (R u46 Z2439 46) 48),Z3568⟩,⟨Z566,(R u29 Z1546 29),(R u56 Z2756 56),Z3823⟩,⟨(R u1 Z798 1),(R u115 (R u107 Z1786 107) 115),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1071 6),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3390⟩,⟨(R u89 (R u65 Z408 65) 89),(R (R Z1345 u25 25) u28 28),(R (R Z2565 u52 52) u58 58),Z3633⟩,⟨(R (R Z627 u69 69) u93 93),(R u96 Z1617 96),Z2785,Z3861⟩,⟨Z856,Z1880,(R u57 Z3117 57),Z3957⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4111 u100 100),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1110,(R (R Z2326 u110 110) u125 125),Z3443⟩,⟨Z457,(R u96 Z1413 96),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3670⟩,⟨(R Z682 u110 110),(R u1 Z1650 1),(R u56 Z2814 56),Z3883⟩,⟨Z896,(R u6 Z1924 6),Z3227,Z3981⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4152,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1155 71),Z2382,Z3510⟩,⟨(R u107 Z507 107),Z1481,Z2719,Z3763⟩,⟨(R u71 Z726 71),Z1716,(R u56 (R Z2882 u52 52) 56),Z3908⟩,⟨Z954,(R u71 Z2000 71),Z3291,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4014,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z976 u28 28) u52 52),(R u56 (R u48 Z2019 48) 56),Z3317⟩,⟨⟨(R u71 Z308 71),Z4166,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u56 Z1176 56),(R u48 Z2392 48),Z3519⟩,⟨Z527,Z1499,Z2725,Z3776⟩,⟨Z735,Z1736,(R u57 Z2920 57),Z3917⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4041,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u29 Z1022 29),(R (R Z2141 u44 44) u58 58),Z3372⟩,⟨(R u1 Z370 1),(R (R (R Z1293 u25 25) u28 28) u58 58),(R u57 Z2497 57),Z3575⟩,⟨Z577,Z1553,Z2761,Z3829⟩,⟨(R Z814 u25 25),(R (R Z1823 u44 44) u52 52),Z3096,Z3942⟩⟩,⟨⟨⟨Z161,Z4068,Z161,Z161⟩,Z1079,Z2265,Z3417⟩,⟨Z431,(R u89 Z1362 89),Z2583,Z3645⟩,⟨(R u46 (R u6 Z642 6) 46),(R u96 Z1633 96),Z2797,Z3868⟩,⟨Z868,Z1892,Z3158,Z3966⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4120,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1126 7),(R u48 (R u46 Z2333 46) 48),Z3472⟩,⟨Z468,(R u96 Z1419 96),(R u115 Z2677 115),Z3701⟩,⟨(R u7 Z695 7),(R u65 Z1679 65),(R u115 Z2843 115),Z3897⟩,⟨(R Z923 u51 51),Z1958,(R Z3233 u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4021,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R u56 (R u48 Z2028 48) 56),Z3321⟩,⟨(R u71 Z312 71),(R u96 Z1200 96),(R u107 Z2421 107),Z3531⟩,⟨Z538,(R u96 Z1520 96),(R (R Z2747 u113 113) u125 125),Z3783⟩,⟨(R Z760 u32 32),Z1744,(R u57 Z2926 57),Z3925⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4047,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1051 u69 69) u93 93),(R (R Z2167 u105 105) u122 122),Z3378⟩,⟨(R u1 Z383 1),(R u89 Z1301 89),Z2541,Z3593⟩,⟨(R u29 Z590 29),(R u96 Z1567 96),(R u56 Z2766 56),Z3833⟩,⟨(R u65 Z830 65),Z1858,(R (R Z3101 u122 122) u123 123),Z3946⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4075,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1093 70),(R u46 Z2278 46),Z3427⟩,⟨Z440,(R u96 Z1406 96),(R (R Z2591 u113 113) u122 122),Z3654⟩,⟨(R u46 (R u6 Z653 6) 46),(R u96 Z1637 96),(R Z2803 u120 120),Z3876⟩,⟨Z880,(R Z1902 u69 69),(R (R (R Z3205 u110 110) u122 122) u125 125),Z3974⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4135,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1142 71),(R u48 (R u46 Z2341 46) 48),Z3495⟩,⟨Z474,(R u29 Z1431 29),Z2700,Z3735⟩,⟨(R u7 Z704 7),Z1696,Z2847,Z3901⟩,⟨(R u115 Z933 115),(R u7 Z1974 7),Z3245,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,(R u57 Z2081 57),Z3331⟩,⟨(R u7 (R u6 Z316 6) 7),(R u121 (R u89 Z1252 89) 121),(R u107 Z2427 107),Z3563⟩,⟨(R (R Z553 u28 28) u44 44),(R Z1532 u93 93),Z2753,Z3816⟩,⟨(R Z787 u112 112),(R (R Z1770 u43 43) u51 51),(R u57 Z3012 57),Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4054,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1065 6),(R u107 Z2214 107),Z3385⟩,⟨(R u65 Z399 65),Z1322,Z2560,Z3613⟩,⟨Z610,Z1579,Z2771,Z3858⟩,⟨Z847,(R Z1874 u5 5),(R u57 Z3111 57),Z3950⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4106 u100 100),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3437⟩,⟨Z450,Z1410,(R u115 Z2630 115),Z3661⟩,⟨(R u70 Z670 70),(R u1 Z1644 1),(R u56 Z2808 56),Z3880⟩,⟨Z889,(R u6 Z1915 6),(R (R Z3210 u110 110) u122 122),Z3978⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4148,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1150 71),(R u46 Z2346 46),Z3505⟩,⟨(R Z500 u43 43),(R u29 (R Z1451 u25 25) 29),Z2707,Z3759⟩,⟨(R u71 Z720 71),Z1707,(R u56 Z2862 56),Z3905⟩,⟨Z945,Z1979,(R (R Z3259 u123 123) u125 125),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4033,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R u46 Z2122 46),Z3339⟩,⟨(R u71 (R u70 Z342 70) 71),Z1269,(R u48 (R u46 Z2450 46) 48),Z3569⟩,⟨Z569,(R u29 Z1547 29),(R u56 Z2757 56),Z3825⟩,⟨(R u1 Z802 1),(R u115 (R u107 Z1789 107) 115),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4061,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1073 6),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3401⟩,⟨(R u89 (R u65 Z411 65) 89),(R (R Z1346 u25 25) u28 28),(R Z2566 u58 58),Z3635⟩,⟨(R (R Z632 u69 69) u93 93),(R u96 Z1620 96),Z2786,Z3862⟩,⟨Z858,Z1883,(R u57 (R u29 Z3118 29) 57),Z3958⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4112 u100 100),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1116 7),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3445⟩,⟨Z459,(R u96 Z1414 96),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3684⟩,⟨Z686,(R u1 Z1655 1),(R u56 Z2815 56),Z3884⟩,⟨Z898,(R u46 (R u6 Z1925 6) 46),Z3228,Z3982⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4159,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1156 71),(R u48 Z2384 48),Z3512⟩,⟨(R u107 Z510 107),(R u29 Z1486 29),Z2721,Z3767⟩,⟨(R u71 Z727 71),Z1718,(R (R u56 Z2883 56) u64 64),Z3909⟩,⟨Z957,(R u71 Z2002 71),(R u96 Z3294 96),Z4010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474097 ok2474097)
