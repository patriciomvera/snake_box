import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (lf 155653) (lf 7449468967) (lf 51133398294605) (lf 3506485)) (node (lf 1433759) (lf 16711622839) (lf 59930564976683) (lf 3473785)) (node (lf 1261025489527668744) (lf 1153025970829459632) (lf 1153058409375531192) (lf 589831)) (node (lf 29140078370853) (lf 7449862223) (lf 3482023) (lf 136350717116456))) (node (node (lf 565253) (lf 434227) (lf 139103053717661) (lf 3408201)) (node (lf 5570207763) (lf 4228276251) (lf 139104396091565) (lf 3473791)) (node (lf 1946378261) (lf 55530505183301) (lf 14020088513050138345532) (lf 17046683655)) (node (lf 10846928731713944436742) (lf 6107603027) (lf 3293455) (lf 12214632502))) (node (node (lf 684626317392527492) (lf 103916265447573) (lf 17114587295) (lf 3473749)) (node (lf 83418980732527781374738436) (lf 16980091061) (lf 17114718383) (lf 12080685108)) (node (lf 1302559) (lf 58829174317131) (lf 115457101795695841518534718) (lf 819217)) (node (lf 8560118009301034123428) (lf 119311307415701) (lf 3244315) (lf 14227947604))) (node (node (lf 918828892453732484) (lf 11437512784544503578646) (lf 1603340847750348836) (lf 3391851)) (node (lf 10256632915856606773254) (lf 17114325151) (lf 679987) (lf 16644087928)) (node (lf 8191210140627843104918) (lf 14027432139) (lf 17249050865) (lf 116558433779736)) (node (lf 4094009381) (lf 136903762026649) (lf 3375401) (lf 1966186)))) (node (node (node (lf 286727) (lf 12819226791) (lf 6241820701) (lf 3424567)) (node (lf 1187857) (lf 12416622761) (lf 13355992207901063725098) (lf 3219847)) (node (lf 7969822190145161560200) (lf 1153024871049330848) (lf 1024123) (lf 14630469639)) (node (lf 88253503491431971867082756) (lf 16040730831) (lf 3178761) (lf 12080185396))) (node (node (lf 1613957) (lf 3691405347) (lf 1826911) (lf 3342667)) (node (lf 10134659219) (lf 11585104750432842235930) (lf 138554371571884) (lf 1105925)) (node (lf 6241361941) (lf 13691822212) (lf 140754468831420) (lf 11274616849)) (node (lf 11745435815) (lf 6107586579) (lf 3162391) (lf 138550679928886))) (node (node (lf 630801) (lf 103366442524836) (lf 6376005665) (lf 3391835)) (node (lf 117108525703317) (lf 139100905971869) (lf 141303419314353) (lf 1089608)) (node (lf 2080595991) (lf 58829979607107) (lf 140754603065534) (lf 1966097)) (node (lf 8560118009301034107016) (lf 118761551593620) (lf 3211553) (lf 139652204838996))) (node (node (lf 385031) (lf 105015642742935) (lf 1958087) (lf 3309935)) (node (lf 12282175639) (lf 12819341497) (lf 8523800631) (lf 17046741118)) (node (lf 10625473221738958618640) (lf 14027432133) (lf 3187075) (lf 16107372568)) (node (lf 12685025453) (lf 104576584825608357357961242) (lf 3506473) (lf 16644964472)))) (node (node (node (lf 9518817198302440767492) (lf 1369121227842879504) (lf 68725718556701) (lf 3391803)) (node (lf 663569) (lf 136901614280857) (lf 59930565189709) (lf 3441021)) (node (lf 6107127827) (lf 5570650179) (lf 8255266907) (lf 868359)) (node (lf 94569275629700) (lf 16040845519) (lf 3244301) (lf 12080463924))) (node (node (lf 581639) (lf 1482805) (lf 8523604047) (lf 3211601)) (node (lf 1220629) (lf 4094074909) (lf 1648378493627121710) (lf 1187845)) (node (lf 12684861595) (lf 43435608825923) (lf 2089087) (lf 12214255633)) (node (lf 1384489) (lf 51132995624981) (lf 3375385) (lf 819272))) (node (node (lf 1286289) (lf 846777897163456660) (lf 1585318752055590944) (lf 3375457)) (node (lf 7822122132367603810436) (lf 8523341871) (lf 9445818464107209818288) (lf 14630821978)) (node (lf 10805829783) (lf 14631403723) (lf 141304359002361) (lf 16912449553)) (node (lf 7181000739) (lf 14966907031) (lf 3457315) (lf 136354072559706))) (node (node (lf 647215) (lf 855785096552431766) (lf 130857454583974) (lf 3424627)) (node (lf 12282224791) (lf 17248542897) (lf 25233924214) (lf 10200743943)) (node (lf 2617548835) (lf 15906480325) (lf 3252619) (lf 98967321215016)) (node (lf 15906349229) (lf 122060556427418) (lf 3309867) (lf 139654620758136)))) (node (node (node (lf 1089541) (lf 16174686381) (lf 121510733455517) (lf 3547567)) (node (lf 1712273) (lf 136901614182553) (lf 68726792429645) (lf 3359103)) (node (lf 119857371906203) (lf 55530236715075) (lf 68726792364093) (lf 16643981319)) (node (lf 25841275035683) (lf 5436448841) (lf 3162383) (lf 139650057355316))) (node (node (lf 1630343) (lf 1387141674136125460) (lf 14967070879) (lf 3342675)) (node (lf 29139004497941) (lf 68723570810925) (lf 16175194287) (lf 10201636888)) (node (lf 12684861589) (lf 12101424440460528091144) (lf 14093884496544902529086) (lf 14227767313)) (node (lf 1333091880732508168) (lf 1531270608053633044) (lf 3490073) (lf 16912449608))) (node (node (lf 1417349) (lf 34638307581975) (lf 195720318328900) (lf 3375461)) (node (lf 30238247673875) (lf 12819292335) (lf 974931) (lf 1089642)) (node (lf 12819095707) (lf 6241755205) (lf 17249067257) (lf 92369177608216)) (node (lf 3020251173) (lf 14899789974) (lf 3211559) (lf 1966180))) (node (node (lf 1695889) (lf 101717107974297) (lf 136905372803241) (lf 3375481)) (node (lf 18143619751945) (lf 17248526513) (lf 140754200363224) (lf 12080021511)) (node (lf 1351717) (lf 5436465223) (lf 3326211) (lf 119858042454056)) (node (lf 7449485359) (lf 6241869909) (lf 3375413) (lf 7449485359))))) (node (node (node (node (lf 286725) (lf 7449600047) (lf 68725718605909) (lf 3522869)) (node (lf 1695903) (lf 101717107875993) (lf 61030076604459) (lf 3506553)) (node (lf 119307280507017) (lf 1153025970829459616) (lf 8523849851) (lf 1105992)) (node (lf 55528357437477) (lf 100949364644900102929465414) (lf 3514795) (lf 138549740404776))) (node (node (lf 1122437) (lf 3557187619) (lf 995415378645057692) (lf 3424585)) (node (lf 1812127763) (lf 11585104751533025017898) (lf 138554573168844) (lf 3506559)) (node (lf 4093878299) (lf 55531042054213) (lf 141304224653533) (lf 17046757502)) (node (lf 10846928735012546469894) (lf 5704933443) (lf 3326223) (lf 12214681654))) (node (node (lf 756683911430455428) (lf 101716973625493) (lf 1144036915530023070) (lf 3490133)) (node (lf 99516071190675) (lf 16980091053) (lf 132507192107185) (lf 12214255621)) (node (lf 2214846491) (lf 58829040083011) (lf 141304358887615) (lf 1187940)) (node (lf 8560081976655523119240) (lf 121510330671253) (lf 3277083) (lf 16107864148))) (node (node (lf 253969) (lf 11437512780695877238806) (lf 1908935) (lf 3457387)) (node (lf 10268893331) (lf 140200551833775) (lf 1666398940255895602) (lf 16912449541)) (node (lf 1318945) (lf 13758980293) (lf 17249018097) (lf 119856968712216)) (node (lf 7315234853) (lf 136354006204568) (lf 3408169) (lf 16643981418)))) (node (node (node (lf 548871) (lf 16040452263) (lf 8389369933) (lf 3473719)) (node (lf 139273) (lf 12416622745) (lf 13355992209000575352874) (lf 3375485)) (node (lf 1269787) (lf 4765294659) (lf 8523833451) (lf 14630838362)) (node (lf 88255274378863047984037892) (lf 13893198023) (lf 3227913) (lf 116560312827956))) (node (node (lf 73735) (lf 3691405331) (lf 6376087631) (lf 3457357)) (node (lf 10403094675) (lf 11585104751532353863706) (lf 1957999) (lf 1089543)) (node (lf 6241624093) (lf 14228693124) (lf 140754468700348) (lf 11275477032)) (node (lf 12282306727) (lf 12470404363979179180050) (lf 3211543) (lf 139650191573046))) (node (node (lf 237573) (lf 103366442524820) (lf 6241787937) (lf 3440987)) (node (lf 117110136316053) (lf 1135011022027194524) (lf 9445818464107210014928) (lf 14227767301)) (node (lf 6375596059) (lf 12175256455500821782594) (lf 140754602934462) (lf 1966225)) (node (lf 3154485291) (lf 120960574849172) (lf 3277089) (lf 14630551642))) (node (node (lf 647175) (lf 104465954168998) (lf 1958055) (lf 3482023)) (node (lf 100615985488019) (lf 17248542909) (lf 2039929) (lf 139271)) (node (lf 10805829785) (lf 14832771277) (lf 3195139) (lf 136349643374616)) (node (lf 15906250925) (lf 104576584825608357357895706) (lf 3522857) (lf 16913399932)))) (node (node (node (lf 1204357) (lf 11879702697) (lf 105181121517887267174711324) (lf 3440955)) (node (lf 1187977) (lf 12416524441) (lf 59930565189677) (lf 3473789)) (node (lf 10404368998033204142098) (lf 1613893) (lf 1007723) (lf 1106026)) (node (lf 98967322140804) (lf 8781650092566125297862) (lf 3260685) (lf 16107601972))) (node (node (lf 1122439) (lf 29140480991253) (lf 8523603999) (lf 3162451)) (node (lf 29138736029715) (lf 8389107765) (lf 1648386740299874350) (lf 1089553)) (node (lf 14832345243) (lf 1468216364241534982) (lf 69826975096895) (lf 12215001142)) (node (lf 10920688686960707141640) (lf 46734814781461) (lf 3408153) (lf 868424))) (node (node (lf 1417361) (lf 1499191) (lf 193520355377184) (lf 3440993)) (node (lf 7822230220957683957892) (lf 8523341855) (lf 9445818464106941382832) (lf 819205)) (node (lf 12819112095) (lf 5436448843) (lf 141304359002353) (lf 16912621692)) (node (lf 10994736874783114616866) (lf 14899937478) (lf 3178789) (lf 138553095848026))) (node (node (lf 9961593105864873607174) (lf 104465886920854) (lf 16712081641) (lf 3473779)) (node (lf 6715326495144419672198) (lf 17248542881) (lf 25233924214) (lf 10201653272)) (node (lf 2885984291) (lf 15906611405) (lf 3260675) (lf 100066832859176)) (node (lf 8707709976289488486564) (lf 120960977551514) (lf 3178801) (lf 139654889193596)))) (node (node (node (lf 73733) (lf 16174686377) (lf 139103053766861) (lf 3227973)) (node (lf 1204243) (lf 4228358187) (lf 68726792429613) (lf 3383707)) (node (lf 119857371898002) (lf 46734412128323) (lf 1711436586065690716) (lf 16644104312)) (node (lf 30239321546787) (lf 12396576851988690042896) (lf 3211535) (lf 12214403126))) (node (node (lf 40134926082057) (lf 1387137825643986964) (lf 140202699612367) (lf 3375445)) (node (lf 46731190542357) (lf 68723570810909) (lf 140203907735759) (lf 11274616837)) (node (lf 14832345237) (lf 1477220814650114056) (lf 14093884496544902398014) (lf 14228267092)) (node (lf 1333091880732491784) (lf 12544200348022960848916) (lf 3522841) (lf 17046683720))) (node (node (lf 1417373) (lf 65425170161687) (lf 195720318328868) (lf 3391845)) (node (lf 30238650343447) (lf 12819292319) (lf 974899) (lf 1966085)) (node (lf 14966579355) (lf 7315497029) (lf 17249067249) (lf 98966247473176)) (node (lf 4094009387) (lf 16711885013) (lf 3227943) (lf 16643981412))) (node (node (lf 1302663) (lf 136901614297269) (lf 136355549880488) (lf 3408249)) (node (lf 1261025489527685140) (lf 17248526497) (lf 140754200363192) (lf 12080701492)) (node (lf 29139809902627) (lf 6376005711) (lf 3350935) (lf 11275108392)) (node (lf 3154468903) (lf 6241869901) (lf 3391797) (lf 3154468903))))) (node (node (node (node (lf 548869) (lf 12819243183) (lf 6241820749) (lf 3359031)) (node (lf 1695919) (lf 136901614297257) (lf 13355992209000642732106) (lf 3539321)) (node (lf 6789122479188201341064) (lf 1153025970829394080) (lf 8389615723) (lf 14227767303)) (node (lf 55528894308389) (lf 14027448523) (lf 3547567) (lf 139649252048936))) (node (node (lf 1220741) (lf 3557187603) (lf 1135028616763637916) (lf 3457353)) (node (lf 5570224147) (lf 11585104751533025017882) (lf 138554573168812) (lf 3539327)) (node (lf 2214830101) (lf 55531042086981) (lf 139104127525053) (lf 10200743953)) (node (lf 10846928735012479320070) (lf 5704933395) (lf 3227925) (lf 16107618358))) (node (node (lf 237585) (lf 103915996881045) (lf 6376104017) (lf 3539285)) (node (lf 117108257235091) (lf 16980091037) (lf 132507057856689) (lf 12214902838)) (node (lf 4228128799) (lf 58829979623499) (lf 141304358756543) (lf 868369)) (node (lf 8560118005452542083208) (lf 120960776315076) (lf 3522845) (lf 136353669906516))) (node (node (lf 385041) (lf 93696104730988573316399126) (lf 1908903) (lf 3309933)) (node (lf 100615985504407) (lf 140200551833759) (lf 8523817079) (lf 16912523388)) (node (lf 2214846489) (lf 14832738507) (lf 1157564759124410608) (lf 10201366552)) (node (lf 7315365933) (lf 1794139) (lf 3424553) (lf 16912449642)))) (node (node (node (lf 286739) (lf 16040583343) (lf 8389369885) (lf 3522871)) (node (lf 270353) (lf 16711622837) (lf 1941613) (lf 3391869)) (node (lf 6107144219) (lf 5570601027) (lf 8523833435) (lf 819207)) (node (lf 88255274414894044026257412) (lf 14966972619) (lf 3178765) (lf 119858847760436))) (node (node (lf 188423) (lf 417827) (lf 8523604059) (lf 3457359)) (node (lf 10403111059) (lf 1548349) (lf 69826438324303) (lf 1106053)) (node (lf 85837127663781805736280084) (lf 116561924366468) (lf 139104060407996) (lf 12080021521)) (node (lf 12282355879) (lf 1744981) (lf 3227927) (lf 14227767368))) (node (node (lf 368669) (lf 101167217803412) (lf 193520355475536) (lf 3178845)) (node (lf 117110136348821) (lf 1564735) (lf 9445818464107210014896) (lf 14228168788)) (node (lf 6375596055) (lf 12175328513094859710530) (lf 1153061708313116862) (lf 16643981329)) (node (lf 7181017131) (lf 14967054535) (lf 3359011) (lf 14630600794))) (node (node (lf 385055) (lf 104465954168982) (lf 1630375) (lf 3359091)) (node (lf 10671546515) (lf 12819308721) (lf 25233924214) (lf 1187847)) (node (lf 10805813401) (lf 15906513101) (lf 3219847) (lf 138548666662936)) (node (lf 12684992677) (lf 122060556427466) (lf 3162411) (lf 17047617662)))) (node (node (node (lf 1204359) (lf 16174686383) (lf 121510733455565) (lf 3522875)) (node (lf 1319057) (lf 16711622825) (lf 68726792478797) (lf 3506557)) (node (lf 120407194820755) (lf 42336097181763) (lf 1007707) (lf 1966087)) (node (lf 98967590576260) (lf 1712209) (lf 3293453) (lf 136351522422836))) (node (node (lf 1237127) (lf 33538661720085) (lf 14967070927) (lf 3227987)) (node (lf 46730922074131) (lf 8389107757) (lf 17114734831) (lf 1187973)) (node (lf 12684894365) (lf 1695943) (lf 69826438225983) (lf 589841)) (node (lf 1333091880732508196) (lf 1531274456545771588) (lf 3424537) (lf 1966152))) (node (node (lf 1679505) (lf 34638307680279) (lf 193520221159456) (lf 3490145)) (node (lf 7822230220957885309060) (lf 69823216672815) (lf 9445818463007429755056) (lf 1089636)) (node (lf 14966595743) (lf 7315497035) (lf 17249067261) (lf 17046683665)) (node (lf 1425579) (lf 14899937430) (lf 3195173) (lf 139652607492186))) (node (node (lf 1302673) (lf 12416639157) (lf 16175145129) (lf 3539315)) (node (lf 1253401) (lf 12685090993) (lf 3080313) (lf 11274616839)) (node (lf 2886000675) (lf 1695823) (lf 3285391) (lf 11274879016)) (node (lf 1433647) (lf 122060489179290) (lf 3211569) (lf 1433647)))) (node (node (node (lf 172037) (lf 8855234388183685070992) (lf 139103053766813) (lf 3227975)) (node (lf 1543675923) (lf 4228358171) (lf 13429720636300764741676) (lf 3408255)) (node (lf 1286173) (lf 55531042021443) (lf 1711436586065690684) (lf 16912449543)) (node (lf 30239724216359) (lf 132505178595533) (lf 3244303) (lf 116560447045686))) (node (node (lf 79790579942186610048679940) (lf 11363464594523139899412) (lf 140202699612319) (lf 3391829)) (node (lf 46732801155093) (lf 12685058221) (lf 140203907735727) (lf 11275378728)) (node (lf 14832607389) (lf 1477224663142154248) (lf 14093884496544365527102) (lf 14630469649)) (node (lf 128104984289447) (lf 1531274456545656852) (lf 3162395) (lf 119860995244116))) (node (node (lf 1679517) (lf 65424633159703) (lf 195719848296484) (lf 3424613)) (node (lf 30238650327059) (lf 17114325175) (lf 1007699) (lf 1966213)) (node (lf 12819095703) (lf 7315628109) (lf 141304224751857) (lf 100065759117336)) (node (lf 7315234859) (lf 14564368537) (lf 3260711) (lf 16912449636))) (node (node (lf 1433735) (lf 12416639145) (lf 61030211084363) (lf 3424633)) (node (lf 1261021641035644936) (lf 12416589985) (lf 140754200232120) (lf 12214255623)) (node (lf 55528088969251) (lf 7449747535) (lf 3416479) (lf 11275157544)) (node (lf 7449468971) (lf 8389369947) (lf 3424565) (lf 7449468971))))) (node (node (node (node (lf 155655) (lf 16040468655) (lf 8389369941) (lf 3408183)) (node (lf 927837191354318982) (lf 136901614297241) (lf 13355992209000642732074) (lf 3187075)) (node (lf 7969822186296669536392) (lf 1153025970560958624) (lf 8389615707) (lf 14228185172)) (node (lf 55528894341157) (lf 14966989007) (lf 3383707) (lf 100067638165556))) (node (node (lf 1351813) (lf 450611) (lf 1135028616360984732) (lf 3490121)) (node (lf 5570256915) (lf 11585104751533024952346) (lf 131957301805228) (lf 57349)) (node (lf 4093911069) (lf 97926090784102505085681668) (lf 140754468831452) (lf 10201735192)) (node (lf 100617059377319) (lf 6107586627) (lf 3277077) (lf 136351656640566))) (node (node (lf 368657) (lf 846777897163456660) (lf 6376103969) (lf 3359067)) (node (lf 117110136283283) (lf 139100905971885) (lf 132507057660081) (lf 589829)) (node (lf 6375612447) (lf 58829979639883) (lf 140754603065566) (lf 1187946)) (node (lf 8560118009301034123400) (lf 120960776315028) (lf 3178785) (lf 138552693194836))) (node (node (lf 647185) (lf 105015777091751) (lf 15637995687) (lf 3285391)) (node (lf 10671562903) (lf 1144019320927797406) (lf 8121147447) (lf 17046683653)) (node (lf 2214830105) (lf 15906480331) (lf 3162371) (lf 10201415704)) (node (lf 11879686309) (lf 104576584825608357357961290) (lf 3457321) (lf 17046683754)))) (node (node (node (lf 548883) (lf 1450033) (lf 68725718556749) (lf 3359035)) (node (lf 401425) (lf 136901614280873) (lf 68726792478821) (lf 3416479)) (node (lf 6107160603) (lf 5570617411) (lf 1040507) (lf 1106020)) (node (lf 99517413531813) (lf 14966972615) (lf 3195149) (lf 12080414772))) (node (node (lf 319495) (lf 417811) (lf 6376087583) (lf 3178833)) (node (lf 84672462880915) (lf 4094074925) (lf 69826438324271) (lf 139269)) (node (lf 10537361557) (lf 1630279) (lf 1153060608667254972) (lf 12080783412)) (node (lf 819750800968704134) (lf 51132995625029) (lf 3277079) (lf 14630469704))) (node (node (lf 9887797121271134814212) (lf 103366241058964) (lf 193520355475488) (lf 3318163)) (node (lf 6641530511650192507012) (lf 8523341879) (lf 8892402629997261095088) (lf 14630469637)) (node (lf 10805829787) (lf 13826097355) (lf 140203706269886) (lf 16644186232)) (node (lf 7181033515) (lf 14967054487) (lf 3391779) (lf 16107913306))) (node (node (lf 647199) (lf 101167352037526) (lf 16040648871) (lf 3391859)) (node (lf 12282159251) (lf 17248542905) (lf 25233924214) (lf 1187975)) (node (lf 725166411895472272) (lf 14832738501) (lf 3227907) (lf 139648178307096)) (node (lf 15906218149) (lf 999920078253801626) (lf 3195179) (lf 138555109113976)))) (node (node (node (lf 9798992004) (lf 11879686313) (lf 139103053766869) (lf 3350935)) (node (lf 1450129) (lf 16711622809) (lf 68726792478765) (lf 3539325)) (node (lf 86871888846994) (lf 46734143692867) (lf 2072701) (lf 1966215)) (node (lf 1368103) (lf 5436465225) (lf 3326221) (lf 138550545711156))) (node (node (lf 1368199) (lf 1387141674136125476) (lf 17114587355) (lf 3277139)) (node (lf 46732801122323) (lf 8389107741) (lf 16175194319) (lf 10200743941)) (node (lf 14832378013) (lf 1477224663142154308) (lf 14093884496544902529118) (lf 1187912)) (node (lf 1333088032240467976) (lf 1531274456545771540) (lf 3473689) (lf 16643981384))) (node (node (lf 1286277) (lf 30239992635415) (lf 59930162274341) (lf 3514795)) (node (lf 1237015) (lf 69823216672799) (lf 1007735) (lf 868357)) (node (lf 10671579287) (lf 7315529805) (lf 141304358969585) (lf 17046839422)) (node (lf 1417261) (lf 14497136790) (lf 3227941) (lf 868452))) (node (node (lf 1433745) (lf 101717107974313) (lf 16712016041) (lf 3252619)) (node (lf 18143619768341) (lf 17248526521) (lf 141303956185305) (lf 11275395112)) (node (lf 10699336765825203077155) (lf 5436465227) (lf 3293443) (lf 116559507521576)) (node (lf 3288719399) (lf 1810525) (lf 3309873) (lf 3288719399)))) (node (node (node (lf 303109) (lf 3691421747) (lf 139103053717709) (lf 3260743)) (node (lf 1812111379) (lf 4093992987) (lf 139104396091597) (lf 3441023)) (node (lf 2214830107) (lf 46734412161093) (lf 1711436586065559612) (lf 16912539772)) (node (lf 10846892702916925472774) (lf 114912791199888) (lf 3260687) (lf 119858981978166))) (node (node (lf 79791760533807327459983364) (lf 1387141674136010772) (lf 17114587343) (lf 3424597)) (node (lf 46732801187861) (lf 12685058205) (lf 17114718415) (lf 12080021509)) (node (lf 8117414157133615939732) (lf 1477224663142137864) (lf 14093884494345342271550) (lf 14630920282)) (node (lf 6789194545579406164104) (lf 121510599237781) (lf 3195163) (lf 14227898452))) (node (node (lf 1679533) (lf 11437512784544503578662) (lf 1603340847750348836) (lf 3457381)) (node (lf 10256524826167014998022) (lf 17114325167) (lf 1007667) (lf 16643981317)) (node (lf 14966841503) (lf 100344827939109294114947140) (lf 17249050873) (lf 10201137176)) (node (lf 7315267629) (lf 16711884953) (lf 3309863) (lf 17046683748))) (node (node (lf 1695879) (lf 12416639129) (lf 61030211084331) (lf 3449251)) (node (lf 1261025489527685128) (lf 855787295642878112) (lf 136904768684216) (lf 12214919222)) (node (lf 55528894275619) (lf 7449731143) (lf 3449251) (lf 16107503656)) (node (lf 4228243495) (lf 6241869853) (lf 3473717) (lf 4228243495))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c12a825301c216ac2b685bf0226000c06b82568413082404345b18afe194a12dc8150d31095e010801d003604042d985b50afa15fc2fd863d0ca6212c35f883904b6095c1ed883a84b70b742af86e70dc610b41fe844e84b311cc27c425784f613f212ac003003a006c361825704b2096c12a85b10b6e233a468c43108a6179e1be85368b6f007c00e801b020216cc2db857d0b0217ec2f3884d036e1aec23c86da916f0a3427e45b1803a006c2d888ce905f16e42c1868309e11abe34785fa8b63156445b42578006007400d86af11a216c412b81010b6616e42be85830bf61a0c41788d3913e213600f801d1099211e00f801d108e13f2446c88d0bf12346010801f003a006c26c84db09ce1b7c08085b30afa17ec31e823b07721afc365828d114916c600185b091171a3c32d45b1803a006c080888b0b6122f625080608d5f000c0a4801d0036234445e81010b6216e42c385830d321a0c35786e70ab2234a357c04b0d5e0004353853b0a7210c421682011175234e46086de91a3139c27486df0ab21b9a45ec00301ae007400d88bd0dce1564467c6df119b13c4465c10111931a0c463c6570b7122f6010801d003604042d885b30b72161c2be85830c0a1a6431e868304be14ec270842909e222f2462c57f0cf916f634385bc918715fc33e84ee9183139c27848bf8a760e0429c48bd8dbe0ee441186ca917701cc089859b116b1a242df489f88e61b6a446c5870d3214ea432c21b060d20e613d826c8bbb16042f340038006042c06b85dc8bc3144c36b45dd90ca22d428a86ce8007178416680d70bba000c361828104d9000e001810b01ae095445b801f003a006c45a86cf115a1aec4468559113e0a3427e85e307b615f4365863d107122b62ac889188ee0a5427d45dd8bc20b3400180d7003e00742ee86c3111e1afc150823b11221aec0d588ab84fa09c22eec6df01ae139c12a85dd110e1aea2eec6df09ce007c00e85dd0dbe139c0b188b7059a042c45a86cf053a0a244568303058222aa45cc41f0a4d22de16786e6916b10dc1f883f507b20d94459c38b069d22c633d88af8d1e1a32456c555115713c4371867b07fa15f4346851e914715f4424c5fb1095180e42586be8bc3180c36f800301ae178436188a3109122a61ed84fe914f0a0416e826c914b0f6c27e48a3850a22860d5826e9073008400e8838912f088411d45e18bc2136426d84e90dce225c424c8490d75223635f888d0475225e010801f003a11dc44b86bf047618042c1864307721b2c44dc3db052a13fa2f0c89b0bc21aea424c021003e006c0db85e30afa212244fc01f003606da44ec28d09f5226e44d86bf08ee0a3c30e84fa9137007c00e821f0476097c44cc8030bf1225e14788838ab213ea301c00301ae220c30186c2912b10b429d489388520f52301c01f003a180c35d888709ca1b9c16e888f0d7e224426d823a9123007c00d888d911a17ea447c27504d922362be85e3036d180e0d5885f0d7e088430184e50dce09f416e82708c0706ac30145e18bc2222e2c386051113089c12f4887803e006c0db84f310ab21542f345e1803e006c2f081b6910b10e41ec4883844e139c12f86050b0e19e427a488184360c2243fc6b10d5221fc21f8441010d21fe35886a907b20cd4237808705c2153243ec57d0cf613c2301c01f003a217c2eec86f0d7d15d62c2860284bb0a5410d81c683430b0c030400590c613c2001c0050292000c00086a704ba03842d785750bba0682437c4f30cf61a3c2fd823a90bf09dc137425d800a1aec0cb825d10be1b7c23b886e90f7160c32148798abe13f243bc3b910eb197c335864090a715642af885290e708ec438c6430cae1802437c0f50d621aa400c82950082071c10d86da90db1a3c31e486b851e13fa434c23b08ba219e40c85fe90cb143c37348638cf2218634d869890bf1b4c010801f10bb117442dc81d09e5216621b83d890af189442ac66b0d01214e37385030dc5176e33b85da90a3157c427c28109f5213642384fa90830a8c307c5870c1d187e13a826e800b052400086a7108203842d785750bba187c002484b8442189e00f801d047517a62af8071850213f2002c021003e006c00280030d4e069403881f70d8e0ccc0dd833b0c4e17a2420c1490d5e008400d80050d4e0674363884b0afa1884420484b8042007c424c65b08ba1b4a423c28d04761afa30ec5630db515c635780210036001435380730b3a15c430e84f506661a0c19d86278b06189a422c28d1087158c27d484186f20cec03983330b3a20fe33b861c907b189419d86c690771b2c41cc3a1077120de25a84d2906b13cc40dc81b0bf520ce03985990ad217cc10843798042006c1bc483185820c22417c4f50dbd20b613d826e90570b04294437986760de419f482984420acc11b482786461172412c5110742138a1b3c36506cd208e1ed83d49043139429c436786ce149a40fc4bb0aa6151a40ec65b10371a3c33d47ff8ffe004240cc5810cbd205e2be85fb047120562c3863a900f00440c388069027106c03048118b36203e027880d8ada163a405c567002120260088807809e159c343858c900b19e4401c69b0c09200627482cf0a711ffe039856b0d12166a3fec59b00e51fee2bf86908ff303a41eb47f781960f223fac025015604bc08b807500c1) (ReplayFast.packedGroup 6 0x245e07a80b10ace01e402a80510d6a0f6c48a873b01a202ac1a7891708be197c2c0864107720ef41d083f707e61cfa48bc9170e8d159e2b3874f12360a54146872b030a1cba48dc5670e9e246c27d891f8ac61d2a48dc5670e9e21be239874a8ff7089c13045838ff619722b3c6a9013512a61908458813712a439581850e5e248c1458923123e12a4395817d03060614346865b02f21d1c2c1873b01361d4c120c505091e101c28d409b82f2196c34684a90e5606140c1817d123e248c2c1873b0e4e1d3c397863d0e8e01e402a80510d6a24a4058824101a2026c055834f12421bb4358808909ea19f42bf865312360c7400885670ad21634027840902ce0edc1d0873f10de0fd248dc459123612341fb852c925312a439581850e5e05e449345838e4e1cac3a7872f0e6e00ec3a3892d049e0f041df89290ea6160c22c874b091a1584297458386420c642c149298a0a123c28d845906b20c64494492d855a0b043a9892b8a0a123c28e49278582093a2c1c6ed0d6202241e580b109ea1a0c2c185b90202249c0b38808924f249c07e49298dda1ac4044850509ea146c34183f7081a160c1e5804f0b7202c42c680fd0ad2159c008892784ea0364399492389521cac0c2872f0d1a05e43a389230ea61414247851d055a0922492c3a3074a2022491c4a90e560614397817905820922490c491064a116248dc459077a0ed4248891a923f196c3a3891508b2245e246848f0ea6245c3a5491b8746246a48ec3db0e7523f604c809711f9246e37686b1011202d405d8808923311cc41b49178132025c2ae847309a912a60bc8097012612a43a78477052a072248ac3db0e6e0c8c39d44a989521d2a489c2cd04e515ae344856a9223089c1314811902201ca254c179012e024c23a81c303561ccc27a86790b0e1a643a388370eae026404b84a9122212ac2b084d29223142c40044a98e8e142c04c809700aa014c25484cf0956200241bc099012e015402984b5106e122e25484ce86ab122c24383550695243e05c8238906f026404b8553106d243621483f0921716340274903885210b448149098566147a470c1ab11c1241e05e83b6920b0c8c22c490387da1cfa480c2b30a3923fe43b8458901715a440548fb91f61a0a47ec48d09aa1d2a47dc87b076d23e605e823891ef116443a83b491eb14e429d8381086612c603984b10b42193c33448f3814e044a478c1cd03a20fa41f3810d02220d241a2880891df061447588ed90ce116a475c4db017a061411d48b98ac223a40d0849f117123a629585290842217a473c5030a3e1a2c2c386991001239613e88e38356071a0d0c2c50341238613e826a865b0dbc19648df91b6128424f881300c22376162852a91b7149c29482c31025236601d810091af0f6c3e44813883a204a46ac2df097a1532469c2dd0a95233e160824a917b139427648a787ba0f5a451c87f0771227e09b8373117915c62b886c2910f086c18046258cd61892440c0050a6d21fe27a887d90da19ea437c429089d21361ef8849852e13f2423c29109f920e61ef84fc8d8f065c137461d8a36179e430868a8bc30f7c27f456d8dbe15b435f80010d6e035c1ef802100360f5c19786c70676228c310456d80021adc14883df0c3a13f2000c5e100021b7c2b6801f003a179c26d882f847617ee2fd86a98afa180e33d84f48bcf21f44244571803e0074273821f10dd15b600086df0ae21b0c06b86bf111e0b7437384e5059a007400d84f10cf21a0434185870b02160c34c86250b7214ec2b6810086f70dec2f3457181ae000436f86bf01b620e407a801d0036180c373882f0202139c27886810b02058c35886a900321b6c363857100821aec144821b08ea0c1c0e382df10fd15c631284e706f2221c0ce8570905f139c417483d8512220241cc6030dce156c36d46438042007446746038036007400086df11821a0c2c185b902021a042c086250cf2161c34c84e701ae15b42d1c2cf0a7515ee144821b05fd15b6010801b085211241ec832f0ad9095e039857b0b4500062f0800101ae187441e83db0d96095c16688470c86160c300884d0d8620e430148478042007c00e83bd07ee101c371852b0a4e0ab4160848d0d7e08fc2ff86d30b02197c22f425787b61b2c12b86e70042007442383bd0c86160c300884d114e1b0a426c89f09f62134146821f0d7d095e1ed86cb0d8e008400e801b04ae211c1de863b0c7a190c2c3857d0b061a64310860111a610a42248339065e0f62469c53b09b6234a423c01f003a0fdc20386e30a560ab416086bf047e08842fe82a50afe184a12bc021003a006c08085b30afa18f41de83f7080e1b8c29582ad0582095a41ec61d01ae20f2225c44b067d20f645b86bf00e21b0c10f883d0b0217fc423483d87ae0cbc010801b1079233e20383bc8bd70b0429545858d0a06dc2c285ea8bcb19fc2f2486b90c2196226fc8150a3d000e23b886a8003000426b8003003a006c46780010006137a429c877104d137e26f84dd0042007400d81010b6615f42fd863d07721b2c1ed8853108d217e24f88bc90770b7444748158ff617f2353c43f0b7f12fc2a3456d86721b1a000c001000615b22dbc1ab10bd15b600e801b020216e42c1868309e9095e35f8255803e007400d8101047e012e35785b280031b7c02581490002)) (q (ReplayFast.packedGroup 6 0x10cc29d496b81720aec11c4129825208e22cac04f0c9e16524b4c3fd0f79259e281851c8ad715ac008480d809e20342fa461b8cee186a4b2c0b10471034e055812f01a5258e28383fd0a351a36347868d0a3924a6216892892c310dc2a7495f837a0c1a252c19701ae09c2251c4a300be12924aec1ab04d5256e11382cf0549129e02e805b094d256620b852b02630fc41f681f102620d9c03049578d22194c206851f024e113a4aac421083e01824a8c24d049204e406840e585b60394136436d86da0e7a4a2c479123123de1d088f68cdf19bc271493186461eba376c9450dda155c25a893104b211cc2a48441079a11c4104c0370411251621f881e9247009401483c8922f0e8448b404b809608e247ac3db078d2096191882508b2206433946ed896a245233ec54b02ba0f622ccc6870b31197601280290795195e11082368c7f0ed443a845c8aa315442a346098a0a123c28d45b98a06146a2dac67f0c7d11a62818944813719fc32e40518136182402883d900f2015449186ee80a311a402840898cfe16d2028c5b901121d3c028805507b6109a311c55909f9181616782608b7302244a0874e8a47158c45b43bf8cfe188a044c52312a21d5c27284f10ea602240288055084e0fdc4a887570a0619ec347868d0a3e0ab428d848d0d06195c2dc867d0cfe1a7c3a5809b0132025c04a857d0e5e09d417f824b059a02c41df80cb10420f5439384ab01ae1cdc07e84cf007611d439540898e661d4c4a8875709ca13c428183f70cf619f433c868f0cfe1a6c346869f0c0a146c28186ed01120b3c113880104be080447a848f0e85247e063824a8a4725443ab809b0a461ccc23483d901ae247c27284f10cf21a6c30287fa8c1b1864306446988d21d2a291c74b013624241ec846988c611a4291495381ae0f624a8c74b096a2542491c0ad1245254604d874b129f156c2a3494b8a1614e24a2c68f1289247e16787328c13014402a84230e9618243a7894b123e1cfa494c50d110121be43783d48c13252c494809b129e18243ab8547096a13f42a5805300aa129c17485288c13252c4a789290136182232fc097012a0b34167865f060d20c625589148c131cfc216850d10621cbc27e82810e6613a410f82cf0a761a7c33f860904c2035c411494f8abe252a4a6c48f0e8d252e02880550849252645884f4928f250c2be49458d1a146a43ec4ed10fa0ed243fc87f076d20c604b8095051a20c22cec59d00e5250e45884ec92531cfc028805508461094494874b123f247c3ab809b1263154c25a8546923f1394216850d1186139404c8097012a1a7c29b853b0e9612ac166856112621342484c0ef0ddd23f62aa88d28cab195c32a486f81ae098234cc5090a3d15f628489088ad3035c057409b923e15f43998943013623f43a987570ad210a443786990e9d24e624684d090df0f6c43784f8923f24e448f874e9273026c2be8733128623f43a9875708521a662778503127115f62be89450e9e250c27745878bce14da2bec09b11fa1d4c3ab8503128610a41fb8097012a19e433d85870afa1a64346853b0a3e0b3415682ff04ea0acc39749458ad20f6c140891f09f9250e04d87570ad213943a783db12831d2c49fc4730ac613e2499c28109fd23f62b4807900ea105c22148a78ca615fe2bf867d09e9026e04d874a8c7b02c431e46b181d2229a04dc05100aa10dc21285530d621d3c04d84e70e6612d4477c2dd0a911ac60288055086e10942a985690cb70f6c12c463d86260f2204dc055086e014421285530132025c25a852309a2152424682cd05ba1d0c3998227122a1d3c27986790cf6161c2be86050cb6098422d80d70136118c1eb456980aa01442b48437084515a6499873b085215a43a5458d87be211a2b4c7570b0215a43a345818132025c27284e90e9e1ccc2ae847309f213ec26a88fd07be09ec246872b0e4e1cbc47787428ad31d5c28583f70dda1ac404485810a6e14ec2558203095a24543a784ed0cf619f42be857f0c7a196c329844f028a01cc2cc85690b1a1d0c39b89210646209c48283bd03c6049402745238132025c2698523099d245604c80970aba11cc26945818d321a742c3857d0cb219e4276874f0aba1d0c239858109f2026c48a845e927b13b449cc9390cf124ee2d884ec9273161c34c85a2926f02f411d49358cfe1822433c867104d23ee47d84f29267015402884268ddf1bbc35a80169263149418245b18b6219f248ec5810e95245e19183b49133226413048fd812e024c14288e28cbf0a043994581891e23f42ae8752847f08fc39383df0e9e159c11f872707ba1cec05887370646209c32d865f0afa160433d86410772216e26c84ec847f159c48b823f1236216c3a74919851e13ea42dc7470ace1d4c282845b0cba15fc348851b080e247211fc917047e159c42d891912361d3a48cc05500a615442948919094d24a61ed874e90b7159c11f8917125202c429583f7077e1cec42d874f122a117c43a83bc925f1a642c3865908b524b6278867b0afa196c22d492990b6157c3a7485b8eae139442d89170ace116a48bc747091e1d4c3a58561122d248e1a783f4922f08fc2468747091e14a43a945fb8aa614a211fc7471246123c3a982c1122e1d3c15680b10ace1cbc2fd823e9247245c3a785671237116c354c6a90cb5) (q (ReplayFast.packedGroup 6 0x1abc430845b134e195a0c9c3ab032610b43e883db04b21f3a4d5c3db09f1064e1d581930d3a263c4e083db09fa09644d5447d842206ea0c9c98f075611f40c2822111161abc319845d061a08ec050819293831b843a788b90fd1064e0c2888b08ba008422d84930922123435782210c7a195c1ed83dd055a0ac4370874f0e321d343f4852f0b2210844aa856f043207442cf8193033607cc3d381d501020b642e6c16f060911f63ed83db04b21f621d5c221075a263c1d5842d0f961b3c39e818509de19ec44586af0c66116c22e8237047602842488493061a0ac42e6890a8757263c11083ad09de19ec33c888b0d5e218429d853705a60b44256847d0f961c2439e87af030a164c2e8845d0476028418c83aa88fb13bc33d86af0c5a222c4e08221030a116c11b848d08fa0ab414e852f07ee0faa4e0c7430daa22e43ec4199931e1f543cc8199085610bc3f389c10fbe08843c281850eaa1c8437384ef0cf61a0444586af0c7a177422d823707ba124424982b10ede1eec485803b0e1616640fb81b683331e643f9819913831fc41ed84f908e61fb231ec88b0d5e117431e823a833308843ef8785030a1d5439086e7075a13bc33d86810d06222c3578655047608dc3f382ad05620abc4dd845b0c6611742468491075214bc2c8890b0ade0fdc2d2861b03a2113422780c1064e05dc1cb8165033216624dfc3dd137b03a41ea49bb874e18ca1fdc3fb13730e6422649b781d209b24dac2af1367060411b49b1837606e40b881a4935f1a0c32a844c935b02f41fc83b693570a0437249a988b61ff4248880e934f14ec29b84ad0922124c15889a585a60b44408480d836e06ec0fb880d0421268e2d1879f0f9e2686140899f88e613ea4cec3e1050e13f24cdc4730f252666088880890930f844244997841e058c1834995859e1e8a4c9c091011a114a39fc73f002a185a4c8c7d109e2261433d498f8a1e14543ea498d8b5a16724c5c5a3131318cc34e498782d215e42e54985844218ca4c1c405064a0ed24c0c6f10e4a047c3b1497f8b8e05a208fc3a107f21134227837b0b26172c0b4811f024a0fa41db897d8b6a192a4bdc4e511e313b4391c6330cf51c7e227889f080a204238dc3fd0fa11c5e06682bf04951bee37d876e8e271e8c24787a08e1f13b427284e70f551c2e01d81ba8e0f0ff43ea47038f4e168c3f846ff807200d41eb46fb8b461d7237bc5070a0a1f32356c6ad0de71f9c24787de8dcb168c3d246d182b6045a356c4590fbd1a6e11f87428d1f123c22c468988b218da343c7e1091e1f622d1c4e90b45024e01380250499010e04980428c1705dc305467f81de09b233bc185105119d606381ed849a092c0f681908ce70ca41e240178dba005a338c6cd0ce119be362866e8cdb1b94336466b8dc219aa333c6e90ccd193e36c864e8c931b2432446478d82191a31cc6b90c7118de36a86368c6b1af431a46178da2185a043c6b5010d00ce01180328087008c02140418046010201fc08b007d00f6045803c807f00ac01f403d805600f2043c6ad010d005600a8086802f1c5c00b46718e0e005a337c6ff002d19b638f80168cd71c6c00b46678e46005a327c713002d192638180168c8f1bec00b46398de6005a31bc70f002d18d637b80168c2f1c2c00b407d80fa005a03dc07b002d00e601c8016806f00dc00b40338066005a03fc07f002d00d601a8016809f185c02740118c2e0042039c64f00e515de32785768b27199c2c945798cce15e22b9c6670ae5168633b85a08adf19dc2b745d78cee175a2d6c6770b59169633b85a48b1719dc2c545ef8d1217ba2eac6890ba9173634385cc8bdb1a1c2f645a98d0e16a2315c67f0c5518ce347866e8b3f1a3c2cf462d8d1e1922308c68f0c21174634d85d08b2f1a6c2cb46198d36191a096c6190259185630c86148b7718642dd43838cd60e0a1afc66b06bd05de335817689c719d4271462b8ce2138a2e8c66d09c5173e33984e2875718dc1d545cd8c660eaa2e2c6390755168631a83aa870718b41c1435f8c560d7a0bbc5d102ed167e2e781768b2f17340bb412d8b8a04b2039c5a100e5164e2cf8072809f165c02745918b22013a2bcc593009d00462bc80108aef15dc00845738ae600422b7c56f0021234628988f0913f13944684095812a227a494c4e51251237e2b088de92df13a44b740e584fe039246ac55b11a9037e01680de8423023c1084169811a05a2060c01d018120062878800831b007c0c64189803e06220c5c01f0315038601680e0833f00bc0cf41a3805e068a0d2c02f03490cce0188332864f0084193403f803600fa01ec01b00790e6e048839a92f3140c410436d81320db2196c02906590cae014832a808700cc021439f81320e7a067c025019d034601280d0843b025c10e4041806601020b7c09502dd03ce01a80f2835f00dc0d740d5804a0352194c0290651065601381948323009c0c84193804e064a069c02501a525ce1b1834e8d1b05b4184439187220e1c2694389899a0e2426a46638cd6198a330c68d09e117f633f85fc8b371a3c330458f8a0625d425680730b361a242c78973092e1254027468d8d1a19ea4bbc0b301f5227e294889f0a550e4e19a83928b3316640394975881a0aec28f49738a3a146c15d82b90816013a4b8c2030402097a4b7c2d712db) (ReplayFast.packedGroup 6 0x58c37e8731017a21cc07d8593074a16bc07043af8442195c11d82ad017a14ac4e5830103d60ebc40949cb852e0a043ae49c98a52149c4d482c307ee1804409887b00261b1414084fd07be1ae432480bd138f0c8c1de48b38d3e17f432b82ad0a5614a4028841d11661a7c2fe8657055a14a424689c58136116a3fac3b1085208b40c287f50a722004166865f098b1e84140884f09fa271410e86d5026108764e1852506060c040f584c5043a02041ef816e938b14a429382c30daa204a3fac22d030a0ec421482210d3e1a742fe861113521b544e187f500a214ac15683f10216197c15249c3883a23724d4c5290a4e0ab416180510472204c4d3c0bd1347213435c43b1845a088429b869f013617f441c89a30762195c11d82ad017a14a4246845b12f50ec616985370d3e17f411086a30caa1a7430889a7135214ac1568239054a050c22783b10c5526a60c280511351269e169869d0c221a7c49a82210a52149c1568051054a269c4dac14904c126a64d4852b058a22ca4d4c41d1165269e34f85fd0a52149c15682c30472204c05e83af8d720ebc36249a3845a14dc34f85fd13460ab432b818505860b143a18185134e061436a49a78fea204c29349a3845a14dc34f85fd07560884313852b0a520fdc028841d134608ec05e848d0d46195434f809b116611841928993130e113a4d1c18511671b543fac85f0fb11c8e1d1862a81cf0f7c1ea83d301ce038c08b88b307e90eae11082b1017e08e2116c6bd0fe9064e08f81930a1e1d5c39187f28327047c0c9822d07561fca4cdc015006d0eae1d5898193021f1a4cac23902420a924c8c03b03712606218843308521e0c3f784ef0cf61abc41c888b0dc61d4438e87dd030a2434158898111761f924c0c67910c21a042ee87510e3a14e440082d10f5216642f989bf04221db438587b887571e0c1d587dc8bdf22d42f781d30552027c089488d80760cfa1d5c7ef0dc61d4438e83ab0fc908b6446822c917712bc4d4488d911a105c29582ad1176243420b865d0e86256646f87d8921b061441a86569177105c32e874f113f237c3f4488d882e19743fac72b11be1dfa0c9c11f0326269c3e3419383261d5c391c1390f91064e0c9822c8da307f445d437785020c02098c52b0262149a116c6cd0e76237c3e141938442105c295852703e204e402a88f503261fd44864139882e14ac29381f10cba2564116813900c20d9c1f980ab0da108b620b83cb06e20ca20c9c1f1055a19741ed88f5078a02c409c837100c208e432f888c823f263c0c9811f045a1e62150c3a1085a13b433d86790c5a21841f4853b05421c8a116c78b0f1a1e3c1fc83a1085a1be435f889f045a14ec15083e90c9616d41da83230f1108b6117822d07f20e8434f869d0d4616d43168655076a0f9c226831d064a0c8c1bb880b0c5e0e6a44fc3f907421e24191880d876a167e2e8863a823f08840c9898f023e1f243ea83a10b3e23c43f8459f8f920fe41d087850fbe08840c28873109a1dba08fc193131e167c08f880d085a227c3de4931881210144074839844226d2406c59f101a13c433d8839113f1f2c278867b0d5e222c2758221030a0ecc4c8483984420e84319480d8b3e1efc38287390d960eac3e043af850220e208fc98f101a047c21687bd0fa20ebc3e5486987320cfa37dc17b030224921d7c42d044206141d786fb10e6266a37dc3af085a111c4cd80bd130a16cc46c87ae875f10b411083af1336061405e823b0c0221ec49883bc875f06141d883af10d1047e4c7811f13461f4208fc98f0a760b4416982210df61f1438c874d07420a7408f862b0ca51bee4c7853b05a20b4c110889f07420fe437d829d12f725ec1ef8764853b0fe41d08221017a241c31d86450c3215d41f4829d04711bee0c286fb07be21cc4c0875f0ca60c8c2da83b48df713f44398071052e1bea439c0bd10e6241a44fc5a30f3a227c427480d8d3e088440687c513121f42406c80d0f7a26543e549c187460e944054995844226524cdc84d0ec526560c2869f0d3a18cc2fe809b076711741d9823a901b20344ca497b92f613f24cac69f04421efc4c4c3a10c5525ee14b8764901b2034110869d0c660e843e0480d830a1a7c04d869d044218cc1d086cb0e7225ec1ef87610f5a00ec22d84910bfa179432b82b1055e20324bdc4f9113f11cc3e1459f84421ddc3bc859f0f020e844bd459f8ef210b43bb83a1044226242d1877f13421dca0c9c1930f2e1cbc36088b90f250ea61d4856e853f266c4d5419989120a7c1f541938332263c0c9859f132a1f5c4e0822109de19ec3418655118e19e443086810bba14ec2d182cd05a60b440c286af046e0ab411d863d07ba264c3d9876700761c2c05981b7041e00bc1828163113e03fc2ce85ad01c126563eb8995138310b43e649a787b609643f549958fc6263c0c2822107b613f44d3869d0a760a044ca430b86160cca4d3c3db0c79167e0c9877c834713bc3c041938332263c0c9877b0ef2068c3c083db04b21dfa0d1c42d0dea1aec39489c104a624a427689a7095e176c0d1867b044218cc4dd83a90ade05fc0e8859e938324f43b9486390c6168a4d3c42d125213b425784ad0cf2167443082d30a75064e0cc898f03261f4c3ee842d0dc61d4438e87eb0756196c3f743ab830a13bc33d86791116)))) (q (q (ReplayFast.packedGroup 6 0xb441698429086226fc3fe87c5101e276e41a88388b8f1a7c32985c30b7a164c2e3843113b30dec0b484529127039c4498785080e275e2be89978d2217f433b87de9127039c2848893132d2756110862b0d21273e11082b30b2616642e189cf0afa147420784111216274641c81dd108321042fc49cf84421a4434585fd0c1e2744152499784420acc203857d0d16183c43082a30a7214ec0fe81a3080e15f434588610a7610c421985390566088430782a303fa0a9434a86550d2217f42da88af07ca190c4e789970e521bd42c987fd0b86044c05f823d076e05cc25249d3817e08f24d4c3df1379265e2da89cf0a7610cc214853903fa17f41f282210cae0eac41c823913a205ec05e85c1132e0f7c32f83d50e4603a437e856e834710cc203857d0d2223144d481a293a308841d58239016e044a4e7c3a5016e0eda4d4c4070afa1a442da86430d2a19543458861118a17f411082b309da195c1d5883904721c643a6817b016e047a449c0e70a12224c15984070afa1a442fe89a9044208e405e884d0eb126a6203857d0d2a195434588610d2217f42da82d105a6088415986270cae0eac41c823902f602dc05e89a893932134038875c935321344cbc7250de2047a459c3df0a01224e0a5878106fb101c4a3411d889e14dc226816306fa0c0c183859903d2171c165811d02d1064e16689b68297101c2be86950caa1a2c4308691118a17f42da82d105a608841598657075620e4313823902f602dc27687190e9a047e08f8131886204c208fc59903261ff2073c11f01ce052a38fc389073d1496191833a898b07e410081b900761e220a5c14b0f2d0c6e2cc87fd126202d425288fa816b02ec05a819392160c6c2b5414b8e5e1b0446f879281cf047c0c980e70f061fcc292876d0e3e052a252c3a3074a15aa0a5c0bd04420f9426287ef094a08e430088c70bf2218430785ff0bba143c3a8871d11260a94151853b0a72052c0fe84310ffa22d445988d90f7122ce0a58167088e044c1d28872913f028c0704893859a0b3c3d482810f7200ec46c89970375112e22588d8894b129438fc1850fb9129605e822104761804463887b0bf2218440185ff0bba0abc15882ad0a1e1b8c3a8871d094a14ec29c843308621c7c3d4826104be25c406c819b0b321ff42ce856f121624c418d471f85021ee401d88d90376058c1078308894b0b3416787a905020c04181820f02c606d425280fa898b143c279867b098a1f72292c3e50f06149442687ee8cbf181c34e82610a76035c449452589e219ec35780f50dc61d4438e85970cae1b8c3a8871d01ea14942cbc4f10cf61abc41c83ab0d06195433c88610a1e05ec4ac88b305a60b4429a821c8a4b13c433d86af10720eac34186550cf2218407a850f0dc61d4438e822103660b3416982cf05a20a6c10e87a9086209fc074865f04e2065c2cb40e78326047c073847d8a1e144c3f340e781ce1e1423e87f104421d5c374884d11b61f7c3b7848d030a149223ec4f10cf613143ef422d83020f6421a899a83030cd44cd40e781ce08841f2822d0302227c278867b0d0219e434186af0bba218432a8627075620e411d80bd098a1d0438681b305a60b4410e84310b321ff42c485c70be6242c498816908aa0e6401f847c843b08740b4871e83670884278867b0d5e08ec05e80b710720eac31386830caa19e443086810bba1844410853b086610c44d4865f0b321ff42c485c70be6242c45a893102d2044c22a82ab073205d401f82110365270e045808f0375227e3a786e1113d26a60fc8201036926360fe8810830308841f2801f030a05ec0c087db09e219ec33c86830d5e218432a83ab0e821c3445989590a6a0b4c168865f06f62634226465f89e219ec436865e92b313c433c88610a7610c421985390cf61abc1d5861102f6007c1108959003e08844c6c4050df71bec3194959876225641d1863292b315cc2b785c30b3a044c0fe82aa91db16643fe890b12620c941de48b389e219ec35783ab0cf2218443685370a7210cc21882d10cbf16642ce87fd121624c418d83b10add1316357888b044206141d9c3b313090ec61d280b711f50c6e1d1831b07690ebe1308971131a037a1bbc399066d08762e385c90b3224c4098c37b0899039e1168131098a08742148433086214d41bb83af0442039c29582ad0cae17e430788b281cf0ec424680e7109a149435c40e7876212344e188df01ce149605e88ed0475039e20d80e686ef0884294852713520ab416183f700a217e440988030c1e006435586b3054a0a8c0fe85930b3a16bc1bb89c90da90dde130825f0146037c0cd856f074621ca10ec3b1043a014432f852b0a760ab434f85fd0cad08761168959091a087429582ad11da195a10ec22d12b2273c29d82cd0b4627441bb86c50502213c10e84fc86ef149429d82cd102607ac1bb86e493a3237c4d086c4939f123449749598a52149c15682c307ee014432b88130bfe17e430085dd10c2195429d85a3059a1b14140844f02c60c1c10781b5032e09aa459c2a51063042c1f847f586461182262c1850761039e073876887631b544ac83af90621d2a098c3b1085210cc21887f5116614e440082cd05a2197c262822113920ebc30088c702621b1442789cd88e61b72098c9c902620fdc292881303d60c0418282811396) (ReplayFast.packedGroup 6 0x2242fe860f10c2189c11c82a50a76027c21981130b8216942d680c101c218ac2d0800b0bda023404580fe8d6f0f9411082b30afa14741fb840b0bca1a1435b89878a761a7c34e86a3011217f430886550c4e08e4152880f0af2027c4ec86310b4e25de03781490286030422980ff00760e6a35bc57d056610a422388f304ab09544df86b691e7162c24e84f10e31185630a85c68d4b25d4348868b0bfa183c4ca46a18e721b2c1f2822105661a8429d869f0d3a17f449a88af0c2209842be82a50292102c4ec46a18e0a1ce436583e5044212742f688af0ec219961ef865e8c2b1c1439c86cb07ca088415989e90bde17b429d869f0d3a02242fe88af0c2215f4152840b13b205240a180ff00761eb22f7c975102a25aa2f6c43108660884159849d0d221a2c2fe860f10c208e415282a30a7202cc368449d886210cc11082b30afa147420585e5101e16543fe8665093a14e434f869d0bfa18444ec82a4893b088415984af03fa0a8c24e86130bfa19da2f2c22113a1171e39c86cb07ca1f1445e858b84420acc33d8679115e1abc30888610afa25d4152853b081610cc4ec40019126039c28482cf00021ddc3b9858b10621e022d7c40b1371162e1f284858dea1aec39482d105a60884159848509e219ec33c8683115e1abc3088861118e15f44ba851d0cae08e420581e3016616bc2bc890b0b2a14dc2e185ed0cca163c089849d055205fc0e944858dea1aec39482b309e219ec33c8683115e1abc43086550afa25d428e86570816078c1c140019126039c28480008707203c2c587fc807f05ac082400180120b3c000873910621cc2000c2cf059a0f9400080890bca00fc07c802d005600bc37e80ff0502058c183820f037103e615982210bfa08e4059896b0cae05ec41c86270bca0b4416983830d261a2c34a86630c1e218432a83430a6e03e44ec890b055217b44f1859881f30b4416782d3081604c4227807301f2177c2fb89de86870b441698221056610c429a859d0ffa15bc40785ef068612542424383856608842fe8239016625ac05886771072195c31382d105a615f428e840b13b2242c2ca89dd0b32199421883830552185435285370b1e12721c1c5fd0c4e25ac205890b0b3210c42f683f702f6074c315858f09020c3c29b86a107060e5c47a87ac807f17f4159822104720b3c2e386950caa172401f840d024a113c21489e707b6272201fc5c70d2a195434588610bfa20e4110862705a20b3c169803f0b1710c4098837b0816261c229403f856617f432b817b044220e431385e50b2601cc2ce87fd0b96177c2fb858b101e05a420584550732084401f88f28b8f0acc2fe8221047220e4313857d12ea102c2bc85a701820284315400187ca184c348869f0afa0fdc1988601118e171c000802d00561c1407e801b816223d2000c0010afa102c159851d12ea0f942d789768003007400d800101f925de29b82d1059e0b4c2c787c10f4620c61ed8070814f0b4416985930ffa170c053436186c20e7a2d7c2d1059e0b4c1108431088e164c3fe82550b8616bc40781dd0552044c44f89768b8f171c2e4c70510921bc22e3c3e5066217e4348857d08160fdc159851d12ea184c16882d30b8e20c42e489e9014e212435b40a78afa102c159851d12ea0b4c110880f03ba0aa408980a70ba127a6426876090630b441698221056610a421887fd13d2203c0ee8831055127a642686b693cf1e744d4876086631a442be83f705660884313823912ca02c447a87048013002434888c5066222f43a6433180121a442fe86950caa1a2c430860f0d26198c46283bf0bca0cc24f2c0e9020d278e25681d28663088416784f10f4e0cc44b589e18ed60ce613f8192866313c43e282b30cae05ec11082391072189c1f2833907ee102c1984339859e1e9c38c82d105a6088415981310b2601cc2ce87fd0b96177c2fb880f0bde125419c844f02d203e44efc21111e706940dc43398e3210a429a89bf0ed602cc2b78343090900262be897507ee102c34280090bfa0efc46283318d0a08843138839056608e4058880f05a20b4c27887c50e321ff41e383cb06261edc1cb88f3016600ec4ee8331067123ce3e283dd0ed51a1611082b30e9a1ce4045809109e219ec34086af0c4a08e405883cb06260cfc39a4009844223cc004801d003600043138601118e03f2004c8f30d3e184c2be840b056614744ba82d105a60f941108685005a0024015871909e219ec34186af118e20e44ec80ff0b2a0aa422385f10a6e11fc0e9468587ca25942ba86850d3e0acc28e857d081625d416882d309e2277c29b858f0fc5277e16882d308621ff440784970fc5259634f86130afa102c4ba82d105a608841598657107227640bd880f0b2a0aa43fe85f10862074c2c7853691e715f4205897511e61dac37886b705a20b4c4b249dd8cae20e40bd880892cb13c433d86af1072203c3fe84310b9123ce159896511e61c64486870c92cb1b7c48686d291e70f94479896493b3088441c82390af2027c2e1811292cb15f41fb82cf04420acc4b282d305a225d42be840b044227742e4880f107217442fc48f38afa102c1fb82b30a3a25d4167822111e625963d3879d09e20f7433d86af12ca0f1a479c61305a20b4c11085c713ba172440781dd11e60aa22e4c69f0ca617244ec87fc93bb)) (q (ReplayFast.packedGroup 6 0x2ec278867b0d021a0c46288af0bba195408f853b12ae0b4c16881e3081604b43cc85090bad078e29d82d105a6147c28d844d02620ad41ab8810823f1dc427886810bba19ec30888af07ca1cb437c86bf086610c408f840b081a058c29c84c50ffa22d440782b50a3a077415182a7045e044a0b1c72d0df21afc168812d8ffa203c15a851d03be078c3858788823f10c4219877109e21a0431285dd0cf622bc39686f90d7e147c28d82b5056e047c29c84c50ffa203c1ab835b111a1e2208fc43108661cb437c86bf066102ee3ad8795016a1e2c05d85a30a760ce43c340f784fe26da05dc42907ba26fc3c38227059e13c433c880310dd02d6203872d0df21afc3b885c10f2a02d405d86910d1622bc2da893510c214e429d88bf085210cc07b875b023e1e1c1138261111225c406c819b0ffa1674252856f0f120c5c1da411f8502267c3c940f793520f7c3c382270cbd02ee3b885c10f2a02d4203872d0df21afc28f851b055a0ad415b85c9017614ec34f86a3013616d449a8655089e11341ab890b023e1e1c1138261111203dc0cd89c1076d047e35f872d080e11341ab880f0c62113c0b186f905020c0c16c82db01f60dd43c7849d073503ee39780150c8d02ee3b885c10f2a02d42188433080e146c28f82b7056a1cb437c86bf023e203c3fe80bb0a721a7c04d85b50b4902ee2578790816b101c3b885e50d221a2c34a8697013616d404488610caa172409886f905a20b4c396859d0b5a0b3c20385e7016a0adc05d8167025a227c07d45e78f1e060c4138788816b1be439687fd080e1afc407811f0f1e1ff4407859911da0c9405a817d08bd1796167878705020b4416982cd080e1cb437c86bf0a3e146c15682b5056e0c0c0b1811f101e1ff4218844f0ca221842ebc537095a1e422e4c84d0eb5170620384ed0cf6222c43688af0a3e146c15a82b70b4b1cb437c86bf0f1e1e2424ec827064612640be892507690cc616887fd101e047e24c878e8003039c00080f90f0a1c1c4eb411d880e25a207cc0010442039c28480f90ef20ff4225857d059e1a443b988c509e21e041408989114a1dda07cc00101ce142407c868508961b3c384873d023a17e42ba88610d2e127429d411d889619dc3e540f9823e0b3c08e80f90aea1a5c2be83fd10621e7a07cc11f023a0b4416782d304420acc3138657107208e40bd80f907fa10b42be868b0d2a18644308655066217bc059842d13260d4c41886fc866315f434a86550d1621841d685c9024b264c098844f0b3204944bf40f9859e0eb4384873d0f3e0cc44ce80f90ec5047616882cf05a60b3411082b30a2e15b41fe857d0d221a2c34a85fd118a186443086550c4e195c41c823902f622f438c874d023a16862f780b306a710b4098844d0ffa203c2b58353074e0f9a08ec7a70e9a1c64216876b04fe04722b6c7d100da1cf438486cf106a002c4b2411f84420acc08f844b0d9e1c2439e87bd080e15f4345860f10c20a8c29c853b117e07f421989ce88970ff4216857d0bce14ea08fc11f0f7a0ff42be86910bfa19dc3df411f84420acc203857d0d2217f43138657075620e411c817b1312047a1a6c34d0c52013c3758010823f02dc203857d0d2a195434588610d2216d416882d30e121cf408f430f82961ef43e2825587fa01b42be41498292028c089401b847202c42be83f711e9000644980010f0a039c4cb87c90f0a062c3f882b30afa006c2ff86010c4a231c3e4884d0ede235c1fb83c7078a02c418987bb0076112a00dc3f70442006c11c418b928614242be897507ee102c41a82b30f9208843aa87210dce142441c82390b2202c42d283cb062613c43dd867b0d0218940c580c113ba00ec19d830f0c65062e050863280db1a44005c8c51179000644983e501ce1424000800b0eee1aec394822105661a1412a853b0d3e1a742fe88af0c22195c11c857d054a0a8c0ec8173013e102c2c885950af2175c2f885c30316044c495806d03a5095634286f50e520884159843308620954348868b0bfa183c4308239054a0a8c29c809f0da10956218843308521a1437a86bb0e520884159857d0a3a0fdc2058445009613c43c083db11ea0f141e980b106260cbc11c87750bfe189419b404b844219ec33c86af0c22218432b82a30a72078c4c6400b8a1218541f2822105661a142b8804b0d221a2c2fe860f10c2189c11c8677054a14ec04f8433022617042d280c10c56168400587410bd9012e3428221056615f428e840b0bca012c29d869f0d3a1a8c04485fd0c2219543138239054a027c4c9880f11e61642025c57d07ee13ac11082b300960954003873107b623d432f80b1102d09562b6862711321b0a003c433056614742f2857d08161a14110849d0af2001c01686fd0b86098408986070c220a92025c57d088e10a41fb822105660954352808b137e23d441187250162035c02580fe8d4b15f4223843308520acc28e85e508161a14110849d0af2001c016802b0b8626fc08986f1054a03fc04486128d0b088415986a48ae30f9411082b30d6e15c4348868b0bfa231430788610c4e08e4152853b013e10cc08985c10b4a030431585a1001617b4279874c8ae30f9411082b30afa14741fb840b0bca1a142b8898691e7276431885a512ed15c647985710dbd1ade1f282210566094c35b86910d16) (q (ReplayFast.packedGroup 6 0x2d6002850f016a10b4094856d117a1b3c39e858a82530eb428780090d0a0eb428780090ae102d61d6850f0a76002412a856c801f0ffc05a4005801e1a7c462800509de1fba002c001001e001426240c9900a13ba05ac10d07d1003e00787ef098a0002007c50f001e168c05a87a901921db413f876d0a1e168c3d481930a75032605a800f0f0613cc33d86af0bca276c287853b05a6222c29b87830dc61d4438e87e501921f72070c03b06750326256829c816b02d41bd8000816b000400780c90a1e14ec16685a3016a03dc2f340c9853e0322069c03b062d0326287853b09e61a0c32a89930cf61abc2f2884b0d0218944ed853701920cc4407831b073222341ac844c819312b42b087e080d304bc05580ce801f00042cb8069075a143c4c0800106f6003c278867b0d06231c34086250bba10b4034850f0002276c064853901761abc2f2884b0c2210a42878221082e0fc408582ab054a034c046808b020208d44e140d383fa0c6c14f803b086210cc3fe859d101e20fc1cc833d06160cfa064c9db09e219ec35785e50d0218942ee8433085a0eb400082cf01a602ec2f2884b0191034e2788683118e0234024808b0762040407f8413016619342d480e0819310a420b83f105a20b3c218831b0076179c064880f0bea0cc4108802f0371032607a803b07320cf419f832f06260f641e580ef025e033a007c431086610a4034850f0442003c38e87510eda13c44df867b0cf21ea440182cf10020ebc13080c5814a18ca007c0d3085a000405d83f704420314278800f0cf61c9435783dd078e02c411d81850e81031621483f107da1d641ee83c5078e0d8c06480c5022e020c1a7400f88520884278867910060ce4278867b0d5e04a4425867910061a04312861113b610a41fb83f10216111421884330a1e088410e8539055607f43fe859d101e20fc1ac856103b61ed41d78337001e0cca094c2210251034e216800101a610a411081690eda13c44df83dd0cf21ea440182cf10dd05a61d88429082e0fc41f6810b02d10ec6048808d0b5905a632e84290a1e05a4395875909e226fc1ee867b0ee60f1c1e2861112b603241b182ad00c214b4250877e82d310a411084f10cf2200c0b48339805a00bc3788263137e1bf20b4c4f10cf61abc42586830caa18444ed84310866143c110821d0a720a9415582b103fa1ff42c9880f0b9605a422a8399063715843da429d830a22ea10ec429059e15840edc0b501cf26fc3d24069800201a410e85c101ce1694287853b053a18143e88409080a076a073c5a50b2e13c407386830caa264a10ec42d01a71f4c05dc5610f9d01a600080bb00d2170406985a5081210142cb81db817a143c29d82d105a60884279867b0d061abc32a884b0476264c18d806b0df5034e287853b059a168c069876101ee1e72094c2b10251034e287853b0b46102406989e10f4d034e287853b05a20b4c16685a313b613c433d86830d5e19544258993043a0ec437e406987ee143c1108429086610c403487290d761bd43c0877707e2042c069875909e602f433d86af0c2208e41578931066206cc29c40d38dea1aec39484310866143c06985390366230c30941b385560a940ed81fd12621ff2069c2cf06721dca034c0d30b4a111c05e8069011623343a6406987ca01a2069c5a5088a10a41f2822101a606cc045874d0e6213c416786810cf21894401826101ae16c20d9c597086208844ed84f10cf619e43578803109624c40d982cf0dfa0cc2069c44508520fdc06984f1093a1a0404587250c4a03a42d8c3d9065e0cf439a40d38ed60fc4069804301d209fc08282f3136d127621883e513b613c433d86af109624c424e82cd06620ec607b86f08177143c00080bb0762168c38187730f3a1cc430a80e68763088421984310b621ca435d86f50f021ddc3b984f1059e20041d8867b0cf221b43578803075e22244b880bd120e1ff411d8171094916c62eb85a50b620f942cb822109e219e44018627036706cc016802f04ca1bf20d9c4f10cf61abc42581b28c4f0b3c3d485e78ac21e9205dc0010176179c2e086158b4a1816287853b05a20b4c2cb80bd0112143c279831b0d06195409845e78b82175e2eb85a48bcb0884158890e8baf0f9405e808900d3175c2cb80bd086210cc287822109e60c6c33d80690d5e256411d40898122023404584550202022432945d785a210c4219831b0b2d17261f183d4863702f411084f313b619ec341886d0d5e231c425823b02f60c6c016802b01f902ee00080bb0b831e0c1bdc5610efd039e287853b05a20b4c4ed80e709e219ec34186af0caa212c1bd821c8177000405d85a58f8e15843e140bb800202ec2d285b1812202343a685ad927611522d2c3e5093a165e3f784c58ac21fa224ec4f10cf61abc42581b306f71c7414fc5610e2906ce28785970365039e278881b075502ee05d827f016902ee16689b7016b1db42b087688003039c28480010f3202d43c580bb053e1e541bd800b80161a7a1bdc79512861e34216879507fa1cb437c86bf0a3e0adc45e85b103c502ee00080e70a121e6405a878b053e02ea0eec2b50a3a0774151433185a60b443fe431786f60dfc19e42a7844e181205dc0010f3202ec117c69f118a04b645e8794823f0b6407d40bb80021e5407385090f321cb437c86bf0ee2) (ReplayFast.packedGroup 6 0x4c0ff866d066e1b141bd866b09ce0e3419c83630c8d0e3619b854886f715642a441ff866e0ba42aa81fe86ef0b2430b42e9866e0ba4362418b8742062a174c54700260ba432385550ab219b433584e706c713bc33d88af06a7004c1be857d0ce20d0e1fb865c85d30094013824d049e0ce4174854c86730094013824d05ee093a19bc013066e0b842208338831702f40c54331804a009c19843398a96156c00b4337898212fc0434333804a009c4934331851a093218ec50f05a625b218dc5550a950c5e287853a862b1554294430f9292146a0d3c1a705b209c2185c5090a350b5616a897110410b2620b83ca858f12ec21f8546853f0614496429d87ee197420386cc84c715fc34f4255897a08d616f8548845f004c00b421d830a219c11d4211830a209a0d1c3a50746068a100c29909f907fe2a481f9888210fc16f808683ef009401189e483bf0c8c0c2863e83b70c9418e880883b30e341f941d7830e116a0e9c0cb049506ee16382c900c106ce30684e28297052c22c411f86460e8408f8458834705fc40341938572126c28e418d844618ca0c5c2b3080608e443883b682f71564426417382ae03ca0b4c26103fe098a0b1c1ab050a07120a5c313078904b60d28211036904a60b981d903a5049628786130d3e0a8c23f8538823f20642e740cf805600bc3868185036d02de0dd80a7836e07dc10840a384420ac44e9401d841e0bfa000c001003a158c0038792813b103415b851e8097194c4ab85af1215007600480070f32143c39686f90d7e1dc43ca801d013a10a421984310f1213b433d86810cf222bc30885dd0c4a200c430882100961e1c1138261111225c40ee80d703361ff42cc85f301460f541ec832f014e1d6c04483dd0f15029e2ea803b0e16036419d818d063215aa025c4ed0d02177433d88af086210cc214850f04a61cb437c80a700961d6a053c03b014e07e410081b8814f16642ce85f30bb6029a04ec01d0a1e08bc29d401d8a1e1cb437c877105a60b3c168809d086216642ce85f30bb604b433d8681115e177400e875b0f1200ec053c9b1014708440ef82b50a3902761678787059a1e543b88789013a03dc3ad409d8a1e13b43418655118a255c33c88610cf622bc2d785370d0218942ee82d301a6058a004c00700121e5a044c22704c20ebc1d2809d014606cc47d404b81d2012c19a83d8809709fc4db82db023d007616682cf01ee1e1a00dc3630651002600085610f25001e0008005000e1e1400487f10ac61fb2004c37d0315001e00287f3000215843f68005800a001c00085630efd001e00480050002001c02585630a1e112c15982210112006c21484330862029c203857d0d221a2c457893510c214e405b801d0e4a19940a540b7805a00bc378826502d10076110868b0c1e0a8c0fe82a50d2217f400e85930ffa170c4ea83a5094a044c0bd89d2814f022400d84290a1e112c3de89e70d0a1a8200dc50f0a761a74457801a8113143c1598221014e14ec09280890a1e08842f7844b0d961c142f640a784420acc053869e80970b3c2b180cf0852012c09489e7029602dc378816993521bf20a5c72513521cc205bc57d0d2217f4345860f0d26198c11082b3003a10b42878829047220e41d5817b016e0d0a094c40713cd012e15982210112012c3828125880e02f42be80e7902a08e2044c739080e02f4044404b8a1e08842f7842d0566002c2be86910d261a2c2fe86630c1e007441482391072012a067c0cf00361a5432a868b10c21a4438a82b3044217f411c850f05a20b4c0058124819f0acc110801b0d22029e2fe8239017a1f0a00dc57d0017101c3e14007800a00240008563003610b43e785630016033c1ed842d0852143c11086db0e921da405389bf000e22bc32f40cf88520b3c053401d803a007c11e40a781ce1da2005c5630015012e059817b0685002e28782210bde03d4218842d08521c5436d87490e961b742f683db07a6208c1678331065e1e94077800b07ee105420c857d019e018434883c903ae0efc189880f06ee1ed200dc001000a002400d804b0ac6143c3b487cf052e112c16682cf136e1e92025c5630a1e08842f782b30e2a1b6c3a487cf07fa112c2be82d305a21a4434586950bfa18644308655047220a441c80b302f60d4a00dc0050002158c00482b30036012c34f869d0bfa22bc2be83f704421da41f083c7016208f40c287d88097143c2d189cb0ac6143c29d82cd0b461e944db87688037001400482b30442012c34f869d0bfa22bc00d404b800a00042b18715000a0024000856307ca143c29b853b04420acc36d87490f6a00ec05385fd077e20a411c831702f602cc198856b00960c5443440a78a1e184c34889650bfe17e43128317014d02d625286328097179441c880e801300040048004801723d403483f08013158c2af87ea800b001400587810566143c11080b500121f14203857d0d16183c43082a30a72012c29d40b58e9a1c6436f87810566143c11081290fa21c6c216844b0afa0b4c16886910d161a542fe861910c219544148239107205ec2d08124809707f40d1400b8016001405a804b0ef20ff44a3404b8dea1aec394850f07ca121429d88bf086622f42878685056619ec457857d0a3a102c02540b5800a0df428780b50012112c2e387bc8013143c187814b0011))))) (q (q (q (ReplayFast.packedGroup 6 0x182123c3a7075108ee1d088f08473126425441278b5e11342278397024e204211ac441045f0b842a5422d8aaa0866260823483ef1ccc00a866e83b3158410d84d4837b008400f8460837707641f841a38e4e005431c4007800e06ea0d0c00711b50606003818082a3001c4cd4147800e08b203ec00700f901ee003807a806b001c01a407f800e01fa01bc007006d04fe00386fe8073001c01c4095800e025209dc00712a9046e0038950820f001c47440f9800e217a053c0071171024e00381a0810f001c4094061800e0182014c029002d016616081370a55013627a842d10c500a600382c100f601f42b0804d00520a2c13a808700b6128402c85cc810f1584160852b000e013413a828b05121bbc0148561058201ec03e8057060a016442f813b0322093a02cc5fb05cd015e09b816e8053001c02682750cde0a3433586ef11be158416082ed05fa001c273861700f61bbc08d822700ae123442f84c30c9e18dc014813f019a19c44128648805300a42a4866680af145427385fb0cce10b449e404d8582013410d821903220922026c0070ac20b0404a83088053001c377802910be005a014c3f70c9e142c2728421083a19c41508616804f092c127828f032100960ba819e8047060c0be8808803302f4004401388f21402003c04d000e004c13f86b880270134003801304ea1b02009c019009a001c009828104fa19ac31a84f50cf61abc41c401980261b540268007050209f43358635030a13d433d86af0cae004c003804d050219ac36a827d0c6a13d434085dd0cf61abc4458185004619c43598019044208ec05c802508b611741ad830d101e16442fa861b064e00ec053870a804b0ab40098007009a0a04335827d0c6a13d433d888b004a19b4014802700ae1ba44c784e50c65015e2468314804f1b540c2845a804b004c003804d050219ac36a827d0c6a13d433d86af0ced008e36a8007009a004c05e828104fa19ac31a818509ea19ec357889680130c8c43b8210800f1b2400486cd0026021c335804d000e07dc31c86d5064613d433d886d11161acc35580190026008c33683330c8e02f448283bd07720d7420481a3104d008e457886d0daa00940098027080e051c4e38247017a191a003c009010e0134003826d01d20f8a003c6d50d921b3419180130cd6013416e86e909ca008c3368333000e0f8a011c4f50cf6222c08340098046004c043866b09ea19e4430867b0d5e22bc02680930c8e002416682dd0dd2143c272853b085a185c01483530cd900264918013055e024c335804d00ae09b413580f1079e05bc02c86e909ca03e433686dd001215844af40f98dd2145c28180f9055a0d0c28f40f986060bfc264856480b3013413580130c8e1b5402c805711fa19b4165867705fe06f435e4087939a008e01186e1108608ba011c04d0046009c11c8025004e0b2411786d509ea1a042ee867b1116061422d86d5030a06c40268013091a1b64247866d0ac203e4136826b032e06b40da820f07120c1c0a8808681f308c402682dd0dd2139407c423984721af219bc0d70d8d0cc62a9854a855f0f740fb804c800f004c32382af000d0b5e2af84fa82c711dc0b142c9849a1b02157c04d053b03a44504147828e016402b85170595051e1568013066619b42038698828b05140a3853a847306ac0e2421d8a1214720ffc22b074a18ca0fec4070af907e62ed819e83bb02f410e412981ce1472083c6d500261b64247868881b712b42cc40c989d20b5c130814d0a7502d627482d701b60982014c029004a0b22044c561110d013636281f903ba013405a86b90dd2004c335866d0192143c16784e90d661aac00c84f10cf619e4308886110060c7429c88bf0111032600983330c8e1ba4167822709d200940118671000a0a4c064826101ae0f7408340c98dd213a406440b5802619ac33680b5025219c205ac0130cda0ccc009866b0c8e1ba405e850f059e089c27486b30d560064279867b0cf21abc43088030476168c29c88bf04c2097c0b8814d12e202d43fe41298dd2143c2748029004a004c279867910c2168c2168376809b004c0ee866d03f21ba436283330c8e013409481fd0ce20f6c49141fd8a1e089c274813987f20e840fd412980260774336855f1345013600981dd0cda157c36281f90d6a185c09c86cd0666191c4d3855f0dd2268c2af80130666191c28782cf044e13a40268239055a14ac29483f7091a04a40fdc59f120d04a61138239055e08ec1d586c90252181c43681fc82530e941d182270d661aac00c826104be036c0b884a5138215cc2bb890b0b8617c418f839902920ef431d86410c1e0d7c15581fb02520d043fe404d8abe143c167822709d217e430088611006183c43d826104be036c06c86c90ba20134156852b07ee07f61de83230da901361d1850f0d661aac00c82a5054605d40fd84a50ae615dc3fe85c30be210c40a48541009a278a0eec1f90dd2143c36282cf044e13a435986ab00260774323844b05660a742be88e70d221a2c2fe893510c2183c4b788bf054a0a8c0fe87fd116a07fa174c47709fd07fe11c8261024205220eec1f90dd21b1428782cf044e13a435986ab004a006400980270662093c33582ad09e219ec33c88af0c222184401851f013a0774151896f117e097c205890b03f616620fcc2e903f2) (ReplayFast.packedGroup 6 0x7b2177c4ef065615c42a182e7010a0834102859707820bba2cbc571078e02ac0dd4543865612ee2b882d90976150c16c8585086a0f6c00a838d099203ec31b866b0c9e0acc2c5c105091e19822a1c435094a0e641eb44bb8ae20b6425284ba89ef04a43c944e5810a25cc1f642ef86260da426882ef09ee0bac125847509ca159400044ef886e04ba1b4c369073d04be00d83ec822f139c09785730a761a7c46284ef0a8502ae05581168b0b142428987e48b031a1c28e4577820a13b22b9c6ad0fe515c60af815907e115b634387ea8acf1964430853b09d21e922b2c10509d21e9a273c46d09ce1fca097c65910322184340853b09de1fc208bc12f022d153e13a82488a8b101c3df45438fc61f6c34787ee89cf140c28587e485df0bbc17684d089cb1e643f887850fbe04140c2885c89170a3c124446d8a0614143f3426589d209920b2c165089e053407f43d1843611d40e341bb837625cc1f94251831e094208cc3dd0595041608284e702321e92193c10d13310afe06584128233139427381050f5612d42ad86a70a920afc16f81f6820b04142738118841700ec1934119823210fc105854507120e0e0d684fc8417046421f8441070603bc00a82e304150e0e47784b5002d04661c1811911a50e0e278838305c60b94252438389e2153c237838482330e0c2a7811900720f621c1c2e305ca150c03f8035093904660788118820b04142728799070606ac3c28197091611ac23287e70fbe061427a867b0d02222c2ee845b00ee06d424687f3041e1584266438389161394283846d09e60b641e8838288db1394236826704fa1e140828799096e13d43ef807f0cf606141c284f111160bb417783871272116a283c0f105b609ca236c4c508d913f613983850069131616d82d90949122e27287ec87a306b416c838484d309f44504267823609ba082c4c5020a0cd426483d1111d0416272848b020a199c077888e820b1394082848b09fa09a40d5826709d60f5c333867507c513f6272848b0cce03bc30f44f3802a199a262c4c509760cd426444f181de0f62264c2db041209d416c839904dd131623684bb82360f62236c11b08da09ca258c4b512c112a625a855b0a9909de13b895c894b0cd400a8038893b109c23183d8891720ec08dc0ef0069034608d80d100b60642242c03b09ea232407e44698b761a5a22ac03b0b0a13d218bc4f50cf622bc4b14119897e13041cc410584f226dc18b80e9035a06ac01b80c3015e010c0ac8105028e05b408c40db895e036a15fc2e10a910af615f82bd00c1107e1ed83d2800f041c22a85290a4e107c00344618a56149c22ac49f000d112e1a2881084d7139441088bf09610146028826a800f014400341a180a206820c0c0510301051e0288146802b014400a413b80a204ea083c051020d03e602880f8814f0144053409380a2024a043c051010d0106028804080c30144030442780a2054400a803908e110860288419082a0182209c3dd079104d609a81d2882301443358441087e0052105c549041609ca207c1f103de0942079c0a901e51016416827b015207b2201c41507e50f563f585030fd9004e14a856300250e16077827282af13042a740ad82ae02b2076c0ed00f50d861c2836084cb0b3c1138264879f140c2dc84e90b0d0efe0768115015d0ec616783a98c661a742a04365844e1e1a1a7c365069d0e9e02d8426815b02b408b439980a2005401a438d80a20054336420b84160546028815087130144220801503ee00dc1c1c03504e50dde0d88376800b08c400241d78926075a1bdc50307050dde29880008047007c0114363846200021afc50908950016298800486b7143c372418b8442062a04ec5090139003e28a800e86a714444dd43438a1224021a0c50f0b450ce6287895a834f09f40d34173815a05ca104c05104110cce1678888863f157c4d5431781d209e4137406d880e01b42dc41298a120acc094431589d20002174c29905d10c0e2aa85ea82e305c422d42ff880e16e217ec48f1256116c1568179049108fe1fe86088297104428f4075881e0c7c1da405592921472029c4e5062d014602a873b0e861cdc19180530e9e01d43a980510e9613d433d888b08b212342b08526812f0c8c42e407982ca113a02ac055065201443a183cb047e0f1203ac05100aa052c17e840700ea02c4029874f0e8601e434882ff076e21b433d84ed09ae025a17fc0530e9e01d405884070e8601e434884dd012f253428d40798b6a231442d83b680ef123c22d407580a61d3c04b814b07aa01d433d88c112121cca03ac09702960f541e3873b080e01dc03a8079115e1bbc05683f10e7e141c28d894d0e85052e3a180530e9e1d1c2b3848f1235025e029874f012e1d5c272814b0e861d1c2b3848f1259052e3a1874700a61d3c04b875709ca123c17f814b0e7613b420384690cf50bfe029874f012e1d5c40c86811179025e029874f012e1d1c3a18505091e0c3a04cc6310735025e03b807500f210dc1fe873e80a71d0c3a5894100a201e402a84730e8e1a6c2b3883700a60d3c48e82ff0eae12ac39d850b0e6e116c191865910c2240c29b84d90b0218fc203875280a7026404b805300aa245424542ff86520f2a17ec6730e750b2e06583c68593086c26642af887204541f842a187b60f12135c373027a)) (q (ReplayFast.packedGroup 6 0x158c42640cd87c2033420782bf05960dbc21245ef938a17c2054c1ed015203422f6c7130f5113fe37987f2897b1f2c3e9848f0f9910de3dc83230fb9109e49a8264880711cc42243e38abe0f8a1ffc3f705410fd6201806087c711dc4d5434f87fe198a18dc11d0fa60fe43e34251843e08ea10bc2470b3907160e381c5042e06520d4c1a90426071a09ac2bd04a20182066c0cd05220f8409a8108825304a43ca422f87ea1f120aec0150c9d055e25e85ee815702ac11780ab0ab202ac0ab84370b7e109c27f40e3817a039a055c43702ba0f4c42c80ab07c6038c335415d866a10dc0ab86a302ba0c6c2f684a90ada1fac3f087d90be61ed20aec15d02b20d3c42c431b886e0c6a351c0150cd517b605584370f86162e25a894e8b0b260c43a892089ff005400b43f58f6e0c8c3ed4157886e055a1c5c5050b1503fe07f8724869f0fd41c5834e89df1fac1598792883f215c19f40ab815612d42ad85ec855f1f743cb829f0f05045608a834e815702ac20b8585083e15b41fb84ee815710dc1f6801b01560abc335415785be055a21ec7e30fb6123c3f7443b88ca09ba207c3e10596032c148840f07c20a443fb805d09fd107e2ac841f087616fa20fc559043208bc00a8039083d109e2398426845f156421e822e81a303440f64427896a109a350c7d90ed21dfc00c87b48d370c8c0c287748d1f01dc34746978abe2242347c7f50f651a263e487bb0f321e143b780190fbd1a160f781948cef01040e445438a06150a32fc21f11f108f605e823c8c0b192432f85c7034603ec0ee86048ceb1b5c3888745102119ce369870d0e822042335c039006a0f62333c2950ac611e427d420981d20a1c10489b68ccb087c0ee44ed8f8e1db427687970fba1e0c3dc84e100311786247879085330a642f0434f87ea0d3c1f84209841209ba073c0e70a3d198e0b3844e8cc3143c113898a86db134c1b684cc8cbb0b7c32e465f802a19c232ec557097a1522324c0150c91163e257858e81a70414069438385c60e0a323c1050c8d078e4c981e2824f264c093465189d2197a24ec10511e108ee082823a811f023c4194399873212721c4c43f07111936082885c86ef08c41bb45d7820a21f21e1c5050bad09c603f827083770f0c0dd46478a1a2252094c2210251025e08280968c830414486429f820a0a7a1bec10506f9051e110814685e70e844d642a789d20a9a02cc2f300b106060d681808587158416141f184ea233a028c1f100a118e63ec87930ed21ed40ee877e8c3b18743ef46358e3e1352318c5bd0225189e17c81c88c4709ec27d461f86e60dac26a461d8f321eec3c281dd0edd185e146862281e703cc3ef4615822e07b2302c0150c6d17ee191824b049202c40bc885285fb222c45782fc8be70c8c120c2410b0611622f8c69112cd15c616f82e10a590aee1ac82ba874f0e9c1f845098a1215c2055c3f101560f2a2e8c5130ba10cae19587e48bdf0b8c2a445ed886e151a210c50f1309103e20784208183028406045d184421742161c4a1058614ba1d9c88b0d5e0eca044c2cd059e1e9c049827d0111179e11983b88b83172c2e045d783ae160c0c945d5881612642dc45cd877a0ed405f89248b97126c15a896683e7063c0f945c7802a18d22e0c09d13490aee1ae845882970aec0a54325864a126422c45a9830a01da264c4c904d9169606383ca8ae720043d2427180f601f413a82708ae30acc11082a28a87187429c452d802a19aa1d3c05f074d06862af81a089df1fa418787ea89db13b43cb441f87b6107a276c7b90f8e1e0c3ee81dd0ed91346203879c89771e2c0c28776896312f42ad84d088f7087c3d243c78b4a1e0a196c2f70f850cae20387c080bb0174195801b06520dbc1ed85a9078d06ee2d481bb12e6020c05542f7880e1faa138c151073209c2154c0050f2506fe0028790806f00d401b88aa828f1424154412f844e1e9a08bc0a90069017602e832d022e0cac29685730a4e11ec16082c305ee0be40ca83dd008211940df40f390021e8202ec11701e615c42778313025e06ec214832900ba02b425881470a85100e0c78248828f1fac272840309da19ec0a384ba89df15c42774573825e06ec2b983c68b77041444045ad860a0c04145805685530acc15445a987da15cc1f9436584420d922b9c15b0155045e08b80a7065512c6232827288071f6c3f187ef0f4e123c1a0886b08b1051e44585ac822f16a425880f308520c4c00d83290656017420180ad02b6045c13981ad028d045e27285730b761e9c16781168b771394276867b022e222c2d685b1859e1ea22d6c2cf0b5915ce3f886a90ae516b62d687a08a871fc42a185728b5b1c4c22c45a980360ca41b783ec8b4b06143cb432d882e0cb2268c21509a112c607984b0883f107c1eb8435073115f62be87948b4715f43c945978106165a2d0c279049903ce2b880f28b3f09d41254597810a0b9a2b8c36f0651159e2af884c8acb002c28f417387b20f4c1ef81728977161425d44e5820a15943f844bb8cf2218429d87ec85df041400040f381e614b4175852681e70cac2b884ef05de12ec17384e50ae212ec2cb82cd06260f6c214856d0b0a11dc07987ed0ace000427484590f41165e21484bb06260b343f68565022d03ce16583c701e6031c01c83d68a87207438743c184ea) (q (ReplayFast.packedGroup 6 0x19d2132c497091e19ca12dc7c1091e1efa125c7b3091e1ec2122c2d905b6001a11bc563133d084e2f0878e84131d9c247876483f710fc25441f7844e12720f5c55b096a132c1c3858a83cf07dc2bb41e3885a08fa01ec3230c9a24140c2818702fe27042c4890b06ba0d5c1de833f017a00f20a5c5771162052a0e2c10505a9016e1f0805a831b05fc0e2818c838f13d440e8458828b10cc0a2844e80f310cc03c41c589ba13841d941bb8a06078a0d4c4e90cc102260288088818f13a40fd407b818e01ea061c0c300f506863b68783090a1ee20cac0cd0ed1063e2ac807082c7032c2d0413387fa0dea084c01902661f3a066c17b07be058c4238003008603342af87b50f86058c17b83df00061f6419187eb0086211c14887ed031e0ef4058810905f6092a0c7c5b50d221a1c2dc417389be08da0b1c7ed00ae0a64154410b8552015e08287e90fda13a43d2805701df0a1c1ef89bd0ff20cd401c815f041100e633f803880af042c0b180ef0f861ed43f684e90f4a04143f484d904f60f8402b87d90c460bac2fd41638fda13a43d281050fd2042c08ac27b0cfe01ea085c1050fd21fb43c980ef0f8613a43d284d900b61a82077c7ed021601ec08287e907b613a43d280ef07ae119c262838482171fb408287e907b613a449987a481ab0fe419188f681a30a6423b829504621f0c3b480bd05ae1fac1ea832d09de088407340ad923e01ea043c685032a017c31a4083804e01f623b889a804f0a64333802680b711dc142804102c6238c0f38194804f01ec23b829500fa020c33b8295004e11dc0ca805b01aa01040d483bf000d020e03e829500f6009c23b8019086a0cd42788173008207241d3819480fb0a5403d802708ee02ac00c821311220bc44ae807d0fda01043f587a5000e12940e2843507b205cc0cb80d707e20fdc2d184270d2101f621c80830229009e03d808700fa009c0588403003215b40f487eb015a1a4406840ad803202b43f540d1865a146a056c5b50fb21f0c20383bd06461ed203ec0190156100c23b891900fa15b414781e9055a091417c82eb04ee1fb402087eb038e14740cb86910d1624d430787a506720994085856880fb122c020807c810f017c0c782bd0915015e13d80d108ca101200cc567015a106c0438051037602ac0d0855f012607ac448805705020a3400c87ec80af0c24180815300ad02b62b38051037602ac0d0855f1122129c29585eb01260d9c1f980ad04b60d94230801980021364274801884b70a0421d884e803300643d041bb882e096c0dd88f484b7105c15041e983d202ac23e41af8dee06bc3f241fb859e0d7a014c907076a00a43b241dd8f9e1da40c58792835f14443e94161868e112a028c47300a104f64be83e68277017c02d8423058500663c387730f3a1d7400c879a826f1f2c3d787790f1a1d8c33287bc82670fe4406411f84420772057c0af00f5014609e80f90aba237409e8051098e130c07c813702661284043849f0aba13ec27c82810cce0854176811f079a06ba08fc3510726001c076816080a3199c2ae884f00a103ae1108798806b03ac01a40518806157427d813d01f204dc250813b010e01441fb848d04c60c1416686ed05ea12ac1b281e9079e11841fa811f0f7a1efc25d842d125e150208fc11f07421e343e587630f5e19943bc411f823e1e3c1b8897b0a82096c483411f83f61e3408f878883f711c40fd875888e306144398763023e1d7a230c61d0f910fd626c84e90d110f3e3c387a10ee6272c3cd81dd0f390bd61b68085066a06be0d7847083d3144c28a87cc827b15742938529027a0bd403081e90c690bd62ae84fb05ea187a1ccc77d091e1dea014c0290ec1043608682a48367089c0d98888871b1104003437b885a0f3a1b9c21f126d07be0f7819086e31f7c21687ca853311dc14c41bd837a1b4a172c55f113909c603f837106e6169403d41c188ea086c0e0407d851211dc313889c80f701ec03e407f85121c5c15e83f480fb01fc03e800684c70a5c459425d897212dc003423f84c60d0211dc4ab04c620020fbc67902bb21843234127824e054629b82030a75041e149886481f70b940034033851a21e2014c3230ebd005e13d824a802b14fc26b853c801308d40044007802a005c01484f301561cfc00a815d0a2200cc2e380090a5a192431b85770cf621b435781510cda154c08380fb08c2001c1fb89170ce1041e2a982210476061411b8671055a041a0a8c0090a5a00a427980150c6e15dc33d88af01561cfc11f815c806f12542dc4029801214b401985c7020a005401482cd06ee0b3c07d82710cdd00a6004852d00520e342bb867910c2140c1bd40298066171c004852d020a0054014837701f500ce004852d006613cc2bb867910c200dc0fb880102a20d0201bc0090a5a00cc2798015006e0b34287837a82a312ac2148398827f0fe41d088728067005400b821b0ab611d425a836c8013005400b8151002a00cc09f8009080603ea09fc47904b9002600a813f0462158c23984fb052e00220d1c563134104fe1ed813e8013171c07d81a3002a19c405e86370c920024270860486f7041400a853b085219aa025c5af0a06255c082804b06f6034c2cc436f87920dbc47a44258f92101c3f9440f89d20012054c28d0152223a066c55f01990f8608d85b68597) (ReplayFast.packedGroup 6 0x1f3c1d087c309c21ed43ec8477095e12b438a86db0e9206543bf803b07b601e43c981850c7a178c30381b70bd21e9405a819b042d01e602e80190f9e0e8403c87c282131f0c0a3810900ba049c3c982270fb21ed43d2827b058217ea0a3c0e30a62015a084c7c30fb201740f487b506460422093c7c308ee033435040e380ba12ac3f680d58aa2020e116804c80f30f6c019405d80f2074c03c87d90fc21fac251805d0ada11dc0f484af095a1c5436d8749032a1ed43bf803b01aa16a403b845904721e4c0c183230f860f6c1e4808301c602c43d285b30d3a25bc080859902ce242a06ac0790fd6128c02e856d10321a4c2dc83f705420cb203cc7e10fd611dc3bf87b500f215b40f4819500761f643e780d50f86051c09381cf040605d43c985a90a12183c32c417587b6185a0a3c3fd072e10ac1a3837f067a1884457862d0b360664290412781aa1f0c1fe87490db61c5429884b30cd201cc09386590d1601dc11c852103060adc2ca4127821e10bc1fe860f0c320fac241814703c901e623b81e90fda12bc25681950f6a1dfc3e787490db61c543ec856d07fa258c216812702ea1a5404d81830caa08e403c834f102107961ed86170f25074e05587ec810709ec041819d80f607b20bac56d0fc21fb43f580770b0616e20a6c2b30cbd049e32986910d3e147c28d81e500f210b438a86db00ae049a005c3db029a002c20381748017199c00541758a2e109426884e902ca00020a6c3db0299059620187c2829b101c0d187c2807309fc35889bf071e091401c4125890a0cdc22a411b88f618aa086c531021503c6348869f12de163a072c5630cb5038e44588af08b2146c18983fe81bb09e40e940d387b6148a026c43f0719002632e82c70011012e34385170096038c21e404b8a2e034c2f6804b0d0e12d411d84fe809703740258687091a145c02684ff0156156c14384bd02ca132a06ec04b0d0e123428b80dd0ab607ac142404d8a2e034c2f680e5097a06bc02640e58a2e02ac06ec4ff08da145c06985ed044e0b3c45e867b0cf222bc4308803038a079a025c51701a617b402585770cf619e445788611006037405584ff08da05d407287450fae03c40038375021a0a3c03540f181ca1d1428b80d30bda15dc33c886110060374055846d09fe05d40a082cf00d5039628b80d30bda15dc33c886110060374055846d09fe05d446280f1091e03940a0811b04ee12b4079411b8a2e02ac27f8105059e089c15b812481cb145c06985ed009615dc33c886110060374055846d09fe05d433d88af01e2001c1ba810d0235037606e86870a2e012c0728007029a13fc22084a8829b053428b8208829b145c25e80dd029a1a1a0bac2270389039628b84bd01ba1a1c072814d885210b425484fe81cb145c343857706ea06bc06e867910c2231408280d30bda255c07281fb09fd0396078896f01c9043628b80d312de17b206ec2cd0d0e11d41cc8517009615dc33c880310c219ec308810501a617b40f4822703ea1c443a280dd11120674086826b09fd04363eb849b059a03c428b80ab05c212f400383750cea0adc08640dd8fae126c36b81e9059a041428b85ed01e2050417380ab097a15dc087806f044e19ec33c86110c5a200c15282ab1112098428c82b702ea03740a683eb07d20c441a641f58a2e17b411381e9059a041407881f509fe02ac17084bd000e0dd42bb867b0cf2084c308862d1006043c13082a50556053428c848107d5084e24787410da61c3424b8227020a19ec33c861106a6200c444819d0336099419382b7054907d611382cd020a14c445e82e70cf223140a088611006049445f81c5056e0992025c517020a034c2f680f103ea012c16682df03d213fc45e8679118a218440188bf044e032413b8045056e049403541e783d2041445f853b01e210cc08d404b8a2e079c02584fe841322f433c886101a60d042f641e78d0e145c24680ab095212c425e816588520e541fe89af0aed012e28b80d30bda140c45e867910c225bc3438475117a19ec45781f504960e64078804b0237027413b406b8e2209aa025c8bd0d06195433c88610d021894462850300ce01ac21883790b76012c256849b0fad03c624c84950fad034e34385170236034c27f84a904a60e0c1c440d38236034c078818109f903c634380e30a2e10f4082811b01e209cc0d5853102a3223c000411b898a034e08d80d281cb054413b40d385221a1c246851707b2034c166824505ba0e1c21a84ff097a079c21e84730ac6132a069c3d90852145c14c825b035e12f40b28007088213fc0a0888f0426092c28b826901ca141c13683990412065c140843d020a22f422a86810cf21a0c46285bb030a1894430865512ae034c3eb8151055105961ec85170532096c25e83fd035e223c109842904960dd421f84ff04d209b41398399050209fc0cb843d0412041445e803b08aa19e434188c5030a2184463865512ae1f5c0a8816505530fec1324299835a09ca148c5170d0e12d427f8291087a0974078846d095622f44948679097a2184442882108de244a148c68701c7100c0718212851f123c24c87110e8a1b5c2e0425b887210d400340e38d0e11cc14782090d0e158c159822103d226ac12d840701c50a3e343856304c50a1e17084a8850b09740038215099909de13287d70936)))) (q (q (ReplayFast.packedGroup 6 0xcc2da84d9002d00ce0258033029a017420383ad00f2150a00bc643075a00cc2198431085a101c1db80b1002e0ab42b2868b10c2183c02d8539059a045202dc4db0a660a8c1528121013e044c2e185bd01e2073c0e587b300ea022a014c05b03761a442da800109b21e4c0a680ef075a101c01441bb880e168a02dc14d00b603bc0a641958066161c031414d80ba06ec0a68403006615ca0a6c3ad037e074c3d281fd0d2217f40a6819483a70d9402e8667046e000427483ce837f01743c384e90002199c3c941bb8a2e139c203869d115e018a024c8b50235009e15b81528027009c3c1801301de076a013c0130fba06c40248179078e09ec12680b103761f1c0138137074210dc3ee84030ada23fa0dcc7c70636245a024c1bb004e0c6c02440278376004c01381bf01de13b2009c01307be1f743dc81bb0f8e1ea40dc87830eda19940e941b98372076e02080870fd506e61ef8013802606e417487828373074c0d881b90fe61ea4274836283a71e5c0dfc4030fd5004e3d4876d0f721fac0dd87c70fba004c29187830cca1e5a0ddc0e50fd506e63f580098aae00220dbc185105d04de09b87bd01ca1f3a09bc7cf03720eb43cf81b70ac62134201813683730a0411b87ce836f199c3e741998aaa08b435384110ae2152a07dc2e301f5062e007816081ab18c40454045823e022a01ec04501a900ae015804500790586022802b02c1060e015804503b5023e015808e82eb011401585cc80d7011403540db8056011406d416f8056091a011c02b008a008a0b3c02b1381058e022893082a7011401589a4829300ac0dd4011805600420a3c02b0ad5048e015856e823f00ac405411b805601143fe4109805601142ce40ff808a00ac2cc40fd8056011412b40f1805601142c940738056011403940cf808a15e2062c0450b29013e022804e812301142c8408d808a203a045c0451215019e015804511a1018e025851a80931f4c3ee87c7074210dc31f4031808a00ac082822710020d0416782a701920e0406283ae805f0a8c1558123029100b61d083f910fd00ae031871909ea1a0c463867910061a042ee80630e3200c4033808d0df209c437a8105005e00ac01681b702f2022c033808d0df200ac016827502c60124126408d80c61c6404680eb0e39019616f800680631c54380870d00c61c64046871d09ea19ec45780310e4202ac384804b12c500c60318719011a1c7427a8679005600c43408625067a0e5419d831310c2177433d88af01e2033c03286f501fa0fdc2dc8457012103f603380630e3200b41e283cb07ba02c424286f081e3023438e850300c61c6408284ab0a6e1c442228608819f00bc01584cf041e086c0dc86f48123018c38c802f005606dc42a88bc811b019c05387148117244437e40678e1a1c1403187190aee1a043128701005600c4292406588ea1c52031c0651122019c37887010e1a1bd404583db0e0a047c031408b80ca1c0438688b70df2033c2f1888b01161bf414088a504221c12045c7010e1a019c37880cf0bc6061410f86650c7a1c12033c0650e021c341ef858d0df2080437a80cf030a178c424888b104e1c12032c5630e29018e37c84030e29012605880fd0de10116022872900921d3433387488093012421485770d02189434188c70e821cd4045808d0122018c19e8739065e0f4c1ee83d901ae03fa031c08b01220c8c20f85768093023404888a708a5011e160854e808b0114084874c808b011c024806300ca019c022867301e205e402380670092019402280630cea270c2f1888b00ee054a084c10901e3046c39681470e9a011c033804900ca01140318673030a03c20a3c14702a71d440288748828f07a408d872d008e019c0248065008a018c33a808b011a051c3a484730ac6098c4d587250e7202f4203810108d2146a0a3c06700ca018c024804504c9046e0a3811b0e99051e023804900c6019403380450ce6054c3a881470cea0e2c15682490162022c046828b0aee232c3924153828e02c4045808d0aee1a0c46381010e4a0b041458248828f051c4938750828f011c033804900ca011403186750aee19ec457824f055a24ac3a0412780960c3a08dc4030e9104260bc80f18aee21544e140eb81a2180a043c2950ac6086c23c8945010e0722071c4e504fa06ac0e040d58e321b7c3ff40d1915e012c1a140cd88ea0b2205ac57f0d220c2a054c77906ee1e3203cc2cd0151017602e82cb0fd9017602e80510fd9017602e84250f9201e43f9876f046202f427380eb0566039a03cc79908061fb202ec0e50fd90166180830902a601640b74033806601743f68079095603543f5879301561f3c0ca85591356062c3e14079806601743f6828d1105017603c87eb0a6200cc02e80b501a20b943c940b580f21fac019805d0f8602d43d280cd044e0b9431c405d80f201743f540b580f21fac019885080f31f6403c87c30f6a0c8c28b856d08b2206434982fe80f300cc3f084ad095e06543a486db0e2a07a445483db11360a04146877f0f4a1e4c078821f0f6a17f449a896b016a163c2cc8695115e195432885350b5e242c15c89b280bb0c7c019c0e300f2042402e80190f9e14c40f48057085a0f6c2f480330f26046c34f835a80f3017400c80e30f9e13641d087c300f20f6c23b8033037d01e6071805d0032) (ReplayFast.packedGroup 6 0x15e2888056803b0fb400e413b87e2007209bc415003904d620c801c825f107400e4129882e0072091c41b0039048621c801c823b10d400e411387ca06e2013c2b5004d00a628280288217144c0fb410983420162081c48f04810406157805880af0e8402b40ed8042060a071c4e906650386144813481a70fe448b40c385060a7205dc3ef0039000e0018198815f000c07140ab800604ba054c0030b9100f6001803c813f000c0944099800608ba043c0030879020e00184e48103000c2be407d80061e0203cc0030dbd01d600187e280e3000c3d3405d80061fa202cc0030fdd015600187b680a3000c3e2404d80061e52016c0030ed5006600187da802f070c14980408027069c16c815080170c8c2eb4009817a00b2001c00900160f6c14680030339002e0058017002601443ec80090016005c0098019003a0e8403882c1051a17ea005c16500130024005805d009a1a5c086404d8012013404c400b801600d4009400b8012013402a4009846e0a5c004804d00a2004c00b85630f16017402c87bf08e61404159822100ea0104043800b097605ca02cc281010101361ed804d00260f8c2f4807900b200d60418034809b0f6c49f807d031e01340258365016213da03ec05d07b624fc03e810a80e301c43d68017002601443da409980aa004a038c3db00e2156412c87b480e3017403880d30f6901c603885630f6901c63c483db00e22294040c079052a103a037c06f022501d627585150a1e0074055804280bf02ac00e4059862a017202ac0170f8501361ed804d06520f22026c3db06dd010e02e87f0807f023404c402b80221712012c2250245007601287d3003a1e340688100804b00ac04181370fa2007408287cf0ac200942218001043611d41c840258ac200ac04187d5004a04dc3e8815f02aa00fc10d830704fa051201fc02b010604dc3e8801d05dd00ae01a87d5004a04dc3e88145026e1f4400e80350faa00940828001026e1f442bb867910c204140d5850f0a7600fc0548041020626f2012c429006a04dc3e8801d020a00ac012879f137e0104000803f84fa06ac1e887ce804b04dc3e8801d0f1a10a42bb86791006218433d8611006a1f542188433020a087c2878005059e0ccc15381c50362046c08488b50bb60094017402b885200d43ea87cb0f7a04dc3e8801d0f1a15dc34086250cf61abc436888b020a1b3c3d783ab0056108201ac555045a00fa00ec01d0f9900a624b82b500a9007600e87d3035e1f3c01a803b0faa027c33c886112de19ec457802911161b3c3e58063125601dc20681e10116036c400403b8ab6162c12a804c803b1f3c09b87d1006a15dc33c8803003a010c01d8953054d00ee2b087d50076207c33e86a2808704dc3e88429047e1f5401d804c807f152c17085bf000d00ee04087d505be00fa00ec01d0fa604dc3e8803b0faa027c33d88af0052222c4c780350d9e1ebc3e584bd00c604741c580770636103414481e10ef2022c0be814c803b0074021820d040a02143e7856108c60db2021c01d00b202ec0214059842a1f3a021c2c1010216b4295403b803a020416f803b007f155402c82070a9100ee01d83cd0fa604dc3e885770cf622bc44581af0242018c18983f7078a0c6a01dc01d11aa1f3a00ec3350e7e1ebc076805f0ef2010c00e828b018600fa00ec1370fa20cbc27a86810bba189400e87d3035e19ec45780ed0ec600ec070833d062601d4057815b0b920f2c1fb806280eb1d8c09b87d10fa613d434188c7118a03b408286cf016201ec46c85c90636112422080750fa9007607682c1003a0a2c3b180e10f9e158409d892700f61f2c19187bc827705e4121870b015e083c0ac814f0609007616080ed026e233c124807b018605e42e487630e16057c0aa801c80bf0a243e5805f023b04dc3e887d30aee19ec17e87ca80bf04dc3e882c1119e092403d8179012e1ef202cc2c1060615542d640358f3e055c02c8275066a06b42528035099101660ab879f0356017c02c87ce80bf04dc3e881e90fa6017c08e812680b31e7c0ab81ab0ef2065c2b0804700b21d8c358813b032101660238179058209d407a809f0d0217740da820f00b1055e3cf827504cd02a616681370fa20414455888f0151053644581370fa204143678459053e0c4c18c878d023e0afc11587630c6603640508484829307140354145847e1e7a090c7cb0096116208ac21f0389040633d809e80bf04543bc87af020205e402f82bd0b3e02c4090405f8ef21ebc080805f0321040601d81370fa215dc34188c70cf2218433d88af04ea145c0828249049a0ab40d780b10d32121408080d7088e20ec3ea853b059a09b2090c1370fa209d409241158ec603ee06583c081e307e408440ef82e208a412f40e58aa6055c0268331103e03ea04fc1370aee1f4203cc7a500a21ea400b80e50f3901d628186530d221a7c4ab814880cb1de4055878480b7087c0b44057868a10041f3403785261a32019c6830caa19e443081448053102c01b4017802e22b400b8029001215640198057097e130411a800680af185c2ac805700b60864026405b851a18541ec4057866a0f342a682e100c900ce00b80ab03b900a60bd8017829a068c00b401590c2005200bc0170a2e0174273840700ae065200bc14d01de145c01483e100ba139c20380630d22)) (q (ReplayFast.packedGroup 6 0x3e3c580eb0f8d0036004800d0fba0df43c7400d806a003c02f83a1003a003400fc475096a156c10d836d09a60e1c2a3401d801204143dc84370aee007433d400f8aee19ec01a80d1001d006e2bb867b1116007c00d400f801215dc33d80350fe6003c01b80210f5100de10d8036806b00240a287970f32012c036403386fa1f7200dc1e90aee19ec082818d003500760f48052803707a42bb867b115e064c445814b064a022c0b3849d044a03b4054864c801f002444587dd0f7200241088782801b012c2bb867b11161a3c34d84588017086c23a88e480130034082805d001a013c023800d00760414004803f00a20064006804f0012041402684d9023e0fe40054009801a04140168019001a04140a6800d020a0134004807d030a136c09f800a801b003c02e80a70019005606c8022801f0034053801a801b00d400a80750032010c02e850b002a0144004807d001a01c403c800b07f20e8421680ab003a18ac2e784af095a192c02b800f00ce0f9c1f483490222043c01e8023033605da00ac01b0076003400d800b002a1eac3e480690fcd00560f1850d0f461e843ce842d07f20e8427a89290b0a00cc25680db0c5e0052037c431095a16ea006c097001a011e023800903de0542006c09701ca0004004c00d0012086c027803788ea02fa006c009020a0172004c0970012158416080951079002604b80a7012e11d401a821b017e028c00487c90f3a00842bb40098146025c10d8475017e00d42b08009006e01bc066836103d212ac12e808912521e6412887aa8013086c23a80bf006a002c00487990fce1eac288825080171584006400980161d94004878e80170e84061800b0f11030e286825100121d72051c097043611d405f80350ac20064026804300a20264001807500e2087c28580c3006e01bc066836104ba0b3c05183a10111030e01a8043012e01d4285821b08ea02fc038821f00a215840168139001b03dc25080f9001a237200bc4750c761914401857501c60dcc0cb8016817f09f4061804111c5028e23a85cf036620640cb845f002f05e400b409780ba006e01a87ed017e1f64051801b0582011c06e81790f86025c3da40a381461dfc3b480bf003609d4023817903e202c409287b4814702fc00d80d303e1006e08687e10a161e4c051801b0f85034e08b85b6803702fc2bb867910c2006c16688e081471f642bb867b10da222c36d81050f6a028c0c681d712420c8c2048174817f15dc3d28679059e218400d80218a1e08fc214802081770a9c06c803080b7051c2d5811b01be016a054c2331145028e44580a303ae21b4082818d02ce18cc11280ed077208cc32640158d06195433d886d07f2034c00a40a39242028a010c67b0cf2218440182a70062035c07a80a8803f008400f845c8147075c04540698742042a029c88b10da18cc2f38826804b088c012401d80e214c404180ab0761006e0298647085204a409d801d00360f1403483ca8127122424384ad069502260b5821b09aa18d4083836b02be056405d40878baa160c11c4037843603e42b082c5006d01be2b0821b03b2127c07c8093006d013e01d80828007000c00c40178436005c0e0403f8072020a006c12f001900561cd844c801b048c03040038006010c02e8087091a0034216812c801b123403a808700ba000c0a78157001a0552003c121023a001a006c00d0086022400a84ab0a16124c248848d017e013c01f8561019a01f40c2806f0cb20502037c60f0ba20a8c47582ad005a14bc1fb811e807f12bc25684ab0a1601e42fc86010c1e195415182ab055a0ac40468561019a046c297807d02860fdc22881df007d013e1d0812c802b022400680430a16124c2488079017e04f400a84d9074a0e8c06a854102fe1a7c34e85fd0c22166c05182ab009e033c31485c300de0d5200ac0430a160ea400a8659015e05064138054827b0e841fc811f005a0bcc00a863a817f142c2498079091a0b44169812d07420fe408f802d017e0bcc0b0813c817f0fe41d080bf0c96003a044c043092601e423f808902b61234096c56101ef14a4293812301250226021816505360b340e881cf001a136405780f704a6124c03c848d005a08f42ff81410bba0fe40b180890bb217d4096807c82cb074423f800d0086142c2498491091a035426c8165055a1584057852f07ee050408f8937005905960218165015e195a0b2c0150bf10506300887b120e00b408fc0c300fa077c02a40af82f20614057807c817f02fc2da85fd0776115c05140d580f20ea42a081670d3e022c2da85fd0812028c22b8174801b010c2858493092201e4246808300e20b3c0b2804d001a035423f83a90a82059c34f808b0bfa0eaa06ac00d009a01c4167850b00f203542a084ab095a12bc066807d030a047c15888410145047e046808b0236059c31584e30c2618344da82aa81ab1a7c34e87230c2207fc08f82a30562022a006c04d00e20b3c2858079001a07440bf81a9074203540a080cd8ac203320a0c07100fa066c305888881ab12ac12e854102821a7c34e85fd0c22028c06a82aa82cb12340a840898ac20224091852682b7142c1d083f90c560ea432582d105a6062c1f341578442055602681518ac220aa0a7c05d010e0536053805080d30f7403d80688007000c043400b87f2002a0a2c03b0f25) (q (ReplayFast.packedGroup 6 0x1402e4001800a007c00c800100a202640818074800300ec002800700fa010c00c801300e202ac0418001003e0084167842d06821a7c34e8935115e097c2ea85cb013a066c048816f03510006002801f00420004016807d00e20b3c0558019075a000c03a8055010e0024348809b126a016422c87fb01de0c3406c802a8013007c16785cb013a002434f809b126a016403b84590ff60c3400a400980420b3c02d80530021001e0008017008200241e840018076003c00d80010039000e00280028003001400f8043007201c423a821b0002000c00681330956001c0054021800a01e200fc005006900061388000803b07b4000401b8196000200bc2890001003e14580008017000415e821b099e0e7c042859703aa15ec0b681f300c100260008271043611d403f846b000f000400384cf00f60dac1b483ca800f12dc1ce84ce800b003c018803b001e00c4007801b000a00742bb867b10da00242bb801f020a001c010803c800f000413a800701ae03a4020800b00450016007801f003a15dc33c802502ba005c0008005020a007c00d85770cf2218402d804f10061a042ee867b0b36222c023831d007e071c06d84af08b60c4c19083190ba601cc07e811b057e177c3148033012607340e8808f0312051c4c880a70349009600082cd00da238413a888f01ae0094011c1ed0162025200bc00f0aee19e440188610cf6184400f8105063a004c01e806d044e200402282a700b6025c23f8049005d004e0008275006e0672008c08b02a6036c4a540078026001c011400f801e005c02f400f801e00442bb867b115e00a2011c00104ea09bc44783d905b60602008c00f0aee19ec4458027055a1fb4011804d0021008e0078027055a000414480ac801f008c051804b0aee19ec457821d056a0adc44581bd0cf22184082808d0a8a022415d806f063a003c0454023802e008a008c04b002202d2026c00101ba019a011c9490002012c0828063043a0fdc156812b023201342bb867b1116019c00887df0f7601943f3876f0f561ab403b822706260d6418c80570796008c05880a50909004615a804b0aee19ec44581bd0cf2200c430812b00d200443d080f300a612b4257840b0ce5004615a85770cf2218433d888b0256041415d831d00de022c06d801080d301143d14067800209d42a7859f02f202c403380770f621dec092876480cf1ecc3b381250ef901360008041051211d410d800b07a207240cb81790aee19ec33c888b100601343ef80770fcd013607187a300ee1e82022c227059e025c03380688053020403140278aee22c4035402581f6000200bc04b062d00464bc880102a600a43d1400f804e036c4bc400d8002032c08c8135026e0382002c2310003003c00680350002017c1fe8019000a018c348809b0bfa0134001803500ea0f0c26d804d08b605fc22c8313006a01e404f80b1082600b402a896b016608e418c8044801f003401a800100be0ff400c800500c61a4404d800308b20c4c01a804d002e017c03c809f0162104c0168055001e0092000c00d00ba0034001800d0086013400c803500f200141d6809f04420acc1a185ef0d2202bc0bf809b00b2000422c80a1061a00dc00885c5018e01c2012c09b0472116c22c809102fe0c640b7802500b101be0f4806e814f07a405d409383d2024a004c0090225018e0f48062805f07a401740a383d2049a04bc1e9038902560048108811b0024212408980120caa040c009065901b600485b080d707a42c0406983d201aa033c1e90191016e0f488be80b307a4315405783d218ca029c1e912dd013e0f48820808f0024371403f80121f9201ec0090f5100d60048058806700243b6403180121faa00fc0090fe5007600487b8803700243ee400f83d20acc110840d0172039a006c0090036003c00681448037006c00780eb0289006e007801b0012007c3f5401b8012003c0a2878300360ac4320401b80121b8c3f281010922124c048861b019e169c06285f7028a0f1c3c185770cf6222c22e86810bba19e402f8105000a0eb405b82210ba206dc1a9820b0181003e004801b0fe603ac007401b8012003c006800f01d6002400782ef03621fac01b87a909ea19ec33c801b1116218440181e9022a25bc08281e9059e038c45f80ef01e1006e00482ef001e1fac01b87a90cf619e44308803001207a44b786e303d20454357888b020a0b3c45f806b006203fc0eb84910bca022a007c2ef001e1e640d8800903d21e1c3c786bf0f2e15dc33d8679115e006c28d851d0256102c2e581e90aee19e440188610cf6222c082808d0bb2089c16780e3038a03bc0cf401b801207a440188610f0e1e3c3cb848f06ca0b3c0648148801f1e4c01b82ee800b003c002805c802f061c4e2400f801e005c3c780090065005e00b800500361e4a00bc009000a1faa007c009001d003607587dc800b0024006805900a2101c026801900aa001402f83a103be007c03e400580120034021805101320164203804d003200740418071000a00d41d283a3002e03d400481e90032016403c800300c61a443458695013624d4430865508be25bc098817f00b5005e004804300aa01640288407003200b405e8017138d00d60048059076a16d43488080803b002402c8407009a00dc03e8005030a136431f4005800a010a006c009001a) (ReplayFast.packedGroup 0 0x2))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  intro h28 h29 h32 h44 h48 h52 h56 h58 h64 h96 h100 h107 h112 h113 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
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
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1129 7),Z2334,Z3569⟩,⟨(R u71 Z311 71),(R u96 Z1408 96),Z2710,Z3862⟩,⟨(R (R Z553 u28 28) u44 44),(R u96 Z1635 96),(R Z3103 u123 123),(R Z3955 u100 100)⟩,⟨Z856,(R u7 Z1978 7),Z3335,Z4045⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 (R u29 Z1223 29) 57),Z2374,Z3653⟩,⟨(R u1 Z377 1),(R u29 Z1440 29),Z2794,Z3884⟩,⟨(R u6 Z638 6),Z1705,(R Z3183 u58 58),Z3977⟩,⟨(R Z922 u51 51),(R u57 Z2070 57),Z3388,(R Z4070 u114 114)⟩⟩,⟨⟨(R Z189 u100 100),Z1307,(R u107 Z2427 107),Z3712⟩,⟨Z443,(R u96 Z1520 96),(R u115 Z2850 115),Z3908⟩,⟨Z686,Z1855,Z3237,(R Z4001 u114 114)⟩,⟨Z999,Z2158,Z3445,(R Z4118 u117 117)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1345 u28 28),(R (R Z2567 u52 52) u58 58),Z3803⟩,⟨(R Z500 u43 43),(R u96 Z1570 96),(R u57 Z2928 57),Z3934⟩,⟨Z735,(R u70 Z1935 70),(R u96 Z3305 96),Z4021⟩,⟨(R u6 Z1074 6),Z2265,Z3508,(R (R Z4158 u56 56) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u71 Z1153 71),(R u48 Z2342 48),Z3575⟩,⟨Z315,(R u96 Z1412 96),(R Z2725 u49 49),Z3868⟩,⟨Z579,(R u96 Z1639 96),(R u57 (R u29 Z3112 29) 57),Z3961⟩,⟨Z866,(R u71 Z1994 71),Z3351,(R Z4051 u100 100)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z1231 57),Z2382,Z3670⟩,⟨(R u65 Z396 65),(R u29 Z1453 29),(R (R Z2804 u114 114) u117 117),Z3896⟩,⟨(R u6 Z651 6),(R (R (R Z1742 u97 97) u100 100) u114 114),(R (R Z3206 u122 122) u125 125),Z3981⟩,⟨(R u115 Z931 115),(R u57 Z2083 57),Z3422,Z4075⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1317 u89 89) u122 122),(R u48 Z2444 48),Z3735⟩,⟨Z460,Z1526,Z2903,(R Z3916 u100 100)⟩,⟨(R u7 Z697 7),Z1869,(R (R Z3259 u123 123) u125 125),(R Z4007 u56 56)⟩,⟨Z1003,(R (R Z2167 u105 105) u122 122),Z3470,Z4122⟩⟩,⟨⟨(R u7 Z293 7),Z1365,(R u115 (R u113 Z2632 113) 115),Z3824⟩,⟨(R u107 Z510 107),(R u96 Z1614 96),(R u57 Z3012 57),Z3938⟩,⟨(R Z760 u32 32),(R u70 Z1944 70),Z3318,(R Z4028 u56 56)⟩,⟨(R u70 Z1097 70),Z2299,Z3514,(R Z4162 u56 56)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1187 u32 32) u56 56),Z2348,Z3591⟩,⟨(R u7 (R u6 Z319 6) 7),Z1417,Z2759,Z3876⟩,⟨(R u29 Z599 29),(R u1 Z1658 1),(R u57 Z3122 57),(R Z3969 u117 117)⟩,⟨(R (R Z894 u81 81) u114 114),(R u71 Z2004 71),Z3375,(R Z4058 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1269,(R u48 Z2390 48),Z3690⟩,⟨Z421,(R u29 Z1487 29),(R (R Z2829 u51 51) u56 56),Z3900⟩,⟨(R u70 Z667 70),Z1747,Z3211,Z3985⟩,⟨Z951,Z2124,Z3432,(R (R Z4106 u100 100) u114 114)⟩⟩,⟨⟨(R u70 Z271 70),(R Z1321 u122 122),(R (R u48 Z2459 48) u64 64),Z3758⟩,⟨Z469,(R u29 Z1549 29),Z2909,Z3922⟩,⟨(R u71 Z717 71),(R (R (R Z1903 u69 69) u97 97) u117 117),Z3291,Z4011⟩,⟨(R u29 Z1022 29),(R u107 Z2214 107),Z3483,Z4137⟩⟩,⟨⟨(R u7 Z297 7),(R Z1373 u123 123),(R (R u115 Z2645 115) u123 123),Z3837⟩,⟨(R u107 Z519 107),(R u96 Z1622 96),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3943⟩,⟨(R u1 Z795 1),(R u70 Z1950 70),Z3322,Z4032⟩,⟨(R u70 Z1103 70),(R (R Z2325 u105 105) u125 125),Z3524,Z4166⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1204 96),Z2362,Z3620⟩,⟨(R u71 (R u70 Z345 70) 71),Z1421,Z2770,Z3880⟩,⟨(R (R Z630 u69 69) u93 93),Z1696,Z3178,Z3973⟩,⟨Z899,(R u48 Z2022 48),Z3382,Z4062⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1292 u28 28) u58 58),(R u107 Z2421 107),Z3706⟩,⟨Z433,Z1499,(R u115 Z2839 115),Z3904⟩,⟨(R u70 Z676 70),(R Z1821 u44 44),(R Z3233 u64 64),Z3993⟩,⟨(R (R Z976 u28 28) u52 52),(R (R Z2141 u44 44) u58 58),Z3437,(R Z4111 u100 100)⟩⟩,⟨⟨(R u70 Z275 70),Z1339,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3775⟩,⟨Z477,(R u96 Z1565 96),(R u57 Z2921 57),(R Z3930 u117 117)⟩,⟨(R u71 Z726 71),(R u6 Z1923 6),(R u96 Z3297 96),Z4015⟩,⟨(R u6 Z1063 6),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3500,(R (R Z4149 u56 56) u114 114)⟩⟩,⟨⟨(R u71 Z303 71),Z1404,Z2691,Z3858⟩,⟨Z538,(R u96 Z1628 96),(R (R Z3099 u122 122) u123 123),Z3947⟩,⟨Z845,(R u7 Z1965 7),Z3327,Z4039⟩,⟨(R u7 Z1120 7),(R u48 Z2330 48),Z3563,(R u7 Z1120 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1130 7),Z2335,Z3570⟩,⟨(R u71 Z312 71),Z1409,Z2716,Z3863⟩,⟨Z562,(R u96 Z1636 96),(R u57 Z3106 57),(R Z3956 u100 100)⟩,⟨Z858,Z1979,Z3337,Z4046⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z1225 57),(R Z2377 u112 112),Z3654⟩,⟨(R u1 Z379 1),(R u29 Z1450 29),(R (R Z2800 u114 114) u117 117),Z3885⟩,⟨(R u6 Z641 6),Z1707,Z3198,Z3978⟩,⟨(R Z923 u51 51),(R u57 Z2072 57),Z3390,(R Z4072 u117 117)⟩⟩,⟨⟨(R Z190 u100 100),Z1309,(R Z2432 u112 112),Z3713⟩,⟨Z450,(R u96 Z1522 96),Z2889,Z3909⟩,⟨(R u7 Z688 7),Z1858,Z3246,(R Z4002 u114 114)⟩,⟨Z1000,Z2161,Z3446,(R Z4119 u56 56)⟩⟩,⟨⟨(R u7 Z285 7),(R Z1346 u28 28),(R u115 (R u113 Z2623 113) 115),Z3806⟩,⟨(R u107 Z504 107),Z1578,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3935⟩,⟨Z739,(R u70 Z1938 70),(R u96 Z3308 96),Z4023⟩,⟨(R u6 Z1076 6),(R (R Z2275 u100 100) u112 112),Z3509,(R Z4159 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u71 Z1155 71),(R u48 Z2343 48),Z3577⟩,⟨(R u7 (R u6 Z316 6) 7),(R u96 Z1413 96),(R Z2726 u49 49),Z3873⟩,⟨Z580,(R u1 Z1644 1),(R u57 Z3116 57),Z3962⟩,⟨Z868,(R u71 Z1997 71),Z3353,Z4052⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1232 57),(R u48 Z2384 48),Z3675⟩,⟨(R u65 Z399 65),(R u29 Z1454 29),Z2806,Z3897⟩,⟨(R u6 Z653 6),(R (R (R Z1743 u97 97) u100 100) u114 114),(R (R Z3207 u122 122) u125 125),Z3982⟩,⟨(R u115 Z933 115),(R Z2086 u43 43),Z3424,Z4076⟩⟩,⟨⟨(R u6 Z258 6),(R (R Z1318 u89 89) u122 122),(R u48 Z2450 48),Z3737⟩,⟨Z463,(R Z1532 u93 93),Z2906,Z3917⟩,⟨(R u7 Z701 7),(R Z1874 u5 5),(R (R Z3260 u123 123) u125 125),(R Z4008 u56 56)⟩,⟨(R u29 Z1006 29),(R (R Z2168 u105 105) u122 122),Z3472,(R Z4133 u114 114)⟩⟩,⟨⟨(R u7 Z294 7),(R (R Z1370 u89 89) u123 123),(R u115 (R u113 Z2633 113) 115),Z3830⟩,⟨Z512,(R u96 Z1617 96),Z3052,Z3939⟩,⟨(R u96 Z771 96),(R u70 Z1946 70),Z3319,Z4029⟩,⟨(R u70 Z1099 70),Z2300,Z3515,(R Z4163 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1194 96),Z2354,Z3593⟩,⟨(R u71 (R u70 Z342 70) 71),(R u96 Z1418 96),Z2760,Z3877⟩,⟨(R Z602 u5 5),Z1693,(R u57 (R u29 Z3123 29) 57),(R Z3970 u117 117)⟩,⟨(R (R Z895 u81 81) u114 114),Z2005,Z3376,(R Z4059 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1277,(R u48 Z2392 48),Z3697⟩,⟨Z424,(R u29 Z1488 29),(R (R Z2831 u51 51) u56 56),Z3901⟩,⟨(R u70 Z668 70),(R (R Z1772 u43 43) u51 51),Z3230,Z3986⟩,⟨(R Z972 u28 28),Z2126,Z3433,(R (R Z4108 u100 100) u117 117)⟩⟩,⟨⟨(R u70 Z272 70),Z1322,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3760⟩,⟨Z472,(R u29 Z1550 29),Z2910,(R Z3925 u114 114)⟩,⟨(R u71 Z720 71),(R u6 Z1909 6),Z3292,Z4012⟩,⟨(R Z1027 u5 5),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3488,Z4138⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1374 u89 89) u123 123),(R u115 Z2678 115),Z3839⟩,⟨Z521,(R u96 Z1623 96),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3944⟩,⟨(R u1 Z798 1),(R u70 Z1951 70),Z3323,Z4033⟩,⟨Z1105,(R (R Z2327 u105 105) u125 125),Z3545,Z4167⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u96 Z1207 96),Z2363,Z3635⟩,⟨Z368,(R u29 Z1430 29),Z2771,Z3881⟩,⟨(R (R Z632 u69 69) u93 93),Z1698,(R (R Z3179 u58 58) u64 64),Z3974⟩,⟨Z900,(R Z2034 u56 56),Z3384,(R Z4065 u100 100)⟩⟩,⟨⟨Z161,(R (R Z1293 u28 28) u58 58),Z2422,Z3707⟩,⟨Z434,Z1500,Z2840,Z3905⟩,⟨(R u70 Z677 70),(R (R Z1823 u44 44) u52 52),(R Z3234 u64 64),Z3994⟩,⟨(R (R Z977 u28 28) u52 52),(R Z2142 u58 58),Z3439,(R Z4112 u100 100)⟩⟩,⟨⟨(R u70 Z277 70),Z1341,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3776⟩,⟨Z480,(R u96 Z1566 96),(R u57 Z2922 57),(R Z3931 u56 56)⟩,⟨(R u71 Z727 71),(R u6 Z1924 6),(R u96 Z3299 96),Z4016⟩,⟨(R u6 Z1065 6),(R u107 Z2252 107),Z3501,(R Z4150 u114 114)⟩⟩,⟨⟨(R u71 Z308 71),Z1405,(R (R Z2699 u100 100) u114 114),Z3859⟩,⟨(R (R Z550 u28 28) u44 44),(R u96 Z1629 96),(R (R Z3100 u122 122) u123 123),Z3948⟩,⟨Z847,(R u7 Z1967 7),Z3328,(R Z4041 u114 114)⟩,⟨(R u7 Z1122 7),(R u48 Z2331 48),Z3564,(R u7 Z1122 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u71 Z1144 71),(R u48 Z2340 48),Z3572⟩,⟨(R u71 Z313 71),Z1410,(R Z2721 u49 49),Z3864⟩,⟨Z574,(R u96 Z1637 96),(R u57 Z3110 57),Z3957⟩,⟨Z860,(R u71 Z1988 71),Z3339,Z4047⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z1226 57),(R Z2379 u112 112),Z3656⟩,⟨(R u1 Z383 1),(R u29 Z1451 29),(R (R Z2801 u114 114) u117 117),Z3886⟩,⟨(R u6 Z644 6),Z1710,Z3204,Z3979⟩,⟨(R Z924 u51 51),(R u57 Z2074 57),Z3415,(R Z4073 u56 56)⟩⟩,⟨⟨(R u6 Z255 6),Z1312,(R u48 Z2437 48),Z3715⟩,⟨Z451,(R u96 Z1523 96),Z2898,Z3910⟩,⟨(R u7 Z694 7),Z1860,Z3247,(R Z4005 u117 117)⟩,⟨Z1001,(R (R Z2164 u105 105) u122 122),Z3458,Z4120⟩⟩,⟨⟨(R u7 Z286 7),Z1348,(R u115 (R u113 Z2624 113) 115),Z3816⟩,⟨Z506,Z1579,(R u57 Z3000 57),Z3936⟩,⟨(R u48 Z746 48),(R u70 Z1940 70),(R Z3311 u112 112),(R Z4025 u114 114)⟩,⟨(R u6 Z1077 6),Z2276,Z3510,(R Z4160 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u71 Z1156 71),(R u48 Z2345 48),Z3579⟩,⟨(R u7 (R u6 Z317 6) 7),(R u96 Z1414 96),Z2753,Z3874⟩,⟨(R u29 Z590 29),(R u1 Z1649 1),(R u57 Z3117 57),(R Z3965 u114 114)⟩,⟨Z870,(R u71 Z1999 71),Z3372,Z4054⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 (R u29 Z1234 29) 57),(R u48 Z2385 48),Z3684⟩,⟨(R u65 Z405 65),Z1481,Z2820,Z3898⟩,⟨Z656,(R (R Z1744 u97 97) u114 114),(R (R Z3209 u122 122) u125 125),Z3983⟩,⟨(R u115 Z942 115),Z2117,Z3425,(R Z4102 u100 100)⟩⟩,⟨⟨(R u6 Z261 6),(R (R Z1319 u89 89) u122 122),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3742⟩,⟨Z466,Z1534,Z2907,Z3918⟩,⟨(R u7 Z704 7),(R Z1875 u5 5),(R Z3262 u123 123),Z4009⟩,⟨(R u29 Z1013 29),(R u107 Z2201 107),Z3477,(R Z4135 u117 117)⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1371 u89 89) u123 123),(R u115 (R u113 Z2636 113) 115),Z3833⟩,⟨(R u107 Z513 107),(R u96 Z1618 96),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3940⟩,⟨(R u96 Z777 96),(R u70 Z1947 70),Z3320,Z4030⟩,⟨(R u70 Z1100 70),(R (R Z2323 u105 105) u125 125),Z3517,(R Z4164 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1198 96),Z2360,Z3596⟩,⟨(R u71 (R u70 Z343 70) 71),(R u96 Z1419 96),Z2761,Z3878⟩,⟨Z619,Z1694,(R u57 (R u29 Z3124 29) 57),(R Z3971 u56 56)⟩,⟨(R (R Z896 u81 81) u114 114),Z2011,Z3378,Z4060⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1286,(R u107 Z2419 107),Z3701⟩,⟨Z425,(R u29 Z1490 29),(R u115 Z2837 115),Z3902⟩,⟨(R u70 Z673 70),(R u115 (R u107 Z1789 107) 115),Z3231,(R Z3991 u100 100)⟩,⟨(R (R Z973 u28 28) u52 52),(R (R Z2138 u44 44) u58 58),Z3434,(R (R Z4109 u56 56) u100 100)⟩⟩,⟨⟨(R u70 Z273 70),Z1334,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3762⟩,⟨Z473,Z1552,Z2911,(R Z3926 u114 114)⟩,⟨(R u71 Z721 71),(R u6 Z1915 6),(R u96 Z3294 96),Z4013⟩,⟨(R (R (R (R Z1056 u69 69) u81 81) u93 93) u117 117),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3489,Z4139⟩⟩,⟨⟨(R u71 Z301 71),(R u96 Z1402 96),(R u115 Z2680 115),Z3841⟩,⟨Z527,(R u96 Z1624 96),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3945⟩,⟨(R u1 Z804 1),Z1958,Z3324,(R Z4036 u100 100)⟩,⟨Z1110,(R (R Z2328 u105 105) u125 125),Z3546,Z1110⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1212,Z2365,Z3645⟩,⟨(R u1 Z370 1),(R u29 Z1431 29),(R Z2776 u56 56),Z3882⟩,⟨Z633,Z1701,(R (R Z3180 u58 58) u64 64),Z3975⟩,⟨Z903,Z2040,Z3385,Z4066⟩⟩,⟨⟨Z162,(R Z1294 u58 58),Z2424,Z3708⟩,⟨Z437,(R u96 Z1518 96),Z2841,Z3906⟩,⟨(R u70 Z679 70),(R (R Z1824 u44 44) u52 52),(R Z3235 u64 64),Z3997⟩,⟨Z984,(R (R Z2143 u44 44) u58 58),Z3441,Z4114⟩⟩,⟨⟨(R u70 Z278 70),Z1342,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3778⟩,⟨Z486,(R u96 Z1567 96),(R u57 Z2924 57),(R Z3932 u56 56)⟩,⟨(R u71 Z729 71),(R u6 Z1925 6),Z3301,Z4017⟩,⟨(R u6 Z1067 6),(R u107 Z2253 107),Z3503,(R Z4151 u114 114)⟩⟩,⟨⟨(R u71 Z309 71),(R u96 Z1406 96),Z2703,Z3860⟩,⟨(R (R Z551 u28 28) u44 44),(R u96 Z1630 96),(R (R Z3101 u122 122) u123 123),Z3949⟩,⟨Z849,(R u7 Z1968 7),Z3331,(R Z4043 u117 117)⟩,⟨(R u7 Z1126 7),(R u48 Z2332 48),Z3566,(R u7 Z1126 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u71 Z1146 71),(R u48 Z2341 48),Z3574⟩,⟨(R u71 (R Z314 u69 69) 71),Z1411,(R Z2722 u49 49),Z3866⟩,⟨Z577,(R u96 Z1638 96),(R u57 Z3111 57),Z3958⟩,⟨Z863,(R u71 Z1993 71),Z3341,Z4048⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 (R u29 Z1229 29) 57),(R Z2381 u112 112),Z3658⟩,⟨(R u1 Z386 1),(R u29 Z1452 29),(R (R Z2802 u114 114) u117 117),Z3895⟩,⟨(R u6 Z647 6),Z1715,(R (R Z3205 u122 122) u125 125),Z3980⟩,⟨Z929,(R u57 Z2081 57),Z3417,Z4074⟩⟩,⟨⟨(R u6 Z256 6),(R Z1316 u89 89),(R u48 Z2439 48),Z3733⟩,⟨Z457,Z1525,Z2901,(R Z3915 u100 100)⟩,⟨(R u7 Z695 7),Z1866,(R (R Z3258 u123 123) u125 125),(R Z4006 u117 117)⟩,⟨Z1002,(R (R Z2166 u105 105) u122 122),Z3469,Z4121⟩⟩,⟨⟨(R u7 Z287 7),Z1353,(R u115 Z2630 115),Z3823⟩,⟨(R u107 Z507 107),(R Z1586 u93 93),(R u57 Z3003 57),Z3937⟩,⟨(R u48 Z752 48),(R u70 Z1941 70),Z3317,(R Z4027 u117 117)⟩,⟨(R u70 Z1095 70),Z2297,Z3512,(R Z4161 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1163,Z2346,Z3589⟩,⟨(R u7 (R u6 Z318 6) 7),Z1416,Z2758,Z3875⟩,⟨(R u29 Z596 29),(R u1 Z1655 1),(R u57 (R u29 Z3118 29) 57),(R Z3966 u114 114)⟩,⟨Z882,(R u71 Z2002 71),Z3373,(R Z4056 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 (R u29 Z1235 29) 57),(R u48 Z2386 48),Z3689⟩,⟨(R (R Z417 u89 89) u105 105),(R u29 Z1486 29),Z2821,Z3899⟩,⟨(R u70 Z664 70),Z1746,(R Z3210 u122 122),Z3984⟩,⟨(R Z945 u81 81),Z2122,Z3427,(R Z4104 u100 100)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1320 u89 89) u122 122),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3756⟩,⟨Z468,(R u29 Z1547 29),Z2908,Z3921⟩,⟨(R u71 Z714 71),(R (R (R Z1901 u69 69) u97 97) u117 117),(R (R Z3263 u123 123) u125 125),Z4010⟩,⟨(R u29 Z1019 29),(R u107 Z2203 107),Z3479,(R Z4136 u56 56)⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1372 u89 89) u123 123),(R u115 Z2639 115),Z3835⟩,⟨(R u107 Z516 107),(R u96 Z1620 96),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3942⟩,⟨(R Z787 u112 112),(R u70 Z1949 70),Z3321,Z4031⟩,⟨(R u70 Z1102 70),(R Z2324 u105 105),Z3519,Z4165⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u96 Z1200 96),Z2361,Z3613⟩,⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1420 96),Z2762,Z3879⟩,⟨(R (R Z627 u69 69) u93 93),Z1695,Z3158,(R Z3972 u56 56)⟩,⟨Z898,(R u48 Z2016 48),Z3380,Z4061⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1291 u28 28) u58 58),(R u107 Z2420 107),Z3703⟩,⟨Z431,(R u29 Z1491 29),(R u115 Z2838 115),Z3903⟩,⟨(R u70 Z674 70),(R (R Z1820 u44 44) u52 52),(R Z3232 u64 64),(R Z3992 u100 100)⟩,⟨(R (R Z975 u28 28) u52 52),(R (R Z2140 u44 44) u58 58),Z3436,(R Z4110 u100 100)⟩⟩,⟨⟨(R u70 Z274 70),Z1336,Z2560,Z3763⟩,⟨Z474,Z1553,(R u57 Z2919 57),(R Z3929 u117 117)⟩,⟨(R u71 Z723 71),(R u6 Z1921 6),Z3295,Z4014⟩,⟨Z1057,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3491,(R (R Z4148 u114 114) u117 117)⟩⟩,⟨⟨(R u71 Z302 71),Z1403,(R u115 Z2682 115),Z3854⟩,⟨Z528,(R u96 Z1626 96),Z3095,Z3946⟩,⟨(R Z814 u49 49),(R u7 Z1962 7),Z3325,Z4037⟩,⟨(R u7 Z1116 7),Z2329,Z3550,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z1220 57),Z2372,Z3647⟩,⟨(R u1 Z373 1),(R u29 Z1436 29),Z2793,Z3883⟩,⟨(R u6 Z635 6),Z1704,(R (R Z3181 u58 58) u64 64),Z3976⟩,⟨(R Z921 u51 51),(R (R Z2059 u100 100) u112 112),Z3386,Z4068⟩⟩,⟨⟨Z163,(R (R Z1295 u28 28) u58 58),(R u107 Z2425 107),Z3710⟩,⟨Z440,(R u96 Z1519 96),(R u115 Z2849 115),Z3907⟩,⟨Z682,(R (R Z1825 u44 44) u52 52),(R Z3236 u64 64),Z3998⟩,⟨Z998,Z2156,Z3443,(R Z4116 u114 114)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1344 u28 28),(R (R Z2566 u49 49) u58 58),Z3780⟩,⟨(R Z496 u43 43),(R u96 Z1569 96),(R u57 Z2925 57),Z3933⟩,⟨(R u71 Z732 71),Z1926,(R u96 Z3303 96),(R Z4020 u100 100)⟩,⟨(R u6 Z1073 6),(R u107 Z2259 107),Z3505,(R Z4152 u114 114)⟩⟩,⟨⟨(R u71 Z310 71),(R u96 Z1407 96),Z2704,Z3861⟩,⟨(R (R Z552 u28 28) u44 44),(R u96 Z1634 96),(R (R Z3102 u122 122) u123 123),Z3950⟩,⟨Z854,(R u7 Z1977 7),Z3333,(R Z4044 u56 56)⟩,⟨(R u7 Z1127 7),(R u48 Z2333 48),Z3568,(R u7 Z1127 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
