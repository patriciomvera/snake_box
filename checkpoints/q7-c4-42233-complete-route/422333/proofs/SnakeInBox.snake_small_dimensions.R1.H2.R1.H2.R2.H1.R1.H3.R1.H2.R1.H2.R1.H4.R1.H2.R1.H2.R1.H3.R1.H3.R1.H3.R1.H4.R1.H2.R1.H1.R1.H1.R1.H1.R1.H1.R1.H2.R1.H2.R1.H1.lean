import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1876667 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10201735192) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102266662305938) (lf 53332287348821) (lf 1076488969238724782)) (node (node (lf 46730922074131) (lf 14362001462) (lf 46730922074131) (lf 46730922074131)) (lf 8523341883) (lf 123709890978005) (lf 3449251)) (node (node (lf 14832345237) (lf 128658296356966) (lf 14832345237) (lf 14832345237)) (lf 113812943986883) (lf 123710025179345) (lf 3490133)) (node (lf 58827026571307) (lf 5302214727) (lf 136904835899593) (lf 3441023))) (node (node (node (lf 1613957) (lf 16643981329) (lf 1613957) (lf 1613957)) (lf 3691323417) (lf 66526963769369) (lf 16712007896)) (node (node (lf 7822230220957683957892) (lf 128655343566906) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228358193) (lf 9298167940976811344028) (lf 3326223)) (node (lf 12819095703) (lf 99135754527527676485877768) (lf 6913024067) (lf 3490145)) (node (lf 3020251173) (lf 6510223439) (lf 129758144315562) (lf 12483338298))) (node (node (node (lf 1417373) (lf 138548666662936) (lf 1417373) (lf 1417373)) (lf 1414164371881811994) (lf 136903761928345) (lf 69826438225983)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 46734412161093) (lf 69825364418591) (lf 3424567)) (node (lf 2885984291) (lf 113813212455107) (lf 1062977070777794724) (lf 3285391)) (node (lf 1433647) (lf 5839151171) (lf 130307900350669) (lf 16912523388))) (node (node (node (lf 1187977) (lf 12080037940) (lf 1187977) (lf 1187977)) (lf 68723570860061) (lf 1810525) (lf 141304359002337)) (node (node (lf 1286173) (lf 125358956118106) (lf 1286173) (lf 1286173)) (lf 7822338331541218279556) (lf 140202699579599) (lf 3375433)) (node (lf 125906229436579) (lf 14027432139) (lf 57731273498665) (lf 3424633)) (node (lf 16040583343) (lf 990910679573102740) (lf 8523735143) (lf 14228185172)))) (node (node (node (node (lf 1335443) (lf 12080783412) (lf 1335443) (lf 1335443)) (lf 12685058197) (lf 53332287348809) (lf 1657385143260479568)) (node (node (lf 46732801155093) (lf 15435874358) (lf 46732801155093) (lf 46732801155093)) (lf 69823216705591) (lf 121510733455565) (lf 3383707)) (node (node (lf 2214846491) (lf 136355146301546) (lf 2214846491) (lf 2214846491)) (lf 127007486173379) (lf 141302345474209) (lf 3473751)) (node (lf 10994736874783114616866) (lf 14027448523) (lf 136355080093896) (lf 1105925))) (node (node (node (lf 319495) (lf 98966247473176) (lf 319495) (lf 319495)) (lf 434201) (lf 119311441764505) (lf 208915598770236)) (node (node (lf 47832447049751) (lf 116561655005256) (lf 47832447049751) (lf 47832447049751)) (lf 4765294659) (lf 53332690034767) (lf 3227925)) (node (lf 1318945) (lf 128107132035269) (lf 13134568226422340206660) (lf 3424613)) (node (lf 4094042157) (lf 6510223433) (lf 8389501035) (lf 14362001413))) (node (node (node (lf 9961593105864873607174) (lf 12482723880) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685107355) (lf 12765570287955625001034) (lf 1720444884026638398)) (node (node (lf 50031738724379) (lf 136353669906516) (lf 50031738724379) (lf 50031738724379)) (lf 97926090784102505085681668) (lf 140202833862875) (lf 3522875)) (node (lf 1351843) (lf 120410416439491) (lf 13208337187768711561254) (lf 3457393)) (node (lf 7449468971) (lf 12544200349672429731860) (lf 139104127590605) (lf 1187975))) (node (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (lf 139100906021045) (lf 53332555816989) (lf 141304291885280)) (node (node (lf 2214830101) (lf 139652607492186) (lf 2214830101) (lf 2214830101)) (lf 8412670172896167501956) (lf 9371954918371161194654) (lf 3162443)) (node (lf 1026919682161262724) (lf 14027432133) (lf 66527500755017) (lf 3187075)) (node (lf 3288719401) (lf 103366625961301253300994070) (lf 8523735087) (lf 15033491552)))) (node (node (node (node (lf 1089541) (lf 13422362641) (lf 1089541) (lf 1089541)) (lf 3691307031) (lf 48934106505241) (lf 811091)) (node (node (lf 117110136283283) (lf 17046683702) (lf 117110136283283) (lf 117110136283283)) (lf 140200551866543) (lf 139103053766813) (lf 3244301)) (node (node (lf 6375858207) (lf 139654620758136) (lf 6375858207) (lf 6375858207)) (lf 8486430125394151096454) (lf 9445746397716005126304) (lf 3440987)) (node (lf 129205167055019) (lf 14966972619) (lf 59930565173291) (lf 10200743941))) (node (node (node (lf 1368199) (lf 116558433779736) (lf 1368199) (lf 1368199)) (lf 8120606745) (lf 136903762043033) (lf 141304224653501)) (node (node (lf 963857191810515078) (lf 125357748158536) (lf 963857191810515078) (lf 963857191810515078)) (lf 13356277955) (lf 69825498701911) (lf 3277083)) (node (lf 6509830169) (lf 7969930299079227113608) (lf 130307766132933) (lf 3408231)) (node (lf 11611234469) (lf 1008921229322190992) (lf 68726792478797) (lf 15301640197))) (node (node (node (lf 1433759) (lf 14630469672) (lf 1433759) (lf 1433759)) (lf 12550758555) (lf 122610379350171) (lf 141304358887615)) (node (node (lf 10404368998033204142098) (lf 123159664394326) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 125907571876035) (lf 123710025162911) (lf 3178821)) (node (lf 1351717) (lf 1053955576194228418) (lf 130857454854342) (lf 3391859)) (node (lf 11879702695) (lf 121510599237829) (lf 1067481769849749676) (lf 1105960))) (node (node (node (lf 10109185061857406386195) (lf 126455917625396) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 139100905971869) (lf 53332555767885) (lf 3187075)) (node (node (lf 10805813403) (lf 136354475212896) (lf 10805813403) (lf 10805813403)) (lf 56630151028807) (lf 1843297) (lf 3342667)) (node (lf 56628540137507) (lf 15906480325) (lf 7047258153) (lf 3416479)) (node (lf 401449) (lf 122610110881991) (lf 131407411994831) (lf 15436144742)))) (node (node (node (node (lf 565253) (lf 15033573472) (lf 565253) (lf 565253)) (lf 3691421721) (lf 53332287332377) (lf 141303956185305)) (node (node (lf 117110136348821) (lf 119859250413626) (lf 117110136348821) (lf 117110136348821)) (lf 139650796044446) (lf 139103053717709) (lf 3162383)) (node (lf 14966595743) (lf 48933166964805) (lf 7181475939) (lf 3375457)) (node (lf 1053944578930204834) (lf 16040845519) (lf 131407546245323) (lf 12080021509))) (node (node (node (lf 79790579942186610048679940) (lf 125354526933016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8120508441) (lf 119311307448473) (lf 140754468831420)) (node (node (lf 972865490711134356) (lf 138551887888456) (lf 972865490711134356) (lf 972865490711134356)) (lf 1613893) (lf 69825364451415) (lf 3326245)) (node (lf 725166411895472272) (lf 1663051) (lf 129757943210180) (lf 3359083)) (node (lf 12684992677) (lf 6107603027) (lf 7315693613) (lf 15704342533))) (node (node (node (lf 139273) (lf 15704342568) (lf 139273) (lf 139273)) (lf 4094124077) (lf 122060556427418) (lf 140754603065534)) (node (node (lf 120407194820755) (lf 136353804124246) (lf 120407194820755) (lf 120407194820755)) (lf 117111747322053) (lf 140202699612375) (lf 3162439)) (node (lf 55528357437477) (lf 7315497035) (lf 1908841) (lf 3539315)) (node (lf 12819226795) (lf 120960776315076) (lf 7449960551) (lf 12482723847))) (node (node (node (lf 10403111059) (lf 139650057355316) (lf 10403111059) (lf 10403111059)) (lf 1135011022429847708) (lf 68725987057693) (lf 3260675)) (node (node (lf 10805813397) (lf 128658162139236) (lf 10805813397) (lf 10805813397)) (lf 56630687948871) (lf 12986944728738600517664) (lf 3375445)) (node (lf 126455045701766) (lf 5436465227) (lf 7047028777) (lf 3539325)) (node (lf 1482915) (lf 118761685827734) (lf 140203773452495) (lf 16912449543))))) (node (node (node (node (node (lf 1204359) (lf 327697) (lf 1204359) (lf 1204359)) (lf 1482805) (lf 48934106603593) (lf 1144045712696787118)) (node (node (lf 46731190509587) (lf 14630469686) (lf 46731190509587) (lf 46731190509587)) (lf 8523341879) (lf 123709890977997) (lf 3482023)) (node (node (lf 14832607389) (lf 136354877866086) (lf 14832607389) (lf 14832607389)) (lf 118210990497987) (lf 141302345490649) (lf 3359063)) (node (lf 58827831877675) (lf 7449731147) (lf 1117020816129425608) (lf 3473791))) (node (node (node (lf 1105927) (lf 16912449553) (lf 1105927) (lf 1105927)) (lf 8120623145) (lf 123709622509781) (lf 140754200363224)) (node (node (lf 1237015) (lf 136351925076026) (lf 1237015) (lf 1237015)) (lf 4228358177) (lf 9298167940976408625308) (lf 3522835)) (node (lf 14966579351) (lf 99135754527527676485861384) (lf 6913024035) (lf 3514795)) (node (lf 4094009387) (lf 53331750395977) (lf 130857655943338) (lf 13422362629))) (node (node (node (lf 1679517) (lf 139648178307096) (lf 1679517) (lf 1679517)) (lf 1414164371814563866) (lf 8265118743802991411352) (lf 210015244632158)) (node (node (lf 50029859676187) (lf 125358553464916) (lf 50029859676187) (lf 50029859676187)) (lf 55530505183301) (lf 105784551419033653416149022) (lf 3359035)) (node (lf 6644129827) (lf 120410282221763) (lf 1892455) (lf 3375473)) (node (lf 4228259887) (lf 5839151123) (lf 130307900350637) (lf 17046683653))) (node (node (node (lf 1319057) (lf 102266661453876) (lf 1319057) (lf 1319057)) (lf 8389107765) (lf 53332555817045) (lf 141304358969569)) (node (node (lf 2214830107) (lf 126458467762266) (lf 2214830107) (lf 2214830107)) (lf 8412634141899923931268) (lf 140202699579551) (lf 3408201)) (node (lf 125906229502117) (lf 13758980293) (lf 8121032807) (lf 3449251)) (node (lf 8781505959783715651750) (lf 1761367) (lf 7449927759) (lf 14362001415)))) (node (node (node (node (lf 1597587) (lf 442385) (lf 1597587) (lf 1597587)) (lf 12148056213) (lf 66526963769431) (lf 1657385143260479536)) (node (node (lf 46732801187861) (lf 15704342582) (lf 46732801187861) (lf 46732801187861)) (lf 69823216705583) (lf 139103053766869) (lf 3227913)) (node (node (lf 2080595991) (lf 138554169589866) (lf 2080595991) (lf 2080595991)) (lf 127008023044291) (lf 9445746397716005191888) (lf 3490135)) (node (lf 102816082665643) (lf 14966989007) (lf 136355080077512) (lf 1089543))) (node (node (node (lf 581639) (lf 10200989720) (lf 581639) (lf 581639)) (lf 991285) (lf 136904298930391) (lf 208915598639164)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (lf 5033730115) (lf 69825498701915) (lf 3277077)) (node (lf 53328528793625) (lf 128107668906181) (lf 13134568226422340206628) (lf 3457381)) (node (lf 4094009381) (lf 101553310987325458780586000) (lf 7315742765) (lf 14362386518))) (node (node (node (lf 1302663) (lf 13422362664) (lf 1302663) (lf 1302663)) (lf 12819325099) (lf 12765570287955625000986) (lf 1720444884026638398)) (node (node (lf 50031738740763) (lf 138552693194836) (lf 50031738740763) (lf 50031738740763)) (lf 97926681079912863791333380) (lf 123710025195679) (lf 3350935)) (node (lf 11476983971) (lf 129207314800843) (lf 13208364209916567142438) (lf 3482023)) (node (lf 4228243495) (lf 12544182333624451366932) (lf 139104127590573) (lf 10200743943))) (node (node (node (lf 1812111379) (lf 119858847760436) (lf 1812111379) (lf 1812111379)) (lf 139100906021037) (lf 68725718605909) (lf 141304291852512)) (node (node (lf 6241394717) (lf 125359358771296) (lf 6241394717) (lf 6241394717)) (lf 1630279) (lf 9371954918371161129118) (lf 3195211)) (node (lf 1368103) (lf 14832771277) (lf 57731273269289) (lf 3219847)) (node (lf 401455) (lf 12617996333166656897046) (lf 69826438324327) (lf 15301640199)))) (node (node (node (node (lf 73733) (lf 14227767313) (lf 73733) (lf 73733)) (lf 1396149973036613654) (lf 66526426882073) (lf 24831082578)) (node (node (lf 99516339658901) (lf 109963645616186) (lf 99516339658901) (lf 99516339658901)) (lf 140200551866527) (lf 123709890928845) (lf 3260685)) (node (node (lf 10805829787) (lf 139654889193596) (lf 10805829787) (lf 10805829787)) (lf 8486466157489772093574) (lf 9445746397715736690848) (lf 3342685)) (node (lf 129205167022243) (lf 16040714443) (lf 61030076801099) (lf 10201636888))) (node (node (node (lf 1630343) (lf 117657945423896) (lf 1630343) (lf 1630343)) (lf 335897) (lf 136904298930389) (lf 141304224522429)) (node (node (lf 1253401) (lf 126457259802696) (lf 1253401) (lf 1253401)) (lf 13624713411) (lf 53332690001951) (lf 3277089)) (node (lf 87046200935750735069642768) (lf 8560226109437932765320) (lf 130307766132901) (lf 3424615)) (node (lf 12684992683) (lf 1008921229322158224) (lf 68726792478765) (lf 15301910628))) (node (node (node (lf 1695903) (lf 15033172008) (lf 1695903) (lf 1695903)) (lf 855787295844155546) (lf 121510733373595) (lf 141304358756543)) (node (node (lf 120407194837147) (lf 125358687682646) (lf 120407194837147) (lf 120407194837147)) (lf 117111747289283) (lf 140202833862863) (lf 3195205)) (node (lf 55528088969251) (lf 1679437) (lf 130857454854310) (lf 3424627)) (node (lf 12819243183) (lf 121510599237781) (lf 1135037413930401964) (lf 12080701492))) (node (node (node (lf 10134659219) (lf 128654940913716) (lf 10134659219) (lf 10134659219)) (lf 851282596235411612) (lf 68725987057749) (lf 3195139)) (node (node (lf 10537361557) (lf 138553498501216) (lf 10537361557) (lf 10537361557)) (lf 56630687899719) (lf 53332690051153) (lf 3178833)) (node (lf 56628540203047) (lf 15906611405) (lf 57731139051561) (lf 3441021)) (node (lf 11879694480) (lf 122609976533143) (lf 131407411994799) (lf 15704342535)))) (node (node (node (node (lf 1122437) (lf 15301640209) (lf 1122437) (lf 1122437)) (lf 450601) (lf 48933972287513) (lf 140754200363224)) (node (node (lf 6641530511650192507012) (lf 123157785346106) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1144019321196232862) (lf 139103053717661) (lf 3211535)) (node (lf 10671579287) (lf 48933703852101) (lf 6778806339) (lf 3408225)) (node (lf 1053944579064422562) (lf 8781650092566125297862) (lf 130857723322570) (lf 12080685108))) (node (node (node (lf 684626317392527492) (lf 126454038577176) (lf 684626317392527492) (lf 684626317392527492)) (lf 1531963) (lf 136903762026649) (lf 140754468700348)) (node (node (lf 972861642219094152) (lf 139651399532616) (lf 972861642219094152) (lf 972861642219094152)) (lf 46734143692867) (lf 69825364451407) (lf 3162411)) (node (lf 1008894837821505680) (lf 58829979623499) (lf 129757943210148) (lf 3391851)) (node (lf 15906218149) (lf 5704933443) (lf 8389501005) (lf 15704563818))) (node (node (node (lf 270353) (lf 16643981352) (lf 270353) (lf 270353)) (lf 8389107771) (lf 999920078253801626) (lf 140754602934462)) (node (node (lf 120409073901723) (lf 138552827412566) (lf 120409073901723) (lf 120409073901723)) (lf 125907840344261) (lf 122610245099679) (lf 3211591)) (node (lf 55528894308389) (lf 5436448837) (lf 7047274597) (lf 3252619)) (node (lf 16040452267) (lf 120960776315028) (lf 8523735147) (lf 12483354682))) (node (node (node (lf 1237139) (lf 12482723894) (lf 1237139) (lf 1237139)) (lf 1135011022027194524) (lf 68725718556749) (lf 3326211)) (node (node (lf 12684894365) (lf 136354743648356) (lf 12684894365) (lf 12684894365)) (lf 98530627489893313900199942) (lf 12986944728738332016672) (lf 3391829)) (node (lf 26940786663461) (lf 5436465223) (lf 136904835916005) (lf 3359103)) (node (lf 1482899) (lf 999917878962077846) (lf 140203773452463) (lf 16912539772))))) (node (node (node (node (node (lf 1335431) (lf 1187880) (lf 1335431) (lf 1335431)) (lf 33538661720085) (lf 66526426882133) (lf 1144045712428351662)) (node (node (lf 46732801122323) (lf 15033172022) (lf 46732801122323) (lf 46732801122323)) (lf 8523341871) (lf 139103322218715) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 127007083520195) (lf 141302345490641) (lf 3408215)) (node (lf 58827831894059) (lf 6375989319) (lf 136355080093924) (lf 3506559))) (node (node (node (lf 73735) (lf 17046683665) (lf 73735) (lf 73735)) (lf 8120623129) (lf 119311441764553) (lf 2072701)) (node (node (lf 47832447000599) (lf 138550948364346) (lf 47832447000599) (lf 47832447000599)) (lf 4228259873) (lf 1826911) (lf 3178773)) (node (lf 14966841503) (lf 119310502125765) (lf 7181459491) (lf 3375461)) (node (lf 7315234859) (lf 5436448841) (lf 1941613) (lf 13422862408))) (node (node (node (lf 1679533) (lf 12080021544) (lf 1679533) (lf 1679533)) (lf 12819341499) (lf 1794139) (lf 210015244632126)) (node (node (lf 32437539397651) (lf 126458065109076) (lf 32437539397651) (lf 32437539397651)) (lf 55531042054213) (lf 123710025195735) (lf 3391803)) (node (lf 11208532131) (lf 129206375243971) (lf 13208364209916567371846) (lf 3408241)) (node (lf 7449485359) (lf 1744981) (lf 139104127639757) (lf 17046741118))) (node (node (node (lf 1450129) (lf 109963242962996) (lf 1450129) (lf 1450129)) (lf 8389107757) (lf 53332555817037) (lf 141304224751841)) (node (node (lf 1946378261) (lf 128657491050586) (lf 1946378261) (lf 1946378261)) (lf 8412670170696942895236) (lf 9371954918371161194702) (lf 3424585)) (node (lf 810742502000967812) (lf 14832738507) (lf 7047274569) (lf 3473785)) (node (lf 1450033) (lf 52232641470535) (lf 7449927727) (lf 14362402902)))) (node (node (node (node (lf 1597603) (lf 1187894) (lf 1597603) (lf 1597603)) (lf 103915996881045) (lf 53332287348761) (lf 1657385142991847472)) (node (node (lf 83417800140907063963435012) (lf 16643981366) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 69823216705567) (lf 121510733455517) (lf 3178765)) (node (node (lf 4228112411) (lf 139653681234026) (lf 4228112411) (lf 4228112411)) (lf 127008023109831) (lf 8302034753247350751392) (lf 3359067)) (node (lf 129204227498147) (lf 16040730831) (lf 1925227) (lf 1089553))) (node (node (node (lf 1122439) (lf 102264782405656) (lf 1122439) (lf 1122439)) (lf 3557105689) (lf 123709622509721) (lf 1711436585126035516)) (node (node (lf 118208171548823) (lf 119860189937736) (lf 118208171548823) (lf 118208171548823)) (lf 5033746499) (lf 53332690034719) (lf 3195163)) (node (lf 6509830175) (lf 128106595131529) (lf 13134550210374361710628) (lf 3506533)) (node (lf 7315234853) (lf 123709085573321) (lf 68726792478821) (lf 14630821978))) (node (node (node (lf 1433735) (lf 14227767336) (lf 1433735) (lf 1433735)) (lf 12819325083) (lf 12765561280206010400794) (lf 1720444884026638398)) (node (node (lf 50031738707987) (lf 139652204838996) (lf 50031738707987) (lf 50031738707987)) (lf 112713432342723) (lf 123710025162959) (lf 3522881)) (node (lf 1368227) (lf 129207314768067) (lf 131407277777095) (lf 3506545)) (node (lf 7449468967) (lf 12544200348022960848916) (lf 1135037413930598604) (lf 10201653272))) (node (node (node (lf 5570207763) (lf 123157382692916) (lf 5570207763) (lf 5570207763)) (lf 139100906021021) (lf 51133398294557) (lf 141304157634784)) (node (node (lf 6241361941) (lf 126458870415456) (lf 6241361941) (lf 6241361941)) (lf 47833655337027) (lf 9371954918370892693662) (lf 3244363)) (node (lf 56628003282983) (lf 15906513101) (lf 8121032805) (lf 3375485)) (node (lf 3288703017) (lf 12617969311018801217558) (lf 69826438291503) (lf 15301927012)))) (node (node (node (node (lf 172037) (lf 14362001425) (lf 172037) (lf 172037)) (lf 450613) (lf 53332287332425) (lf 2039929)) (node (node (lf 117108525703317) (lf 116560715481146) (lf 117108525703317) (lf 117108525703317)) (lf 105015844126878) (lf 139103322218709) (lf 3293453)) (node (lf 10805829783) (lf 1646665) (lf 9445746396616225063072) (lf 3318163)) (node (lf 837765199746654370) (lf 14966972615) (lf 13355938164705535475786) (lf 327685))) (node (node (node (lf 1122313) (lf 119856968712216) (lf 1122313) (lf 1122313)) (lf 991273) (lf 123709622493337) (lf 139104127525053)) (node (node (lf 720660063086346376) (lf 128656283091016) (lf 720660063086346376) (lf 720660063086346376)) (lf 13624729795) (lf 69825498701903) (lf 3178789)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 128108474179749) (lf 3457383)) (node (lf 15906218155) (lf 1008921229187940496) (lf 8389501029) (lf 15435874309))) (node (node (node (lf 1695919) (lf 15301640232) (lf 1695919) (lf 1695919)) (lf 1548349) (lf 122610245001371) (lf 140203773386943)) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (lf 125907840311491) (lf 140202833862815) (lf 3227973)) (node (lf 55528357404707) (lf 5436448843) (lf 127558852591782) (lf 3473779)) (node (lf 16040468655) (lf 119311307415701) (lf 1135037413527748780) (lf 442375))) (node (node (node (lf 10403094675) (lf 136351522422836) (lf 10403094675) (lf 10403094675)) (lf 1135011022429913260) (lf 53332555767837) (lf 3219847)) (node (node (lf 12684861595) (lf 139653010145376) (lf 12684861595) (lf 12684861595)) (lf 47834057990211) (lf 53332287299617) (lf 3211601)) (node (lf 127005338427555) (lf 8707854109071898132676) (lf 8121032777) (lf 3473789)) (node (lf 11879678096) (lf 122060287959238) (lf 140203773485263) (lf 15704580202)))) (node (node (node (node (lf 1220741) (lf 15435874321) (lf 1220741) (lf 1220741)) (lf 450585) (lf 66526963769417) (lf 17181909224)) (node (node (lf 7822122132367603810436) (lf 125356808634426) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139650795946142) (lf 9298167940976811344076) (lf 3244303)) (node (lf 12819095707) (lf 99135754527527676485877828) (lf 6778806307) (lf 3440993)) (node (lf 1417261) (lf 1712209) (lf 130857723322538) (lf 442373))) (node (node (node (lf 900799099506311300) (lf 128653061865496) (lf 900799099506311300) (lf 900799099506311300)) (lf 34638710399019) (lf 136904298930377) (lf 139104060407996)) (node (node (lf 972865490711134344) (lf 117661971955796) (lf 972865490711134344) (lf 972865490711134344)) (lf 55530236715075) (lf 69825364451359) (lf 3309867)) (node (lf 1008894837821472912) (lf 58829979607107) (lf 127558718357668) (lf 3441003)) (node (lf 15906349229) (lf 5704933395) (lf 8389500973) (lf 16644087928))) (node (node (node (lf 401425) (lf 16912449576) (lf 401425) (lf 401425)) (lf 68723570860085) (lf 120960977551514) (lf 140203706269886)) (node (node (lf 120409073868947) (lf 139652339056726) (lf 120409073868947) (lf 120409073868947)) (lf 125908377215173) (lf 140202699612367) (lf 3227975)) (node (lf 88253503491431971867082756) (lf 6241787981) (lf 66527500755045) (lf 3375481)) (node (lf 12819226791) (lf 118761551593620) (lf 7449960527) (lf 13422362631))) (node (node (node (lf 1269907) (lf 13422362678) (lf 1269907) (lf 1269907)) (lf 1564735) (lf 68725718556701) (lf 3350935)) (node (node (lf 14832378013) (lf 138553766936676) (lf 14832378013) (lf 14832378013)) (lf 98531217785703672605851654) (lf 12986944727638820388896) (lf 3424597)) (node (lf 26940786647049) (lf 6376005711) (lf 128108608659657) (lf 3383707)) (node (lf 1532067) (lf 122060220711062) (lf 1144045712696983758) (lf 17046683655))))) (node (node (node (node (node (lf 1597575) (lf 12080021521) (lf 1597575) (lf 1597575)) (lf 12685058213) (lf 48934106603545) (lf 7449944145)) (node (node (lf 46731190542357) (lf 15301640246) (lf 46731190542357) (lf 46731190542357)) (lf 8523341855) (lf 123709890977949) (lf 3547567)) (node (node (lf 1302559) (lf 139653412798566) (lf 1302559) (lf 1302559)) (lf 127008023060679) (lf 141302345490593) (lf 3424599)) (node (lf 58827831861283) (lf 7449862223) (lf 128108541542600) (lf 3539327))) (node (node (node (lf 188423) (lf 10200875032) (lf 188423) (lf 188423)) (lf 434217) (lf 136903762043093) (lf 208915598770268)) (node (node (lf 47832446984211) (lf 139650460008506) (lf 47832446984211) (lf 47832446984211)) (lf 1441185969645944864) (lf 53332690034775) (lf 3195157)) (node (lf 8191210140627843104918) (lf 128106595147973) (lf 1876069) (lf 3391845)) (node (lf 3288703013) (lf 6510223437) (lf 7315742821) (lf 14228168788))) (node (node (node (lf 918828892453732484) (lf 442408) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685107371) (lf 52233044189259) (lf 210015244501054)) (node (node (lf 50029725442067) (lf 128657088397396) (lf 50029725442067) (lf 50029725442067)) (lf 55531042086981) (lf 123710025195727) (lf 3440955)) (node (lf 11476967587) (lf 129207314784459) (lf 13208364209916567371814) (lf 3441009)) (node (lf 3154468903) (lf 12544200349672429731908) (lf 139104127639725) (lf 1105937))) (node (node (node (lf 1712273) (lf 116560312827956) (lf 1712273) (lf 1712273)) (lf 8389107741) (lf 68725987057755) (lf 141304291885304)) (node (node (lf 4093878299) (lf 138553095848026) (lf 4093878299) (lf 4093878299)) (lf 8412670172895966150788) (lf 8265145767599913156766) (lf 3457353)) (node (lf 1026915284114751620) (lf 15906480331) (lf 7047274537) (lf 3506553)) (node (lf 3288719405) (lf 12617996333166656897094) (lf 8523735119) (lf 14630838362)))) (node (node (node (node (lf 873787397950718084) (lf 12482723857) (lf 873787397950718084) (lf 873787397950718084)) (lf 103366241058964) (lf 66526426882121) (lf 1657384043480219696)) (node (node (lf 117108525670547) (lf 16912449590) (lf 117108525670547) (lf 117108525670547)) (lf 69823216672799) (lf 139103053766861) (lf 3195149)) (node (node (lf 6375596059) (lf 138555109113976) (lf 6375596059) (lf 6375596059)) (lf 7896134315035445444742) (lf 9445746397716005191840) (lf 3391835)) (node (lf 129205167038635) (lf 13893198023) (lf 61030211084363) (lf 1187973))) (node (node (node (lf 1237127) (lf 109961363914776) (lf 1237127) (lf 1237127)) (lf 8120606761) (lf 136903762043081) (lf 141304224653533)) (node (node (lf 711652314142883974) (lf 123158724870216) (lf 711652314142883974) (lf 711652314142883974)) (lf 6644359235) (lf 53332690001999) (lf 3244315)) (node (lf 6509830173) (lf 8560262142083443769540) (lf 13134568226422339960868) (lf 3359079)) (node (lf 7315365933) (lf 941365585509941392) (lf 59930565189709) (lf 15033475168))) (node (node (node (lf 1695879) (lf 14362001448) (lf 1695879) (lf 1695879)) (lf 105015911211163) (lf 122610379350219) (lf 141304358887647)) (node (node (lf 10404224882845128286226) (lf 119861129461846) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 117111478853827) (lf 140202833862871) (lf 3547567)) (node (lf 1400995) (lf 981897982156300482) (lf 128108608413863) (lf 3359091)) (node (lf 7449600047) (lf 12544200349672429617172) (lf 1135037413930598572) (lf 327687))) (node (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (lf 139100905971885) (lf 68725718605853) (lf 3162371)) (node (node (lf 6241624093) (lf 128657893703776) (lf 6241624093) (lf 6241624093)) (lf 47834058006599) (lf 9371950412022486253726) (lf 3260747)) (node (lf 56628540153895) (lf 14832738501) (lf 7047258185) (lf 3391869)) (node (lf 401453) (lf 12617996333166656798742) (lf 140203773485287) (lf 15435874311)))) (node (node (node (node (lf 303109) (lf 15033171985) (lf 303109) (lf 303109)) (lf 3691421737) (lf 66526963769429) (lf 206716307046488)) (node (node (lf 117110136316053) (lf 117660227125306) (lf 117110136316053) (lf 117110136316053)) (lf 139650796044462) (lf 123709890928797) (lf 3326221)) (node (lf 12819112095) (lf 44535120453701) (lf 6913040483) (lf 3342687)) (node (lf 1053937981860438178) (lf 16040714439) (lf 13355938164705535475754) (lf 1089576))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 991257) (lf 136903762026697) (lf 140754468831452)) (node (node (lf 7969714099905612644488) (lf 136352864600136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 111063963566275) (lf 69825498701855) (lf 3309861)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 130307497435301) (lf 3506535)) (node (lf 15906250925) (lf 5839167571) (lf 7315693645) (lf 15436128358))) (node (node (node (lf 927837191354318982) (lf 15435874344) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094124085) (lf 122060556427466) (lf 140754603065566)) (node (node (lf 120409073885339) (lf 128657222615126) (lf 120409073885339) (lf 120409073885339)) (lf 125908377182403) (lf 122610245099727) (lf 3342661)) (node (lf 55528894275619) (lf 5167996997) (lf 130857387475110) (lf 3506547)) (node (lf 11745452199) (lf 121510330671253) (lf 1957999) (lf 1105974))) (node (node (node (lf 1220755) (lf 138550545711156) (lf 1220755) (lf 1220755)) (lf 1135011022429913244) (lf 68725987057741) (lf 3227907)) (node (node (lf 14832345243) (lf 126459138850916) (lf 14832345243) (lf 14832345243)) (lf 56630687883331) (lf 12986944728738600517712) (lf 3342673)) (node (lf 95668720124038) (lf 1695823) (lf 8121032745) (lf 3506557)) (node (lf 1532085) (lf 122060287959190) (lf 140203773485231) (lf 16644104312)))) (node (node (node (node (lf 1351813) (lf 15704342545) (lf 1351813) (lf 1351813)) (lf 991287) (lf 53332287234073) (lf 17181909208)) (node (node (lf 7822230218758660702340) (lf 126456320278586) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1144019321196232862) (lf 8265136760400524181660) (lf 3260687)) (node (lf 14966579355) (lf 99135754527523827993837576) (lf 7181492323) (lf 3473761)) (node (lf 3288703019) (lf 53331750412361) (lf 1071986469458493610) (lf 1089590))) (node (node (node (lf 9887797121271134814212) (lf 136349643374616) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1414164371881812010) (lf 136904298930329) (lf 2089087)) (node (node (lf 972865490711117960) (lf 119860995244116) (lf 972865490711117960) (lf 972865490711117960)) (lf 55531042021443) (lf 69825364418639) (lf 3408183)) (node (lf 2617548835) (lf 12175328513094859710530) (lf 129757741613220) (lf 3457387)) (node (lf 8707709976289488486564) (lf 6107619411) (lf 139104127639781) (lf 16912449541))) (node (node (node (lf 663569) (lf 17046683688) (lf 663569) (lf 663569)) (lf 68723570860077) (lf 122060489179290) (lf 141304359002361)) (node (node (lf 837756402579759250) (lf 123159932829786) (lf 837756402579759250) (lf 837756402579759250)) (lf 125908377247941) (lf 140202699612319) (lf 3342663)) (node (lf 125905692565667) (lf 6241755205) (lf 57731273498697) (lf 3408249)) (node (lf 16040452263) (lf 120960574849172) (lf 7449960495) (lf 13422878792))) (node (node (node (lf 1220629) (lf 14227767350) (lf 1220629) (lf 1220629)) (lf 4228341815) (lf 105181121531399715726917660) (lf 3416479)) (node (node (lf 12684861589) (lf 139653278580836) (lf 12684861589) (lf 12684861589)) (lf 98531217821735768159698950) (lf 141302345490653) (lf 3473749)) (node (lf 1400875) (lf 7449747535) (lf 136904835915977) (lf 3408255)) (node (lf 1532051) (lf 1777753) (lf 1144045712696983726) (lf 17046757502))))))
set_option maxRecDepth 524288 in
private def p1876667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b5e4c2861695ab0e741984a538c121cbe529872e95a70efc45f4ad18c1618a42e7c76f0e8917362e680450b9d1b663b486d8959f145c2f08546959b15c45134acb85120902564c04300821742563c48b0c760a6622c8457037a03d44b08046852f0a640288296958b295449a4ac3814a10441f64ac1893612640234abf808601141394abd875217642b285a90c112aee2008a229573096c450496d92da008429e4a038a2e280a500c3b9082a280255bc21b10911d463a88612956b221c559c21b10a92ac6418823310992abe41c823310a92ab6119821b105526a601889a8944b10541dc8a24955708544434aa9884e0f6a553c7f700ad2a9609083fc9547145c28c8900954303d422e4a2d8c2628b451446998ed21a6254fc2b306a1273e2a289cf0a512a763098a2d07cd2a6e00e802107bd1cae1e3872b0a592a662ad82c5063a26341e34a978cbe195a54ac5ad0c4d2a4e0f8860e9523156c2944a8f8c5e1872546c5b5058a2a2e31389bb078d1bf63b186fc951317bc32b47298ec61ca2372c7630dc92a1e03e80de950b002c18580af07f92a0e28b85b50ce12a061f3854514ff1cd43844a31881228c253eca2f0c8529ee2bd855294f3098c3154a778e961d2253ac2f314e70ea418e4a718c2e278c1e34a6f85021912534c5a714d129b62f082f314d727443214a698a3214aa34ec69d0091299e4d584f894cb1c7427e47218e461c82531c5a90c4d298600580dd0d99297e1a6894104a2117a52ec1311452296427c4a5b84ba18aa52cc7030e31295e4bd876c94ab18243bdc77b14a71df43a14a518c0a166a527c097017d29364ed862a9497276c3214a498ede1c6a523c5d90a3e1512342c6850e412916218861e9487105c30b417b82f6182a520c5a50a5128fe4bd86f8947b0c1c2bf842f066d28ee2178620926f105c49b4a39883228de09884f8946b05bc2a34a33882a28c61d484f68cff05bc30985470cfe1d42360c7630d8128be3c087338ec61cca3a6c7850e020f1a342ca130d0a1d32516c7050ee21d42515c65f0c3d28a605283ea944f07c43054a25858a0f1a511c3b7078d28862ed8642943f0bac1994a1d876e0f2250dc9e90a552866242863a938f04c44e346cd86a2117a343c6870d99285e2f58544942b12c43214805900a086c4064925924a1ca2509c3a90c1d28462ae8616941f0bcc2a44a0d8bd6151a505c5ad0c5116be28c85af058e14a2504c5190b4e15b429446738ed619ca347c68f0091281e4e2831c8d1b1a3401f408981120f22338c2c50a5119be338866e940b0bcc1f34a03858a2806294872b078d27fe0c181870896112406480cd067a0cec49f49fd85021922374c7690dd109de159836305cd09d613b804104e927ee03d80ae93f325841a749f786de0b824fac36f05cd27ce4f8884b0ae222c24f8c5790ade21524f7c8dd084e23324f6c8b30ae6215a4a3c491128d27ae21483f893d3256c30b46e78e961b9a4f3c5a50a71279628380bc93c7262c3af49e18372011a4efc2830c89277631389db930e1db24ecc9d90f3927362ac85810afe27324ecc21b0f29275e25889d58506191a4e9c4b1136a27464be83e68e0f1d8c38347038efa1c0a4e7c97b0e4927363da86c30f61272e28f856313830bcc2a249a786fa269a38bc019002a2702350c7170cfb012433e86a09393097412049c7875213ea4e2c72f0efa1b8237dc6fb0ee21c6a4e1c2b10621270623983ce937f261c39249bd896a192a361c019002e1b0a4ddc9250df926e62f089b78a2e15124dac4b10c8d26ce27089b18bf2195a4d7c3070aa126b632189ab930e1c624d4c1dd00ad269e1bf8642934b13141fb49a38dc61c9e3b887268ec325ec38c46818d021d82356c76b0d5926861a6845c933f006400a83b70795267612d862a9337135c1a5845e9333172c02349978ebe1dbe3b8876e932b109c3104993884e187a33fc67f0e61264626d83fc931f0d3422f47018d0a1c02395c72b0e961bfa4c6c6e313171dc437d49898eba261e3be877a930b25ec3ae498389b20ff2361c5170a591a2634486c2930316fc31c497f886e186a4bec7070ec61e0236ec75b0db9109621283f892f71df4397497986de011a4bbc2c50a5925d628b852a92e7198c4b8c43f0c3d25861b2896092df109c1fb496d8a7a14ec1b882e092cb0e5c4b2496b8bf60e5c02b49698a32169c2cb49678a3216b42ca47398efa1ce24b2c1e100ad258e2ec88ec92c30d9c31b495f849211624aec18b04a5256e39387710ebd256605480a712a9255e41b808910d91cd63a5873492ab05c40b98929925200024a9c29309c619724a8c0dd08b1253e4a688848d071a0c395494d8436214a4a5c86d042a22124a4c1650a7d251e2478046928b09b449e469b8cbe196a347c69b0ceb00fc33a868e928717642a3466f8cde00024a0c34d0b4124fe000803f0cde1da4346493d8b8e1714023493b869624e626e8456926f158c30b493585121912499c5b51263098c314492f860e0fd2496c2c5115d24ae1a482b692530124339876b0d35249e34d8048924b1a043b949238566166a490c09707b9247e10f8235108d247643e840f1101246e10f822b10c1246648c88fb0ab6240a48cc56d0ac623da48bc8d3081623aa48ac915122e22f420588c0922f105c20288d0922b232446c840111e1) (q (ReplayFast.packedGroup 6 0xe8a5a3c3a9083e13da044c41901112d1620f80370d3a0c8419186dd05520bfa5a1c3a90bb618225a0c4270c352cfe40e87ef0d1d2cf61ce84f688cb11941d1c3a309ed2cee29e8539037605924fcc5bf13f22b0431b4b3982de1f8259bc3a9116927e62e58639037206cc29f859d0b420b5c1c989f8966b0ea459142af88020edc3c087850dfa1c1c157869e93ff1bec1e347118e4213da363c6c70e2227fc11f49ad8bc226b45194b3390b2085c4454b3182ee00340a2896c965f2cbc4608403115d2cbe200840911512cb61db8a6c9657217c11388789653211410d8860964f147c592c2f315012c8e2bd858111652c8628f85eb0e1e1dfc3214b1f8af6187258ec397061d2c6e2bd8550963307c45094b1785ae0ada58ac855044e21ba117c877121e08bc42e4b13851a0a2c3474b1190ee089c42e4b0f844e217a586c43b0c3d2c2e13f8890961315fc30d405b80be016c27d4b0790a21b6610d8882855f1c841f382af09ed000616580010dad0abe157837b07920f1c042831706b61b62582c84d044e219a581c84f044e21a2567c6cf0e7227fc2cb46d985961b4436c866f0a460bf2542c7c515071c3c3bf4a0d80560e0417e80010dbd280e2bf861c93f7230445f84a7117927de48d885b044e21d24dcc9270dd60cfa4b1c9631372237c25c88d0937312ac25888ce92c723d446e84a711d10e2e1c58395066d1ffe1d383a10d1d1fee450827f04811fde3ad8239843e1daa112c225108e08e44154225844a088c41347f5911616b444347f182ea155a3f6c0550722168c0da81948fd3012c02784e68fcf00cc01783f880cf0e2c03347e59526209a3f0c51f14191f7e477846711c91f263e487db8502191a3e6c7cd121a16b447f47d78f8a288444547d38bb216523e8c11f01bd1f3648687c711fd1f264ea887a8f8f146429447c58512191a272c4e5073213ac02881230c0a15341fc47c187321814274c05109d91396274805309c91eae027804b09d9104e20987aa8f7b048c05847bb92c623ba030c20f03f2007a01dc06100751ede55687b3908e087441344218b5216d447c44138842234420988368f5f0f7408083d88843102c21088328f5b1d8c205800e8f5723c446c840d107d1e9e02180de8f4b00cc01885568f43166c0da85d48f13051c3c4479b886e1e4e2bf86208f1f0d3415b478d886e1e2e2c08620836b166c0da85a28f1306c40b2477d8ab626e2007c7ab001d1dc63d387c88ed71e7c3e347698f821e223b1c7af0ef91d6e3de87708eb31f143b547578f761da23aac7a50ec51d4e3cd875a8ea31e4c3ac474f8f6e1d5a3a0c7b30ea91c8e3cb87528d971e843a840578f5a1d3a01ec78f0e8100b63c687228037006c01640238f16008a008c0110d9500ee00d803c804b006c01d401380b200940094007800e015a002c00500ad000e0018056801f1f9400747c98fc2003a3e3c7d7001d1e263fd800e8efb1fa400747718fee003a3b5c7ff001d1da63fa800e8ec71f7c007475b8fa6003a3acc7cd001d1d5e3f8800e8eab1fb400747538fa2003a3a8c7db001d1d3e3f3800e8e831f2400747238f8e003a026c04d001d012e025800e806700cc00740318062003a016c02d001d008e011800e8d971e24007404f809e003a017c02f001d00fe365803e80031b2c00046b98d961ae2024c741009119ee3a0867a8cf31d0433c46ef8e821bba33bc75b0ced1aa63ad86a88d171d6c34546eb8ed61baa353c76b0d4d1aee3b486ba8d3f1d8c34f470f8ee21d42386c7710e1d1b163b886c48d2f1df434b46cf8efa1c32038c6cf00e11b2636786c88e171c8c38546138eb2184a351c7570c251a7e3a986128d2f1d3c30946938eaa184a038c6a300e1012634f8048807f1a5c01f46918d2200fa33dc693007d000633d80008cf319e400046778cee00024e7c517139d27d62af8a0292b3009c4ac4955805225524e5c5651505270e0038a8492d717644e549658ab62b3a1d5c03312d504ce02d813282bb005c0ae42fb80560bea17fc02b05fd0bf601582fc8597006416542c980320b2201cc05f0755004e0098038811b005404643b58b0228ea1d9c0331385008601089f6876300844fa43af805e27ea033c06707650c3e019830e862700cc189431180660c42172c02105c900f6016803c83eb019c1da41f380ce0ec204dc067075d007600e809a813f007404f409d803a0272050c01d0141019603281f2827301940fa406380c604e209ec063027900ee016803a85d300cc4b240af805e02ba0bbc03102ed02c601780b085c30084170413b80c604ea0bcc03102f10b9e01082e685c70084171416780420ba200fc01f02cd05a600f816882cb007c0b24ae7803a2b9a54fc363153d09de010827684f7040c251804504f52c061a5845695ff0d2c2d04afd8ef6191257dc3170c112be61a585f10b351d2e1a5839a8e7f1d2c39f473b8ee21cea57bc5c10b360d8c29c46998d32012238ac4b70c8d1a5601f87150d292bd625c83bf07cd2bce308852895e316a43144aef88ce22fa52ac3a914aa28523a4c7490e961c7a576c76f0e092bae4ed8a628ce719cc00046d58eb61b52369c76b0da52ba62d388c695cf01d407980a095cb1dec3054ae388ce189a570c97d145105c60b885230a8d2b7e2f5864295bb16a44634adb86060fd256cc4d90cb9) (ReplayFast.packedGroup 6 0x16fc0308093043a1d42624c3ff0fce1eb2623c4b109ed24fe131862c82a705640a9893e988b10f458449e393c60f2a60ac5f31829310e2f7865898830c441fe4c3f877e12e41f54c3d8972191a61dc3bf094e0faa56acad50ea930e62398a22986f0edc1f64c3588ae0e642cd4c338bea137432e4c3183e2098c5684c2f880e28a2616c46b0c5530ae1dc846b079130a60f883a90c191a2e05887bd0242196a0d0c1a1127d004e3458012984f078414e4c258bb6191208ac1150161308e28b874e873f12bc1cf4c2182ee155a60fc47b0c4d307605483ea983715c4150467f8bb2147c33f4715851a1c524dec5e713790d761ad835d1445055e0ab867694d712fc5354c198992196a60bc4a7146107360e681ad0d1d30560c8859c845708ac3ad4c1384561d4a608c125023e094a3cfc0a3025202d23cbc79f0f2d2d2e5a586b502b91e7e10d879e981f02fc05d80ad0275303628d851d0cdd302e2f08ad09813144430c850c980f1a8c3858ac2980b0bcc5234c03817e02ec08a813a98030edc5028a5914652ffe162815b0e552ff602a829497f715fc1874bf98d2e1db25fbc13b0226046422c4bf5872211725f9c11d05292fbe0fb86ca97b302d408cc11902752bee25887c894d317642a2442388460f6a4f0c5c30b82011a494c2f705f224a24bcc26f04e2011a410c6390c6e09bc1388978903318e431b853b0206278236fca9b091618ec31b826b04da0dc402346b781ae1172279c1f10aee18321f2c5710a32176c2948319959a0b0e3938744854314645ec8a68838727f40d5c77b159906a65ec852882f7206400280030ec5044628e869e81df16d428b855b0bc203bc32281110a8a1cc4399876f0e8e18a4150860a8223178407786430ab6145c2da802b03520e1408887470e8a1ca4399876f12ea14a436189650c4e0aa40bd86db05f60f9434f417b86be04fc369867305920ef434f41118bc203bc3218385035200ac32281c30222156c28b85b500ba182434c867d0de61b7c0bd85290d061dd4313835d09e600e20bdc38505520d6c17d84b1007103be2f0855b0a2e16d43c0877f0f061ca4399876f14ee25d429486c312ca05ec313862900ba06ac09f835f01de1a5435b893102b906a62f0855b0a2e16d40d486430f021e0c3948a7715f614a20d4c2f305d617842ad85170b6a12940d4805d102a1d1c39486810a52272c18c88130c2e20840e5c42707e906a62f0855b0b6a072c30581a90d861c9434189870eea19141508628839700ac2f0855b0a2e16d43a387450e861ca43b7898712ea14a436186270c5219140d582c301de070c33a8bee835300ac2f0855b0a2e16d4304860b074a0c5c29487250d06261c3ba86450c4e18a40e18bef01de06a433a41c38bc2156c2da81cb03862594397860a97e3046c0574bef870a044449349438a3e250a5f6c005000e00ba1d9c3f9072a0eca5f5c39707652fa61dc844a94d7179c1778a6a97cf1db4367844897cb1b243bc4be38e021a8a5f0c3b710992f7e19382b105c52f7624083da8d4315c453444c38d42130a5e5c7330e0e10445e54a6982b629a25edc64314421784480423d847a19125ecc6830d252f5e53b860880bb017c02e860c85170a2c2f48644933317244cc4bd58056009c1f64bd38a3e1c3a37bc039007e1bda5e8c519179f169c2944bcd88122f2e1798bc98a8a18441f34bc797862f1434684770b76189a5e2c47904c218aa0f6c1ed0c1d2f0e12f8bc18b7a18a20bdc9650b6a05ec4ba4bbf85662ef61b182e297772e8c1ef4189831208fa5d8c43717612ebe179831c8d171a2c34846b3975e0c722c8c48b07b504ce35981328287050c2c84bb988821e2a5dbc3a910952ed610d880a976714ec29f858105c12ec616e83dc87830f041f347ff80be1ffa5d7c7030dc12eb61db83e6935f15fc4d74bab88821e4a497c42f125d119627d846502561a3a5c7c437171d2e965d28456975314fc234c7890b41032623480c881d710241d48a3101d613ea064c0c908952e9e01b831e974b047c22e46b380921aca5d1c0f300ea00725d0c57d135d2e7e2df863c969b2d344934b9d82fe16725cdc25f0c52069411f48099012000c00380050ea52bbe2398aee80df042c03780d0973305bc2a54b97800a1c8a5cac0050eb52e4e3bb872109f10e8e23b83a29723249431443c380d20f0c1f5439f873e13ea2c8c59103112e3e16e83d8971b0b5c1ec4b8b8d6203425c4c7350d25269e25a89a6970f2dc45944b858bc221c25c1c5db10e52e0631d86390b96251a5bfc51d0a3619ca5bec4b116b52dee2ed88ee96f3052c0ca4b6588822d925bbc3b711b92dd634b87250a552dce0688240934f269c27b4b71844e2d625b7c71b14652db6162852e96d710bc5844b698bb623e25b3c51911ad2d962c0861a96c711045844b618452209a5afca770dfd2d760c6859c96b70edc1f54b59842a211a5abc007000600c25aac5c30a7d2d4e01b832296a316dc1d38608958f056c29742998c760a6431b4aa1927a18e254dc48b0c7618dc0de8a9b158e2a842df85c9008e03d407f845d07be0e4454f4aa1891618ec31b81bd15362b1c55080ff008e258422e80750fa12a860de848b15360f6c1ef843706e20b8c02382b315411e1e3648786969f08b44214b4d88ea11c433a4b4b87760ef43374b4988e2))) (q (q (ReplayFast.packedGroup 6 0x2e2647c227108d32364028003000e001424d49a9900a26a23d2c0050f49322e2398aba9913197c30e4c87896228825a6c5e516992d0e2bc8b42990b09743144c83828a05da640c57b0c41312e28b8c4a98ff09a431e4af393161c9c57983c698fb00340bb4c7b858a11cc6244c798a3a04fc2954a1b8ada14642d38a1a98ef28bc3254a4d949a191263ac4730c4d2bb625883b708e60f9c576862698e7145c2a34b7d88022df2638c5b90d192bf62ed8afd159931be25589d498db0ad41884c6b8c0a1672634c3b714e1099e133847d0c550f0623d82c1078d07ae0f583c098cf1e043bf86fd0ede0f1c4f3c6270572279a1c3c25b0c510df61be83870c112b5e1a684569583159428f8ac0825704ac27c495b8c2e256c296496b881e2b5c4b54c658b5a14aa624c5b518912a2e2d48a8a94cf04c45334c6388e6298a338c56f0ce1318606e845c98bb2af42398c5b8e8a1dbc5314c5587520b1430482c30a5131365178644989711cc1628c498a521a0c3ba862698471c9c3824c13829a05da5fac0bd017e01cc0584bef812e0f6a5f6c5c105aa166c1cb82b697af096c43d4bc98b4e16525dec92317792e3e43d88a7167222825c0c1930b412d5e0fe81ff0ed50986313862b0b7609843464b2792f61c0c5e44ad581ae0412560c411164919c62d386709543109c1ec4a6986e6040c0234a118e1a11245f486470706043403581cf124e2dfc3874a0784d618e24fcc2d904e218ea406c80d000a000c003876a93d7048c05749e18032005c297480197ea1162377c33f0dde1ac23a8c801000a001c001875093330e9c2388c46930b04bc23a84f892f303fc00e49498bb221ca24ac805092920861958020878307bc34742a985520f023cbc79710411b7e3cb86de928f1e5c4bc49458f2e2fb249ec797133120663cb89e08fd31e5c55047e78f2e206214cc79705311eae3cb8b808f4b1e5c5ab47618f2e27e2026c797009919263cb87aa80971e5c025402f8f2e00ba027c797009d00c63cb80308abb1e5c3f340338f2e00ca24dc7970f4912563cb8ac0884b1e5c4a343d58f2e2522023c797008d0b663cb893c84731e5c4a241ab8da20b2a02bc10301ee094a01ec79700ae1d040188033084a15543a782d9007a10dc3ad855d07fe19242d2801b092a28443af872709360ccc1b683d4807b1e5c0188033084a15543a782d907fe015c3a081ab0eaa00f431d82390eb6313c21d84330cbe003c3a887630eb20bcc1d4813109621df43b084fa807b1e5c0d5864900ae1fa41ef8755006200cc21285550e9e0b641ff8741005e00f407f8209127a00743ab89eb0876003c3ad896b130a2842212c2d900ae06ac32487f7086e10ec30c87e90c760f7c07f84248fd30dc4171466197ae1d9216cc79700ae1d040d586490b4a00cc00d803d07b60f6415c837105c61fa449e82d90eae18ec1ea83370ab2281c3ad8ad514121d6434186610eca312430b4a078f2e1f9c007804b005e006c32f866502761d643b18723017a313425881c317de00723f4c1ab07b60254286c75109df08cc39143d58f2e013c0f986650fed015e3cb81ab0c9200c4019804f007a16fc4cc85c90eae0d4411c875b189e2e3c007875501360f541ed83d909de025407c853108ae14343a8855500ae1d8c206874f077e129c2b285d9164d0f563cb81ab04721d6c5c78755189e003c32485bf0eae00f44cc803100660ffc219876307520f541ef82b90a6215543a785650a3e0bcc5038a6887ab0f5404c80ff0c76186459d44ef8f2e013c32485bf0b920d4401e89990356012c3f383db01e603fc22e863b0fd21984277463587521d8a2e8c4b90c85126e3cb803100660ae419585290aaa308a24ac5270356192431d82d91896304a16cc1bd0ba22b2416c83d907be10e4212c209003906ae3fb8797092a1d8c324862f007a18d4245802f006631543aa84250fd2015c00784a709362a843ab8ac10b961d042d2804d009e10dc584874f0c021c8c2ec8a970eb206ac5ed4c558f2e192401e8ac10b961d0424a87630916015c23085a50ade316c00783bf094e1e5c20483a9006200cc27b871d0e3e1c1c53b8a0518aa182262dcc4f0fed192632487f698a310e405b4649989e19240074c4f8f2e316a324c7970c92126c0258495093204ec02781f3091600bc019801b189e1d5462884370e4602dc62cc2330ea1313e3cb86490916015c24a8763094e0efc2308031006610241d48a310e3a1c7c3838a77140a1d3c2aa85570ab2175c30681f10e4519263cb802f006618dc31e8c5900ae1fdc32f86650eb231743b18c4d189e0ff42558649001e1e043c283bf0e0e1c846318755081231841f34c63886e0f6c1048b8698c31e5c018802f0066006c17983a90e9e13ec2aa81290262186405e875098bf0d8c1a74c598f2e18dc31e804b18b2318433285030eb6317c5ee4c618f2e012c31e8c590c6e317432f87f698bf08246094c5d8f2e012c027866b09da316e21387e698b311644af8c5781ea037a62ac74f0bae155a629c19b037d31263cb8c4898a3040424f83d707a60cc20d8c1b1032931363cb8c4c95ab1d5c2ed85a50a322b543ab85db0c8a313e141876a95ab1e5c2b6803300361e043c187290d0229dc29486170c120ae418d83ff15a931362eb85e10f4a1d3a625c7970ed6171c01e893d04e2) (ReplayFast.packedGroup 6 0x36e66dc8dbb824a047422d4db98012037c22e4db781e6037a6dac87110d221b443c8cfb1b61283e46e8907141e22ea6d9cdb30c2e240c45b890911b223c455ecc050e5e2af26d9c75f0eca1b1439a8db11392224c44b889f180a22826d8c87110d221cc60288649b5f07f46d6c05500a60a524f1c9e30c2d03e605d80bd01f202826c0c51f0a8d255e48a8d790c2e1d7c4c5870f1b5636044ab83ca9b57231c28f88c49b53243c42e8223111d36062398d809a3b34744294da7918e29f44624da5912e0edc44a4da38656368619383f49b07360c4614d9f90ba223c11088409b3b217c6cdc8910442210a6ccc8f911a623dc45882f3142d365e439815b10b1365647c85eb11ed36166c288d29b2723b425888d49b230bcc46b496b92d623726c7c8571b1b08cc41d4d8b909608cc417496b91762434483896b10852a8e55188f90a3e23da6c4c8f5119a100446e4d79921223246bc88f09b0f11cc53849bf937e14a26c2c4b111d5360e23988ea9b0329c454589089aff23644698a0911ad35f6328861e9af735ec6be8831081a23026bec401080e20da6bdc8d1117a10644194d7988e62a2a6bbcd290c7935d643e888b11122af44424d738ebe185c4468219107d35c60fb8ba29adf03bc3a0411b823601e40584d6d8b4e14640d44d6b920a11ac4714d69807602fa6a5c0051a95359e4008a9f08b9359624587ab0c6e16fc49e80f501fe200422e8a9f07bd358e51183c70772233a6b0c5ef0cb904be0fc81fb0065004e0978131002510a604b84289abf07740bb4d5d84ee0cca6adc5a918610c6635085a70631321612e8c851ab32f941204d5787ba1ebc00e4d55861600ca6a6cd491a99354e64d85549aa31b743484d4f8616155a6a6c125073207846a5c003000e1d626a4c399024a07840024d478be617c44a24d45869a34026a1c1f115a135060038003000a003a69fc04705be0f624cbc997133934f601d80bc818b132c0624d3b83f607e43ac4d3990aa088c4434d3788d6113269ac45908ae035c1a380469a67187430f84410b0d27fe23182c513fe333a53ec5eb14fa1f82698c0cd16fd052e2e0857b1636154c339814b0b452c762a98b1d0aa934be4278233106534b62ab85530afa0c3a695c5fb0cb134a61368d2784d6011a692c63b0c6e09b449e4a73843e2202534c2c514e520164028a688f2f20143cb46df900a1b7a4a3c805128d24f6402893c9033201440c47e7900a1f9a14cc80505311eae40287aa9537201454d4761900a1d82002c8050009000e4028002800f20140034425900a10921d5c80507550ba640282e8808f201402342d9900a0b6211cc8050471348e402848d0912011a214c42907b9348604b80fd07b5347e202861698cb14646324b95900a001c5ca4aa7900a137426f8aa69a3b22140b788ec86d7143c289836b013509e608182789a3706f40dd820e9a3311cc54a4025900a15fc0124d17900a0b642ce4b97900a001c5cb4d15843e2222689c5cf0c1134461c98d0f88be260c22b8d0d81ee32f2685c073015d34262aa85511a0f077c0bb46b38d660fb2682c8050926125c0234c77881228124b2c5e118ee2592681c2830c9534062d0859b03b6065267fc805000a000c00386ca99fb07640ca47e9900a123c24889470fd127e640289f90c6d33ee39a87830bc2285267cc4b114d915ae0b7856b0a9110461798411180a29fc1f74673871e0ad41a740c5900a0d1c023848701a61162038c6750ce6020c062807099ef17ec32e4cbd823632f267ac12519e133ce235862699e3047422c4cef80a6015414e4ced829605da675c51f0b2933a620187730dfa288a144c2890425339e1db84031519339604d850a9497292c3134ce38c4e276c4ea4af395e61c6a012c32f066611040124ce1885e06c266fca6f13b60e1a66ec42b07e9336e1c38cd993b61f6a66bc7db10c533561a6830e8abf0b14179855f139d27d61db840313e9334e1b2835099a3086c4224ccf8802129c27b4ccd876e332e5fc86269993212410b887a998f048414a4cc588be115c07b80de998720140124cc18082128a65fc5b5113932f603c80de993b201432d8c9d0cad32ee4308cb9843a20a265bc56f058a10545394cb590ce21c44e58864928b2014001894499672ccc4394cad8a2e32b2548c5171521312e6258870929325244384cb190de32be1148838995b156c2a24aef95de230423588de9957028405f438986c2117c22b80f706d6128a1b0c38906c207ca654c27708be115c07b836f094502e622080b8994f17d432b4ca584362172651c401076e156c17982c507521acc5024ca183c2180264fc805000a001c0018768993b04841744c9b83be1e9264cc2291055325e11488328f4b20143d24c9595de189a63dc871044e215a625c229107519fe2b3867e8bff157c62543e58b4e0f922fec80501e6011a250c5fd00aa17fa24ec49d0086128262ac56f18a92fb62da8ad0958315bc63d4153802e054a494c02b125125ae2ec8ac086830d045f645698ad225aa59fc7b5167d2f2628c8bc8873f10241cf4b49882a2d22506c2ad14191fb61cc87ec942f147c50b4c058aca3012338c5190ce131b62f58644834b17bc2ab4143834a050a5bcc1d716f106c61c78c6c828f051c0d84bf180f22fc2649c805000a000c003874e991f323c4304c9180fe)) (q (ReplayFast.packedGroup 6 0x4420e83f104fa09dc6dd8c6108ae00b407086551a9a0e6400385d7094a15641728771009e042c5ca86451c361e042628681148605ea085c57f0c0903862cf824f08b900b60f089230099004620e83f105721d6c4e4893b05ae33d416e82df01c21e9c3ad893b05ae0fc416e8cf5083a272415c82df01c21fb4001876900220a6a011c003081d004649d8cf5083a1d6c4e483f105720b5c16e82df01c21fb467f80030eaa00cc011802d002226a4252827d0ab2195426c84c9034a1674007817b192605fc0ca82f3081206741d4831d0dc61b8437386c50e062c9c38f824307de178c2f283a301d6042c34740e19392156422c895b018201d406f86cb07b6038402080f501e20ffc67e863d0b3a1da414d85d712b61d5401780310066008c016801108ae0d2c13e89830ca206940078c9301360bcc288817b07520c7437186e10dca1b144bd8b270e8e090c120854b095e12cc30481c703461a642dd868c927710743ad89c907e20ae42ac8b01024a1fb4003893b0b02361c64f87a78f4e18da6c3c125053e2ef60018b95000e1dc426c84c9001e381c6c3817a960310743ad89c907e22b5c49d858119e21fdc4adcb01000524ee7008dd705c11e9e329829a8eb737f467a829f07e210743d38cf51bfa24ec00380030e8226a401981a51926145c4a28983057236cc32a865309922ef4195895b0c3e1d6a4adc007000615643d6895b0e46056c62cc80917de31625decbbd0b3536ce22b8459177e01d46d94dfd87e210743d38cf503c2160c4918bbd068e013419583db00ea116414b809103a60764329863702d237f23d3c2771b76160c3d387ed08ad1e9e13b87a69baf0114680458383c2166a20ecdd70b05103e3ac804f094a1d6c32387810d02185c207841d1a8213140bd4c6d945e31b270dc75b0eb21dc400786471312347a70cc9511b5e115a70bc003072231826c3c3b71b0d385610f8b94974f22d442c890111ae2e9c41e4e139216223c4828b3910b93846315847315e2231a707c90d1226233445d890718ba23d2706c3fd07ea10c45f84e0b841e01d422e4e09913e2e3c4244e07922a131c00380031a8210143b84e058c063232701cdfb11992e0e5c188789c030d8c15982e09bff23b447788851bca214a2c1c583052d37f6048808f04ea06fc0234dfb9176100c46e4a81921a22ec46e890705e60edc28f85d915012e9e1798ba69bf316a44864bfd841e080255bcab710f5104646388bd10fe22a446284111061160e5fe85831bf2137454f83f108ba01f403a87d101ea080429a820e9bf3014c54f8dba84af095c1204df790e22194436887318ba219a41fc91b107e08a443a45838b06375e1268d669b5f2a7c159804e8b0736bc67a85831ace18dc03a859106562efc6eb84569beb2fbc1ed8d0b012235541fc4df3916223e442a8b4311d5268e4d18b52939f0bcc4e745838b060a5a6f8c3271bdf0ac418745839b5e0fc46b3811d00ea2ff425284dd0caa13644d48583000e000c06f804305c636ce19583da8b07047403a82b90ab237b415882cf0aae160c1ed843b1b6637bc458888711f223dc4698411107137be2108aa30a521c94341897b0eea37541c38ab9112e227c60288929bdb01f40264bfd9ace047422b8bfd153d37ae0b481be9bd30edc5404de7882a23426f2c16f128536be6d78277049a11726f1c5570b0d378648687cd11ba241c45d872512f630126efc21f10fd36be6d782771b760a7c13b89390f4f117400380030f4e0b9a6dbc8ff119a243445d891311ea14645604daf84ee115c6d782970ca618da03ac0751b6d36be13b845d08ae0a5c0288dcf065607740f086530992136430f8dae9bbb0edc33f4ddb8a5206a43418da50eea0e1a6d7c2b90ab224546d78aa31af2185c3af87270ede2f3c2108dd98a52230c63a88ea9af32454464890f11b20edc6bc4daf9b5e155a6ebc653052d2f3e47e8bcf1215375621086289ba724941c347cd8f9a244a6e7c2e502ce002c3d34dcd86520da40b34db99a3e231a6d7c32705620b921f8c1fd07e13216131886e92af23fc43c87cd124a24ca2b4c225121d0fc66d7895719ea00140ec81e1001a09f42ac8dcd05ba16746e78a9f03f2359c22b8db9018203d4252863d07e21fc42b4843b084e32146d9c8b91216241446d88410822223a642cb29189636cc6428dd184362162642c5d90b52321461888489b6721ec445884704b607c42ec85a915a115a600281d903c20ffc0fc859d0ab215a414b4411814a10421f8c3f1061d15a60f0800d04fa132426c830f0fe236cc48788b9121624142b488da9b9b27244ab80511b9a0cac6e7c0091ace36dc1ed4dcd80a2003400482e30086037c6b34dc78842371c47e495783fa255a6e5c291052600126e4c4a51546370c6e286470f021ca429484211b8f169c4854dc590aa23dc47c888718da28bc59c43e587ca24026e1c85f1226241c48688910f9a05bc392897b1285370643f8dbd843621324abcdaf1b7a0cb419582b90ab237042be858112ae2a7c4e48005024a272467880049a93191c32285e11b2508c64518231105927260f081d90b39255e6dc84571a92166c0fc845d018203d4078863d052e049413e84c909b224545fa8da91652255c6b98da50d8a27226e0c00d05ce09dc0218db89b7f2124119882c9b7b0034170804306c6) (ReplayFast.packedGroup 6 0x8c008836f14b60ca429a857b1766348c12287f68653296c008836f15fe008c5ef82e705c6120424683d71a460cb4194857f0fee0a44149883f0276000c4a28b9718a208cc3a84a5b80220dbc57f802314b614d45d98d230eb6091414e8aff00220dbc52d853517662c9c6914245852201941224a5b80220dbc57f802308c20ae42ac82e705c6122c691857f03ee296c6e3827d038e2c4252dc29100ca091447dc1f714b5074e0ec81d3037d1fb64648909116e236448784030fd90f9622f80f70945068e15985a11392248c127845f024a068a1d1c3a307ca230c4648a09118d0f961d18d7f07ca09745e8890887e323ec484851907e12f962948727179f1d143054bbd852213740034b67831e16825aec85b043622325a7c24d08bd2c9e29a80231603074c122475b824a1d6a57fc02303ee27da538cb6711a5296e0fe8168948721dc10cc88f0432210241fc4dd0bea1d2a410c4d907e91fde4e4818f0b3a16841a58604880b16a44454245849609140df42dd90f6218c10c882c84bb0edc2024231889e166c1cc8604831b0f44410402380460a5a08bca15112d008e1188023139214d4008836f08c206343d381171766122c691823704fa09d4032825d037d063622786550b35045e11880110f4e06342408116846f104c14a418d802208c43d3818d00461fdc16e83d707a2122c41f8231139200442308559007608dc66380ba907f004411887a70fee008c16e89c90b1217bc0fc812f18411fde1188011022f0084410832d0fee272414a8cc7022e02f441f47f783f207ec3fb418d8462272400887a714860f4469183f7024201ec0c6802e8f4f002c1a687a6948700844108da0947f217c5a7887893d3191c48bc9ab146508c611882968ca7121c023440f824a135c4d4800703c2155a118c023081e0b5c006800b0462004429a836f0992194c100879709460404081820e8cd722ac46888d718ba2352207c2970022103c1e8802305ba08c409284d90ca6195426e8df11352155c30f8588881f08c400880230a6a0dbc2ac8021176615f420782968b0707e40fd855c881f049423082b909b21324329840f0f2e245448d8582881f136426489151af2103c30b875f13161dbc48b866b119623cc55d88da922f13740fc81fb1b5201345de487596e221923f6c3b7151519ae52d841d94c621ca118c2310566107400845839192242446c8903076e288c28f8be28ad3242c45c88db180a2412118c011004608c429a8d23091612343ad829500aa07640e98a9f037e117c13a81fb01bd08c60118535002215640108821065a0c9c2be8230881f22546d28a70853f19ac3cb89f684630dbc5d9846105720fd414f8425090a124448a823100fe247c464890910b6240c44683cf147e3792118c75b122a09f409d829500aa07640e98a9f037e117c12a8947018232f459480b7046209043628d72853f0dbc5d9829e880b1014538429f87ea0a7c243875b052a1d6c02a840e853f0dbc15c84a31af203dc48d81f903f636bc22f41a38732001a011c1a30022008c2278583024a0a52011c023052d06360c68aff0009008e00881a30046245c16783d7065a0cac14f85590ad235f4691848b08c209f45ae87ed009607ec2ce825d82fe256c5948cc904ba296c5f2823e8fdb272414a456989161204230866d0cae078414a8cc7022e02dc11b841383f607e402542378ad2104c41682371145104e209825b0c561fb43b78d7310e9262628b8c48922f09dc1d8841d80161e9a205c99d1139008e1b78167177e0b8c246845f0016008a14fc01106de2f7c14f84d908150a7e0d18011083a04942278583053d1076008836f17be102e205832b07e9102e1b78167177e12341e8840a8347068c14b440b87f632f422f41a38022068c24583d10902118415c8559083a0494329865509b213746f889a9122e187c205495b994a223a49dcdc70c4e1dcc39485291569102e26c840a8f5b001c00280030eae1d043d685ad13d21f1a48bc557154510763ad841d0529102e6e383f101c21d7c30b89170a521a0c3ba862711e6102c46d40e19b8e03823f6c6170ebe1dbc315823710811e9e016845e8eb7014c08e8a9f08bd107600881a3091a0154028840f953e2a1c22f43f191f6312448741a380220dbc13b83b1001600b40d1845f052e003400586530c720fbe4a3820087cb230c63488fa87471cb434187010eca185c4648a2311b10b9642b83e511ed068e15c801106de09dc1d8816706560cb40d18296838f2a8c31387730eda1ca44c387cd0a52365432241a3801600b422f81250ca6136426484a30162040407e80b70c3e08946bc40e18e4e1dbc3138bce805b03dc011c11d01bd004613e855907e21074008802d1392038416b8cf505ba0b940d18e17009e1d54011857b0c0a071a172c2e50345038620e89c901c20e8c092829c8747038420e802d139214d400883f104fa156456b895108ae33c43b8804f005e00cc3ac83471c022ecc195857d172a0fec649800f0bc2347c4c4864481c3004420e80e105cb19540e3c24b0b3903860088293083a00b44e4853507e22b5c4a88457009e1dac1a38bb31c2900b60168cf505ca0a72016c02d19ea00440e382e51c2e10741f8865509ba203449180e1177e0cac391821718b10b964e4841c8537085443741c78022068e1268458805b)))) (q (q (ReplayFast.packedGroup 6 0x15fc7554ead857215646db81f71d5a3a6a709c55905a215ec70781f71d361e043bf87330ede384c6ff8df704c6384274ec4a505662e94003839909ae2c8c158800d05ae0b3c6eccc210b0d370e442847310fd35be48588b9119623f474e88f296470ac400682b90ab230845918e0f0b02370a591c2b90ab22f6c3c0877f0f0a1ca4399876f0e42384c5918dc715463762591c5590e6637fc15c82d1165e0c7459188c51ade28ca4abce5505662e942638007186a00446d4845d01ae0b4c4ab4d998e521ccc2948d9892af0acc5d284c7000e3064262845d01ae129415c85591d5212940fb8ead1d36255c4894ead9b8e1e043bf87290ede2b1c75688fc958f2b1c3e388729d5b23e46e2886e9d57370c1728a0b01de256a754c00d0ab20b442bd82d509422a040bc80471d3631440c587810f06078c3998a7703ca15a43058ea78b523992169c2b105ae0b3c16980471d4b062c2c3824911f606fc751c1d503a2155a563c7c7158e21626e7cdcf08b9101e2018407105d3a86239899c853b0a743214de985e6100c6f44e9f8b4e3a7628c85db18a9349e31e82d31a4d162e167858a9d37288470149d593aa221a74cc17903c53a5e1db8a049c0727544454c35974a30d46a680069503380c5404e958b4e222a749c901121a22d446b88ef18a233ec4e04d1d91de23d468e8a7c8c931574324410b8c0a042c2bd8bbe9d2309442d0424783fe091c635c04d18d53a3e141888a9d1b202410a880c845707fc1154e8b9442176c5724e89872a0e642ab4cf983fa3a1a5d3c8b519f223ba4c6cb2f174e263471749c594ea27142b44e7d9b56147c73e89049d0f0134027804b1c093a1614188889b8b098c5784a0b910e0a0c6e2462d9546371c5e785290d061c9c3ba87450c5a2174482890b0bb22b32316ca0b0c5a3a0e4a78473118d2f3e5518dc711ee23f442a88f91b0617640f880e1179d3a06141888c9cff036c265845a9cfb35bc5454e7b8436222a5c0cb81009e39e62cd8d4d0c0939de1d88dc489d301542744e75809a013c0258c929ce703bc44e4e718fae32cc3c087290f8e2c52737c7730eda1ca439989870fea24d47044e6d98a229bc3c08e5b063b1b943998dff063a285c3f087330dca2ebc72b816f05e6213a540ca81119939ae5b88cba9cd32bfc4894e679602359c54f805300e939966e8888a94a3353461a8a509cc719a430f4e6190be086c4484e5f920a217448588db119637744474e5d876e19aa72dc8570436222272cc21b110d395e45a8de5109539567268b869ca709fc4444e51909e393e10d88809c9b07ec0fc8abb8e46086c3b549899576230c465898911892aee4a58abb11fa241442e88db10ee145c0ad8de7876e379a55dce3f0ee61bf455d88d3131223526f3c4010e552cbe59788ab1bce22f26d0cda111b5392e239894e9adf35bc4824e4988ba2e945434c198cc6306266cccd91339391e4ce89db14dd39162f08a6e9c8739044cb8e369c83225412e88969c6f08d471b4e3f8c56096c53c886294eb241446d88f314ea22e271ece390ad138ee465825d11b538e631586270b522ae271bc84f1a3e213257fce13145e2bfa71aca2f1269088e42c8223111538a6486890710be22445bb816f0a3e38a4349432991da0ca444d4e3390b238c6119883c9c5f242c46b88ef1872231a14ec647053a17ac7124e2d872a0c42715c5a90c151f5e3eb8a211141295652a889a96172c2c4534e298e6a283a713c8a5113611cc44a4e258502227a711c8a7122637e41c34a15942a226a5bbcb77119933fe67f8642822f29bc08b889a986b0d2c61a4e218962225a70fc0f5150d1d4e5b887529b230d2c2638456863b240445a8b371b220c7270ec45908ba137454f4e1b9056385e10d88269c2b2354514883a9c0f235c514883c9bfb087c4064baf90fa221444083a9175d378e08d80b49baf21f45028888975f21f45d788889b93231445e88c118ee22a26d9c05b102d36a648f8b5c9b43234423988bc9b2b14bc6c3c60b1afb07c442a4d79991a1fc424d4d7380e600ba6b7c47311d935362cd81db0b41352e44e8935110d33fe2f0889f0f8a2222649c003193e324c0028d6f1a9533f6028860499e30364025464f9ac22be462184df0c9e06942ce81d71919068e0778886823f068c6b3811f07b533261c98a9e994b068c6b383db09be01d2634c947170d3166141887a964f28bc5374b0188ae047c22e422b84561d4a492c8d711de0a744da411f823e01d208ac0bf03f6045405d47cd91fe243448987cd124a2a5257fc8a5120a242c44785eb12691fd6443888b0fea1f1a205c1790332078a1d8c28111390ca62f58a6e853b0a0445042458006037a0e3c4810761068e22b8db300a62a7a011c40b0c562a5455c40118ab200441b7802315fe091415981a30eb6071c29a82d105ae15ec1948b2716020a725e8cbd118a317842ed890097a319143c18a770c192ef66d88a5708392c9e230827d084a011c06b848708be07dc70784a50c8e1e043bf87330ede384c52dca790839071e011824503461d6c15882b3038e0b3c194829d03c207746f141c7804609140d1875b05662bfc008836f0572059c2bf85590652296c230827d164e370c6e38aa3038e03843988e12964f09ac14e88fb03a5296e13e8425008e035c6e4845e86532ef45a7424595fe) (q (ReplayFast.packedGroup 6 0x118415c85591952117c24380df00a639e43e68aff18a239bc01140e19646047c1b7831d05ce373413b8bdf064e118400882b90ab232a422f848701b6011c5b384a10736001c0c584a11b8e2a8c3e680e118a20b9439887450a8e05ac0f181e50c150f962c2831d864e00442c483e50d36047c1f2831d1caa0c9c24882b308be0dbc00580df00a201940068053084a14d473c819b18d206fa1f2c5891caa0acc5918327023e0dbc00888d918320f9246cc11f064e0c7472a82b3001611842ac845f01ee037c0298e791cc22bfc46c8e38923b0a0444a48d998a21dcc3b68733130e29bc70448b785022c2a451c03b0169087e487821f119222dc45188d919d2267210fc997043e24724cbce41132e185a5cac84f11aa235c440816f1b012996721890e863b2c8c193811f06de004418e85890b02306432d8e010cbe0f924e2c8c1075222a212ec25d11ad0c7629a8b23064e047c1b78461057215642c48581176600ec70082b108be03dc06d804716ce07dc4e2848504d604ec3d586191c1a2fd45978d8f14ca39845978b95063a12c43c08e9a972b230442988ef1bba2212532cd8f11ba23444558833063a0ea40988a64938b03dc2518cdd08c2397c5b88bbc8b1316241688e54931b21340b7887e921329e4439425d921209744634989842a35d23dec1fd00991eb628b89c08e571eb45ca424796ce063c229834b03fa091c12943fb806600bc1fd462d88be07f40ff8dae845707f4115441d8af615fc0b343279b52047c228844f094a004415c85590c5a131426c84d709b61cac3de832b064e16042bf83f9128a39e420e8e611546314473b82e51d361e0439487330a5231cc2d3885902de222a20ec41d12ae109220ec4610ab210723dec72b0c5a135c26c84c51b52047c22784a506de11842ac81670af639e47308e9b0f021e1439987211ade37fc519884d118a21fc0b78da68e57047c24583d11b5218b426c84c51cc518b66d4811f06de1cac31684250cbe18e41358e55001600341f7472d909a231c461831910cd193e449889b112a300444f462d8e56137c26e80111b52306408f844f06de118415c85590c9e128c020810102061cb40b382e70afe001c6a6841d00c2262220ecbcf1b8e2a8c29486830eea07dc3168b1104c61072396c11f06de00446d4872b1832193c25181030202137c26e844f057214d42bd85811766002c00680071a9a2ff42ac8b2f138a00ec07e8101094a118402b81db0f7a196430c80b7131a104472e8a8a8c9f1cac26e8df1002236a460c811f094a0dbc23082b90ab20f4424683d71b9e2c8c2bf864f05c600ec6e3800b02321ef405b8aaf1b3e1cb43e38dd10fe91cb639686830e421dd43138dda9647373c72a82cf0b0d1cae6d4811f094a0dbc23082b90ab22c8c2128491090a122c72a84e9001600346cc816706560cb42bf82310e56066c08c8065170e251c0df820b02a202fc6c78d1d1cc2365e5518e771b82379c728472b954612942ac81f701421ef405d8d7b1b1e2cac5058dc11ca20edc5908d970e55366608f8b23090a13a42458da9094a0ae42ac857b0b0208c45978a8118a2366432187810e6639b47044d99823e2c8c2458da90af612942c08559090a109472a84e904622a04597803b0016124415c826b03ee1eac05087bd0c3202ec6c7831d0f022f6a591cda9023e12941b78d991bb213a46fa82e702ce15fc3e08231164537d66ec811f1b520f447314ddb91e622e451888da9bb336646d4811f089e12941b78461057215640e38481059a059c6a6857f0f9a2a8c5ed80e10efd36666d4811f089e12941b7857b0b0236643e084e90b36373c59182e09b9f0b5c72a4d999b5216042bd811f089e12941b78461002215642408487098e132c1708e79000e2a045ed87810efe1ccc3b78ea91c7935be4258ca5843621f24aec1db03ae155a4abc26b12b9243e71d890e84331c84518411f9caa002c1598139023e115a0ccc89b18ba22520bcc603184104e631e845d174a092462b411f9caa0acc61a8da9001a002c00882b90ab2086408f8c191c3a137426f84d90fa2001c020819912ae3294167857f02722a8c6e38bcf0a521c9c3a2817903c6175c6ed8caf959a2172652ce1d0fa2010c0b38ca50c3234ac2c3495789be38740058c570566003429a8e0b0401047e10c8e55056630d46d48011023d19ae6e38d6e823f047c33582b30572255c657857f0ab23aaa657c0511b9d312e5518d9892af19ac159800d001615ec250845d0fa201040cc81391d31047e335805100aa129400682b905ae0b3c08f84ed084e01442ac85871bea371c7388b2a823f0b5c219811e8cd7129416682d30cd62c8c380c4d709b6001a335c2b1001a0b5c1678dd905a70e6430142cd898e132c003421992ae3954159845d01ae2e942528c351b52004408c8e1309ba136400382d30cd6371c00582b90ab20864195832d059a15fc0238aa3179e18b40c5852904aa1cb439381f711f61c043a2811b014206fc05b8c4b03ca35ec30585d91c5d08666e385590b0e00ec695861917ea07dc65d821912621dcc3948ac7195d19ae15c85590a6a0b442bd82d5165e00ec02381f7049209444e281bf1bee075432c861917ea10444c6866b0b520edc4988e7d17f1384e4ab8e550566117406b84a5186a36a474e82d31c26129415c85591d5a) (ReplayFast.packedGroup 6 0x3b64c580ed144536ce00580ae81db03b41e549a5885626946d3c3f503623432674c84b116a22a443e83b717122ce2309c7330c251a4e34987350c2727046b740718a2e0edc349861303521cd416382bf0a8a151c0b882f902e6256403889268b93195c674865a88ff1724247863681db03b423f456b971215aa674cce91941343622b8d0d08bd1ae635c815c9b471ce43a14ccd88e633326acc25b070e09fc6ac4d99884a18bc0b1853e9b2f227c45085d91b2b289c424440b801a102c0a84d8791de04c441e4d818bb223526a2cac90c79350e029800b0692037c22f4089910a21fc4308089105534762a483470b353446437851710e1343e1cb8393056e013a300c05300a21802674c3971a21332620981490096059406c811f08b11a0656b811f069a2b5c340893a832b01541a58cc10b46053c0ca47d38a3e1f4a660c34b036931fe17c8c6985ee2562629c6270c56096c65f4c41800600142da87409483232c52088da986b0dcc22b4bfd83fe012a5f2c36508bd01d622c83df023a01d25e7c59d028e14fa5cec25b0ede1b141c3823f0b4a2e7202cc81d00b220425c5c005000e1d0257fcaff11612dce005835096473a0c4854aff91ee230c74b88d28d9b231445e87ad1151091612280070d992b6e1c3889c94830edc34b47698006001c3b4490f869a30d214fc041053d1da6520876887a322e41e8890e952b136432b4a6591b636844ce88969483267436549c38526372c00380030ee102ae055802e932f122c31d863704d2251c1b8836713232c041ef423985b2124411c863a92ab02545ee43299c420ca24a2c1f306611fa63f489f88e27346c691447f807e1c4c23f46799c8a22922c1cadb0b0514b6416899d10810eee07788ca840b03bc46d417b80fe28720a0c3b710fd022e003817a80db10942278b668093145c32287810efe1ca437e87330d8a14b41e783c718e601b41dd8049027e19e4102808b0d622dca02fc8ab096222ba02cc05f00b22054179832080930ef45a5813f028231cc32085ed048608fc02480e7171524ee0068d44921f26744494817833634d23b1c77108e61d8a409c003172d15264a3863c882f36cc4098417102d05b60b685ed18e500a601580290a9123662128d3481c3156415c8a4101c103c60788062843f1cec3b78a95043e259a3fdc09107bd1fd63fa8163084a2e7a3fac1b90b7e05844a383471a011fb6212863c8fc323bc59b8608844b0e1411247cd89961162395c73f0f051c8e23e847b0d191a6e1a682e715ae1a0622f80f71031199e12d8d428ca710e4490458b902a1f8c26145899b72235a1c2c093041d0df61be83850e8e1ccc50b43e587ca348c5dd458583f61d3a289c1fb0ed50a7e04c829e891b14c4070442d8c8e190c2f08e84851f147c2ec8a631496332c3b987750eda0eec1de873314ee261c3f0837d0c8a0a3c4aa43f19d0224421f2cd2308b10f4645c83a3915211cc457432b84361c8a123c1b90fee091c5cf432784d6109218ecc7f02c61092173c34d056e166c1cb8e7885cb2774322429f9a460f7a115c45908ae035c1a18046843f118419c84568337120c329418d800e251462041518692001a08fc0451981004608f836f01c206342bd857f05c600340058327083a122c691848d177e118400882b90ab2117c060822b01be014414f8d610cba066c2eb80651b8e0544485885d11fa07c410f41519b8e38e449d87730eea1db43948a770d121fd46ca8151037e09543fd85191b0d0a7e070818d023e0dbc20e83d10902122c731422b81c2063408f836f083a15ec2bf8bbf064e117c171800d0902122c6918bdf08c20ae42ac8e911d4a07dc47d824904a2371c610825d037e175c2fc81e50f9a071c313890b11fa087e28c8be4838f1dcc3ba872914ee2b1c6f9418d81c20c9c08f836f08c2004415c8559045635840c684850916071c0b38da3122a0e8a0e3c22b064e0044070865b031a047c319848b084a358432e8cc90bf233dc29a857d00420194006825d18a5063600880e1064e08ac6b0865d199217e42a6865b19ee047c230821f031a343c0e384810cd9071e2ac82b914ca0fc20c6c36f05721564530825d031a071c1fa845f01b61cac64f425d800e036c22f422b823e08ac242829e84570c9c08f836f043e08ac72a800b0566117c07b80df0226162c6e6816719520cac3338512845707dc12e82b30455097612e811f043e348c0fb8461057215645b3891b07e109de6c289d484bb087c08f836f17be0c9c23082b90ab209dc0b3832b07ea32a44878487008e2d9c1f8825d1b8e189c3b987290d0235fc3e38d1f1185087e6e780e10afa0c9c08f836f08c20ae42ac8e0105c2002c158845f01ee128c1728cbd01be264410f42e5808e117c5b380db05ca243c3f68e370ebe1dbc0fb8a5a85cb0fd421689c281c30c9c00880e107ca1a6c07083271646047c1b7831d02ce0b9c6d1827708be12142488425001a002c23082b90ab20b9406f805300a239e4032819b170e251c0df81510b0a2a8c296872512f61a5c6ff8d9716ed161673b88fe85cb0c9c591811f06de0c740b38da301c2121413b845f09221094196832b08c20ae45b380db154604ec08d80bd1af6370472883b717c6288a070cb23063a0c9c00883e501c2306465440e181c22c8c08f836f063a0b9c0058277064e))) (q (q (ReplayFast.packedGroup 6 0x2e1a194cb870b022cbc24685590d9a39841228e8510ae23b459a81f117a1091662886350a3e09143c08e9b14de0ca2366c5bf179d1ace6cc869b8f5611fc4a34693955a214a01ac6fd0dca1c1c39083cb006a0c8a2e4cbe3078d12262448b868a8f21e445d885f16ee2ffa01acb7d09f601fc01a879e8913122472d42118cca121450c8637128e0d9c61a41ad84061fa43328b2f035a22c447f8d8511862cb446941ad965e145c0d688dd11762ddc46688f511220b1417983a914d21acc370897b0422283a0d6c5e1027e225c44985c9113504fe2f08517165e29bc3c087290dca1c1c399805900521b342a285470d8604fc02f88ab10fa31fc5ad413f8e520b144bb8529035a04fc5a5869e8ca722ec4668c5511e9184e2588ca28b9333ec3d6409d813a346a2c5c897114e2274424889b114212c40f885a71d1512266fa8ab7091214322b5c5e10962070a286c85f10aa2f842f08a6f0a2e2a0a244ce591c9e086c28b889110fe178453783b71505027603b809c805b00b472d44818436215a116cb61042e08b441543d397c2212c42783d310b10fb656e8de687a7147c5c489c0805b00b45c343a380061d02198c2c503510cb622c84570362383214fcde111fd03b63df882311fa22e446d80ed046f1784489416f8bc223fa06fc45f036a01f406f805319f9045e65a886e80eb0dcc2ea402d9b5205bc016848d022e01d40b78d23005a12346d4816316aa12242c08dcd03f20a7c2ac832d012208dc6a1853f0626169458b83391cca147c3e985d90e7a091639986131729045e016816f091a0a7c6d485811b9a09140cc828d06620f7c22b8339041614fc73081171cca16943bf873b0fa50cc66d4816f005a12340cc8d23065a0f4c731432d82c6346c29f4245891a20645e7407587b201d430c865a846f012c027804d048900b60b78da90b0e10dc11b8df5065a1734008829f0332194c1ec83dd19861224048802d03f20e8a11ec23d0cb500b66a181f306620ad422f802d150e180432e432d83f20fb4167832d022a07ec28643ed83f210dc0cc865307b20f746618461091202441d187a70f1e197417585d71b3e2ad46568a5718a50e8e019804f128908de11b816e86fb352c47f428d98a2176448642378b0e08dc16781fb03f239d211bcda90b0e10dc7318199890210cc1ec416f82de256a0cac0f7150d05be0b78da91bb216040ca823703323064331823d8cae36b465042379b52369c30c85c8833336a42c08559033106560b78da91bb216042468195134a306433186570bee17d4189878f046d06566ec816f1b5216040ca8da70d0210c40978413075e260a0cac16f1bb206542fa85f70bae36a424685810ab237044a78d6f06261e3c59783a908e6344c2d2853f02c2144c11e87730dfa1b94383873300b20a34147c21b109d0a3617983b718021a4c2578521133e0fb44ac854a847b33243b441959b521604246865d032a0c4c3c781fb03f2013411b4199807606642ec85a9047a224c333884a847b16a411e8c5d1bb6226a11ec8c1157a22f20cccb2f116a231c46b8ab9164623bc1db82f31c222cdc3b987770dfa1c1c3908a1d07da13f403f80a3025202d46c3416f8ab205bc734823d02de36a46ec85810ab23984628819919ba0bac73285a9148e1cd439987830e8e29bc6cb419983321e8c40888a9116a0e8c43e85a9051d0666628828d033216a4628837d18ba221471a8dfe86fb21fc4e28ac4851b22845918e46847b256c0b78da91bb216042ac844506fa38a411e88ab116a147c674423d98a208f44508849171e16a439987471b2908f662884f11d4e08f446b8b95145e0a3211ec23d1cc90df67078b2f18a218d428f85a9149628542b5823d18ba22f2146c6430c8a0a2c1be828d0b1508f628f8c050e621cd43b7873b0f062bc411e85968c6b3a4c46b8611174d05be6d48dd90b0212342ac869b0c6a2f3c46d88b910ba244c44788190bc20bcc0b7854b044233ec4208a5511e51a6e6d3869b082610c409783af07f918d66ec86351cc236a42c0848d179e20642f085a514fe337c4494a7f8bc2160452a85591c26225c6d2884910f620b4179816f158629fc2a54e138bc2337a52ac43f012604dc6b446359bb239846d485810bc212342ac8bcf0b4a292c31a8a55112d292e02f83a3149518d62d285e1091a156434d81f90a2607ec31a8ac4979f14fc173816302c234041a58bcf1c1707ec0264bcf8c0a2f3a5e6c7330e0e230445e84b1179937666fa8dd89c130b1445d4df58b0e36a44e7c42f0b0503b61db82c508061eb44e787310b7216dc0764de1919a22ec1628de09ba716d46e987a30fba2044455887d00e2096c0f78bec9ba716d46e989ca9be716d444a86cd14ae0e1a6f8c72f1469344e68986269bcf199c4264ddd9ce6229a5a6c0ef1cc129d647988db08020edc28b88230ff21efc45c82c505e60ea46518a75153212bc25986e30dc21c9c4bd89770a521eb40d68b4c9bb337644ad4ddb90a61eec3334b8b80062e2a2ffc8d1115622f42da85fe9bb32adc55a8dc10b6a0e1c3b98e511b9f145c6c1c3b70d3d2bae47c88eb1b06234c5758c86822b025c21d81149b9b109c6d34db9828a00c24e9c2f313a515ae42988d11182221417983b70ad52f865f0884e9b4f369c1fb45eb924a17ac08b4a15912e270439a87831429) (ReplayFast.packedGroup 6 0x364c480888914de10041db87810efe1e1438386c50e422df41f38999130a02a40538459018209041218259030a061c3488b3f05ea19da122c7b713122ee400980f7045a19947308b2f020e09124c4c02d002603dc116866513121eda53ac3f719c20ff2533c21d1c2d0c4670a888880e3004c116866501ee00b4212862f170e01c4340873d14ce0c4444f4a679cc231445518a6f0f0237044c48d8311a926266e08989134b3944200894e9313398428982450ab629fa038cb87045a004c3178425005a01c439ec1630a7501c65c3822d00261094230866501ee01c455b8e6118a229bc3c087290e6637046c789890e7a105420c87cb10711cf653787810e661ca44c48a6f0f0a1c843bf873b0f021ccc5518203033a251439e498991d623bc33887ca928b04c411984fd075221543e5c77d05d60fd42178d6e8e7b1ca441587910f9620f441c821b0b4e25a42ad869f134a14aa038c4610cca01c46df8c511af61cf46978a6f0f0a1c843c087330e0e1a4c1db84b116fa311c02d84f907ce27641d08131107f20ec41588390ab631a4639473d9af6230445e8831118e12c45338c8680e319946bd8aa3084a067447f88dd119a241c45387c30ffa2094421890d11ea2ddc146855b0b4e224403884b314590ed61da88cc8d0310c4310458b890a084450c8637037a1cf413943b591fe237448388f516ee251445d4311913a156c2c5423d8b4e31520a4c4410c4503de009802d1911004e016801301ee10ac31041078aca159c42540f7805a187433481490026041c0168621086203dc11e8681075e04bc4c14149805a18743348013005a18842188a430026041c016862108620ed41968461029238fc3ba8a77131232ea0a4c02d0d0225b40a4820100fa01ec4cd8311130520a62f0856517991b261b78538802700b400987b7087e1882358c6c90d62314453786798cf21e02358c90d0d62388a364c907120231442d48cde81e31444078845a878320a441e8d5b104d022610a8cb88027256c72d8ab71b820224083894f165e00b472883b708e626743b987750eee1bf43728a770e421c5c61c82b90a7216946b782f3075215941e083211526183c27e805903de004a360c4430c411ac628f8bf88cf31a7c28f8e648bff05844b645eb8a72157e70080f39a9a051c2d04089820e00b40448dc101e6226c71388a7112e12c42008da518ce1f22079c02d01e6144e220862081e7041c0448b8701e63702277c6690c3903ce07989f501e6144c0fc868103f613ba289c473133a1dcc3b689870bd62ddc486851f0d3d03ce41b8833108611cc0794089820e02245dc8dbe8113041c044878a882736b432e4089820e3704220808903f20e2407b8681047a04bc28981fb107e01341ddc21b172d03de0fc802d0776157c0fd8a870086010407b85d30826115a2afc45908be047c1b285d303f6104e6d785388777180432e811d0eb6116422f811f06ca174c29c43b18ea208a4404408981120a241148cba851309fc41540898512096c12080c101110a2636487791c7e11cc6e1821d106d022622c84611c7e1dcc37e8cbb192e0edc10a8088847b1a0420941078bfe041c11e816f19ba0bac47e8905114a244c11b8b270ef908f608388cb11b60edc48288fd0a2e08f44898a830cf108f62ff802d0343198c30e416f88560fdc66e86631939041e08385ff085608f2083c5ff0776041c469816f110e10fc10e883882df0edc47b889d04b6206c3d885ff088a2a6433188ff02de0ec43228cdf1c8e05ce3c0877f0b7616f423e86c50cf61a5435886bd110e1b04565869f047e01bc0a181730511041e1dd85ff005a041c44f8cbf1bba225c33186570bae157c449843d113e37743318622820f0eec55681070f6a1fbc40e88d5116616d41db856f058a100c673838708fa11ec3b987290dfa2db429483cb0a36147444483870eda1a2412d827f1ab208fc03581a0820f17fc5618aad077617fc0168107087e188a083c51701de156c53a8c190cae175c0f08dd3020e0a52556ce5b0bfe2ab4561c66316992ab62ff843d153300b431143bb8bfe00b444a88c511860eec2ad85170b6a233412d86630cae18a42eb87730eea37cc394873314ee10f429485450c120ae4175839d065d29d65bb88bb11ba210c44882f3180d17fe2ff88fd119600b43108d9f120a156c218844114e917fe55a894f005a188454c84310882370423985ff11aa339c45945ff8a2e17fc2da8ccc9533363c28b8ab1005a2a6451d8aad15822af610e887c955b2b044174a99956211cc62987730a2e1a7c1db8d2e94ff15944584a4b91e623ac47680ef11e928ae5608611151928561dd88c293eb087444249a5830e2d2a4acc21d1111122610e888e847b00b4310422d805a1872079c4b119b100b66d4802d045a2a6c245861907b611641ec80f300220b64733422d805a36a4244822d0cbe0a62116cda9045a1224016865f0f56123421281b916aa08f24a2c2f307522a623a0c87110ce21bc43489f510c908b63a08da90b0e25145948441045925160168da9145612223e9c89d1092218c18c88a08f3f234c434884f0632235a3b4c61f016a110a3a0c02d1b52122432f87e9047918d62478425128e06ec31c44899b5200b424486350cca121450c8637127a1cf607a84588c6b00b46d484890b020ca46d386190d36)) (q (ReplayFast.packedGroup 6 0x19343f188d311ae22043c0855b03861ca43998b211d1625d40b881ef002d09661db8258853b10f430f425981ee2a0c32641739ca2004c2648dc1094a11141db82590a2e23f447f881b0f62096c66c8cdb050205cc3ed42599b820edc00984c9094a096454281a38346223a12cc91311fe096c2da8bf90c51062600984c9098e132c2528799100e21c4433880910f2070414082590a3e148c6888873107e21dc5c2825b19b2336c4fe85bd08f611f43bf868d0d8a1aec0c442598026132443c8869094a219c1db8a8510c1090e239898b0ede279c645414996ba052472d406f8a3a303433b868d0d5e09640378aca82930c8c3088013094a2dc428b851f0292225c4318895113622744508401053a229c2f08a6d0c86224c2c08243114a389c633429d8026129443d83d108c2389c32f89f882930c8c28f85170c22004c2528b7106ba2e1c0a48ab50652090c48686790539052600987c1094a370430985170c9e19a428f80f7029223d447788f30fb62e743bf4149880201a444787cb043a16040a4884086bb004c25284dd09be1eb41ae865f0fd21a6c551435d802612947288dc1129e256c034c4010a46148428b861104b611cc31587730eee1bf438387211916267c50e817d17aa2d6c27b806906ba00023d6c51f0f32201c434886710da34444398809038220b443b865f0f5920b620085230c22096c239862b0ee61ddc37e87070e4228745ad83e7006a01a449446138c26236a327c8fd11fe23ac2398cd88647396c1918ab687a3226c44a840107a115ae2d388b687a3193c52e8bb910590c8e728894f16e237044aa83b701ee0f4473083231ade14365dc87b687a32dc40098dc112aa25dc1e880f70f8213a455a850d131215ac2d289988ad715ac7304999846234724c4ce6112f7178c73d4977876e129443c8a8319ad25561e8865f12aa21a444087e90d36235c46985d90b4e22dc427495596521fa434d8d3314ce222c44388470ab6169c2ec83b7144e251634f874687a3004c25283d0905711cc1db8bf913390f464ad882b165e0f444688da1115629945248a3287a30edc34b8a9d0eda0bcc1e8482b9c9639444a7882b17722ad46298dcf0ee520ae2008945105626740988b92928b0edc5168697106e1db4750493b931a259245bc55b1be22b3241fc4850cca16fc31b46bd8a2e184446988b1080629b234ac8ff0b7e24320a1c6950d7a050a414c97d02f920162838bf48f9718444898a6d11711eb62df85f7139219623d3cc1b10ad1e1e4218a2911211b2e00180070d951dc62ec823c8ec3086c42546e18006001c00287548d9700143b846c38bb2231a309c6251b42336446e43ef87720fba130cbc304c10ed620083b48bc7169c57e458583fe33e2207c30b081d15862b38de48abf0ee469b45139aca1d8221ac5ef152a310c4d9865709c610d2257c5ef0cc6195c26484d30cb2049421ac9a90aae32340ec85a313920d9c33943ef802a28420e3c9f3038d0f5e69483ee876b0edc4ff43238812274a17ac4151801005e00b8b4a82170e4c08542f1800e324a146cbb91ad1095e2008998845b001c620416d8ac205b2112c225123508461eb8e66839b003468441bd88c6333a0d6c23b15f5067621a895482fb100c74b416f8a860a3209fc7a715ad03de11d88b681eb13140b740df89160f6203cc2491c3d01c61598c5e80bb06f4402405b874213da024c5bf0a7500d6259802d825a13e2014c5e3124d004e016801301ee01c402d8035170e1fa40fc8a3b065a18bc06f802903f61b2a014c01301ee01c4016805b170e090c01a81f90fd228ec6d3832d084a18bc06f894f08c201e421883ff116e03d419684611b4e10c41ff85850bc229bc3c087850e661c840148945107100a62f08a6f0f0a1c843c18a770f021ccc3728729033a111428b855b0d861f2c3be802900ba0b141d4897714660bc4191860d096e05f402440f5918a230441889c50bc204c427e89ab14dd01e60098071170e00b402d803503f203dc07a8ad708ae11643ac807914e903d63f4862f1a76037e56b834d1276124406f405b8cca12141088a190c6e2afc16c80f501f6186c22d8511087a0d2c04d4035802601c401681cd045a2cbc122813f113e231447688d51c4a364c45988f700b60ea41db8d490ade0b143c080350f0904fe009807101ee0734116802d048a2e1c12b85e104062cbc53787810dca1ccc09f8565105206b455a8517058a28d45d7413f90fa22c410d855b027d016e009807101ee0734116802d048a016a12bc8951136225c4498613113909162df85390abe14ea116c02d0a2600b40098071170e090c0e680f71af6016c44f889b112e3694416887b0bc212c45708d0280b735ec45b805b1a92231446a8d9311121e041db87071c29016e6bd8ab11a5e178453787850e421e043498707076e1ccc2f084b116fa016c1f389d905f220fc10e88870a2e1a7a0e6c0f700e2004c01688dd119a241c3e187fd104a23d46c48b87048623fc28b855b045a0ed445d847508e20bcc65182c514d212bc25986e30dc21c9c4bd89770a52283c0e687ac845b00b4289822c848716fc3fa853a845b03dc6ce4071805a1edc3408070830f23dc46288ed120208f44594185850229bc3c3825680e303dc0388013045a19947308c51048a227c3da87ef103a231447688d51c4a) (ReplayFast.packedGroup 6 0x371c55183690bae076c0c380570ab6128c1b2818305d61514398873303ee1dbc3a3862f0fc2087c0f988ca8783014c4a983d10c010da63e588c286bb136432f8a970472196c23c8ca105d20e4c0c14165868e005c26c80130b3e07f4196811f06d205941e0835d031905961a3801709b2004c2cf832d023e05921e0cc33049a266a1b4c59f064605961188164866f21c443c887701de21ba19aca57142d0a063dc87f3103e1a3a0b2c1fd03ee059429d848d07a908c61b985d2805f00cc01783fc83e723f445c851718a9060e706845e81c303844548419105d038620a841f106101b619b833506d207ca033c6090752253a00bc7b71cc20d1c218806d002612940338b870c4215641018cff0efe1cec3c087330e52396c2f08ab7052e0a0455a877d12ca145c01580e11cca169c4b485e3046225d463c8183002e2a12070c1f901c10a5e48e893b1185038655a877d0a2e0bac07083f90f1e02aa033cbb91cc20d1c03385870d01019e0368013094a33fc3c08d6f0f0629dc39981070076019c1a38431052e136c5c3861f0cd2188424681f90d9a1acc2508c511bfe0ea4304860d0b4a079431e854904e209bc1ba813b081602fc6b980bc845323ac457867111dd027e10a886680db0d1c036809f0cd215ac218842f1c1e07dc1144107820e215c2bc88b2845318742ac8c51162237dc11483c08c5f23cc4778dc510d9188e0cb82528c2b117c66984588ad7027c731455d921621dc18c885c830f2a8c0c343d791de361c59b84fa815b23ac47c8839116204c41d480ac87370a0c1eb413d827a21fa0fac4570736123c0fa44d7846621621ebcc6d142d027e036809f15461eb41eb89071122217c486816f0ad50f5e0fb827d98a21eb413e82e7842a334213ec86111160c6442341938b0e188209ecaa31116221c44488850ee221f208cce95110d02b627d89ab15bd027e0fb8b05068e07fc0fe81f700da02b4218842f013e046426d813d07e61c040c9893d09220b9a0c9c4a502721184212845112ae09f451f864b0c2a1e14083872111da28cc4594119885e0cb424783d70f56186459d8daf05c2117c1588e0c815b0d1c0ff81fd03ee01b42ae80ad094a135c380819308c210942288957023209f43c586210ab228fc30ac64b0f021e1439987211bfe323c5198e57116504661a3806d03ee07f40ff80ad094a135c08c819383fe07f42ae81f70a4e04e42d2893d01ae117454f8b3b0ab2188c483889110be1a540c986148c4731441188d030f0629dc5138215108908c644586b1108d04661a381ff03fa07dc0568491014204641464139827218f41a18d28815b15741fa83f704620ad4056845708be1244573813b05190b9e1368ad485ab14e431e82d51a5108c61fa83f7056a2fc422f406d83ee3704173806d0c4a07fc40383470c4610bc173806d0c4a292c11883030b4a18bc1fa462385ce01b431283470c4610c435b81ff100f07f473a462385ce161c03686250cd2188a3f6c3f50362115a317cb2b094a18ba35bc625149608c42d2820515ae129451f862f98ea1db44c3842c80db256c11c806d07e707fc195c1fd06562d5a11cc239064d0d060fe81ff0aba01b61a6806d05b218bc35b406d921e01b452f42e7868219a41a38e6b03fe07f45b284310076186c2ae848d069a0adc173864f103203f406b810108be0fcc05b464f94a21fb422e4341868216fc694864f0c791fde1238b668fdb035c40c47cb91ee23ac47e88b118ba23e2357c6af120d1f0646188cd118e178c42647ad91ee23fc42a85671415192e628864a8777203400183ba82e305c44624231869a29441738d4d046232a23ccc0430082174a35dc1f7170d1ac60f88e8a8d5f244c486889110be37e40b785670c2b15843978a26868f2e1c30a814983ee05221a0c5c1068e353473c8a5104620d0422f80dd17010c762df831d0cf314fc008853a8c9f10940c78b670fee091e22982528327167c2eb85270bb217840b78695048e166c2ce8e01031e064c1ea42478b7e167c2c080490a720b4416d82471a521fb2309c3a90c2519362588d028c2707ac306447989be0a4c32d447788f211dc0f5459f8cbe1eac23f8d28854b1e043a3871d054a13ea291c12d09f50a9632582a50c1914862ec83a9180a159452943278c6e0c9c31c432383fe0c8a1e8c1fd06b90e8e1488dcb0526001c1d1435d80a2137c5fe8329869a0972191c5f703221ef41a685a280eb1374619834b0bea24e422f811f00ea093c2cf42c98522270a12cc55b0a2e27042a28b5105ee0b22102c11f00e9062645e88c1119621fc46689d713b629e20bec20511a505c650a88cc82872adc0c4817102fa050c72d417d8cca1a6a0a1c3230026129412c84c90fb61dfc362876f098e132c07b8dc102fa20543d488db1a8226741c3825b04ce2e6c0e0847b028608fa0bec4a509921f6c3c087070a3e1844263817d06520f444ad80f7094a1f6c1ae877e87a316046b7435d8ede26741c38b9d08c21694302890f0a76058470543298d62242a191c013094a09646e08e51076e2a0c3ed4259802613247304173887a1e2a0b8c189002613242528171118a235448383b702e62414242866513f222245518a8482e723dc00984c9120e12942da8cda82e3062400984c9094a37040b984850cca18dc4fc85a51546398462880f704b2))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc1db8a8c8143003c05d818f0b0a02842bf83050399028605d818f001e10942c281fd0922123c53080131a5207dc050803b02ce064c14e854f0a9a0ad412e845f00a2062c08d813b03c606dc31c8619016e39aa14ec425031e0adc229895702f1064e05d818f001e10942c2801311f6123c69481f708c20a740e6825d05d6062c17885530bae07540df85a50326253a178c18b03a22a3c0df42d58bb6231a136cb7b11e909a647f85190a8d064e3968b2f0f3e09f41db826d04d2243428c86528177003c16a80bb0afe064a05dc2d500762544007829908b2064c0fb861901ae046c05080bb1cd5063e2478d29084a124416c818f0fed09b6258826c8327115c22c81930b090b5646c895f0b8e18f214ec425056a114c2a889570c0509a63d8826910dd09f643f888510fa222c443851918a909b64e8864c84d3230c46988eb11fe36143f582af0c99091e65b88b483e70b6452f4193856a036c0c6c55519361542009c00f0af6004c0fe81ff005e35540e64013801e15ec00984ee82872c7c00740f1801a2b5c70c4013801e15ec009808980c60154609407587260e3c2a840638aa60e5c2aa4013801e15ec0098063063a01d2031c57b00c610940dd82d10b09018e22c80d7127a14e4031863c80eb08e42df804900ea18cc3c482470b4101d62df8b9f0a72018e16d8d288027003c2bd8013001e15ec247842503760b846f781cc8027254422c80d7127a14ec29c82d51bde36e42aa400f801e01d4331829d00ea003c2648013013e018c3318c1901ea09b40fb84c90cae0a4c0a185f507260e346e380f108c21d040448c9880c7018c0078075099207dc009406380ea003c26480131832198c32b8063087e050c1c98b4e82870a4c14883b080c7132460c86630cae186c2468063072607f422f80dd1a1d018e14982911d19011602284831a69003e03a800f098a004c0fb8075001e1314009809f00c60cdc10a818280c7131466e81fd00c60c0c0ff803280c707f4262809f19ba0bac21587ed03621184243819b0326117c06e83fb056206ec2ac818d0d5e0bcc0a1400f80ea018c0fb800e8347159c513418d920a244c42e888f12160634517856082fb244c47e885d0bc6242a0a1c1f30efe1dbc52d413583fe1ef2032c5671861003e007813500ca05c40c1895b16560a0c0be83b704d212940d1814284d3060c4ad8283053616d4077811704c621c20d1c19103fe07f473a834d15ae297c2d184610b4a175c1724065826a01d4332823904fa2caa007c135001e01d413481710306256c595828302fa0edc032814395462a0c0f9406580ca050c17881ff03fa0eb42638e7502d20c0456b874b034611840cd85d7031e06fc32285a513b909a604f84c709963a3210fc3b7185d050e2658164826b01d40078581026a07f40ff8b3b05a2013209ac581026a3a340ff814305a2061e0fe804e828707f459d41358996036c0b28187033618b40dd41178c8e276c31440ed801a2cea007c075001e018e5b88142801f01d400784a509e211140318485026a05c4076832d03ee045a09ac07500c612140cd800f090e113c09a8193831e20642d04063801e12941888193064e09a46e3821f03ee018a134c00f094a064c193831100ea199431d826904f909b621f85870c35064e00784a5062201d4194844509e205c4076832d02fa0edc0c1842d0f021c1c617826d087e064a196c90711ba2ddc6fd88bb11fe281461189ca822f05c4216817d0f021dfc1db87290ede045c34f86bd126623da194c66504710c9e48388bb0aca2a02188c00f094a0ca41938411065a31445ed87810e0e1ccc0838b95080e0edc6eb831114da395a196cb7712d5018e5ed87810efe1ccc3b78062864f07dc193432980ea003c265843f0076201430f432783fa193c0ff834d0ea50c4e0dd853906ce011a0a0c141110105f60be88d484db20ec0778838826b118409a421f91b6241448988b9121609b444741a3869a2b5c0cd805d16cd003e03a809f001e05c40c1821f1b8e068c14181f30f0235bc08387ad058a312a10fc1fd03fe39d41a68ad70906059c3d0878f1a1e0c4a0f9cc510c89003e03a800f08c2087c04f813583ee1abc0838c5116222ef409a8e851d1e356c1e94135962204d420281f30b522422179ce851d1e0cd4531429f842a21ca09acc510c8a1e043bf87330ede15a4031c9311b61003e10f81fd1c32116406b845712a204d403a80b1001e0d241a1822b013606ec0fb8c0915ce00ec031843f0175003e3ab87550e9e003c3ac876b04db0bcc2b2839a843f01d410f8487033620645b3818f03fa0d2c1a6859d03fe0134302421f80ea2b5c4a88d9108b234d40fe82510b8631aa0ddc53d037614e20f9c76d130e06320d1c907053e156c47f418d98a2277a0c3c0db0f9903b648288fd0ab603b20c1c89103462222076c0ed120904d609a87b682cb04f40ff81fd009504f60288053065104d603a813501b607fc21f803b08b2121c0fb8caa813f19942428a19064e09b4694836d12c214442858e7f087e018a03ac347002e13640098075085e208418181ff03fa00ba03ac347002e136400981f7068e005c26c801306ba060c0b28075154604f41b4809f030e08544384187830e08546fb418791e622e43b8890a83070d1c00b84d900260d741e0832d02ca0634148832315b2) (q (ReplayFast.packedGroup 6 0x1341828550809f07fc09e81fd001e15fc2bd809f03fe003c0098167009e001c0458c8d0d962e2c37085d70bde05fe3ab81698a3208f2027c013001e17e40278057152e32a20b3c29119ed04f60fe8013001e00c409e81e119ee001a09ec5f90612154204fc013001e12bc33184c91832195c4d8809f0522175c6e582c9193e001c00187570b5204f42bd857f10260e8c3708acd058619c209ec1a1002504ee4b08c60826b0dbc0b340798506223a02fc39507321542009c1fd001e04d40ff813b002612940fb807900a2132c26d80db024a012c0b48603027a30842ac857b0afe0bac15a8b2f174a11842478d29182205fc02f88cd04d224320b4c18f134104f609a813b00f2003c0288603023705dc2a9405f9d36046c3c0877f0dca1cec02f85db12d1017e02f88c6827323fc2b788ba80f3003c0ff8013027a01e4194823909da18641a04079801e004c0ff813d1d0e381403c84ed1aaa103c4ae813912ae094c21281691a5104e600781ff08a2115409c82b7030f0dc420e40798cca121450c8d2900f205a61a1845c827b00c40c4818d0cca121415a8a1900f2117209ac1fd001e07dc09d81690ab215ec0c5813d026a061c0ff804b069a2e94102859b002215343c7418b801e05a42bd855903ee04ec009813d031604d62f981910b460d3409a418b8996061e4048c8d193e204c2eb81c6827b004c00781690afe15ec0fb84a5027a061c6ea8c85031621e44398861108a0a0c2f1418b827a061c6e38930831313b46aa818c82d313bc00781f70276004c265818d0312062c0b481ff00660ac459d418b8be606442d181ff069a00ca0c4c4cb059a000c0184169801e04ec00984cb031a07dc702815103fe00cc1588305056a062c0b485cd1b8e004c2528187027a189c6ea846104aa11740df80d7008e06241ba418b83aa07442a941898a02141430d41878ee61db439489871d362334486817991fe19c445d415183ae076c2a9413b8026003c02a8c131d1101162ae88fc802707f40078045002604ec04f81510af6173400880570b090546007804500aa05dc031413b869617c4660819b08ad01160fe8044817731940c340458026011400780bb0276355466e413b8026027c007804501763a1c0a8857b03ee05a42e68dc70afe156409d813d02f2036c1288e05031611840cd81bf03ca189c3b689870eea29dc3b987290312182a0c5c22b08ae06fc15a8ea282f302ec743857b03ee05a404f85cd08be116415a819b02f2062c0e982528277004c04f800f03ee01142bd8dc70afe156412a824912be117c2308339027a18ac3b987750eda1ca453b873f130e04ec0c4c18902f904ee09d860b1afa259c747890c827b244c09e888e83132b1c0c481e30f8105460228013013e003c0c980bb0066054415882b50336097422f81f30376004c04f85cd001e154c0ea819b031607dc6f5805100f107ce0c5805103ee074459d85cd02d201e40df41e3858a22ec0efc5db116906260c488cd16ee37ec54688ba8313190474d417d96d223fa09ec28302f904ee09e8879027621ba09ecaab161e04ee322877f0ede16d4314404583fa003c09d857b0ab2004c04f804503ee04f40ff81890bae17cc4048c9f1026071e1168c308313126c1a687a08277004c04f800f008a205c09e81ff027600c42e1834d000e17cc3d0413d827a2ff205dc0dd017625420b2c27b08b100be28c85db036d004e0098cef005d02ee5f28a60805f07f4009824d001e004c0ef802f038e117c22c836506a20ad40c48178805f003c2bf857b02ca004c05d80db01ba093c0178ad7040a250205dc00f0afe15ec0b2845f069a07fc025802f805e02ea0efc013001e07840ef819301b6003c22f82b50b09077e06d81de83c306344d482e90aa5077e007845f069a07fc01841658026003c0fe8164838f078430141b78b2a1cac322416583fe093422c845f0922059474382b502f207840c4c1dd0aad059612581f31a2e012c6134031806200cc2aa415188ae116406d818d056a00ca050c27b04a5017e477824711f1015e184892a8027003c02f81ff0026014c18683f507fa10c40574013801e017c05081ff002632a40a8820502ca07f408f8e871aaa0adc1b284a300ae25740cb416583fe059460a8007000a00ba050c00f00be054400980a1061a0fd421781888143123c0c78a6103fa16140508d550c5a0a720a8c95108b202860fe8d551c19017e007805f00aa02842bf8c1300c5046e46188d311d636143d887eb10de0abc13b40a180be004c00780a102360544184858482a3004c0c4800f02360154029858502a232a415b4189801e046c02a8053091e059c0fe81ff0b0a343c184815103e9046e57c818f0409028602f800f0142046c2c2418796da22d208dc05500a6054422b40a192a22b5c0c3405f8142004c007811b040a017c2bf813b03260c142c2413b83fe059460a8007000a00cc09d405f8026028408d8205036e36dc3358dc708c2189c3b6898715d63a6c0fb805f038e0b140c48866836f07fc009800f02ca305400380ba82370284334800f1406046a0c9c5550aa2077c301411b8142064c33481b70456116402081f717ee046c573803b0ed106de2c2800e832707fc009800f02ca2b5c05d857f027607f4019413b9aa635e205dcb2f061e35e42f986cb0dc2022c6a08c9f1716) (ReplayFast.packedGroup 6 0x15405d8dec828723cc44288ef11d616b46ac412d912619c444e405b89663072026c3611ab900ce0058557056a331200dc1e3094a136426e84df009a1b2c1168d410f4a000c045800500360edc019840100b6003c0d2875702a62e2c0a18c9f0ec6298c6738a8b0eee1b8415c87210afe04b20a9c57b0319050e02d865f009a08b426f84dd000600143d2803303c6003c0d2875700621b2c045880d052a087432c87510bae2d8c370814302d22e2a096cb3d0665016e0268aa709be13746fe404d89b206ec4d284d91ca208940f184a509b2137426f81c1009a0c8c2fb8da9001e054c621865f0376016c0f1800f129e11cc4ce87730eee1bf43838721191628c427b82b91ade0e7401282eb1759016e44d87d9101e225c713825105d62eb4382870713161dbc38e805b0259094658d818d113a32fc2ac857f11260b145798a30844b01346d481e3001e054c621865f12b5088e30c8d3c82a7078c00785f709be137426c81dd03b207840d285a30afe3352096c99f113622947138985191600d427b83290ffe04b45e0413d857e15c40a98c64825b11cc4c280350d320994346404d825a078c007813d009a27cc5d587b30ae22aba026c12d009a04f60f1800f0bf6137426c857b163604f42a98175167637bc1928c80809b399409681e3001e13640dd804d01432eac3db404d809a234446988ab0142213a0f7c2c31425013655a85a703de21f444288470ce20ea402641ef8a321d841db85a7066102861d480a08377078c6e0413d83c6003c2fd803109be137426c857b06ba2c6c0f082511bde34ac09e85390376197c3cc82311c9105265d58ab0825b088c09689f703c613640a4412d89b2088c0f1812d117a234446b8d8111aa24dc3b287350ac62e52096c223025a158c2bb8856825b27dc0f7852709b2088c10181e3122a0704252812d118e16243f9881f11de24041db875d0ece1c0c39083eb175a31dc4c282f905ee222c68f87670e421d743818a290152029c49386a70da602344f18329059504b626c822313ee078c48a81c1094a0d6c1db8d1f0ebe1d943ae8767131629dc3818721133e0fac5d68bd5082e096428f88ed111202a4112812c84b30d6c1db8d1f0e1e1d7a112c3151a3e1d9c390876514ee080c4768985044a0e842ee84f310ad08961db8d1f0eba1c0c1f580a7015228a45ea8bad124e1a7435386dd011a0bf415489e2825b26144598b4905de04b42d58b3e83df136411181e3122a129448c8aa30c2e1d7c3b287670e4e29dc39a8721082e089446a87a9117a234446b8d8111a635fc3b88985148e09ec5a885a7057e0e8430582fb03de3542112c2231232078c26c89150c2e27dc10182250ebe0edc551870e844b185c3b2873514ee1d7c39388c1118e231446185a7143628242ec894304b2289c3058c790dae07bc35c422396ba27dc11184df09ba15d42bb856d10aa0d7442542238446136453989f706b6078c26c89150c2e1d7438184a50bf62eb417584df09ba0d7c0c68557059226a40fd8d2b1af219b415b86b3068615244a3893d0a660892096c3a905de284c09684fa86bf0edc69c86170ebe1464387435d8afa0634182812e86b7078c6ef434b81460fa2114c22911810d26028805503c23582196c32d08bd0d1e2da885c868323f44db8904866b14642ca432d871e0ad430a432986be0d6c27b43279216146447e4313977611620afc15f0a750c4649e80470c7a06e429d412d825a07aa0f1c1e31b510c0e03e8c571a8a1f42180cda30c110bce03a8a9f0a721e6418942f1944e2172174ce39091214b2164c53100210abe6e3876f0e760a746ea8ab912ce2b6a14ec90b179223f213dc5a70cc2185a13bc86d14262192134c48b07bd097668683510c2a010c65e425189ba137c0c5402380461dd43bb8a770e421a4c6c583a90c1213f42b781311071093e15a8550849b014432e811d0c2a117c00682b51841092e4f980230eea29dc39f8a270fc2259c42a42498c12289c5db4247861e154211ec5f9082508e60f88a13194908b626e84df000d08ae0838a9310ad08060018007003507d61d4871b0e8a0e7c27d84fd142612cc23b41f3887618820f2c5711891078e3db8b8703b710ec5f780970e2610ec49080110c4107562ec8e5a83a710ec3db41d18e5e30a20e3c2950caa047430a800b001a08020dfc6df01bd064624589970c761b7c4bc83de831f16044bf418b861e06320c3c6650c35059e2ed88d719ce22d20b2c6650b1504f603a82b5031903e600781870021027e2d285391b8d013e2f985a28063003c009803109be0a4c23c8d611832197c0fe80db0526137c02881f708b2059408f86228063004c007804f09b21374018857f017607fc04f40bb801a001418785fb0fe1027e009804f09b202c400780310afe00ec2bd855909ba027c09e8291064634ac32f861903ee03e45218e331562371c0b38c8501761a0c3ba8d190c5d059e57887730e5232c405dc6710176212c0ad8864827b001c04587a50d962e2c370881300660ea40d287570143169c338804d85862a4a018c1fd03fe004c02784dd001e013432f8031052234aa026c09f0026013c26c813d0162137400780310bf60a440268551056a05440fb803b0142059c36040a1814211720b3c0d715ce2f6209ec013009e1374007813d0063001c018413d8bf6))) (q (q (ReplayFast.packedGroup 6 0x48c0b4419594de3164322416b884e0ecc4b741699a1602bc1ed800b09320b8a039c3dd1aae01cc005896f1c5a0fe2052c0a5081a30ea0b2c5b718e1054e57788e711e6118c4654145944e050e3bd8a6e827f233448e87c0827b05f41be413380ea0d42096c7810c8d049e273800309d904861b9849e823f30ec45f411d87720edc46740b1801602c207ac0991762224407a81198076044e04c843b1a4202fa084c0170af614f4359816103f634ec0e682b500ae115c5d2818881eb087442140e38af6018c69640d98b7e091406c83970a9a18140d88d4c81b3166c2ce82b51c0214fc0978788800b053403185530be616645d2800481a7206429f816302c234041b28046809b07dc48d404b919a382447f40458a32169c4df8a208007011400181a11b5101160f180031b52003c01884c90cc6306400d8bf3008a013402540bb870e199c3b9885910aa212c029c7290ce101360f180031b52003c25780310992059433186570bae15642bd8dc708be116419c8461055e38e43a287750c161cfc6be8bc90cce2162025cda90006132433186570bae078c0078031095e059444a88a10b52012c0268da903c6003c01880030992198c32b85d7112a12bc45085a90096227430d843d025a224c393856f0e8a3652025c5590af615fc6ca82c3025901160018da91832132433181e3001e006c0188bf30cae175c257816501ea232c46d83b7008a012c026c2f308bd012e6e3832711fa29043a18cae808b232c2ac857b0afe371c19388fd066222e2019c10901c604ca012c5a90b5e04f43e340238ede38e200fc5bb183d006e2fd8656800f0ffc5848b2e8007078c00d80331b52003c01880031ac217bc09f80071636331c00f812f07ee10c4735401f9b52001c0f1800f0af6000c2f78b1b0062006c6b0813f003e0c3c2a9803302ee051429e83250c41001e6d4801b03c6003c00185ef0cae3584003803100662fcc663802308b20fdc01286190aa5008e0f18da9006200cc00d800f000635842f7800717e6008c2bf855308b2009608f820516f21672011c1e31b52006c00780030062358409f8033003e0c3c60981a48007006c6d481e3001e001c01880030af60bcc22b845f032a078c6d4800f000e000c2bd82f30036115c22f811f0462034c3648046803f078c018823d001d000e00381e31b52003c00d8003003e04646e385d7125e00c401281e31b52003c00d8003003e04640038dc7125e175c13e81210cb600c40268169017609fc060832d08be260c1fa83390146186415785550d7e05ac109401f9b52078c00780231406078c6d48031000e000c00d80230cb6195c6e385d7003e11846dd8339055e054c3a289f30225007e0f18da90062000c00d80230cb6047422c8007023e09e422f833900a6185400686571b8e175c01981c7003e0972011c023000e36a40f18031001e006c022846108b203040a18bab156211cc6cf40459b52006c0f18007071232a410080230006014c018800f024e185406080d9009607e42eb8dc7008a1f4c6ac8c8e824f175c2bf8305056e0cbc19c844105d21dd439f829d045a087441e89671071044e1788a2708e6214a05dc0bb028502f61f688ca804708042eb80071b52371c00181e30062006c011802588c2389c22c8ba501820ce40a180bb02a5008e0f18da9000e371c10085d704fa1944597800300a600c4007801b00460134012825901760304196845f08b20ce415786bf0c2a0d0c13f84a30aaa03f40b581270146084a05dcdc7017635640ee890a809b232c46189c5009a22a2011c1e3000e006c65482010bae2cbc6d48dc7000600c400785590c32153401d824b0672117c68682b701b2044c02580bd03f2008c521424b9b8e0abc3a2824b05e108066d480030036046602981e3049a003a001c0031b52078c0188033052901362b78d12804b369444e88a5151a224a001cda903c600c40078033003619742eb85f907560464001800504020132003c1e31b52003c00d865f152e196c2f78007023a0944090802484a315ec3d5847f08b201743f34025803636a432f865b000e047412881e3001e2a5c2f785d7136200c401982990eb6071c22f8461084a18d419c836104de18e42d2802504bb054c12c861d041e156403f8b2f04ba234c4588855143a2d7c614425d965e09741e486f90dfe1ce453b83350fc1097630883b718aa22aa12ccb2f11a223bc475808b076e14642e44153918e230c4e288a90ade0c045e4400784a2078c6d4800f00362a5c2f785d70cbe26c40188033000600141008153000e01362bf804d198909460f18da90036197c0078a970a9a18720e8c1d114690486090811d065a260a0b4c89b114222740b48892845b222c5e48886844b2f0c391826083bb22e40b488fc805700ac0138c370fc506ee09688a082ff04c441741198006001a05dc11904f9022e460892d11d5001e365808b000e0014370817f171500ce00d81e31b52003c0188cf70bf6076454b8657017600cc1a489c90b4615ec30c820506ce17541fb8459008232f2019cda9003602ec0f1800f00a217ec0188cf703ba00cc32b805504ba0fdc30c81e08177006c02881e31b52003c2fd803119ee0774019805501760d245fd81a4817701540f18da9001e17ec00d8cf703ba014401880330c2a02ec2bf81e08287050c44d40bb80a2) (ReplayFast.packedGroup 6 0x36e4008b72818303fc0dc820d04e500f600e8a9b0cca122c00182111ace164455480c10876186421b80db05be00f4078894701b903c6001848b1ace00f406082110c7a14dc10780dd9b6a398416e8c510309036e00e82110b2210dc2458d67177e2e941818456807b122c16b82df163a0c440a680d5007900760fb801d1965011638c89871c05007609d866503ee122c00180dd084e10ec022826906262e8c274880109da33d40ff801d12f2010412981fd032d02b600e89791a89011609d80dd086e186421d842707fe03c4332848b00060ae46b380d701b606445df8457094a13a409382d3072a15445ed87810f0a1ca439082f7015a169c0228a9113d9037600181f701e2122c1ec8d6701ae064406e818d0bb607bc18c87ac83df07dc24583d91ace03c406b819116b206362ed826481bb122c1ec8d6701ae064406d813b0cca07dc06e80f10bb6000c0fe8e190462129469382b10b4a06342ac81ef04cb21141b5886e83df1ac45ac40f1827619940fb848b000621e447a80f107b2359c06b80dd032223fc42f80d911760b3c19540f1800604ec33288f509160f141ff843b0c3210dc4f78843117604c40f7890703fa03c20f7c0030276199447a83a903ee122c2908c050b4a169c39b863d11fe1c84694826b09f60b7c25283e4837f243441e88d7120222d459b8c51096215945e582a483230b7c49e8d7681e307fc55d816b056236bc0788ba5031905ae55d800304d20d7415a83328277000c1788031037e18ec21d8d290276064200dc65b1362006c14983ba829f13ec52c8a288217214432f83ef10a207dc4358b63115a036458f88e081b315e40f885a703de1a82069cd25092a172c50340af8b7a0994605407b949230b2039c5bf08a615ec039800f00f6017432f86190cca02bc2df81b104fe2fac2cd40af87ea0fe409184e509d60e442cd407b80e6114c0fb81030cbe186406c83f507f207ec4f5407388a615ec2df84270a26197c03d8aa100e61ebc0fb80d280f715ec16b816b00f6313c0a780af0b421674028810a88a726542df85390092091470081f708d111460fd8d551a1110762bc877f0dc60ea44de8b44882f310c544812505fa049a209c8e307722312208c8ad077222a2207c8e10772230a0b4c3f507f205a40918d0b07b9102e44083bf1105101e46e83bf11d10fee425884f140a215a13dc46304f50fbe41a822111050fb632c81250cad0fa644588ef18de23921efc8a308850f6e46a84b911c509de0f888650af209da1b5c3190bc60a0c430404386d6010c07e8ce485f70bec41843d58d0a0aca1e9c4a714b90f4660b8749071d0dbe1bc86f6824318ec0908638849b09343ed405d86de01721e0c65f16c90e7e175839e85eb129c17a43b38c421874215866885930b2440c438d861604ba177c2ef07e901b62178581147a0c1c5d0838d00d90ec62bc8142875b00342ff43ab946635ba1d1c4ab13590e7e2eb8b1a8737199430e410383ee16fc4fc89810f2e040c06943978b961cf2076c4d301d90e3e2bc8c28871710fc640405d8b7e260431b8103008e06e402e8bb28287050c614436f8b8a18dc4b0836f04fd03b626a83ba80c7018c2aa8b1d1bde03b21c4cbe70c4d0e16435887910c221a443384b908d6338a1bec59d0b460d9c1a7435f8a2e0ee434f426f86be230204ec09d04dd0dd645982e911ed0dce2f085d0806b00d427b80cf06f21bba1b8c9b306e20a4c14883ba86e326cc32d8d2b09c60eea1b2c8a9117e230445e811d165e305c52c8a0485670ea4159408f88660d941ed8b8d011e2aea1b6ccf3137630aa1b4c46717ce2b8a1b2cd051a7d0d8642185db1079063602f818c86bf271427b435d8aa2343c0c9435b9106118c4424351824a2a921a1c1f903f63a1a19ac8fd0ae22172199cb011ae21172198cc3d12fa30fa197c4e309c20eea0c4c457174a140c0c443259a4626420e7c643039e191a191c3a908ce344a180c3bb09a6329a17fc4330c3d0bf66d686590732196a17dc2c5105d0be641e88e5111610341df8a5c85ef20ec47689c711650bc6245801285d30ba451942ef871601b2174c6fb14490b2629983848587291446a42bb8b6a2b8a159c131083e13f2157c4ab0fb509be1378638853b22c42d388b485332ba446142958bb2068a13fc5bf175109f61df84b914d909ee1dc874d18dd09861ee836f155107b62d581ec810f118c1dc8a4516d603844f9854307c609843d8881b116223fc41c8855075212ac01b8b470e3a1c6c38f86fd0dca1c3453b8b530642112416082bb07020bfc36d86eb067e2d0c2d58675010e0f22130c463077229145b580e104f60b1413083c71086262c2558b6e84f72dac5228d8a84f30fbc32142618832118c1dc89f1058a0ea41e386ff13161b9c38d8b5310be09762558a3284b30b142b984190752268c3384251884e044c04b8c0e83672c6c683855480bb0174081853f06de0acc02381b30b41093e25884a71122000c441424d8e221e12125c889112217842558642848f10cc5ee40a5814a20e203ac24f00ea091a11ec8d111b6119c46742319b5e192422b422d9106084e10e8834840b1a043db4201896226d44be8bac83c72ddc001811c838f2f5c447411d838e047445e41dd961603dc62c41c7823a2b4a0d2c833146e23420d0c8850956220a0b4c3f907ea)) (q (ReplayFast.packedGroup 6 0x21aa04cc847163221f2021c04308621eda021c043009e00ac00b80050b7e16941738098808711040214099820e026405888da8133041c4a58153111e026431f81e307fe129c57187730eea1c1c53b83fb044e09da058c8d1119e213c4558ae3013707c404a409990a221ac45681f1127e02562e78a12811f23cc0988840809f1e3440c80171cd610ec04a803b017e206400b8e6b0876025407e804e80ef22bc456882f10fa119c20683d28087005c735402b818a023c33180051032170417e87b7026e10fc5b2803b0086026c26780ed09aa195408081d90b4602dc058834e802f005c015805992e61eda015c1f903f62aec40c802b01320b5c0e983dc805707ec00b8005103216fc2d287b7177200ec06a80d71ca2054c6e08077165e041c01d8093093a038c07a8129133e256c31387730ede1b94383894f1ade016401581f481eb378c08240e380ee024c0a9825501f6081c4ad8629016a14f43b980a305721c1c6b1811f129d035e06a881901260b2407d828d016a186434540d59032024c2188681017e03ec16440c58cc6023c14982910601023e331865b0cb217dc076407782a61bf43b9862712b5019e03385e10c8a1dfc3c1876f14ee068c42e884d19e62142033c905111223146b583db19c5005e0fb8017103216fc07a85a503ba01dc334818f0232041c6c7808f1a921e0c2f08a7700ce35ba047c427168214c43d740778132125c219804f87c214c431040178b7e001440c85a503ba01dc2ac85811cc2256c00b8153009a2954027846b156101de30e862107fe0ecc334817300ee244c46d890511ce09f445c40778c3a19a40b98621087e041c0ee8e611562005c2358d6b009f214444c85e1028901366b588c4802f0b94004c5e11cb500162e18003009a00145c38da9009e002400b404f9b5215ec00185bf000a13ba006c3871c4d00260048e4c800b00146d4400b851607a45724009869a0b5c19240058b86066c02688190b7e0014004800b01aa11646c8808f098a132c007857b03f6062c62280770a0e09d408240058b86066c0028abb15ae0d34166808f001e15ec0a8804e800b00140fc800c800b170c0cd85c10bfa091c007857b000900362e1819b1032117422c8d91018a166426283bb001a003c0ce8e6a801b00340ba80e2809b013409a8030809b013440c80d70b86066c099404d823612942d28139026a013447888c918ea1db44c3800312220fc432341359032035c2e18134827307dc2df822e826b348c099c45d069a0fca08dc81901ae263c1f94109897220a461e409b8a1e1454269809a81ff00ec08a80df81be2912030c27100c103c60ad8b7481bf10c45f782510a12293a06dc00d061606ca04ec12503c101d623182c50ae62802036c0971805014e5c8852e807b0a0c43c401d910a093c4404013803a014c212806d026a03c42428491001e000c00980db0afe01d401e809d07ee0fd45f8832c813b186404e40db80da014c00e800f026a000c0098461090a037c07f4075800604fc06d807481ff000c0fc83431a120c1407f80db0211037e09a801d001e01f60fc8450807b037c00e805300da03c424280030026129403a8e9b0f021e1439487210452038401e83d680db03c4029848f090a1244212801d001e000c009857b0b9614e40af8cc300fa017c08d819300da0ac4010407d800601f41588d43032501f60998abb00fa117a08dc4e905a6046a09ace6b01e3014c2128b87003a003c0fc80f1000607ec1a18139026a04ec2188d5507ea113c15b413b803a003c0298425170e04e4242800301e2004c02580db027d04e62bd839681b7000c0ee8445025e0edc01e80da825f22ac46988d11d3e235a084cb2f117a271444a88c10962093207fc03d1219014e3db8053015b19944b840538f6e00740078053015a15ec34040ad8006007400987b701e2399401ec9f301fe02b414c803d112903fe4f981dd0e4a1c9c4c38745027a169c61280c191ea217c58c88ba815b07740dd8179045227cc05685db0ce2030206dcb2f0fe6207c3dc88ef114223e444588c7116a2cdc49288d70962080416287810efe2a1412682ed0dfa1c1c362847508e20f2c1f583c300dd012e48681e30272012a029c0030f6e03c400e800f002603fc029857b170e1a6c1d68c811a1207ec09782b506120622029c1dd00a6228444e85e31091014e4f9805311d605f406088b080a704fc0ee80db015a25ec3c0805310b103fe00187b701e20074486885f03c622ec2bc80ff009723fc0258d6c81ff000c5c3800f0af604241d68e011a12115c1ca8dee81e300745d5800e81bf007400780dd8afe28ea06dcc25124903060a18854815b22c445a85e3109501d6466890d11ea210c45d88ff04b2217a01ec8cd138a21fc16a8ac4805f0c2c2a8401d80060f14245801d1536199401e80df154209a41ff843b0c3210dc5808339018218f42d2802f127a172c04c83e5094a13a41698075015a243447a89ef1176148448340ad98a22f6c3bf87850e761c841eb8ceb05ed00be245801d007a09a458080c10c7a0d9c06f843b005e2e8c06d80ac805f00f406f84370876007454d86190916030431e82691602169419c83ff1542199400187fb03f205ac0ee87ad1cc2253c01781be818300f406f843b003a09a454d86190c6203042a0820909162c045d180ad157e) (ReplayFast.packedGroup 6 0x213c4678a7111a6234444085a700ea22f404c82211065026602c88d111a6213c08a80d910d1020600885d7152e129402c801302c61eec1d480811202238c46a88c5037a118c38d871f0e1a29dc224858f045502062ec86c311ca040446b404b8afe1604021c8f70bb223e201bc16f0af615fc42f80370086012c0048d9a808703f40084037921a05bc2bd817d0a32169c2bf88bb10be177c2ee8011002623a441287c30ffa156413683a900ea233401b896311ba101c20480f1170603fc42187870e121c1c53b871d03da026201bc8bb0b4e217c01b80d910f100de21388bb0752217c01d80df108605a401b841f05d60c84372874701810046021815b0bb602dc2bd8043000605f46e385cd02c2156448588b510b224342f485e7002223bc09b82d500620b1455b8081107a002446b816708f611f455c8cdb00a613040ac8280810300c455b88b5058a000c4868859103e1ee43f980370836020446b84c519ba0bac18f813f0dc5020620d82c519ce0edc23d847d01361dcc394808101c61a3204dc3b7044a2f0c34c80811626130409640118086000c05b857b02fa242c0b088b50b9a00446e3854309e22cdc04d84611d060f6421d8e328137000c48685e910b2207c3f986270eee1dbc390809b06c2107c5a380c5188e190420e409b8262231c0ed8cb28133107c25380eb08c9010e05b857b013201642ac81610086176c730404380b205f46e3890b10b2239448682270bce17a44398043028a07dc55b404380b2243445a87730eea1db4394870714ee261c3678a93074a010c294852f02b2026c23781350501026e28d8611103e1ee43f98135050219f449386f116fe0cfc063844c8087016448688b5058a0c6c18b88c715ea010c46b4099816e15ec6e381610ab2026448588f9116a216447288ef01360aea04cc0b70af6371c0b0855901d2252c089885d10a22114571877514ee085404c41138226046443a846711c20364435411383e2044c08cc8fd1172036443b411390ea025604a8a6281d302dc2bd81610076156407488f310a623ac28c89f5106e01b40a9808b03c903a601d80e910ba2144425885508ce146456082bb109a1ddc03687210566209a074cdc7007603a447388fd064e22e403a88cb00da367a074c0e9046620e441a882f05760ea42e7812a81d300ec0368c950eea29dc11c406d8876044c03640b782c21564628815f02c605ac01d816f000601643dd83a902e6240442b88e30b5217742ef846703e20f5405b80e9023220ea0b9c5d91cc9046621d811900d905be0b7890681d3238c23385a90826231464a84150ee61dd43bb8a8b0dfa29dc39082c1185607b451984fd095a03a459f416b82c2161a0b1c8b30bb222d20b0ce650afe07520afc9050bb2242a0adc0031cc1053e11b890481b715ec06d41438af614e2087cb870157393403e834d061603e415b409187ba0b5c726404d87520242021cb870856010c30f40479a1636cc17183dc808710ac004804319ba0fe426884ff1a16108a021c42b0c420e342c3400988562e1c30f868100122fbc21480970a1213fc249828d17be072a004cb870d021564215861f0cca0164087838b14aa00ec00781f7156e0774730895b009a053c0ad816102c614d40558047068a0adc175800912b606543c0877f0e661dbc0a1854b131a096c5268c2d0db2010a0adcb870856187c332810f0716003c02c895b0d02156402680170a7e393470089230562353466e84cd0c0901363578c5102b6010c02681f102be11ac6d5887f131a231c1418a7d0b52111c0db415f91062394715872f1671056e0ad88471112222c2028c5b0529056e1418c5105ca16a46e8410f970e07dc02c8e610d0210ac30f805903ba199455b855901660f8c278810f110e211c0e3880b0faa223c0f8814517da1db43bc85e70bd21a2434382a700660902087c21b10aa212c3ca88030f9e21744268347028a35641628cdb19be1dcc08785e70bd21ca449384c31a6214a20a7c9e507ed00a62f28028828b16d41c3414391c6040c462413f8ede0e1a081c46b13390176081805c80c72cc4031413d8ac2212a09dc67f1101020639486fd0a520f2c0408c0c8273119c1df83690b26332a09bc011033104d625e82870c8d04ce21f818682631054515412b8af22a4a08fc4b70a45046e2b783a903d6184c30785e90d320592085c57b04890416201827c8203118c17a40fd8cca0bfa07dc37301eb0d7c3c040ed81e619e2071c56f0b7205645b640d7885e330c5b58a3d0afe0c1c177850519b903562f482850c89031625b812a817f14942cb40bd8246351a037c65f0cb1009e013806e8163000c0854087878a021a006c62500190246206814e800f001c48a407988022bb2033c5ef0b3501960488aba809f231444a86c30179010e428846b109900b6231802c807b239c47984a711b500ae25383a9182e13ec233808e802f16fc01585a5002e00f40838b1116560b9c430884711121784618403d805616fc00b85a5008600f403c8912807b00f4595804f1d0900f601e8860809f17841418065108d010e2df801700561e3400285a5008616fc01585810765010e0338b2a805716fc002802b009e005c2d2804302a62c444a585810ab202c205bc58110e22cd449f85cf045502c6058877514ee0b9c04c404380861882058c93f15c6)))) (q (q (ReplayFast.packedGroup 6 0x22e29e82b112d900f61f3803d0e0a1c1c045876f0e3a28c445682bb116100b62a88099005902c65da8802809700ec0364049809202c41cb85bf0a7203cc02583631c0212542a440b1863a1fd2057c2cf07b902a6185855707ea02f41fc40a18b6a230a04ec51711a5026e63e830e812b0e8425484f681232e94093845680eb0aac16540398a3a1a5a00fc01f0cd201d401c801f12c6054c2868e6112b6023e0fb807198a6276c3e440398142003a00fc0a109e2143418a8e61001e05c4038808f0c861e043bf87830e661dbc3868a77003e1efc3fc882310ba23f44738905066a0d040f88a27012a18342db85b906f600e437986f50d3219d423680c317d1007e133801f0122206c47088f710aa1ec46be840f08d6159c057860d06de1122047c1710bb6053c2f084131ad6215c47187b5103a1fbc47b85b501220e243b686cf011e112a04ac16d0bda0a1462640718a1a05c4730800f09e20c544ad80951ad6215c47187b5103a1fbc47b8571097a12ec2da80910ee61dd43b686fd14ee1b3c5138a930bd21a6449386f300720b1c1aa855f082601c204ac50d1cc203bc42a821b0305024607785b51ad6189a047c5b50c4e1db44c387730dfa190c32381cf0bce043449386eb00e20d5c15f833e80e307941e6806b16fd012e02485bf01e614e403882db05a201540a3804a80ef00c4007810b002501be04b8090808f109c0e583f90246011a026c51300b9012e2ce85a107260d3a022cbab01fd010e0128059013500460128059006e244c008839a804b1edc0258bab004900f65d687051316288a016ca97013a01ba015c8ab11b622f454688d2804b0044040809b1912000c022802b11ae22ac46888db047a16a41d4802510660acc016871e804b0094468402b808a0044040809b1912000c015803d11e600960f98024807b253c04d8003007a22d445685a9094e04e201ec5d70096026c001801101023224022802b007a010c012403d8812129c2338c170e3a1c1c1f382eb0aa100ae022809b000602040088c89005623cc45c888f007a2104047804c8057026c001822d0022026c6448045000601dc0158693094e119c53182f88057000c3bb8721045a1a4c204802a808b0044040809b1912000c01b81e3081601141df88e70426010e47285a911be22b41d480ff10a221ac09585cf0085011646b88ab11a2236c11e83a90b52298c3ba802d94ee04ac427402582a62cbc012802d118e239448588d7151a305c02288f8805b054c016884d109e214442e8c631492305a016c3a903e215e401688db11ce00f460b871b0e3e1c3453b84490b1e04aa016c5a90129009645a87dd102222a4455884b115a22e42ef85dd1516129c2d48c6307121dcc3b68777067a0cec39486fd0d9e1c8450e844b037a2614016806b0c0e1a6401281aa813700dc7304099872a2a5a040c0110c4210c4735804b0022016e2eb802f1c99012e01b801102de012c644815e809705cc480805b120216a401b816f0006238c02c804b0f76004434081f30c42235464a8441094e1ddc10c816280b717646c7404b8f761f7c23385d911c5010e53c8dc50fbd00de0088043006e07cc16a40378bb6012c46b803700221882025c04300221a0201bc3c50086176c01b890b0c7e00441ff8441087e077c1368b23075204c46238b69008b090c38d40438c7e0d842ed84d6806f176c31f803709ae0d8201bc01103e6004c02585e70bd2176c31f801105aa00dc099826d0086235c200846309560ee440f87f307d2222c74787810efe1e1413d83310e0e1c343908329055202a44dc844880870b54009804b0c7e00446288037026609b423184ab0bb603741f4891703bd00de009804b05aa176c31f8361006e19941368d870956118c20c804509f100de30e8011806e176c021801100b603f4477405b806e3144021857f007613c4719806d1965012e2ed88e4808700dc16a863f00962e0c02d8859008638c202dc5db006d010e00881f7156e00dc628857f0c7e004c2ed88e5116a010c332826d09562cdc23184150499010e01b8c510afe176c45a80110026239431f857b02fa25c4522826d008604ba025c0370bb62cca021cb37076900de00880130bae00dc02c865f152e01bc1f6805b0132049c04d890111c623541df8dad03ee252402180810f4e012a021c1f71292240406987a70085026e01b80590bae004432f83ed152e0264093805b00de36b40fb89490bb22cca04cc17300b6004401b865f10ae29146c6405b802200dc02d865f00eb29143db405b8afe15ec00885d7006e197c1f68a9700b2004c2ac8127016e016c45688b5109622c4455829d10ca0efc062405b806e01642eb80110cbe0fb454b81270136156400880370bae197c1f68a970af615fc02c81270132004c063805b11ca02c417e405b8ab20044009803700b215ec2bf8099018e016c4458847110e0364430405b8af60a6c2ac8011006e175c32f83ed152e15ec2bf8059024e0ddc04c8013018e030414f83bf0812175c54b84a50bbe169c28c80750f2a200c3e788450d461a5c0d4870b0e4a0af402d83eb0a561a74053815680eb14642d383bf0cbe01d40788b0d10cd031e46f885311de23ac43683bf0541031628c80f08183004401b85d70cbe0fb454b8059024e39ac05bc65f013707dc17e40998076016400988ab11ae) (q (ReplayFast.packedGroup 6 0xae1dc871d0e361bf43b7870d078e189c71c8c5308920ae42d2833901e5008e3db802b129e00840018b07029e1aec1dc847308822ee46298e510ee61ddc20086fd0e0e1c84011402b929e00840018b07000e053c35d8ab71ca200ac459825b00f500ae034882a804b21f4459884b0cfe22d2011cc3b079204bc27c401b878a35ec27b81a5073a287c5d640078f6e2eac4a780070042000c5838473004615ec00d8d61006a12943b987770dfa1c840428a330ec1008e01080070006008c2f78d610aa2154c02f8025005e0cbc0a880c0804b014404d4023800e008c3408021078a01440128b1b14f6320c04540238042253c23983c50bf600ac0948681029e2cbc01284f90e36018c0fb802280571a0401085fb0bf200ec4a78003160e0ee423983c50c4a053c597802500c607e468482eb1bde022c04f862704161dcc05a8e510e0e0d2a012c3c5165e053c021894f0042000c58383b908e6189421089f3007a00ac05d8024800f2eac003403d878a2cbc312803d0055001e02a8021000e19442a9814d1abd01560108003160e253c239857b006a1dcc37e8085043635bc5128854806b11cc62981f70131006e2bd80430266173c01a4007929e00845b1800700aa006c23980cf0eea1ddc53b8721151200d430d84311ade053c51940358ab215ec0684007929e04942528b630042000c58383b908e60f1431280db04760a441b883bb163e001c1c889f3005600f401285a500cd00964a7802100062c1c1dc8473078a32541b487730eea1db43bb82ad0dfa29dc367872107920f1c124844b130a01ac1ab80250b1a00d206dc1251b5a291409340d188420922067c0031c72052c629407b88e601ec519409995c618ac2da8c8480f3005c2f5815a80e30ee43b9876d0eee1bf436787210792112c51c898500d60232010c3c500e201e44a78099160e0014018800f0af6398423986250086008404f81dd05c900865c3894f1cc2033c25a814f094a0f14038807901322c1c0028043001e15ec31282f300622adc06883ad01b606cc1708021061a0d4c22d8cf10776070407289350f3a21f44458405108e044c5a140e5896e12d406c84730f021dfc37e876f0e2e189c3158bc5026206bc14040cf878a01c403c894f01322c1c00280311cc211cc3eb80230efd001600780310009026603c8071129e0f1423983b9019e02642bd80d118cd02664a784731cc2033c3bf876f0c4e12ac1dc870d08920d6431581af0896039c3c2872100f2149c04c8019055600fc36b8a330595026606787810e661bf43bf894f1cc212ac1dc844500e218941e28473078e0f3420a801510fa22cc42581070bc202645cc40d1965e1a0407040cf929e398425580cf085a3982067c94f00e201e40688e610772149c23980cf0b4a050c15c83c7082a03b2067ce610956073c3218647077211cc57183690eda1ddc1c186cf0e42112c08680d901be1b4435681110f8a033c1e683c905560d5c20a82ca819f01ac07280ce822339842558a3310f9034673084ab077211cc37c86fd0d9e1dcc313862b035e112c07385a508920d6419c86470c86073c08685d70b1e0e0c2cd8280810b21f4512888680f301c46b78ab5129e11cc730807102222c1c04287770e421db434487730dfa0f1401881dd156e01e420a82c5134e065438a83c7079e0ef412d8241047e03940e480d10d5a037a088c0791cc211cc25589d501da1054512898b0dfa1c6c3b984f90c560a8c32340ed98de21f203cc4730efe1dbc0428079160d02161e2803118a501e62398e610f0a1c84255808519b201e455b4085946622c203cc4730efe1dbc31587810dfa289413181f710c901c60388e61078a1894286801f03060cdc10b80b080e314342bf8a3b0a860c544a78e610c4a0f14239814f00e2007c0188b03162a2c1c08e8401057616d43b98369070a01e41b68111002a02145064005800a03b4700814280cf019c21040ad92b602b43db412b8e0a1c1c4c5878102560f220b1c5d70aa1058638e87190e0e261c57a839f0ba1057e0eb8cec80a3014432e40ed800a03b20a5c57b0bde0d2458d8a7b15ee19cc2cd814b02ed056e00b853a82af12c42538e6100062c1a0a7c1571cc2053c2588e5082af053c0018b07094e39420a7c94d0039048631c8ac90241002e2f4800a82271d143a1876f130e044c38a80d880ab175c32b405180aa0144093406f887601ba0a3c1150e8504fe2d38e32814b2384052888682731aa406340f381e614fa09bc9871d3504ce21086268263189c5e285b30b620312097c0a30252324204cc70d0ede054c53186270c56112c22485bd0b76039c1568381007e026204ec09d11a9042606c80c481df1204141828f043621444258109109902f607f87b68163215c0778854805302f40588028823702f4058811a825b02c40b2412b817a02c413c4033817a02c401940278162009a000c0bd0001048e05e80b103d5046605e8c0c822b02f40588ace822702c45e3410b817a2dfa07ec0bd0ffd03c605880bd0d8d03ae05e867681d302f433740df817a02c449340dd817a02c434e40d9816202f434c40d3816219ea01fc0b1007d031e0588690818b02c434640c396e22112006c00d0c4d03062d1839106f9025e7268439012d02be7268097812e02ba05ec7cf04361f5205bc8bd08c6234204cc6f1067d) (ReplayFast.packedGroup 6 0xdc0ab86bb156e197c73081dd0fb60cc43c280a30e4200340948223006600a41f18bab165e000c583865f1cc21aec0ee800705d60734726400d89f613e423189c4800700cc0018e610d762adc014803702ae1f6c3bf876f0032256c3348001001a2c7c0504019806e055c0018e610d762adc01487db0f0a1c843c087070066006400983e3175607e4726834d008e0f8c5978d0901120bac0488bad08c209ba023c013069a03e43c780570a9a02440da84248033000c730803702ae1aec55b87db0f0a1c843bf86c50f021c1c37e83e3006600a46bd80031cc2111401b81570d762adc00b8ab10002267c1db8b5b043e095c4c2895b150a029c00c8013107215ec024403f884e02a4726403d812e012a01cc435082d00de4a78029805200dc01680bd018500de05680591cc21e343cd802d016100a601480ac806b23146d5884d03a222a2019c0450f6d009e213802707ba0b8c1588046806313dc27c83a902fd00be383869f0a32381a016c21b002d00ae4ad8029800236f400b4027884e098200dc01b08c60692011c5ef0059008638e87190e0e261c57a8643003f0bac0b1401d91a2234c45e80b705d222aa003c0071879006e23183c51af617443c087850dfa1c1c3908a230572006a00cc51b004d005e3db8c8f002e10ec05780fe802f005c44380190c3e1104218887d10fe000444780ad110a0ea444083b5160e004c5b887e910c1006600b888710fe000444780ad110a197c00c8889001e220c07a824a803321fc000888f0cbe224400b80ad110a2eac43e83a9082a0064441835b034213dc37d8084803321fc0008bab10fa223c32f8017110e02b4018801310f6043c448888510fe10541d4879d003a22040a081ad14d609343c1878508e211d453b8721023e046a00bc87f0002223c5dc887d002e197c44880190af61a044408077000202b4442841511060d6c0b08c168033224443f8001015a2214444800f06b606844d64017977221f443f8001111e02b430f861d163e017421885591112222c021801d1102147c6f4401191da2ee4037800f11662314471841508c612ac0fb889f07520932005ce8511da0044462800b11c6118c2558d1512062ee44f488b280170044007800a802301bc005c857046a240a004c009118a0004482865f1a65002602c88ed0006238c00488c50002118c482865f009a00444ac883b0782215c45983d1058500266c7806f18f5001e4be8af480032e1c00383c500020164730801700160024583800f00622adc0558037084227cc05d4009800e00040058009002e2abc0038d8b058a11ac1dc800100b2398454685b50ade106c6798c490f221dcc3ba876d0e521bf453b8987104e0f343f280d5026a038c56683a506fe036406f80c50106042a005c017000e18941e2800100b239843db80b3087e18842ac801900622adc0ee8e51076e007c443879d10fa071c42385b5058a100c6738a6b001611f423d8020803f0f14000805900622adc0ee8e51170e080c0038e6109e2007c5594021822e014c26081590211007e2da83b704b6051466d8cdf1ab21dcc3b68779097e13042f480330e521a2401c868701b208fc10d82a71ade1ad40cf815d16d900667288b0708d600045c380591cc212e40474017802e00041c587b6802f001c1e2800100b239840078b070f6e0024077887d111204144404007800210f43c58625078a000402c843d003e2dc43c983368003008c0108019005200042528b87000e0f1400b85870409005e00b81f700f2393401583fd07ea10c430c83af06a2196a015c1b1056203ca00cce65008600a44a780070042000c58385a918c61dd453b8d75003222cc08383228033253c63187730e6600a462e813c802b006400a83cc80532e1c00084a5139e008a000cb8703ee253c0118b87040600840018b0708e62adc0158415083200042da85bd0b76386c340810307721dcc3b687290dfa1b3c01484490896032406680d3018e1aac36a808d00ea0f32000c02b129e106470d802100062c1c55b83b9129e11cc1e28c950eda1b3c22580cb019a03243ba8a770ee61bf439483690056106420a8023170e080c3408559005200bc01e8001006a048c307403d88e600bc1ab83a7079a344c307808d038a1aa406e402f86f20e0c6894029939a1e8a000cb8700461a042ac802100062c1c4a783c5192a1dd439f87730dfa080c00383b908e600041e6808d0d4a1aac35380d901a6079c12f8ad1005e00a445940358056253c27a802100062c1c1dc836906f20e9c55b8473078a32543b686cf0896032c06680c90ee61ca420c89e1006a031407e86e902323124155833f0bbe045201ac02100062c1c4a783c5192a1dcc39489e10ef21a1c37e8023170e080c00383b908e6097c01a86a5011a0f34155803d12ea048c72982a6807b069c0aa8ad101d60204376858d067d00d64f08119189214ac155815501d100ae55b894f00462e1c101802100062c1c1dc8473078a1edc05986810056156451984f7012a0e9c01a8c9506d21dcc3ba876d0e521bf439f86cf0e2e0f241e3844b01920aac06680cb011a000435286ab023203a406981550a5500d64a7847309ee0e9c5198b870042080c0018b070b6a16f401787a3020601c44c28138805f2ee455a400185560b2c00086d10dae1ba406c803f067e177c0c085bd017d))) (q (q (ReplayFast.packedGroup 5 0x1bc5dc80370d762adc00288c50bc2007a002c6bb006e000c7308007177201bc0028b07095633fc3c2872108c60eaa006cb07023a00a459780371cc212ac35d8cff003a1e043838dc915fe118c07d8374800f1aec0ee80170006003455b8e61005200dc01e8d49001e1e043c28b07023a258c37e8721150a001c04e840108c628cc1988a1d09f235bc051807f025202e2006c6bb1cc200a400180370d02291421886690b0e00f40078b0709561f243bf870d00320b6400384630772112419c8e790b360e642c14007852e2312001c007000600342eb804300b6004c2bd80151a2e0066020809300c100560af8d4f1c99004e0038003001a175c02189af00e6005400c865f000e000c00685d7008626bc039801500262c1c01b80e10d762adc73084ab1562118c0188719130e1f1400b400d800600342bd807c802b109c06b81f9004e05a41858064802702ac009400d8006001c01b86bb156e00343db8681148a2eac2ac865f002e398449a87810efe1e0c3c286fd0e1a29dc3908249003602ac583801f08c6005200fc8a90762213200ac4ab077228cc5f48a85002a032445880cd023204b200dc01305320a74583846304b9006600180ab160e00dc21a8087156100360018007084e011406b800d007e05a42a7807c801b001c006865f1cc2000c02280d7006e004c58384ab003204dc3a1401993e6092414e83a90c1a04fc6be400d9326000e001802d109d001e003803b12b6000401487b700da3702003c57f1476256c00080030f3622f2001c03700521aec55b803300062c1c003895b02a600044ce87770e42305c0a488a8800f0f8c0198029000e00342bd86210a1a110a006c033000e0034418821d002d003600680070036330c00c401b800e2aba00cc003160e00dc231857f07c600cc01480071af61aec55b811d02ae0064730865f0046048400b8255043a00bc3c8883d051203c200cc03708c615fc0ab83e3005204ac010801b003e0f9a006c3e3006600a40038d7b00062c1c01b81571562118c018871d0dfa1c1c6b1800d05f60b1455e400d814a00da003c3e3000e2c7c019802917562cbc001811d160e00dc0ab86bb156e00640068719130e0abc02380391cc100661f18007163e2eac0198003023a2c1c01b80290d762adc0948047003200e407b404793e6055c35d8ab70086011c42688a91186231c1c785191289011e2318047053a22d442587a31162289c28c8146808f118c1d483d1076a215200cc0070c3e00cc01483e317562cbc0018b07006e055c35d8ab713f200e42308e61049a1f6c19889c50f02028c37e817b07bd001e019802907c62eac5978003160e) (ReplayFast.packedGroup 3 0x2adc05e800f160e001c2318153118a22a46d585650012291432f801f1cc100264548b2f023a22f44fd8b24800f000c05e800f000a010c3db803700521aec55b80090d0218740038b2f023a00044ad865f1cc200344b18643001609343bf8bd3166d002605e800500061aec2ac800912b600040274009800602f400780050012104401240098006161c2ac80bd001e2c1c00280430f6e00dc0048013148a197c00b8e61074600d2004c7b7000600a400480111cc1004e05e8003001e04740148007006e2c1c0028101109e04ec46b40058f6e00a401e80050056197c02680031a65001e46289fb06c9001600380031cc2)) (q (ReplayFast.packedGroup 2 0xc10d800110b5000e4468001970e1edc00380970f6e000c0038bb91a66001455180370d762adc0078b07001200041dc895b0cbe39842558a85002d0026001800f160e1edc00384410c4215645dc8d33000a010c01b86bb156e013c4618299109a197c73084ab0385001e00280430f6e000c01b80290d76) (ReplayFast.packedGroup 0 0x123e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1876667 : (runProg 6 (evenMask 217) (s1876667,get4 s1876667 0) p1876667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h28 h32 h56 h58 h59 h61 h64 h84 h91 h96 h105 h113 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s1876667 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3980,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u89 Z1263 89) u91 91),Z2224,(R Z2855 u120 120)⟩,⟨⟨Z425,(R Z4067 u91 91),Z425,Z425⟩,(R u32 Z1538 32),Z2356,Z3333⟩,⟨⟨(R u70 Z677 70),Z4153,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1773,Z2466,Z3713⟩,⟨Z1008,(R u7 Z1971 7),Z2687,Z3883⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4009,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u28 Z1383 28),Z2242,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z472,Z4085,Z472,Z472⟩,(R u32 Z1589 32),Z2378,Z3390⟩,⟨(R u71 Z729 71),Z1824,(R u57 Z2502 57),Z3762⟩,⟨(R u6 Z1063 6),(R u56 Z2019 56),(R (R Z2751 u113 113) u125 125),Z3912⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4030,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1451 u25 25) u61 61),Z2269,Z3231⟩,⟨⟨Z580,Z4115,Z580,Z580⟩,Z1704,Z2401,Z3575⟩,⟨(R u1 Z798 1),Z1879,(R Z2593 u122 122),Z3823⟩,⟨Z1110,(R u57 Z2078 57),Z2785,Z3936⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4048 u91 91),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1491,Z2329,Z3293⟩,⟨⟨Z633,Z4133,Z633,Z633⟩,Z1741,Z2425,Z3652⟩,⟨Z880,(R u70 Z1935 70),Z2651,Z3860⟩,⟨(R u71 Z1156 71),(R Z2169 u122 122),(R u56 Z2811 56),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u89 Z1301 89),Z2228,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z437,(R Z4071 u91 91),Z437,Z437⟩,Z1547,Z2360,Z3341⟩,⟨⟨(R u7 Z688 7),Z4159,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1784,Z2477,Z3721⟩,⟨(R Z1027 u5 5),(R u71 Z1988 71),(R (R Z2698 u84 84) u120 120),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4016,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 (R u28 Z1387 28) 32),Z2253,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z493,Z4102,Z493,Z493⟩,(R u1 Z1644 1),Z2384,Z3415⟩,⟨Z739,Z1837,(R Z2562 u58 58),Z3778⟩,⟨(R u6 Z1071 6),(R u56 Z2028 56),(R u56 Z2755 56),Z3919⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4034 u84 84),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u89 Z1460 89),(R Z2297 u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z590,Z4120,Z590,Z590⟩,Z1715,Z2411,Z3596⟩,⟨(R u89 (R u65 Z826 65) 89),Z1889,(R Z2618 u59 59),Z3829⟩,⟨(R u7 Z1126 7),(R Z2140 u58 58),Z2796,Z3942⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4053,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1514,Z2333,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u6 Z644 6),Z4139,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1745,Z2431,Z3661⟩,⟨(R Z895 u84 84),(R u70 Z1944 70),Z2655,Z3866⟩,⟨(R u56 Z1170 56),Z2192,(R u56 Z2815 56),Z3964⟩⟩⟩,⟨⟨⟨⟨Z35,Z3991,Z35,Z35⟩,(R u28 Z1330 28),Z2232,(R u57 Z2926 57)⟩,⟨⟨Z457,(R Z4076 u91 91),Z457,Z457⟩,Z1575,Z2365,Z3375⟩,⟨⟨(R u7 Z706 7),Z4166,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1795,Z2485,Z3737⟩,⟨Z1045,(R u71 Z1999 71),Z2707,Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4021,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z1391 28),Z2259,Z3199⟩,⟨⟨(R Z526 u91 91),Z4106,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u65 Z1670 65),Z2388,Z3446⟩,⟨(R u32 Z758 32),Z1847,Z2579,Z3786⟩,⟨(R u70 Z1089 70),(R Z2061 u120 120),Z2761,Z3925⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4039 u84 84),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u89 Z1471 89),Z2306,Z3246⟩,⟨⟨(R Z602 u5 5),Z4124,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1722,Z2415,Z3632⟩,⟨Z845,(R Z1901 u69 69),(R (R Z2641 u113 113) u123 123),Z3835⟩,⟨(R u71 Z1142 71),Z2154,(R Z2802 u120 120),(R Z3946 u84 84)⟩⟩,⟨⟨⟨(R Z391 u25 25),Z4057,(R Z391 u25 25),(R Z391 u25 25)⟩,Z1526,Z2340,Z3318⟩,⟨⟨(R u70 Z661 70),Z4144,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1752,Z2435,Z3670⟩,⟨Z913,(R u70 Z1950 70),(R u56 Z2660 56),Z3875⟩,⟨(R u56 (R u32 Z1181 32) 56),Z2201,Z2844,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4000,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u28 Z1378 28),Z2236,Z3095⟩,⟨⟨Z466,Z4081,Z466,Z466⟩,(R (R Z1583 u91 91) u96 96),Z2372,Z3382⟩,⟨(R u71 Z721 71),Z1801,(R u57 Z2493 57),Z3758⟩,⟨(R Z1055 u69 69),(R u71 Z2004 71),Z2729,Z3907⟩⟩,⟨⟨⟨Z162,Z4025,Z162,Z162⟩,(R u28 Z1395 28),Z2264,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z576 u92 92),Z4111,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1693,Z2394,Z3496⟩,⟨(R Z786 u96 96),Z1852,(R (R Z2588 u113 113) u122 122),Z3801⟩,⟨(R u70 Z1100 70),(R u57 Z2070 57),(R u56 Z2766 56),Z3929⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4043 u84 84),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1483 32),(R (R Z2325 u105 105) u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z619,Z4129,Z619,Z619⟩,Z1730,Z2420,Z3642⟩,⟨Z858,(R u6 Z1915 6),Z2647,Z3841⟩,⟨(R u71 Z1150 71),(R (R Z2164 u105 105) u122 122),(R u56 Z2807 56),Z3951⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4062,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1531 u96 96),Z2345,Z3323⟩,⟨⟨(R u70 Z670 70),Z4148,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1763,(R Z2458 u64 64),Z3707⟩,⟨(R (R Z948 u84 84) u91 91),(R u7 Z1962 7),(R u56 Z2666 56),Z3879⟩,⟨(R u121 (R u89 Z1251 89) 121),(R (R Z2220 u105 105) u123 123),Z2849,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3981 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1269,Z2225,(R Z2856 u120 120)⟩,⟨⟨Z428,(R Z4068 u91 91),Z428,Z428⟩,(R u32 Z1541 32),Z2357,Z3335⟩,⟨⟨(R u70 Z679 70),Z4155,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1774,Z2467,Z3716⟩,⟨Z1013,(R u7 Z1974 7),(R Z2694 u120 120),Z3884⟩⟩,⟨⟨⟨Z88,Z4011,Z88,Z88⟩,(R u28 Z1384 28),Z2250,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z474,Z4087,Z474,Z474⟩,(R u32 Z1590 32),Z2381,Z3410⟩,⟨(R u71 Z730 71),Z1825,(R u57 Z2503 57),Z3763⟩,⟨(R u6 Z1065 6),Z2022,(R (R Z2752 u113 113) u125 125),Z3915⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4031,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1454 u25 25) u61 61),Z2271,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z584,Z4116,Z584,Z584⟩,Z1705,Z2404,Z3589⟩,⟨(R u1 Z811 1),Z1883,Z2594,Z3826⟩,⟨(R u7 Z1118 7),(R u57 Z2080 57),Z2786,Z3937⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4049,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1494 32),Z2330,Z3296⟩,⟨⟨(R u6 Z635 6),Z4134,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1742,Z2427,Z3653⟩,⟨Z889,(R u70 Z1938 70),(R u56 Z2652 56),Z3861⟩,⟨Z1158,Z2170,(R u56 Z2812 56),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3985 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u89 Z1303 89),Z2229,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z440,(R Z4072 u91 91),Z440,Z440⟩,Z1549,Z2361,Z3353⟩,⟨⟨(R u7 Z697 7),Z4160,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1786,Z2482,Z3722⟩,⟨Z1032,(R u71 Z1993 71),(R (R Z2699 u84 84) u120 120),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4017 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 (R u28 Z1388 28) 32),Z2255,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z504,Z4103,Z504,Z504⟩,(R u1 Z1647 1),Z2385,Z3417⟩,⟨Z746,Z1839,(R Z2563 u58 58),Z3780⟩,⟨(R u6 Z1074 6),Z2033,(R u56 Z2757 56),Z3920⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4036 u84 84),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u89 Z1465 89),(R Z2299 u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z596,Z4121,Z596,Z596⟩,Z1716,Z2412,Z3613⟩,⟨(R u65 Z830 65),Z1892,(R Z2619 u59 59),Z3830⟩,⟨(R u7 Z1127 7),(R Z2141 u58 58),Z2797,Z3943⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4054,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1516,Z2335,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R u6 Z648 6),Z4140,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1746,Z2432,Z3663⟩,⟨Z898,(R u70 Z1946 70),Z2657,Z3868⟩,⟨(R u56 (R u32 Z1172 32) 56),(R Z2193 u59 59),Z2817,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3993,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z1348 u25 25) u59 59),Z2233,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z459,Z4078,Z459,Z459⟩,Z1576,Z2366,Z3376⟩,⟨⟨(R u71 Z714 71),Z4167,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1797,Z2486,Z3749⟩,⟨Z1048,(R u71 Z2000 71),Z2712,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4022,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u32 (R u28 Z1392 28) 32),Z2261,Z3200⟩,⟨⟨Z527,Z4107,Z527,Z527⟩,(R u65 Z1673 65),Z2389,Z3472⟩,⟨Z761,Z1848,Z2580,Z3787⟩,⟨(R u70 Z1091 70),(R Z2062 u120 120),Z2762,Z3926⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4040 u84 84),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1478 u125 125),Z2311,Z3247⟩,⟨⟨Z610,Z4125,Z610,Z610⟩,Z1724,Z2416,Z3633⟩,⟨Z849,Z1905,(R (R Z2642 u113 113) u123 123),Z3837⟩,⟨(R u71 Z1144 71),Z2156,(R Z2803 u120 120),Z3948⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4058,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1528 u96 96),Z2341,Z3319⟩,⟨⟨(R u70 Z664 70),Z4145,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1754,Z2437,Z3689⟩,⟨Z916,(R u70 Z1951 70),Z2663,Z3876⟩,⟨(R (R (R Z1214 u84 84) u96 96) u120 120),Z2214,Z2845,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4001,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u32 (R u28 Z1380 28) 32),Z2238,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z468,Z4082,Z468,Z468⟩,(R Z1584 u96 96),Z2374,Z3384⟩,⟨(R u71 Z723 71),Z1810,(R u57 Z2496 57),Z3759⟩,⟨(R Z1056 u69 69),Z2005,(R (R Z2747 u113 113) u125 125),Z3908⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4026,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1428,Z2265,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z577 u92 92),Z4112,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1695,Z2396,Z3517⟩,⟨(R Z789 u96 96),Z1860,(R (R Z2589 u113 113) u122 122),Z3803⟩,⟨(R u70 Z1102 70),(R u57 Z2072 57),(R u56 Z2767 56),Z3930⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4045 u84 84),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1485 32),(R Z2326 u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,Z1731,Z2421,Z3644⟩,⟨Z860,(R u6 Z1918 6),(R u56 Z2648 56),Z3854⟩,⟨(R u71 Z1152 71),(R (R Z2166 u105 105) u122 122),(R u56 Z2808 56),Z3952⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),(R Z4063 u91 91),(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R Z1533 u96 96),Z2346,Z3327⟩,⟨⟨(R u70 Z673 70),Z4150,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1768,(R Z2460 u64 64),Z3708⟩,⟨Z952,(R u7 Z1965 7),Z2675,Z3880⟩,⟨(R u121 (R u89 Z1252 89) 121),(R Z2221 u123 123),Z2850,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3982 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1286,Z2226,(R Z2857 u120 120)⟩,⟨⟨Z431,(R Z4069 u91 91),Z431,Z431⟩,(R u32 Z1543 32),Z2358,Z3337⟩,⟨⟨Z682,Z4156,Z682,Z682⟩,Z1775,Z2469,Z3718⟩,⟨Z1019,(R u7 Z1976 7),(R (R Z2695 u84 84) u120 120),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4013,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 Z1385 28),Z2251,Z3158⟩,⟨⟨Z484,Z4088,Z484,Z484⟩,(R u32 Z1595 32),Z2382,Z3412⟩,⟨(R u71 Z732 71),Z1827,(R u57 Z2506 57),Z3775⟩,⟨(R u6 Z1067 6),(R u56 Z2023 56),Z2753,Z3916⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4032 u84 84),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u89 Z1455 89),Z2276,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z586,Z4117,Z586,Z586⟩,Z1707,Z2409,Z3591⟩,⟨(R u65 Z821 65),Z1884,(R Z2615 u59 59),Z3827⟩,⟨(R u7 Z1120 7),Z2117,Z2787,Z3938⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4051,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1496 32),Z2331,Z3302⟩,⟨⟨(R u6 Z638 6),Z4135,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1743,Z2429,Z3654⟩,⟨(R Z892 u84 84),(R u70 Z1940 70),(R u56 Z2653 56),Z3862⟩,⟨Z1163,Z2181,(R u56 Z2813 56),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3986 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1312,Z2230,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z442,(R Z4074 u91 91),Z442,Z442⟩,Z1550,Z2362,Z3372⟩,⟨⟨(R u7 Z700 7),Z4161,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1789,Z2483,Z3733⟩,⟨Z1037,(R u71 Z1994 71),Z2700,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4018,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 Z1389 28),Z2256,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z507,Z4104,Z507,Z507⟩,(R u1 Z1653 1),Z2386,Z3443⟩,⟨(R u32 Z749 32),Z1841,(R Z2565 u58 58),Z3782⟩,⟨(R u6 Z1076 6),Z2042,Z2758,Z3922⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4037 u84 84),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u89 Z1466 89),(R Z2301 u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z599,Z4122,Z599,Z599⟩,Z1720,Z2413,Z3619⟩,⟨(R u89 (R u65 Z832 65) 89),Z1895,Z2626,Z3831⟩,⟨(R u7 Z1129 7),(R Z2142 u58 58),(R Z2800 u120 120),Z3944⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4055,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1517,Z2336,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u6 Z651 6),Z4141,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1748,Z2433,Z3665⟩,⟨Z905,(R u70 Z1947 70),(R u56 Z2658 56),Z3873⟩,⟨(R u56 Z1176 56),(R Z2194 u59 59),Z2824,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3995,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u32 (R u28 Z1376 28) 32),Z2234,Z3052⟩,⟨⟨Z460,Z4079,Z460,Z460⟩,(R (R Z1581 u91 91) u96 96),Z2367,Z3378⟩,⟨(R u71 Z717 71),Z1799,Z2487,Z3756⟩,⟨(R Z1051 u69 69),(R u71 Z2002 71),(R Z2721 u61 61),(R Z3905 u84 84)⟩⟩,⟨⟨⟨Z141,Z4023,Z141,Z141⟩,(R u32 (R u28 Z1393 28) 32),Z2262,Z3204⟩,⟨⟨(R Z574 u92 92),Z4108,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u65 Z1679 65),Z2390,Z3488⟩,⟨Z772,Z1849,Z2583,Z3789⟩,⟨(R u70 Z1093 70),(R Z2063 u120 120),(R u56 Z2764 56),Z3927⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4041 u84 84),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1481,Z2317,Z3257⟩,⟨⟨Z613,Z4126,Z613,Z613⟩,Z1725,Z2418,Z3635⟩,⟨Z852,(R u6 Z1909 6),(R (R Z2644 u113 113) u123 123),Z3839⟩,⟨(R u71 Z1146 71),Z2158,(R Z2805 u120 120),(R Z3949 u91 91)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4060,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1529 u96 96),Z2342,Z3320⟩,⟨⟨(R u70 Z667 70),Z4146,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1757,Z2453,Z3690⟩,⟨Z937,Z1952,(R u56 Z2664 56),Z3877⟩,⟨(R (R (R Z1215 u84 84) u96 96) u120 120),(R (R Z2217 u105 105) u123 123),Z2846,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4003,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u32 (R u28 Z1381 28) 32),Z2240,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z469,Z4083,Z469,Z469⟩,(R (R Z1585 u91 91) u96 96),Z2376,Z3385⟩,⟨(R u71 Z726 71),Z1820,(R u57 Z2497 57),Z3760⟩,⟨Z1057,Z2011,(R (R Z2748 u113 113) u125 125),(R Z3909 u91 91)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4027,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1430,Z2266,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z578 u92 92),Z4113,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1696,Z2398,Z3524⟩,⟨(R Z790 u96 96),Z1869,(R (R Z2591 u113 113) u122 122),Z3805⟩,⟨(R u70 Z1103 70),(R u57 Z2074 57),(R u56 Z2768 56),Z3934⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4046 u84 84),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1488,(R (R Z2327 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z625,Z4131,Z625,Z625⟩,Z1733,Z2422,Z3645⟩,⟨Z866,(R u6 Z1920 6),Z2649,Z3858⟩,⟨(R u71 Z1153 71),(R (R Z2167 u105 105) u122 122),(R u56 Z2809 56),Z3955⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),(R Z4065 u91 91),(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,Z1534,Z2348,Z3328⟩,⟨⟨(R u70 Z674 70),Z4151,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1769,(R Z2461 u64 64),Z3710⟩,⟨Z963,(R u7 Z1967 7),Z2676,Z3881⟩,⟨(R u121 (R u89 Z1260 89) 121),(R (R Z2222 u105 105) u123 123),(R Z2853 u120 120),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u89 Z1300 89),Z2227,(R u56 Z2865 56)⟩,⟨⟨Z434,(R Z4070 u91 91),Z434,Z434⟩,(R u32 Z1544 32),Z2359,Z3339⟩,⟨⟨Z686,Z4157,Z686,Z686⟩,Z1780,Z2471,Z3719⟩,⟨Z1022,(R u7 Z1978 7),(R (R Z2696 u84 84) u120 120),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4015 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 (R u28 Z1386 28) 32),Z2252,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z490,Z4089,Z490,Z490⟩,(R (R u32 Z1611 32) u64 64),Z2383,Z3413⟩,⟨Z735,Z1828,Z2541,Z3776⟩,⟨(R u6 Z1069 6),(R u56 Z2025 56),(R u56 Z2754 56),Z3918⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z4033 u84 84) u91 91),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u89 Z1459 89),Z2278,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z587,Z4118,Z587,Z587⟩,Z1710,Z2410,Z3593⟩,⟨(R u65 Z824 65),Z1886,(R Z2616 u59 59),Z3828⟩,⟨(R u7 Z1122 7),(R Z2138 u58 58),Z2788,Z3941⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4052,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1497 32),Z2332,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u6 Z641 6),Z4138,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1744,Z2430,Z3656⟩,⟨(R Z894 u84 84),(R u70 Z1941 70),(R u56 Z2654 56),Z3863⟩,⟨(R u56 Z1167 56),(R Z2191 u59 59),(R u56 Z2814 56),Z3962⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3987,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1321 u92 92) u122 122),Z2231,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z454,(R Z4075 u91 91),Z454,Z454⟩,Z1553,Z2363,Z3373⟩,⟨⟨(R u7 Z701 7),Z4165,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1794,Z2484,Z3735⟩,⟨Z1039,(R u71 Z1997 71),Z2703,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4020,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 Z1390 28),Z2257,Z3198⟩,⟨⟨(R Z521 u91 91),Z4105,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u1 Z1656 1),Z2387,Z3445⟩,⟨(R u32 Z755 32),Z1846,(R Z2567 u58 58),Z3784⟩,⟨(R u6 Z1077 6),(R Z2060 u120 120),Z2759,Z3924⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4038 u84 84),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1468,Z2304,Z3245⟩,⟨⟨(R Z601 u5 5),Z4123,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1721,Z2414,Z3620⟩,⟨(R u89 (R u65 Z835 65) 89),(R Z1900 u69 69),Z2630,Z3833⟩,⟨(R u7 Z1130 7),(R Z2143 u58 58),(R Z2801 u120 120),(R Z3945 u84 84)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4056,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1525,Z2339,Z3317⟩,⟨⟨(R u6 Z653 6),Z4142,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1751,Z2434,Z3666⟩,⟨Z907,(R u70 Z1949 70),(R u56 Z2659 56),Z3874⟩,⟨(R u56 (R u32 Z1178 32) 56),(R Z2195 u59 59),Z2843,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3999,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u28 Z1377 28),Z2235,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z463,Z4080,Z463,Z463⟩,(R (R Z1582 u91 91) u96 96),Z2368,Z3380⟩,⟨(R u71 Z720 71),Z1800,(R u57 Z2490 57),Z3757⟩,⟨(R Z1053 u69 69),(R u71 Z2003 71),(R Z2722 u61 61),(R Z3906 u84 84)⟩⟩,⟨⟨⟨Z161,Z4024,Z161,Z161⟩,(R u32 (R u28 Z1394 28) 32),Z2263,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z575,Z4110,Z575,Z575⟩,(R (R Z1687 u105 105) u113 113),Z2392,Z3495⟩,⟨Z778,Z1850,Z2586,Z3791⟩,⟨(R u70 Z1099 70),(R u57 Z2067 57),(R u56 Z2765 56),Z3928⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4042 u84 84),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1482 32),(R (R Z2323 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z616,Z4127,Z616,Z616⟩,Z1727,Z2419,Z3641⟩,⟨Z854,(R u6 Z1912 6),(R (R Z2646 u113 113) u123 123),Z3840⟩,⟨(R u71 Z1148 71),Z2161,Z2806,(R Z3950 u91 91)⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z4061,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R Z1530 u96 96),Z2343,Z3321⟩,⟨⟨(R u70 Z668 70),Z4147,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1760,(R Z2456 u64 64),Z3696⟩,⟨(R (R Z945 u84 84) u91 91),Z1958,(R u56 Z2665 56),Z3878⟩,⟨(R u121 (R u89 Z1249 89) 121),(R (R Z2219 u105 105) u123 123),Z2847,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4005,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u32 (R u28 Z1382 28) 32),Z2241,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z471,Z4084,Z471,Z471⟩,(R Z1586 u91 91),Z2377,Z3386⟩,⟨(R u71 Z727 71),Z1823,(R u57 Z2499 57),Z3761⟩,⟨(R u6 Z1060 6),Z2016,(R Z2750 u125 125),(R Z3910 u91 91)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4029,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1450 u25 25) u61 61),Z2268,Z3211⟩,⟨⟨(R Z579 u92 92),Z4114,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1701,Z2399,Z3574⟩,⟨(R u1 Z795 1),(R Z1875 u5 5),(R (R Z2592 u113 113) u122 122),Z3806⟩,⟨Z1105,(R u57 Z2076 57),Z2784,Z3935⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4047 u84 84),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1490,(R (R Z2328 u105 105) u125 125),Z3291⟩,⟨⟨(R Z627 u69 69),Z4132,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1736,Z2424,Z3651⟩,⟨Z878,(R u6 Z1923 6),Z2650,Z3859⟩,⟨(R u71 Z1155 71),(R (R Z2168 u105 105) u122 122),(R u56 Z2810 56),Z3956⟩⟩,⟨⟨⟨Z421,(R Z4066 u91 91),Z421,Z421⟩,(R u32 Z1535 32),Z2353,Z3331⟩,⟨⟨(R u70 Z676 70),Z4152,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1772,Z2464,Z3712⟩,⟨Z1004,(R u7 Z1968 7),Z2681,Z3882⟩,⟨(R u121 (R u89 Z1261 89) 121),Z2223,(R Z2854 u120 120),Z3978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1876667 ok1876667)
