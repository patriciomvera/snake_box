import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 14362484822) (lf 127005338427555) (lf 127005338427555)) (lf 1663171) (lf 123710025195727)) (node (node (lf 1695879) (lf 3506487) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (lf 129207314784459) (lf 129757741613220)) (node (node (lf 84628054252200188107210772) (lf 3391851) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 104465954168998) (lf 136354877866086) (lf 104465954168998) (lf 104465954168998)) (lf 1008921229322158224) (lf 8389500973)) (node (node (lf 2214846489) (lf 15033171973) (lf 2214846489) (lf 2214846489)) (lf 8389107757) (lf 123709622509781) (lf 8523849851))) (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 17046839422) (lf 101716168335497) (lf 101716168335497)) (lf 7822338331541218279556) (lf 9371950412022486253726)) (node (node (lf 1812111379) (lf 3391811) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 138550948364346) (lf 16040452267) (lf 16040452267)) (lf 6241755205) (lf 6913040457)) (node (node (lf 837756402579759250) (lf 3408249) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 1531272257522401300) (lf 8523735147)) (node (node (lf 2886000675) (lf 1187975) (lf 2886000675) (lf 2886000675)) (lf 1135011022027194524) (lf 14832853147) (lf 141304224653533))) (node (node (node (lf 1368199) (lf 3195163) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 98967321215016) (lf 102815948431523) (lf 102815948431523)) (lf 127008023060679) (lf 141302345490593)) (node (node (lf 46732801187861) (lf 3342673) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 126458065109076) (lf 3557187619) (lf 3557187619)) (lf 6376005711) (lf 598057)) (node (node (lf 12684861595) (lf 3383707) (lf 12684861595) (lf 12684861595)) (lf 136351858475176) (lf 1540279456911376406) (lf 131407411994799)) (node (node (lf 88255274378863047984037892) (lf 14362402902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309487) (lf 12839492374438441746460) (lf 14093884496544365527102))) (node (node (node (lf 1286277) (lf 3408169) (lf 1286277) (lf 1286277)) (node (lf 7315267629) (lf 109963242962996) (lf 7315267629) (lf 7315267629)) (lf 114912455614601) (lf 7181492323)) (node (node (lf 47832446984211) (lf 3277151) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464596172608667668) (lf 15705260138) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714439) (lf 131407411765419)) (node (node (lf 6375596059) (lf 11274616837) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 53332287348809) (lf 892977)) (node (node (lf 30239321546787) (lf 17046757502) (lf 30239321546787) (lf 30239321546787)) (lf 1441185969646010416) (lf 8265136760400524181660) (lf 141304291852512)))) (node (node (node (node (lf 548899) (lf 3227913) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 15033573472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042021443) (lf 140202833862871)) (node (node (lf 927837191354318982) (lf 3440955) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (lf 129207314768067) (lf 6912794663)) (node (node (lf 1269787) (lf 3408241) (lf 1269787) (lf 1269787)) (node (lf 104465886920854) (lf 138554169589866) (lf 104465886920854) (lf 104465886920854)) (lf 1745043) (lf 130307900350637)) (node (node (lf 6509830173) (lf 15435874309) (lf 6509830173) (lf 6509830173)) (lf 95509714816837451367415836) (lf 136904298930391) (lf 8523833403))) (node (node (node (lf 565253) (lf 3227925) (lf 565253) (lf 565253)) (node (lf 828755251310133384) (lf 12482723864) (lf 828755251310133384) (lf 828755251310133384)) (lf 1630279) (lf 53332690051105)) (node (node (lf 10403094675) (lf 3342661) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 14631370824) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758980293) (lf 843817)) (node (node (lf 2214830107) (lf 3506553) (lf 2214830107) (lf 2214830107)) (lf 66524279119913) (lf 14564368533) (lf 7449927759)) (node (node (lf 6644129827) (lf 11275395112) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 122610245001371) (lf 140754468831452))) (node (node (node (lf 79791760605864921497911300) (lf 3211553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361715875) (lf 116559507521576) (lf 129204361715875) (lf 129204361715875)) (lf 7896134315035445444742) (lf 141302345474209)) (node (node (lf 99516339626131) (lf 3473749) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405331) (lf 139652204838996) (lf 3691405331) (lf 3691405331)) (lf 6375989319) (lf 59930565173291)) (node (node (lf 14832378013) (lf 3506559) (lf 14832378013) (lf 14832378013)) (lf 94902964506261946789871642) (lf 14564384919) (lf 140203773452463)) (node (node (lf 99517413499043) (lf 15033491552) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 123709890977949) (lf 140203773386943))) (node (node (node (lf 918828892453732484) (lf 3244331) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686315) (lf 123157382692916) (lf 11879686315) (lf 11879686315)) (lf 119310502109321) (lf 7181459491)) (node (node (lf 84023517546408279781031942) (lf 3408225) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103366442524820) (lf 125359358771296) (lf 103366442524820) (lf 103366442524820)) (lf 5436465229) (lf 130857655943338)) (node (node (lf 10805829787) (lf 12214255621) (lf 10805829787) (lf 10805829787)) (lf 4094124085) (lf 48934106505241) (lf 1007715)) (node (node (lf 56628540137507) (lf 11275477032) (lf 56628540137507) (lf 56628540137507)) (lf 1441184869865881632) (lf 9298167940976408625308) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 97926681079912863791333380) (lf 122610245099727)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 116560715481146) (lf 7449600047) (lf 7449600047)) (lf 1053962173398212802) (lf 131407143297191)) (node (node (lf 120407194837147) (lf 3539313) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813337) (lf 139654889193596) (lf 31339772813337) (lf 31339772813337)) (lf 1794243) (lf 139104127590573)) (node (node (lf 88521290514576) (lf 16643981317) (lf 88521290514576) (lf 88521290514576)) (lf 139100906021037) (lf 136903762026697) (lf 68727731888189))) (node (node (node (lf 1613957) (lf 3277079) (lf 1613957) (lf 1613957)) (node (lf 32438747504683) (lf 1785880) (lf 32438747504683) (lf 32438747504683)) (lf 56630687883331) (lf 12986944728738600517712)) (node (node (lf 1269907) (lf 3342663) (lf 1269907) (lf 1269907)) (node (lf 3288703017) (lf 128656283091016) (lf 3288703017) (lf 3288703017)) (lf 14832771277) (lf 991333)) (node (node (lf 2214830101) (lf 3375485) (lf 2214830101) (lf 2214830101)) (lf 8120639513) (lf 119311307415701) (lf 69826438324327)) (node (node (lf 93469629776035) (lf 12214919222) (lf 93469629776035) (lf 93469629776035)) (lf 8523341879) (lf 53332555767885) (lf 2089087))) (node (node (node (lf 368657) (lf 3178789) (lf 368657) (lf 368657)) (node (lf 1053937981860438178) (lf 125355600674856) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120453701) (lf 9445746397716005191840)) (node (node (lf 954848892909928580) (lf 3408215) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33538661834789) (lf 126458199326806) (lf 33538661834789) (lf 33538661834789)) (lf 14027448523) (lf 109412288176133265261609002)) (node (node (lf 8117414157133615939732) (lf 1089543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178115550791936065562) (lf 14430036119) (lf 1144045712696787118)) (node (node (lf 125905692598437) (lf 15436144742) (lf 125905692598437) (lf 125905692598437)) (lf 1144019321196298414) (lf 123709890928845) (lf 1153061708313116862))) (node (node (node (lf 385055) (lf 3375413) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 136351522422836) (lf 11879686309) (lf 11879686309)) (lf 972888033719779464) (lf 59930162520101)) (node (node (lf 819742003734659206) (lf 3539297) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (lf 6510223433) (lf 7315742797)) (node (node (lf 10671579287) (lf 13422362629) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 53332287332377) (lf 2039929)) (node (node (lf 88859811120685952352403462) (lf 12215001142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5033746499) (lf 53332690001951) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 16644186232) (lf 2751782921) (lf 2751782921)) (lf 125908377182403) (lf 140202699579599)) (node (node (lf 1450129) (lf 3473729) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 125356808634426) (lf 12819243183) (lf 12819243183)) (lf 7315497035) (lf 130857387475110)) (node (node (lf 102815008776339) (lf 3506547) (lf 102815008776339) (lf 102815008776339)) (lf 8120639543) (lf 51133264076821) (lf 1135037413930401964)) (node (node (lf 2617548835) (lf 17046683653) (lf 2617548835) (lf 2617548835)) (lf 851282596235411612) (lf 1117012018962530504) (lf 1711436586065559612))) (node (node (node (lf 319495) (lf 3473689) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 15704342552) (lf 58827831861283) (lf 58827831861283)) (lf 118210990497987) (lf 12986944727638820388896)) (node (node (lf 46732801122323) (lf 3342667) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318457409680) (lf 117661971955796) (lf 97318457409680) (lf 97318457409680)) (lf 15906611405) (lf 8120999977)) (node (node (lf 6241361941) (lf 3473789) (lf 6241361941) (lf 6241361941)) (lf 136901614297257) (lf 52232641372183) (lf 69826438291535)) (node (node (lf 29140078370853) (lf 13422878792) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 68725987057693) (lf 1720444884832075838))) (node (node (node (lf 9887797121271134814212) (lf 3162407) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3020251173) (lf 138549740404776) (lf 3020251173) (lf 3020251173)) (lf 114912455614661) (lf 6913040483)) (node (node (lf 47830433718291) (lf 3539287) (lf 47830433718291) (lf 47830433718291)) (node (lf 11363464596172608782372) (lf 139652339056726) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13893198023) (lf 109412288176132714901618730)) (node (node (lf 4228128799) (lf 1089553) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 53332287348821) (lf 909393)) (node (node (lf 8412490009117514285188) (lf 16644104312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228358193) (lf 139103322218653) (lf 141304358969569))) (node (node (node (lf 1433745) (lf 3522869) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 109963377180726) (lf 15906218149) (lf 15906218149)) (lf 1486230763086635074) (lf 130307497435301)) (node (node (lf 31337759301653) (lf 3424615) (lf 31337759301653) (lf 31337759301653)) (node (lf 11437233557518980268054) (lf 136354743648356) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 123709085573321) (lf 68726792478765)) (node (node (lf 14966579351) (lf 14362001413) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 66526963769417) (lf 17181909176)) (node (node (lf 100617059377319) (lf 13422960712) (lf 100617059377319) (lf 100617059377319)) (lf 13624713411) (lf 69825364418591) (lf 3416479))))) (node (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 1785873) (lf 127005875298467) (lf 127005875298467)) (lf 1613893) (lf 140202833862875)) (node (node (lf 1433759) (lf 3522871) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (lf 120410416439491) (lf 129757741613220)) (node (node (lf 84628054252196339615170568) (lf 3441003) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 104465954168982) (lf 138553901154406) (lf 104465954168982) (lf 104465954168982)) (lf 1761493) (lf 68726792429613)) (node (node (lf 53328528793625) (lf 15033475168) (lf 53328528793625) (lf 53328528793625)) (lf 8389107741) (lf 119311441764553) (lf 8389615723))) (node (node (node (lf 73733) (lf 3326223) (lf 73733) (lf 73733)) (node (lf 101716168319113) (lf 11274616856) (lf 101716168319113) (lf 101716168319113)) (lf 8412634141899923931268) (lf 1843297)) (node (node (lf 1812127763) (lf 3424579) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 139650460008506) (lf 12819226791) (lf 12819226791)) (lf 7315497029) (lf 6913040425)) (node (node (lf 981871590655615122) (lf 3424633) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639449) (lf 1531274456545656852) (lf 7449960527)) (node (node (lf 3422871587) (lf 196615) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 121510733373595) (lf 141304224653501))) (node (node (node (lf 1630343) (lf 3244315) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 100066832859176) (lf 129204227498147) (lf 129204227498147)) (lf 127007486173379) (lf 141302345474265)) (node (node (lf 83417800140907063963435012) (lf 3375445) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 128657088397396) (lf 3557187603) (lf 3557187603)) (lf 7449747535) (lf 8120770601)) (node (node (lf 14832345243) (lf 3408255) (lf 14832345243) (lf 14832345243)) (lf 136351858458792) (lf 12617996333166656798742) (lf 140203773485263)) (node (node (lf 95119098552483) (lf 1785863) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 123709890978005) (lf 141304358887647))) (node (node (node (lf 1417373) (lf 3457321) (lf 1417373) (lf 1417373)) (node (lf 4094009381) (lf 116560312827956) (lf 4094009381) (lf 4094009381)) (lf 119310502125705) (lf 6913024067)) (node (node (lf 47832447049751) (lf 3318163) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447589) (lf 16644784248) (lf 103916265447589) (lf 103916265447589)) (lf 16040845519) (lf 130857723322570)) (node (node (lf 4228112407) (lf 11275378728) (lf 4228112407) (lf 4228112407)) (lf 103366643761306) (lf 66526963769431) (lf 7315529777)) (node (node (lf 30239724216359) (lf 196625) (lf 30239724216359) (lf 30239724216359)) (lf 1441185969646010400) (lf 9298167940976811344028) (lf 141304157634784)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326217) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322021408760414342) (lf 15301640209) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 46734412161093) (lf 123710025162911)) (node (node (lf 1187857) (lf 3522875) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 138550679928886) (lf 7449468971) (lf 7449468971)) (lf 981897982156300482) (lf 61029808365607)) (node (node (lf 1270031589472165906) (lf 3457393) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1515577) (lf 139653681234026) (lf 1515577) (lf 1515577)) (lf 1794263) (lf 139104127639757)) (node (node (lf 6509830169) (lf 15436128358) (lf 6509830169) (lf 6509830169)) (lf 103916399665325) (lf 136903762043081) (lf 8255266875))) (node (node (node (lf 1122437) (lf 3277077) (lf 1122437) (lf 1122437)) (node (lf 828759099802173576) (lf 13422362648) (lf 828759099802173576) (lf 828759099802173576)) (lf 47834058006599) (lf 53332690018337)) (node (node (lf 1220755) (lf 3162439) (lf 1220755) (lf 1220755)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (lf 14832738507) (lf 8121016393)) (node (node (lf 1946378261) (lf 3539321) (lf 1946378261) (lf 1946378261)) (lf 66524279119897) (lf 14832804037) (lf 7449927727)) (node (node (lf 11208532131) (lf 12080021511) (lf 11208532131) (lf 11208532131)) (lf 8523341883) (lf 14698504347) (lf 140754468831420))) (node (node (node (lf 756683911430455428) (lf 3244321) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167055019) (lf 117659019165736) (lf 129205167055019) (lf 129205167055019)) (lf 8486466154191170060422) (lf 141302345375905)) (node (node (lf 117110136283283) (lf 3490133) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840803) (lf 14631485526) (lf 3959840803) (lf 3959840803)) (lf 7449731143) (lf 61030076801099)) (node (node (lf 12684861589) (lf 3539327) (lf 12684861589) (lf 12684861589)) (lf 94905178124558541550665770) (lf 122610110881991) (lf 1144045712696983758)) (node (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833775) (lf 139103053766869) (lf 140754603065566))) (node (node (node (lf 253969) (lf 3260715) (lf 253969) (lf 253969)) (node (lf 11611234469) (lf 125356405981236) (lf 11611234469) (lf 11611234469)) (lf 972891882211819716) (lf 106993846205060452603936802)) (node (node (lf 100615985488019) (lf 3440993) (lf 100615985488019) (lf 100615985488019)) (node (lf 101167217803412) (lf 126458870415456) (lf 101167217803412) (lf 101167217803412)) (lf 53331750412361) (lf 1941613)) (node (node (lf 10805829783) (lf 12214902838) (lf 10805829783) (lf 10805829783)) (lf 4094124077) (lf 66526426882073) (lf 1007667)) (node (node (lf 56628540203047) (lf 12080021521) (lf 56628540203047) (lf 56628540203047)) (lf 4765294659) (lf 1826911) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 15704342545) (lf 26940786663461) (lf 26940786663461)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 663569) (lf 3375425) (lf 663569) (lf 663569)) (node (lf 91277957943850287122169894) (lf 117660227125306) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1679437) (lf 15973802182)) (node (node (lf 102814874558611) (lf 3359091) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136309) (lf 1794195) (lf 1135037413930598604)) (node (node (lf 123156108132496) (lf 16644087928) (lf 123156108132496) (lf 123156108132496)) (lf 139100906021021) (lf 136904298930377) (lf 68726792364093))) (node (node (node (lf 1105927) (lf 3375385) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 15033171992) (lf 58827831877675) (lf 58827831877675)) (lf 56630687948871) (lf 12986944728738600517664)) (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (node (lf 401453) (lf 136352864600136) (lf 401453) (lf 401453)) (lf 15906513101) (lf 827465)) (node (node (lf 4093911069) (lf 3391869) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 990910679573102740) (lf 61030076833839)) (node (node (lf 1351717) (lf 12482723847) (lf 1351717) (lf 1351717)) (lf 8523341871) (lf 68725987057749) (lf 69827243532351))) (node (node (node (lf 630801) (lf 3195173) (lf 630801) (lf 630801)) (node (lf 1053944579064430763) (lf 126455112319016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 40136939708425) (lf 9445746397716005126304)) (node (node (lf 954862087049461892) (lf 3424599) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538661834773) (lf 128657222615126) (lf 33538661834773) (lf 33538661834773)) (lf 14027448519) (lf 109411845445267746617638954)) (node (node (lf 1302559) (lf 1106053) (lf 1302559) (lf 1302559)) (lf 94905178124557991190806554) (lf 122609976533143) (lf 1144045712428351662)) (node (node (lf 125906229469349) (lf 15704342535) (lf 125906229469349) (lf 125906229469349)) (lf 1144019321196298398) (lf 139103322218709) (lf 140203706269886))) (node (node (node (lf 647215) (lf 3391797) (lf 647215) (lf 647215)) (node (lf 12685025453) (lf 138550545711156) (lf 12685025453) (lf 12685025453)) (lf 972891882211819656) (lf 55531981545509)) (node (node (lf 963857191810515078) (lf 3228003) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 30239992635415) (lf 139653010145376) (lf 30239992635415) (lf 30239992635415)) (lf 101553310987325458780586000) (lf 7315742765)) (node (node (lf 12819095707) (lf 13422862408) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 66526426865737) (lf 206716306915384)) (node (node (lf 96218610196643) (lf 12482723857) (lf 96218610196643) (lf 96218610196643)) (lf 6644359235) (lf 69825498701903) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 2751766537) (lf 16912449553) (lf 2751766537) (lf 2751766537)) (lf 125907840344261) (lf 140202699579551)) (node (node (lf 1712273) (lf 3506497) (lf 1712273) (lf 1712273)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (lf 5436448837) (lf 130857387475110)) (node (node (lf 120407194820755) (lf 3539315) (lf 120407194820755) (lf 120407194820755)) (lf 31339772715033) (lf 51132995510293) (lf 1135037413527748780)) (node (node (lf 2885984291) (lf 17046741118) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913260) (lf 14967087323) (lf 14020088513050138345532))) (node (node (node (lf 581639) (lf 3490073) (lf 581639) (lf 581639)) (node (lf 10994520702001000833058) (lf 16643981336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007083520195) (lf 141302345490653)) (node (node (lf 29139004497941) (lf 3490127) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318323159184) (lf 14631469140) (lf 97318323159184) (lf 97318323159184)) (lf 8707854109071898132676) (lf 6778593321)) (node (node (lf 6241624093) (lf 3506557) (lf 6241624093) (lf 6241624093)) (lf 136901614280873) (lf 1540282755513507910) (lf 69826438291503)) (node (node (lf 55528894308389) (lf 14227767303) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 68725718556749) (lf 1720444884831944766))) (node (node (node (lf 1286289) (lf 3211559) (lf 1286289) (lf 1286289)) (node (lf 7315234859) (lf 139649252048936) (lf 7315234859) (lf 7315234859)) (lf 119310502125765) (lf 7181475939)) (node (node (lf 30238650343447) (lf 3178845) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363464596172608782356) (lf 15034171488) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966972619) (lf 131407546245323)) (node (node (lf 6375612447) (lf 1187973) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 48934106603593) (lf 909361)) (node (node (lf 8412526040113556504708) (lf 16912449543) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228358177) (lf 139103053717709) (lf 141304224751841))) (node (node (node (lf 1695889) (lf 3359031) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 116560447045686) (lf 15906349229) (lf 15906349229)) (lf 1486246156383649867) (lf 15839568068)) (node (node (lf 48930482233367) (lf 3457383) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437260579666835849238) (lf 138553766936676) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 123709085556937) (lf 8389501029)) (node (node (lf 14966841503) (lf 14362386518) (lf 14966841503) (lf 14966841503)) (lf 4094074925) (lf 53332287234073) (lf 140754200232120)) (node (node (lf 127005338443943) (lf 14227767313) (lf 127005338443943) (lf 127005338443943)) (lf 1614019) (lf 12913153249393488019486) (lf 3449251))))) (node (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 1786001) (lf 127005875364007) (lf 127005875364007)) (lf 46734143692867) (lf 123710025195679)) (node (node (lf 1695903) (lf 3359035) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (lf 129206509461699) (lf 1892455)) (node (node (lf 84628054252200188107210760) (lf 3457387) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101167352037526) (lf 139653412798566) (lf 101167352037526) (lf 101167352037526)) (lf 1794261) (lf 139104127639781)) (node (node (lf 6509830175) (lf 15301640197) (lf 6509830175) (lf 6509830175)) (lf 68723570810925) (lf 136903762043093) (lf 8389615675))) (node (node (node (lf 172037) (lf 3178773) (lf 172037) (lf 172037)) (node (lf 828759099802173604) (lf 12080021528) (lf 828759099802173604) (lf 828759099802173604)) (lf 8412670170696942895236) (lf 53332690051161)) (node (node (lf 3422740499) (lf 3178821) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 116561655005256) (lf 16040452263) (lf 16040452263)) (lf 7315628109) (lf 991335)) (node (node (lf 981886983952621714) (lf 3449251) (lf 981886983952621714) (lf 981886983952621714)) (lf 8120639541) (lf 12544200349672429617172) (lf 7449960495)) (node (node (lf 6644097059) (lf 1105944) (lf 6644097059) (lf 6644097059)) (lf 4228341815) (lf 14967070923) (lf 141304224522429))) (node (node (node (lf 1122313) (lf 3277083) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 102265856147496) (lf 129205167038635) (lf 129205167038635)) (lf 127008023044291) (lf 123709890961569)) (node (node (lf 83418980732527781374738436) (lf 3391829) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 136353669906516) (lf 3959873587) (lf 3959873587)) (lf 5302214727) (lf 13282196221107966115880)) (node (node (lf 10805813397) (lf 3441023) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 1540282755446259734) (lf 140203773485231)) (node (node (lf 99517145063587) (lf 1785991) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866551) (lf 123709890977997) (lf 141304358887615))) (node (node (node (lf 1679517) (lf 3162411) (lf 1679517) (lf 1679517)) (node (lf 7315234853) (lf 117659824472116) (lf 7315234853) (lf 7315234853)) (lf 119311039013061) (lf 6913024035)) (node (node (lf 84022336846697872777953286) (lf 3342687) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 16913219708) (lf 101716973625493) (lf 101716973625493)) (lf 8781650092566125297862) (lf 130857723322538)) (node (node (lf 6375596055) (lf 12080021509) (lf 6375596055) (lf 6375596055)) (lf 104466155389082) (lf 53332287348761) (lf 663601)) (node (node (lf 56628540153895) (lf 1187864) (lf 56628540153895) (lf 56628540153895)) (lf 1441185969645944864) (lf 9298167940976811278492) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447494) (lf 15302008932) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55531042054213) (lf 140202833862863)) (node (node (lf 139273) (lf 3178813) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 139650191573046) (lf 4228243495) (lf 4228243495)) (lf 1053955576194228418) (lf 61029808136231)) (node (node (lf 87421711769747) (lf 3482023) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825655861) (lf 138555109113976) (lf 3825655861) (lf 3825655861)) (lf 1761475) (lf 139104127639725)) (node (node (lf 87046200935750735069642768) (lf 15704342533) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665309) (lf 123709622493385) (lf 2072701))) (node (node (node (lf 1220741) (lf 3211543) (lf 1220741) (lf 1220741)) (node (lf 828759099802157192) (lf 14227767320) (lf 828759099802157192) (lf 828759099802157192)) (lf 56630687899719) (lf 53332555800609)) (node (node (lf 10403111059) (lf 3211591) (lf 10403111059) (lf 10403111059)) (node (lf 3288719401) (lf 125357748158536) (lf 3288719401) (lf 3288719401)) (lf 15906480331) (lf 8121016361)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 3825541145) (lf 14832803989) (lf 8523735119)) (node (node (lf 11476967587) (lf 12080701492) (lf 11476967587) (lf 11476967587)) (lf 4228309039) (lf 999920078253801626) (lf 140754468700348))) (node (node (node (lf 900799099506311300) (lf 3277089) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167022243) (lf 14631108648) (lf 129205167022243) (lf 129205167022243)) (lf 8486466157489704943750) (lf 9445746397716005191888)) (node (node (lf 117110136348821) (lf 3539285) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 123159664394326) (lf 3959840787) (lf 3959840787)) (lf 7449862223) (lf 61030076801067)) (node (node (lf 14832345237) (lf 57349) (lf 14832345237) (lf 14832345237)) (lf 94905178124558541550665754) (lf 14967038151) (lf 1144045712696983726)) (node (node (lf 125906229436579) (lf 15301927012) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833759) (lf 139103053766861) (lf 140754603065534))) (node (node (node (lf 385041) (lf 3309867) (lf 385041) (lf 385041)) (node (lf 12684992683) (lf 126455917625396) (lf 12684992683) (lf 12684992683)) (lf 7969930299079227113608) (lf 1876069)) (node (node (lf 118209782145171) (lf 3490145) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366241058964) (lf 128657893703776) (lf 103366241058964) (lf 103366241058964)) (lf 6510223439) (lf 7315742821)) (node (node (lf 12819112095) (lf 12482723845) (lf 12819112095) (lf 12819112095)) (lf 4094124061) (lf 53332287332425) (lf 811059)) (node (node (lf 88858040197222780681601030) (lf 12080783412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033730115) (lf 53332690001999) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 15704662122) (lf 2751782949) (lf 2751782949)) (lf 125907571876035) (lf 140202699612367)) (node (node (lf 1187977) (lf 3408193) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 14631256122) (lf 11879702699) (lf 11879702699)) (lf 5167996997) (lf 15973802150)) (node (node (lf 120407060603027) (lf 3391859) (lf 120407060603027) (lf 120407060603027)) (lf 3825655849) (lf 981902380739608722) (lf 1135037413930598572)) (node (node (lf 123156108116112) (lf 16912449541) (lf 123156108116112) (lf 123156108116112)) (lf 139100905971885) (lf 1008925627905638600) (lf 1711436586065690716))) (node (node (node (lf 73735) (lf 3408153) (lf 73735) (lf 73735)) (node (lf 32438747488291) (lf 15301640216) (lf 32438747488291) (lf 32438747488291)) (lf 98531217785703672605851654) (lf 12986944728738600452128)) (node (node (lf 29138736029715) (lf 3162443) (lf 29138736029715) (lf 29138736029715)) (node (lf 401449) (lf 138551887888456) (lf 401449) (lf 401449)) (lf 14832738501) (lf 827433)) (node (node (lf 6241394717) (lf 3416479) (lf 6241394717) (lf 6241394717)) (lf 101717107974313) (lf 1761367) (lf 69826438324303)) (node (node (lf 29139809902627) (lf 12483354682) (lf 29139809902627) (lf 29139809902627)) (lf 8523341855) (lf 53332555767837) (lf 69826438225983))) (node (node (node (lf 368669) (lf 3227941) (lf 368669) (lf 368669)) (node (lf 1417261) (lf 128654135607336) (lf 1417261) (lf 1417261)) (lf 4899528713) (lf 9445746397715736690848)) (node (node (lf 1237015) (lf 3473751) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 136353804124246) (lf 29140480991253) (lf 29140480991253)) (lf 14966989007) (lf 109412288176133265261412394)) (node (node (lf 2214846491) (lf 139269) (lf 2214846491) (lf 2214846491)) (lf 105016045559979) (lf 999917878962077846) (lf 909421)) (node (node (lf 125906229502117) (lf 15704580202) (lf 125906229502117) (lf 125906229502117)) (lf 1144019321196232862) (lf 123709890928797) (lf 141304359002361))) (node (node (node (lf 9961593105864873607174) (lf 3424565) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 139650057355316) (lf 15906250925) (lf 15906250925)) (lf 972891882211803272) (lf 6778560549)) (node (node (lf 963870385950048390) (lf 3424613) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437260579666835947558) (lf 126459138850916) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 114912858317001) (lf 68726792478821)) (node (node (lf 14966579355) (lf 14227767301) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 48933972287513) (lf 141303956054201)) (node (node (lf 100616656707747) (lf 12483436602) (lf 100616656707747) (lf 100616656707747)) (lf 11880144576919061954627) (lf 69825498701855) (lf 3326211)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 16912621692) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125908377215173) (lf 8265145767599913156766)) (node (node (lf 1204243) (lf 3522881) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (lf 6241787981) (lf 843877)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136297) (lf 1531274456747122756) (lf 1957999)) (node (node (lf 3422855203) (lf 1187847) (lf 3422855203) (lf 3422855203)) (lf 1135011022429913244) (lf 122610379350171) (lf 14020088513050138345532))) (node (node (node (lf 1122439) (lf 3522841) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616866) (lf 16912449560) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393167559) (lf 141302345490649)) (node (node (lf 46731190542357) (lf 3178833) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 123159530176596) (lf 3691421747) (lf 3691421747)) (lf 1695823) (lf 991305)) (node (node (lf 10805813403) (lf 3539325) (lf 10805813403) (lf 10805813403)) (lf 101717040857256) (lf 12617996333166656798742) (lf 140203773485287)) (node (node (lf 55528894341157) (lf 14228185172) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 68725718556701) (lf 14093884496544365527102))) (node (node (node (lf 1417361) (lf 3227943) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 100067638165556) (lf 3288703013) (lf 3288703013)) (lf 110514274869385) (lf 6778806339)) (node (node (lf 47830836387863) (lf 3277149) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363446580124630417428) (lf 15302606948) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714443) (lf 131407546245291)) (node (node (lf 2080595991) (lf 196613) (lf 2080595991) (lf 2080595991)) (lf 104466222637226) (lf 66526426882133) (lf 7449747505)) (node (node (lf 8412526040113757855876) (lf 16912539772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228259873) (lf 139103053717661) (lf 141304291885304))) (node (node (node (lf 1302663) (lf 3408183) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 15839568036)) (node (node (lf 48932092846103) (lf 3211625) (lf 48932092846103) (lf 48932092846103)) (node (lf 11437260579116744491030) (lf 139653278580836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 941365585509941392) (lf 7315693645)) (node (node (lf 8191210140627843104918) (lf 1785861) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074909) (lf 66526963769369) (lf 16711876792)) (node (node (lf 127005875314855) (lf 14228267092) (lf 127005875314855) (lf 127005875314855)) (lf 13624729795) (lf 12913288357932668928030) (lf 3482023))))) (node (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 6715398561535624495238) (lf 15033171985) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 46734412128323) (lf 123710025162959)) (node (node (lf 1695919) (lf 3391803) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 128655075131446) (lf 3154468903) (lf 3154468903)) (lf 129207314800843) (lf 6913024071)) (node (node (lf 84628054252200188107194376) (lf 3285391) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 855785096552431766) (lf 136355146301546) (lf 855785096552431766) (lf 855785096552431766)) (lf 1745091) (lf 130307900350669)) (node (node (lf 2214830105) (lf 15301910628) (lf 2214830105) (lf 2214830105)) (lf 68723570810909) (lf 123709622509769) (lf 8523833451))) (node (node (node (lf 303109) (lf 3195157) (lf 303109) (lf 303109)) (node (lf 792726454291169416) (lf 12214255640) (lf 792726454291169416) (lf 792726454291169416)) (lf 8412670172895966150788) (lf 53332690051153)) (node (node (lf 10134659219) (lf 3227973) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 117661166649416) (lf 16040583343) (lf 16040583343)) (lf 14027432139) (lf 843849)) (node (node (lf 1286173) (lf 3473785) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 14564368581) (lf 8523735143)) (node (node (lf 3422904355) (lf 11274616839) (lf 3422904355) (lf 3422904355)) (lf 4228341807) (lf 14967070875) (lf 139104127525053))) (node (node (node (lf 40134926082057) (lf 3178785) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082649251) (lf 109962437656616) (lf 102816082649251) (lf 102816082649251)) (lf 127008023109831) (lf 141302345474257)) (node (node (lf 83418980840616371454885892) (lf 3424597) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3691405347) (lf 138552693194836) (lf 3691405347) (lf 3691405347)) (lf 6375989323) (lf 1925227)) (node (node (lf 12684894365) (lf 3473791) (lf 12684894365) (lf 12684894365)) (lf 33539064487979) (lf 14564384967) (lf 140203773452495)) (node (node (lf 125905424130211) (lf 15033171975) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 139103322218715) (lf 141304358756543))) (node (node (node (lf 1679533) (lf 3195179) (lf 1679533) (lf 1679533)) (node (lf 7315365933) (lf 14631206964) (lf 7315365933) (lf 7315365933)) (lf 114912455598217) (lf 7181459523)) (node (node (lf 84023517438318590189256710) (lf 3375457) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366442524836) (lf 17047437438) (lf 103366442524836) (lf 103366442524836)) (lf 1712209) (lf 129758144315562)) (node (node (lf 6375858207) (lf 12080685108) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 66526426882121) (lf 1657385143260282928)) (node (node (lf 30239724199971) (lf 11274616849) (lf 30239724199971) (lf 30239724199971)) (lf 1441185969377509408) (lf 9298154428528259072156) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 15435874321) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042086981) (lf 140202833862815)) (node (node (lf 270353) (lf 3277117) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 109963645616186) (lf 7449468967) (lf 7449468967)) (lf 1053962173263995074) (lf 13208364209366475784230)) (node (node (lf 102815008792731) (lf 3506545) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772813353) (lf 139654620758136) (lf 31339772813353) (lf 31339772813353)) (lf 1761427) (lf 139104127590605)) (node (node (lf 123705863954589) (lf 15704563818) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021045) (lf 136904298930389) (lf 68727732019293))) (node (node (node (lf 1351813) (lf 3227927) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 14362001432) (lf 1400875) (lf 1400875)) (lf 47834057990211) (lf 53332555735073)) (node (node (lf 1237139) (lf 3227975) (lf 1237139) (lf 1237139)) (node (lf 401455) (lf 126457259802696) (lf 401455) (lf 401455)) (lf 14027432133) (lf 6912811049)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (lf 8120639529) (lf 121510599237829) (lf 8523735087)) (node (node (lf 11476983971) (lf 12214255623) (lf 11476983971) (lf 11476983971)) (lf 4228309023) (lf 1810525) (lf 139104060407996))) (node (node (node (lf 237585) (lf 3293473) (lf 237585) (lf 237585)) (node (lf 837765199746654370) (lf 123156577386536) (lf 837765199746654370) (lf 837765199746654370)) (lf 1646665) (lf 8302034753247350751392)) (node (node (lf 810733704834072708) (lf 3359063) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482805) (lf 125358687682646) (lf 1482805) (lf 1482805)) (lf 100949364644900102929465414) (lf 109412288176133265261609034)) (node (node (lf 14832607389) (lf 1105925) (lf 14832607389) (lf 14832607389)) (lf 94905178124558541550600218) (lf 14967038103) (lf 1076488969238724782)) (node (node (lf 99517413531813) (lf 15435874311) (lf 99517413531813) (lf 99517413531813)) (lf 860289795624386718) (lf 139103053766813) (lf 140754602934462))) (node (node (node (lf 647185) (lf 3457327) (lf 647185) (lf 647185)) (node (lf 15906218155) (lf 128654940913716) (lf 15906218155) (lf 15906218155)) (lf 936859236700815496) (lf 59930162520133)) (node (node (lf 118209782210711) (lf 3514795) (lf 118209782210711) (lf 118209782210711)) (node (lf 846777897163456660) (lf 136354475212896) (lf 846777897163456660) (lf 846777897163456660)) (lf 6510223437) (lf 8389501035)) (node (node (lf 14966595743) (lf 12483338298) (lf 14966595743) (lf 14966595743)) (lf 8389107771) (lf 66526963769429) (lf 203417839222834)) (node (node (lf 88859811084653856798556166) (lf 12214255633) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6644342851) (lf 69825498701911) (lf 3260675)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 16643981329) (lf 26940786663433) (lf 26940786663433)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 1319057) (lf 3440961) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 123157785346106) (lf 11879702695) (lf 11879702695)) (lf 6241755211) (lf 15503769766)) (node (node (lf 120409073885339) (lf 3424627) (lf 120409073885339) (lf 120409073885339)) (lf 3825655833) (lf 1744981) (lf 1067481769849749676)) (node (node (lf 1335331) (lf 16912523388) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 1117015867454570708) (lf 1711436586065690684))) (node (node (node (lf 188423) (lf 3424537) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 15435874328) (lf 58827831894059) (lf 58827831894059)) (lf 113812943986883) (lf 12986944728738332016672)) (node (node (lf 46730922074131) (lf 3244363) (lf 46730922074131) (lf 46730922074131)) (node (lf 797232803100295312) (lf 139651399532616) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906480325) (lf 8121000009)) (node (node (lf 4093878293) (lf 3441021) (lf 4093878293) (lf 4093878293)) (lf 136901614297269) (lf 52232775720983) (lf 69826438324271)) (node (node (lf 55528894275619) (lf 13422362631) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705591) (lf 68725987057741) (lf 1720444884832075870))) (node (node (node (lf 630829) (lf 3309861) (lf 630829) (lf 630829)) (node (lf 3288703019) (lf 136350717116456) (lf 3288703019) (lf 3288703019)) (lf 99135164195684672269221896) (lf 9445746396616225063072)) (node (node (lf 30238247673875) (lf 3490135) (lf 30238247673875) (lf 30238247673875)) (node (lf 33538661720085) (lf 138552827412566) (lf 33538661720085) (lf 33538661720085)) (lf 16040730831) (lf 109412288167125515646877738)) (node (node (lf 2214846487) (lf 1187845) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 1777753) (lf 7449976881)) (node (node (lf 6641602578041397330052) (lf 16643981319) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019320927797406) (lf 139103322218701) (lf 141304359002337))) (node (node (node (lf 1302673) (lf 3506485) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 102266795671606) (lf 12684992677) (lf 12684992677)) (lf 1663051) (lf 13134568224772871192612)) (node (node (lf 18143619768341) (lf 3457381) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437260579666835947542) (lf 128658162139236) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 123709085573325) (lf 68726792478797)) (node (node (lf 12819095703) (lf 14228168788) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 66526426865689) (lf 17181909208)) (node (node (lf 127004935774371) (lf 13422362641) (lf 127004935774371) (lf 127004935774371)) (lf 13356277955) (lf 69825364418639) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716168335525) (lf 17046683665) (lf 101716168335525) (lf 101716168335525)) (lf 125908377247941) (lf 9371954918370892693662)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 136351925076026) (lf 12819226795) (lf 12819226795)) (lf 7315529805) (lf 8121016421)) (node (node (lf 120409073868947) (lf 3375481) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136281) (lf 1531274456747122708) (lf 7449960551)) (node (node (lf 6644080675) (lf 1105937) (lf 6644080675) (lf 6644080675)) (lf 1135011022429847708) (lf 14832853195) (lf 1711436585126035516))) (node (node (node (lf 1237127) (lf 3162395) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 17046683672) (lf 102816082665643) (lf 102816082665643)) (lf 127007486189767) (lf 141302345490641)) (node (node (lf 46732801155093) (lf 3211601) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (lf 5436465223) (lf 991273)) (node (node (lf 10537361557) (lf 3359103) (lf 10537361557) (lf 10537361557)) (lf 136351858475188) (lf 1540282755513507862) (lf 131407411994831)) (node (node (lf 88253503491431971867082756) (lf 14362001415) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672799) (lf 12839366271999003951132) (lf 1720444884026638398))) (node (node (node (lf 1679505) (lf 3309863) (lf 1679505) (lf 1679505)) (node (lf 4094042157) (lf 102266661453876) (lf 4094042157) (lf 4094042157)) (lf 119311039013063) (lf 6778806307)) (node (node (lf 47832447000599) (lf 3211615) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363464594523139899412) (lf 15436824678) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972615) (lf 130307900137643)) (node (node (lf 4228112411) (lf 1089560) (lf 4228112411) (lf 4228112411)) (lf 104466222637210) (lf 48934106603545) (lf 893009)) (node (node (lf 1368103) (lf 17046683655) (lf 1368103) (lf 1368103)) (lf 4094042145) (lf 9298167940976811344076) (lf 141304291885280))) (node (node (node (lf 1433735) (lf 3424567) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 14631223350) (lf 3288719403) (lf 3288719403)) (lf 120410282221763) (lf 15369535652)) (node (node (lf 48930482233365) (lf 3359083) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015777091751) (lf 128658296356966) (lf 105015777091751) (lf 105015777091751)) (lf 1008921229322190992) (lf 8389501005)) (node (node (lf 1318945) (lf 1785989) (lf 1318945) (lf 1318945)) (lf 8389107765) (lf 66526426767385) (lf 140754200232120)) (node (node (lf 100617059360931) (lf 14362001425) (lf 100617059360931) (lf 100617059360931)) (lf 1630403) (lf 123710025195735) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24bc4204c1d8b221df260dc1fd03a6262434e898498332edc3dd4c178a76132c3db4c158f0a1e044b683c51331304e19c8c11843a2582607c38f06bd303619c8302980b009c012837f05c221c44398c0510e9301e3ec8999180e30244ba8c0b8b1e1df2604c029004a1482603c8c3118a231c602c8030ff21fec49f8895126e1ee41f087570f2d0d6e4ab802106b5300e19b877898031d841f04bff83a619f25fec33706052fee01480250ee624843fc88c50a422fe64be850512e92fde1b7879897eb1a944c44bf38e2201a25f8c5b30a492fbe39687b697db25e4285897c97d724845f4c93512652f9e5da887097cb16143be4be3867207f41824be18e4e1ee25efc58b0eed2f765a9887097b716245ecc7d90eed2f5e3b98029004a24843fc88c5174f14845d34bd58e3a1a525e6cbcd05b12f4e19c830490f3200443c4bd18d4e25c25e7c803127e1ee25e6c8730ff22f2e490877297930cd41824bc78ffe232a5e2c18b13012f0e29088f7121a23225e0c2dd177f232c5dec8ef10ed2eee49a88c497730cec3be4bb7923e2ed64a0893e9767074c1734bb18eee2ebe3ec87db13321e044ca435b8f5a0d8c3d585d909720d6a5d6c58f0eed255649f880303e3247c3b9400192aa00044a6807503e2207442ec91d10b92eae1a58885900622125d4c027004a0b725d3c50312e9206e20e84748fd701d43f5881a974b1c143d54ba38b221dda3f5c7eb1082042a5d0c8d3173f24944a248af923a22ba5c4cb8910e52e7619b83049737110434b486b908a241c4354b99857e0dd416c4b97896a01a25c6c4ab17192e5615e893f128a200c3fd8871112621fc16d83e301ee0bda5c9c27f047522d61f6849508f2104445a892d11492e3e33f867d096e1082596c4e116592dfe3a484e101112dc612686e896bb196c37686d096a3196c37a86ce91ff24c44a088fe965b0a9c044435b84de01a211fcb5d15da2b6c5c781170f062bc43c38af316e208fc5bf8b930f5a1f54577876b1392260c5b0850b0f5e1f4c56683a3078a0d6c5968a81123e0c64401887b05ea2d440ef81b0971f2d74576878315e21e1c5798b71047e2dfc5c987ad0faa2bbc56d8769141227244c185ad06be0d8c5b0850b08ee2e3c11781af0f5e2b3426c86eb165a1a6c48f8aeb10061c7c5ca4b9396e208fc5bf8b5d15da1e1c579878315e22b6c50489c913060e4c1c88069172616b423e8b8f0fa52e4e5ae8aed16e208fc3c38af306ae1f4a5b8cadb0b4e2d74576878715e627245048adb16e20f1c4c18b61048e0d925c3c71f15d508fe5ae8aed0f0e2bcc4e48a0915b608fc5b8874915d61e0c5788b7f0f861eb41c98983072201a43d4870f170d2d1e0798308847f2dfc5ae8aed0f0e2bcc3c18af115b628244e4823f0f8a2e3c26e85ad06ae1eb211fcb5d15da1e1c579878315e208fc3a38aeb0f9e1f545a34b8d895a1ea211fcb5d15da1e1c579878315e21f3c3ea8aef17260e3c53483250f4608fc5048983072601a438e8b7f15b61da44e48b8d06ca16b45b085050a1608bc23b84a9035a2ca4340891f15d2200c3768b9591fe1b4a5c6cb5d15da1e1c5798b8d15b52e4e56d8a0913920d741af82a1172508fe5ae8aed0f062bc456d8a0913920e441ae835f047e2e4e08e8088972308fc1b04b8f87920f1c0444b8d9392282408e80890e922cda5c5c5a106bd2dfe5ae8aed0f062bc456d85cd1412260c2e78069072227245bf85a106c52e2649a8920970f1a745744b8581c603845c04b83946602fc53448fb921a23ea5c0c1e903d62cfe59f800a96ff09045b04b7d8166147a5bdc51d16f3100c33d4b5d96ba09344e4898316c22b6a5bbc0df05ed2dd65b488ce96e712e43714b718c2e18540444b6f8ff221cc16d4b6d8fd602e43f4800a96d3200c4614b57801606f45ab4b618a26144400f4b5f8b9a01a25aec9c914122d845798b6916ba1ba45af8adb090e02245b5c3c706c92da65b08af316be0f241b24b6787262d225b0cb5f1412260c3c08af116ce0d8c3c08af107262d825b3c6e716920e4c1b14b5f941227244c18b5f02822b6c08e8b6516ba2bcc3c08b6115e22d243734b658dca1ba413d84ad00d12d7e5af8983139228241ae817316ca1b9437484ad16ce007c56d8117090e01a40448279054606c25b3c48915b52d960b98a091392260c15380890e86137457986e70f022bc456d811716912d8e0ef81b303612d8650489830f022bc456d8391090201a25afc11f15b52d763a2874301112d6e40d880f80b21fac40747e58fca002a5acc00b16af01643f2892d10192d5648f8b53928221ea5a8ca09130609e4034870f16952d3e3ea87ca969b1f543e64b4b8d622ba25a4c70d0e1601a25a3c6a515dd2d161db87b896871bec5a0c37f0f2d2cfe03a87e9125e206a59ec81b00e92cee3ca8b398ff624da59bc6a515d52cd62208b3383ee1a5a598c441165f07f434b4b2d9392260c29a8b2d1652141c284801f0d621afc5748a4f038e1af433f841d15552cb61988a32965707141754b2996261dca593c3190ee52c963528a849647074c33f4b218d4a29b258dcb1916360c640e98b1f865e290a58ec6a515812c6e18582e716330c641928a5c962b2c5458bcaf90d3a2c0258ac6b10d4a2bd2589cb13162a2ae42b18abc962b15bc2ae8acc96272b1456a855915dd) (q (ReplayFast.packedGroup 6 0x155c35989f90b22330c4fe4cdb87622e7e17a8b9f10fd33663d1835c99af1c7434944538a82114c0814cd5830e02ec08047e9925e1fa2669c18b07d12d6e5ad807499a310a42a0426384c609741f44ccf81be0be2666c2bd05ed33164628cc499971b64368849908f133260c283af07cd331e19d822c998b06cc2ab8099012a1a7c3508675045a28644fc833b0b2227b44fe89e5198702fc2904cc186d20f8a65fc5c7140932f619282bf06d20b6265dc613140920364068058997317ac3294cb78d6e27e265ac37f064a32843cc4b3b8dde2cec4914cb3845607f44f84cb18aae32be4f28cad817e147a655c32b0ee532a629d85210852100c2374ca794421f9e3018a048fcb1f9c3f24ca3994624a2652c93b19472f1c28f4ca1926e1fec4918772993f0dfc3cc4c9d817e0b6a64dc783013602543778795126e1fec463851d0d7a100c64cc46f13f1325e2008c8b0b3e1ea23dec3ab0f790e761fc84a9084d0e6e1ce8063073532563c087991262200c49f8b44992707f41154c91896612bc33d4c8f8a16140c2f34c8d84021a52645cb8d0915322625a8420990f2ba42c48ace990b32145558589154d32162c585931599320e25a84269903320452386b51559320636086b314a131fe5678c7d8d3a2b4263dcc7b1352291c04486a70e8e294a63dc6c1137202243548747155d31e6017803112e61aec63bc67f130d31d61938047020d319e6338aaf0d76294a633c6a10d46291a5afc5cf16bd317e21f8692975f2ebc16e4c5d864a1dca62dc55d181122ce48688b2887b181c21e8554989b1074623c6eb0cf530f60ef869a983710a434d4c158d2a0e940ef82f498270edc6124c1197762482603c27700d130161d887b897f7077c34a4bf9977614925fac803119e14ea5f8c7a30cf92fb63ca8be1976a24c25ebc727179d2f463758766978b17bc5d34baf857a25a25d3c3b10f7523de2f78c2511c32e8429d48c9924a234a439c00112b921865ba853a81fb2504467400181aa00044c8886101be25a45fa80fd00022fec4c8486181fa00044c8897910c20cac5eb486180022644430896912ca03543528c4d1311218e014802517e1218600080fd10c1208e47287f780ea1fdc411486193220c7c3b989210ff223145d389788fe3207c3f888e10bf5000607e80d517da037c4b4800110c2317c4b4886312ca21843b58027004a008c16e877710e621dc3fc87ff106a232c0838c0912ea163c5e24863980621863b58027004a008c430896506460b7443987f9106a041c0c58bae90c3253c0108bfd173a0cdc60a89950faa26643c4896d12fa0e3c173883983562d8210ec7bf07ce1d7431b400181aa2fb406f8969000203f410e8c5e8ffb0dd41a6421d843a0c8c4b2435b89e218da10ecc7117fa2e741d1832d12c207f44c4821d13021f642c7899912ea2f845b48c08843b0e8c10e89950faa266461286a7127e25c440185911186316a10ec21d12da0dbc61e89750b222f4210ec3a3078a2664612893f1006230c6048bf880032fb406f896901aa03f406e80010eee009c012821d031626042c789751806259460488c911961ff43ff88f710ee0b8416e836706fe0da43b6899512da255c014802700420d6c3d587ad02861bac25c80690cee1c444c2421d805200940118107106a1fe44628c0312ca311c41c8367132a1eb42d7852518ce25d2000c969004e008c00089810fb61f644ca899910c630144b28bfd173a0cdc5d883a303be163c4ba8c0718120d9c1ef88c505ce1fe4430821d18362582602c027004a008c1bf82e1180a21cc1d183dd0ff2218418183090672077c60848638fb626540128023020e20d43fc88c51072259462e8bb090730dfc623400192d200043ba818b0046009408388370ff6225c4198803127e0c0c1d183e3184a26643ea83c5132a0dbc4b640018316008c012810710721ff443188370ff623ac4198803127e25a40138bb112ca311c1bf89950faa26642f787bb0c6e1edc1d183b307b213b439383030002304a5d7cbaf13013106620852498e7231449a88e898e30c2c3be4c6f8ff223142904bb1866e1df207ec55701f62fb45d880fc98db0e3c3d74c6b823e0d9239cc7390f6d31a619c877c98cf172c4be4c658aae2ee25d8c56b0aca26445d8898098c7107433d4bf586660cac4b08965179207f45fa4b39967221d261ec5b3187a3022630cb39118d317e185877898bb163c62dcc0912e93166216853a98af07f434a4c55878a0d7a612c5ef0f7503f606f896901aa009c01285570ad6159429b80fd132226043bb87db184a26541d18bfd12ca0dfc18182e1067221cc4b087f9056a22541f44c258fb61f644ca89990f7624fc40188931849314e30c8c518e8e1f2a627c4410d25313635f8961189707f45e44c49976a239a623c027004a008c08382e1188b30e441a4c4385460222620c8c70c7230fe3fd88ea987b232c3cc87ff12752da65b4893e8ef70cdc3bd4c3b98722252261c5f30c6e130c3db4c39926a21ca61bc107125220ee477883a973f2e7c3dc4c3585420d92619c36706bd30c643d8c2f9282224a616c7fb124530961f183e706fe259415a8c2498570f5c14f8362907f24b441f4c299246249444b4c278aae1dda612cbb912c1308e0bd83d698431eec26687b8983f16bc1b387ac974f00a40128ba69083) (ReplayFast.packedGroup 6 0x220e44f88828b071a7c3558a0d13f2160c6844db78f0e1ee264dc3a319360e944fa4c9b9a3a326c3e74db5881a14926d9cc9f13d936a637d89351b5136c647d88d48827026c04a89a100f611cc23a8413089936be1c783ce9afb0c2c6be4d378ac234da6d6c1f70d2934263558d089b571c743dc4da992661e52684c9f91037026c04a881a992f10a429d490b921a242a1aac05d00b601ec3ea87ab0f9e34241cc8355192e1b9a6d3c7a10eed3046608851c9b4b35c429d4bbd91962ef416d4da3880614726d0c3ab0f71367e393842d1b3b23843db4d9b81be0c5c68b83b11b3334ac17b4d978032007428a4d9581be02fc15e851f05ee364e5a988c29b23150417d8d8f885236360ef8696970b0bdc5c282f4903b207403a4cb3866632cc4f448ed91de23b259dca0519360f144f887c51b1a1f642e18a1913fa0c6459d4c8f8f061bbc3ca4b3b943a16bc4d0805f00b6256c647859f16c228045b8855d142a1dcc3c18b3a9b1b017c02d8d8a9afb35f41f14d8b8a0a17a26c4c1b30cfd23fe47f86d09b0f0ba41768d1983a60d0264dcc9b06be168468c4d8597d61e7a6c1c73d1a89326e3d28d830c861f6450c8d6f00be016c2f389fd143a16bc04d809500f6268402e895b191e2d8428885a114020d942ae81ad049a285438c8c9b089219f421384749b071e946c0c05f00b617a428285e49aff08b40e98a0c9afb062c4f24d7b8dd619f26bcc505140935de2b589e49aeb03dc16d4d738f0a0dd43cc4bf78f0a2fda6b8c0fd11cd35be2e18a049adb026c04a86bd103627e26b5c5850eed35a649e887905b1359e5f087989acb1e546b1cbe10f6d3586504857d13c9357e35f89e89abb1af44fc4d5b8c661e646accbe911d1355e15e82d8924715f44914d5583a608b2696c7b70f7e1e241d18d2c9aa728646a8c6b11419353e35489e89a0f1e1c6834d4d8d6628326a5ca0d0e0a19ea6a4c09b012a11ca6a3c69d141935163528a109a87026c04a8d418882162c2394d3f8b161df269ec5711a4934ee05f82dc9a7315b469bc4f10c6134d61d88ba705ea34ce4a2887f924a21fa47cc92511f134c605985229a5f15dc19887729a5b0d7c4fa4d2b91ae23bc44048c591a224d448a47f9918a1fe447486329a5314ec5ba851c987f026404a877306160cac19989ed13d232cc1168a1103a61a7c50649238662062c3b98633187e248a693c3670f31200e06f818b0a7e233c40188e70c6534960c586329a4727b4690c0bf13c934562148d149a3f03f448f4d1d8b36281268dc67b1419346603b805b0162048a68bc0df0a7d345623989f89a2701dc4d080af01e5344606f8d0f9006233c29f4be397c60b6a686c07b1a17325c3714d0980f201dc1c7877b079d1ffe06a8bfd13e11fee3018652808f34243fd85eb13ca011c35a869d13d2284467989f101be1ffc3bc87cf06160cec1d189ed057a0b745ee82f68fff285437687d50ffe2872679c099012a324e19c8c9297c703f443847fb8aae339c2c889fd0ff634244f285931412011c50a866d00be017435a869d0e2e27a45088be30ed61e0c3c58a1d13ea1f543d587a9071e0d9c2d789ed0a3e2efc16f4be397c6200c461851f0b5e16cc50e8cf30f5134266738593141216444fe8557142a28843c385ef0ff6341e39087b69953144c09047fb8136025449f894510061fec46188d319513416214846e97c7233c29f80d501be2f8c4f84d0386ce1eba676c33b0ef11ffe50a865b008e1ffc50487831a0616cc6764d038aae1e5449b87fb118e147c6764cb381320254185831f196534063588a1899ff080c34d4cfb84061a5a67bc5c70f590d6e0c5835a913b0f8c400c801113933ce3ea8a210e4232ea676c9fd0b22339e35989f8997717bc3db4bc38b6633ec28f47ff8aae164c2c789f913fa10345e18676808f28540d987ff0ff220d44a18ce7143232ec67689e9037627b467b82eb05ce02cc1c78047143a28043c189e5065a33cc06a80df13e20c0c1d183c5144233f639087b899f731843ce4cf7836633b44f481bb13da27944f48cf70166011c50081b300f201dc02e805b065a33cc06a80df05ce27c41cf830307aa33e63ea8778808f155c2c4858b141227e44f2818b008e0cb40834cf783660baa65dcce714321ffc3fc887d197627b467ac33b19e133ce2ab81030202011c0c589f90b26282265dc775061606cc04c8095037627a419c822713e227940ef82bd05f20bd406f83a3076228045108cbb0f9d33c635a89e899df0b1417b4ced813202541164ceb866e0b9a674c099012a0ce41164ce78aae1ffc3fc89210366026404a86b913d208b4185877299c7037c66ec3a505ed1ffe3ff89e919ba1ae450c4cdd8ffe27a40dd89ed1266245446281b30cea33742ab8ce313fa164435d89f899cb21ec4a0883299c7148405982ea99bb0cdc4f886bb13f216444fe8a150cb6155c29080b305da0d9c66e89f5071e28743c186f50f2d33864ce8957011602dc05e8b5899bb1e2c162876e998b1f543d447ff922a06cc50a865b0cda026404a805f00ba331450886b11432089c11681df03fa0c2c3ba833b13e227b44f282bd0e2e33742018ce10ffe2802670c58b0b0a27e420689fc8fff27942ab809b012a14d406f82f90ede22043c187ff143a281446b87a90a82171c2e58cdf885211bc2ca4cdd918a))) (q (q (ReplayFast.packedGroup 6 0x2ae42b58a2c9a1f343c48f4df5883619ea6f9c36506ba05045b247158e0a1b92389c71300ce1c526f8c78316b922ae49688aa9bdf07f41804ded858a0edc1a64deb84060c226f4c06500c61c5a1e9c43f0d2d0f461e9808307a1379e18b818b1a2e0f8c617cc2f119d379649b88eb0b721e6409986329bc70efc6f0c5f90f75377e06f85690a8137765278af3152e0ad41d583e09bb70f0c5964bcd8ed62f322edc5dd0bb601a26ecc5d70bb201a26ebc5ed0c6e12fc29d4dd580ca019c1cc4dd382f60f526e8c5590a39373e17582e7029603426e0c36f15392e3e5c78db3806219fa6d3c3151b4b0b146c8c3a505e9245648a876e9b17071c33e4c6798ce2bd455686af14a1310e0208c429afb27140444d53879a1f3a6a5c2bf057a29da6a3c9d9011134b62d684010919342e32c865b15fd2066496881899630fe42464b8b95c6164455448c58ede231429d4b478a0a2b9259dc7e30f9524fe1aa8d5291a701d4072881f120e20c2465c2bf05b1231e06a85408b870f1418443558b8628446a388c71b8a281446585cb13fa171c50485590b86284429a809b012a268403d85af168e27e4216835514422cec2f78da486ab231c46585c31a3a01e403d8b4f0e9e369c1aa48c7940a232c2e38a0911a61f5468e87cf0746170c50885af1b8a172c4fe893f1962231c4928d47112e1f5438287ab06ce2e2a658ca051196171c5048dc50b5e172c4fe85590a3a34746e285c31422232c50285c71412172c4fe85af127e100c34e8d4a971735f43bc48d38b5e34746e285c3119628142e38a090b9627f449f855900f201ec51087530bde2e2c3d287a111a6170c5088727140a232c2e38a091b8a17bc69685a30dc52e2e4658a050b9627f42d78b8b13da342c4a28925118e32c2685cdc50b86232c50285cb13fa16bc68e85c7141224fc03d80790ea6342c51085c314221c9c50288cb0b8e28246e285ef0f4e16846964b8b9b8a170c50888cb140a172c4fe8a210b8e28242f787270b5e362c3db87bf0f120e8c4fa838f1715362e2ac88d2927f1564508807900f628543a7871f169e28843c385ef0f6e234e4a2893f124a250446388d311ce14fc31989e51b0303dc28f4d238f061bd43ca4cbb8f0232ea64cc7810f29232e4658dc50b8614d464c841394221a9c20989f899eb0b9433f4c999196170c50885911b81232e2e18a111a3a026c04b805b00be17a4465865516c3164c6e048cb9b8a170c5088535013602544d0807b0c86232c4fc8d47168f11d423984150899232e2e188398d4e28422e1c8cb1a3a33d42e187d51935170e4658a0519ea256c4d08b610b3e168469189f51072172c02f8511084e144c2e18a091b8a27f42ac853500ee16bc51085ef0f12326460987bb13e20e8c1018b469933026c04a8945127e24944a088d311ce14ec69b84291931348e12686e70f4e0d8a67ac5c31b0120e646585c3141228146e2895b134216bc6918a1d0b961c144fe867b0cfa1564201851d118625044678cf50e7a28842f7853b085220e434b4d238b86281402d805f0f1a362a68ac5911035170e4658a051b8a347404d809512b6017c2d785c70b8628744fe8d1514421e046c889f90b2611cc23a843b0806109c6918937124a231c28e855f13c936466e28d1d1196281468a8a210b8e28743c085c313fa16bc2ad8dcd1b222832691c95b1342348a6c8c78112b626844f28d91118e249449b8d238f2a1bac33e8d231b6536464ad89a10a3e147405f84031b2227b26e6c6fb081a372e3ca8dc998c214726dfc925118d34563ec8c9b8e7a1f2a59dca210bde34e2465c8cb0eee28544658c9b143a1bbc3c18dc5140a16bc68a89fd0b8628243be830b1b7e2cec4fa836f0f3624cc49a88951afa0e944f88cf313d2279415a8cd29b7f282450e86ef0f0628842f78bed1a0d345650a88cb19362874377805f00ba1c643c18a0500f2016c4ad89a100f616bc28b85e90f2a1f644988a210ea22504390893f0f720ec44f88cf313d21ad4506867d19eb20e434a4c9b9b8a281404d80950b5e171c2e58a0913fa1ddc2ac87d514421c843c385ef0f6e251449f89251282234c473853b1a6e3452465c05b00be232c64d86430bd216444fc852f00ba1c646df4c9b9196017402f87790e32281402e805b12b6268402f8c9b0bd2164c67a8a0d0cf619f42108d23003a0fdc0eb8d95843e1a5a67ac59319cd326e29785910cf635344fc48f5924a23d2465cdc5140a171c5048557142a01e403d88cb0faa28843a885ef0e421e1c34987b708522382465cdc5140a172c4fe8cf5141a1de4185895b1342232c19b89f11936364633f8d23839a2d8264dc9e51b8a037c29a8a050b8e172c2ca89fd0aae01e403d85af0806116c28e869311861d444a08c9b10f6233c6c848cb8b5e34746e28a050b8e172c4fe8cf5141a1de418585570a6a01e403d89ed1a4627942ca80bf1962232c47788771b9219fc22d86970d261d443e783a305fe36544f84dc9940a256c4d081b305ba0afc4fa8b610b4206b41b14dc78d8227a2691c30b140a172c4fe85af06ce1e9c33d867d080606cc28e88cb11de21dc69082e099eb1de40238cf51a4537165028dc38a1628026e0c6a713f120de49288369b7f1acc68d4dbd867a1df26ddc2b507cd36e615e8c9f061a34222c1c5831421342649b887f05ed) (ReplayFast.packedGroup 6 0x3a96417881c9d4739a4750c89f1285131601d84c5086a002c4584e9f8b62103c28e4827967a209c0614e9d865e3a6e1928a409d333a6418e832914b93a6652083131485263e1b4898e9d2f1e2454a4e958f1239aa749cae715b63a462f78aca9d1f0b1417a4e8d89aa137c2394e8b874a0dbc1f04e89849a37ca743c4ef09da2d6a742c0df0a853a0e54386f515053a060ba81229cff107c3404e7d85420a940d84e7b84021a6a73cc08709b61ba44ad824e9cef1e143c18a9c9ceb28a47348a268c6b062c31a4e738f062b82735ce6b1ce30eac3dd4e6f9cd2341c5434e6d8e3e1b3a735cba714ed36ce0178db29cd30edc3dd4e6789c61d4c658c0830c3d2f0e017802d05d52e1e040807d0c3d27863c28781154527760bc80f293b31dac29f89d59a560be24d4c9b5135127465c38aec939b1ad435f8af8939327245218317144527261968315144d271637786fb15ed270637d8adc937b28c406f8a7e936b26d4566856b146526e63c28a94936b158c2be8a2e93631e146b98795135b1bec53549a995de2b542b28a3a933f0dd43c286fb133e2ce43cb49a58086010434d49a18dc6256c38d4951835a25424cfc1bb1731265e17582e904ee07624c7c2bf064206ec16c496f874a0c541f0495b8dc609bc374495383160cb41f4495184d6075a4a7c2c5074a0c540f282f5128330c41f049358ab22f0a00fc97b003d24be4bb892e925b25ac4964925932e249248ec9831239246e4c9891a9233266c48c4917931e245a48ac9731229244e4b38912921b257c48649079316241a479c98711e523be4b188ee91c725bc47148d792fe235a044c95b011122ee4ad88ba91472564451403d805600f2019c95100652246010889083b700bc0ed4295852a32c2025c02b00950136015804c8093023401a80488113254c0444017802e022200ac0150111004e0098088803f270400f492f937a007a496c9b1003d24964ee801e923b272400f491b93b2007a48cc9e1003d245e4ea801e922b26e400f4913935a007a486c9a5003d241e4e8801e91e7273400f48ef9352007a471c9b5003d235e4e2801e9177268400f48a3933e007a03fc07f003d01f603e801e8087010c00f40418082007a01ec03d003d00ce019801e9123253c00f40818102007a01fc03f003d0166448805880172244005480b9122202a03ac8e300e91fce47187f2909f238c4274813920e204a3fac9070fe91fbe48387ee8cd7247433547ed923a1fb242ac91d10a920be48e882e905324744144809923a2022433c92f10cd214e4978852904f24bc4134865925a219242cc92d10b120864928820902f249440b489f926a24521fac93507e9221e49a8886903f250440f488b913e222a41ec89f1079133e47784ce914323bc46b4293921a0a4a3b7c91b0edd21be48c876e9043245c3b7481f92261dba335c8f30cd5133e45d84ce87eb22841fa481791460fd2149c86f052501d641080749027207c03a4059902e0162408c81100b11fd6409805880171fd400547f38fe6002a3f7c7ef00151fb63f6800a90f70c7c43d4b9586222e525c0c03917012ca65948aee99ab0c8c66a47bd8f121ef2686c7d51a19304e3c48c129bb7010c6ed4c5d8ac631725bfc04316fd039e01b80e6831b023c0c640c5804a0312063c025018d2d163c48b44837f009c0df41c1804e0702074c03701d1039601b80e483df00e40f741ed807207b221ac03b086910460148410916b00a445a44f3812613ca024c0230091030e01280c29ccb1e045a04e5f8f021ee25a8c78316a1076e13581da9963026472f4c8980623222641c0311905140604d8500889b010c226444980861122225c04308951096018842489ff026c27f44fd813613f2067c02d019d034e01680d281a300b406842b781320ada15dc0990575064604b81908327025c0c9404b807a012a0cac0970329013601e804c9727095c5c94b2d80862cb2078c03f01e103ce01f80f281eb00fc07a420d80820832103c041040d108601884208573026415c41dd805e0772105c0410415083e020820e8413010410444278062109a211c0310845076601781d883af00bc0eb48cf895232c21cec031073921ee2b580df0ee6247c4a0887b119e398e17d81df1cc3334434c4e5f84d20ae272ec18b06460f8a72dc14f0bd2396603383a09caf111c34d4e55890e1b8a729c69d157d3946243873f0dc5393e1888b769c9b0fdc34b4c49989218da482c90d1209392e3588abe9c7738ec3b94e49895a16b2723c6dd0cf9391616c8875924a21d2721c1d10cf9390658e8ac4920324d44804e3f88361a0a71ec7070dc612a433d4e3b9266248271cc17506bd38de5a487aa9c6b09141ae4819903201d2719c26f04a138c630487ce9c5f12a43404e2d8b720e1c3cc4e2b85220a3c17a4e29877e389e2fa87ba817702ec1c382da9c4b04e416d47f18fe201d240ac05911c62052711c7831c431bbc3cb4e1f857a037c18882f91a56150a70ecbe1191d386e3c087968fd31fa400548a7923a229a70cc24b06b9385e1b3835c83b706b40ed4e15885211ca709c1af06b93846128835c9c1f1c74706c4290d25382e06f8a2c9c132e8468b4e0788761a4a499c93512661e5a702c69703be0be2701c7310f6d3806126835c9bff0d9c0d982d89bfb1e046fdc6fb0f2d37e63538aa49bef)) (q (ReplayFast.packedGroup 6 0x3e7429f4ddd9bba29d453490190bde3d4c533501d8d82298280cd01914d1406e072853e9a0716bc681501987561e243dd894b1002290415a8a25202f0cb40c583e6a02b1c147bb50138d7a2982808c6bf14813e8e1d58fa2a01f072c33e500d847a0d2a805cf811ae53b9e7ff8ac89bbb37747738af2a00b20244084ee794b60ad41b48ee71ffe2b2452d8369057e4012773cc39112a3b9a804c80111e1401e3608ab6a00b3fd451f4f2583663c92801c6670fd9400635f8a5a9fff14145734fc99f9206327fec16100a93dae0b08f6a9ff72114436867d03660b7c05c810b104201c4364c1a90d913fe643a82da9fcf04bc7c44ddd9fce37727dac6c1155537765278a07138e1e2415f834507560da41908ddd112e22544498875110e2ed41b888cb069a0d2c3dd828b98421ee40da816105162cf43908fb49fef2fa443e4055857e24c4442834b051601d4409886d108a015259ccb391ae53fd61938c9c9fe72ce416d4ff18a0614147494fef9ae635643184d7b836635ea743c0931d0d3fae36089f69fcf3f9c1d58feb14923fb65118fb386463eca7f5cfbd1fcf3f9c4a588011fc93fa61f984349fcf1e2415f8e710bea0eac1b48321056a1ee41f0872f0e42225c44a8875110e0dc416d88cb069a0d2c050812b036a21aa7f2c3ab1d870da47614fe388ea19ec23884b31fc3134c27f4fdf97f60bd27eec6811fb725443734fd990ca08f27ebcb070cb62be27eac3ab1fa70da472e4fd18a0626d27e7c50515c53f360ef8c1a9f97081434a4fc9902621327e3c637093a18ca7e2c0d502053f0e0ff83009f8304fc05480ce9f7f221c44a4fbd8a0a29327ddc6ad1605389615f8e248fd70afc16d834d069602e40b087ea9f731c143d74e2586e638927dbc4a5101d3ed6433823c9f670afc79b4fb18a162b527d7c3511f5b08bc3724e718f1239c27d5c6bf13ad3ea61bb879704b60d2a760c2c51d813e9e1d58fa586de3e8e0c583e29f4327b40098017002a244a7cfc5b317ed3e7607b86329f37158c56c4f998b662aea7cbc41d0cfd3e5635f8ae29f271dcc7c8c57d14613e3e3938ac09f1b0574051810a9f17059c2f68b3c97570afc1ba8d730f2e12945d58f89025e04e41a682db10ea22227c4c5bf0fea23727c3c01511dd3e1600a891a9f0715f46554bab857e2eaa7c0c93b1eff23b43194f7d813e14fa7bdc731160113ae27586368d931b2411e4001804a008c00081029ef321dc41d81029eef1b944a8867c9eeb14145624f7391960dc47b8c1b516b13dbe051853e9edb0afc1b882db0fea0284422810a80ab0afc49b893110ea2084442834d069606a4366823d00aa06e408580b905bd3d9e15f83751ed630844a2894310ea2fa44438f0d06e235cc1a685bb1ece20fc4064f6b857e0dd44098819108a3dac6b987970b7616f44068bab86e2096c5d588709ed70afc49b893110ea22147b3834c9ed3030416f4f67857e3c3416d8f658172042a7b1c0b90a3d305e2fb8c169ec3132c29d4f5f8bee238439c44079032101c59e4f5d8a0a298a7adc65b14dd3d663938a6c9eaf1c845374f558f5a1eac3888b5e9ea7142c5324f5184ee19f2203c80d080e1fa27a7c65f0cba1fa27a6c5ef0a7d3d2e28f84a10a413d263908aec9e8f3be47754ef1928a36fc7784f458d2611145c74f4390322cf440e87ed101a3be42034f41835e093a79fc7ed02ba210c0854f3d8d462bf279dc1b31e731c1433e4f3786d23c4279ac3a515193cce5de851e9e631ad457e4f2f8d622942796c3291e570c9c51d4f298ade1dcc4908bbb1032207459e880d1df2101c3f68ea58172328a203c4070a39039e17b8e2b1d4a039a793c77314753c9620186809e333c647384f238ade1dca435c10b10d608f2790c2db10ee2f1c7754f1f8e422bda78ec65b15a53c6e5ef8c809e330eac4a588011e2f0da476b4f158d06261a63bc02f006231da789c66710413c4605f8e5d1e1f30ec16d4f0d857e0dcc785c0c105b51b6600b80130081126636884990db13c264208867047a0d44783c0a102153c1638486809e071afc5244f018a0a2b223f5c28b0fd53bf677e834c9947328c3b94eff8e422d1277ec88b12953bee3938aea9df316d42d8880e86e30afc1b84ef78e4e2d1277acdbf0a392f0605f8bc11dd53bce0d686809de31484777c4030cfd3bb635d8aa89dd715c46564ee9941e273c5ad4ee792a628fa772c6a515c53b661b48ed89dc706cc33e4ee194ae3b7e3608ab29dbb0ca43b94edb8cfe19ec13c81d69db33b0c52b4ed7856a0f821b8c3711dab06e416c4ed3856a254a645c7051916176c3d44ed189e22ac2645c7110f5609dc13686810dca1b9c20c84dd1915253e2ac8945129236fc464894f10412fd65fa891e9d9f148416e8ecd88063622765c7050f521eac33d84b5029e1782764cec9157a156c5554ec98ab215845524ec7984a3974762c80112953b0e15a832107c13b061db82f69d7f1984398889f1d7b250c3db4ebb89c2112275cc6bf14953ade44f89431ce13ad61dd83b916b53ace3f7882a9d6303541814eaf8126023c31b4ead8cb2196c54d873d153935f65028d7c929f23b429d84510c6122ae15a894e897f104400588a888a30fcc25f851f0a3a02e4228849b11553aae15f889e9d531fb44214ea78f122b9a455c411114a22ac3f286650869) (ReplayFast.packedGroup 6 0x2fa433787948a37146c16e466f9776227c337851ca137078c59e50998f02327a63ccb9b18f1425e2c58c78a12b197432f87e4a12708a411682970571424635a8986a11f0ad44b7508d8d3a241a5f1c55f017e2f8c68b508b8abe366a844cc591ae234e2843c4711fc211d2842c5590ff3062c3fc8caca1070dfc31c8d590f3d4206207840916b141fe15a88eea0fb1bac37d8f14a0f7207c4984b758ab2345c5ba8eeaa0f305cc1e75077a0120f8a83ac5ef1d2941ce381907187021e7a837c7090e0e01a2836c3ff09a61132835c43108662cfa834c395072e01a25cbc7ab0f520e541cb8b96980f1eac3d4867d029e301a833c8830edd41963548a5aa0c7157c6615061904224dc3cb505f8abe02fc5de8520a0bb0fdc226505b8aca17b47425059960a415e3518a5aa0ab157c656505385ee2dbe5b7887ca0a30d7c1368364a09f1a74582504d86de22aa825c35f06c60a7c7194d0987620af46848e64a0930e0c0c383e8a08f0bdc78c83af10313da63cb879507060e0424e8f68a08b1db416c504382de0642820c337173a0c0405383c301e53ff61e2835c9ff7074c384870705ce0bac0a580689f7b1e1411f8a969ef3282400a801312392d5e0db8b569eef0cdc1804f658076203c7b24f6d8c321d1c3e94f6782e203c27b2c4c91e57059c59e4f1985ee0a3417c4f0983fa0ce411440b5816a0b0c16d4bab802a005c01f4a05805a00c4299497f8afe15a456a43738b8e28144bf8dd8836b06d400183ab134e279c1ba8789057e2eac78487bb205a1ee4610871d0e42295478c8937126221d4442834b069a05841b94f1986ea1e243cb86eb0df63ddc5284f0992c2279c1ba82bf128a250c43a8be9110e35cc3cb837706960d342dd85bd0dd61bec3fa88151ff629421b9cb3d1082219c63a82df06e63d9277ec577017e32ac5c482da9b3b157429f4c758336096411e4c718e5a10ac6ce4bab9f7a29224cfc19f038108d62ae80558a7e347c3b94003836a0afc6ee8623046a3c641d5899f0aae163c2c4859300062574193802280070afc1ba855718ea1e240018327134628b45178a2b1ece17e402a4003857e0dd42ab8c750f122f3c7b38003126e24c443a8885176a3fd41a687b913463ff2001c375057e35cc00185bb0b7a21c47fa89a3145e17e477e499f98e2267c7b68bab1ef2000c4498f08800735cc2de878906ee16ec40a886d06ea1e5c37782bf110a2ed4795834b205a000c11e503d919215025d5cf79133e2eaa7bcc2bf175230e444a8f08933f267c1ba878914163c2444b889510ea2fa45cc8d7b0f2d2eae3118bab1edb24f44008f089ed702fc0814f678bee1b046424f2d81721fb276cc5030a0a2b2a5d5c789175531d604789e313f631d44fb4023804a008c4398ba91ef2257275ac83d11b12f3e3608aa48cd7188c7c44235836a377475a8ed880ab08d44988055179d08d61ba8789057e35cc3cb83770b7a16ec37d86ef0fea20444078845167a40b44a2894311922084443834b069a08d40858f8d000e1504216866a98eb02fc7fa8c4518e93ad67968eb50d7e285c4eb899115c63d9c4988f2b1ee93d9e35f8a1713ae26441ba8789057e188c5d58f2b10e2410277ec3750f120afc7b38f6d1dfa40b2795c3750f120afc4428bb5069a40b46108f6a9d6b1afc7958eb496db3c4c3348b6c9d6b1afc3c4903d10f224f46b9837715c6285c4eb89911eea3ad42fb8fb0a0833fd451d4ed9836a3cb476c903d857e0dd416d86bf147602fc7e78ac4a03702e428c901a9d6b16f42dd8eb4a07720fc7c64faf911624f276cc3750f120afc4388879110a2ed449e87bb0f6e341c6b9879706ee1afc38e872d160e1bac37f899113ae285c75a812f1f5d327635f8a16836b37741a28ed9036a29643ed8c9d0bd640ec2c9903d149940fe5e3886ea07717ac3ed83452076293264ec789057e0eac1b487bb128a21d481a858f14462924145c323193906d676c8789057e377478c81b513b6286c1d5836906420a2a0dac5eb057e0d143ed90350b1e16242c9903d036a2ae4517836906423c2461d8ff4a07b171c3d487ad1baa09ec1cc8141028e16b432984d109f93c261d58f16836b1e2415f85f90bee270c50183ab06d20c8478b8897112a224c43a8887176a232c16d8371069a40b43dc81b502562cf43908f08a077171c32887a90f5a051c81cc27b073140de2e3897e9e330c8478c50358fb61dda819c6c114f140c63db8d070e4e2bfa80ac5930eed3b663c48ddd0c463b6452c8a571d3a0eac81887b90e3a1c8452a86b1202a2942818c369057e25144a1894b10ea30b44438801197a0b6c358877306960d341f1819b04b204ac0aa80ff205f07040c6884f10ad0a2e1458f16a05b1e241dc902b8e5e1ee25f9c70f17e5347668e902aa04b00b401889770ba614ca68ec0970136347432b4ed99db24092815c09701361952814c03b006e1502813c661113d3da6279805911810dce15f83731ed13c663c48f189db30eac8138c39112a3b62813c3ab0f12409c3dc894b10023b62813c71d0e421afc583898f202a2be2145c897112a224c43a8887176a0dc4465834d05160d2a76cc6bf1db1409635f8b0ca0470ddc810880d0b6e1bfc3ca50218b720de43cc437786ee407e38087969b0323246df8d810a7d40662ac853a9f3b36fc46488ed0a3e)))) (q (q (ReplayFast.packedGroup 6 0x261c006400f8fb64052006c02b00420044007800d12c60ce463b50d386f606f417050cd81aa0c22848c42921a5085e082821707cd42361d187ce9b6703bc18447398bee1ce2015c02b0022003c00688ef130f36cc848402fa19a0822015cdb3130e00840158011001e0034017822903fa4232866c2a52199437e3988db6a1a7139c23750d18316040284bc71d0dc941f63ed87789eff16cc7754f1586f60abc7434e638e7a2c526fdc3b516b532e62d9851c9787198c33287ec96b31d0c30a87d2940b05640ad87ba93370a6415c498381e60c224b5c2a30411259e1f0879712bf2fa444a428d8f061e62140c28d05011d8e0d1819905b10a0614083e088f334ac2a040618592227a018c09f16b10086008800f001a008463b402d8ec60fa2010c95f0aae2f0c010896712d600b4008800f001a00bc17582ed06761dd41b388ef121a0ad401883a3074a0ec403088e31336260c868818b124a1f3c1f484790bd63dfc44d40318022003c006802112ce00b401782eb067623bc4af8031212e007a018c011001e00340108967005a00bc175833b11de0ad448682ed06ce2f0c4b580df0062250417b40318022003c006802112ce00b401782eb067623bc15a82ed06ce2f0c4b580310ed60b1447190d1124a0f8444a8be920fa1e5a4c9c17f1971262e43f88c91cc525de4a280df10fe0bea4afc95f001a003c008802112ce25ac16288e321a224944c985af140a25dc2d9898b21a60d9c006800f002200844b3896b058a238c86889250ed61e5c3758031005e37ec78a50d38042259c016802f05d937ee006800f002200844b3896b058a238c86889250ed637ea868c02d005e349e1c782ec9327257c3b5802112ce00b401790d11a4e262e4c18bc3126e24f461688011316264c03090e0a1a30034008800f178600844b3802d005e434449b893d185a20044c5899305d60bb419d836721bd43464af876b0042259c016802f1a4d257e010896712d600c40168011001e0034017895f074a238c86982ed06ce0e3c492847921c61e7c86886eb1e29438e869802112ce0034008800f005a00bc176898306ce0bac5e18937127a30b4400898b13260cec86fc8ef1da62432868c36721a1434e4af8011001e00340308c76a04f1e0c813406192d60ec44cd87d900c1257e5e1895e98f3157c68b4bc38042259c1858bc292bf00844b3802d0022003c006802f12be21fc44188971256262c86f899293170044007800d0ee624342b58c7892bf25ac008800f001a0bdc8718897185a262c48d895f12d60044007800d01be31e669790d3003d262e4b582f503be0bdc0108967005a0044007800d005e0bac19d88ef121a079406f898b18f2007a871d0e321c2264a871c77112d60bd40ef802112ce00b4015802f05d60bb41b383e10556089c1a050e18042259c0168011001e003401790df85d60bb419d83671dae23ba76ac37b1da943761e3835c84bb0dec16c825d07c1436e2d98d72a1b30dec16d50d784960d9286ac8550381434e281892ea19b0a7437250cb834a21740f74089854e0f5a010c02112bd01864b580610022003c00683a3074a1f3c3e688e30c1a183c301808896d7092c5b550bd8b5e194284fc37f07620af41868945129621d443f880105b20bd4109903786fe0f82812c2bd061a0ebc07182f69ee306e47b84f0b86fa3c2a614c77318520f8a660c30d074a3302790c2ab044d23763908db68b831fd446e85c09dfb10243f64021801a0044007802118ed2fae84f87ba92f70dfc77e497397d62c9a4acc37f017e16cc7904021801a004400780212196007a044ce81186a0222010c97313060044007800d217a25ac06f856503160af41868959004202fc080883510662eec61c8b5301fa32b416d82f71e3214fc2a085b10b6a0dec7b2497392d60af41868011001e0034866897b01be25cc3ed9025017e157c81b8be3177a0b6c22985eb0b5e21dc48a883b0b2604040bf8650a06f25cc81b90d288a7157c229497392d643344bd80df057a0c34008800f001a24941bf90d50aae163c2c9897712e6114e05f905f05b621c443b80fd1076114a86ac00d001e0044492837f12d643344bd82bd061a43542d790bd177b02fc2af8bbd195943561bf896b219a25ec06f82bd061a00c4016853312ee02fc2af8be305b617ac438887716a620ec17b8101076205fc4cd87d90ca1434e008800f001a0d9c1bf89250fb61eb2868c6fb0f3d36d62ba8db4a19f162481a50cd8022003c00690cb8a16235a864cff30f2d407e10386948e6b1cd440c43bf877e0bdc0b287ba870b0e1480f50c7877e036c17b4d1f8ee6347c2a044798022003c006898308f2235a447c7f5111d43162ae8772a17b42f449750258022003c006892f0b1e4092861c5bb0f2911e6008800f001a16cc282892e87db0fb423c50c197d63c8a85fc0e30a7d42f628288d6a0471e148114d279a4e0bb285dc6a911dd42e640f891e856f0a6c15b50b7874642d62f587d2a1671e241dd8e26a1630cac77e50af8e5a17dc3df50ad8aba147a099c3e702660f82855c7d70f95127624d849d0a3904c685583e3026a04c428f50ab827604dc28f50a98e5a17cc3db4c718bee31c2853c6030f9d42961ba8e3a98ef246c3588c76a1470ef471587b8a143092c372509f98421fc284ec3b105e936863c48da08cdf) (q (ReplayFast.packedGroup 6 0x341a60cc09b012e32fc3298d6d0f5a1fec50c8a210bd634742ab8cb713da0e3c4fa87730f120eac60c4cb78ff628645068d1d205e35344fe858d196d40be2ab81f09a9b1fec50c8d1d0aae1dcc3fd8a190136025c65f86530bd634742ab80fd0a7e1eb41b386b7125220ec4908c391776155c4ce808b12ae279406c80bf195a14841708b3908122d5c0dd87e9026a201c02481069a230ad41f447fb8c86026c04b8cbf0ca617ac68e85570b12163c2c989f913ca40bc3fd87ad10720d9c4fc8d110d6628348bd87789a2327e46a68779061645e44fe807b00f201dc7d080bf140206cc33c917d05c233cc4388d1113e145f66cb8edaa2f70b8c8bcc67f22ab0fec5c7502f9a3a16242c989f90c86026c04b8cbf0ca601dc03d86211a9a27e403c807b0e0a1d443538a110d2635d628884489adb32fc03c807700f64552321ccbf0f5117ee03c807700f635f20adc15b0a0a27f20adc643144201e403d815b0ea228542fd8d7513e117ee3908319076235b45db8db682b7025c65f809b0bd6193c2ab8a210c462674045807900ee01ec3828fb906ce45ec4f88319076235b4490891f12562eec61c8bb516a620041f083e3055e0acc15a815b13d240bc26687f711ca17ec5ff917922fa3e82817c3b106320d9c336807900ee01ec6d087b913ea1dac1c7909d1f421d8c8be8bcd1e1640ba8bdccbf1f721c1404b809b0bd6193c2ab8a2100f201dc02e805b22f627d41cc83d507561e248bf87b9128a30b43b9832f17fe27a28bfc07900ee017438e87270dca284412780191bd6142c079517b997e3ee41b3870500f201dc03d917aa2f317dc2fc899d01161ed439783e302623f22321ca21197e01e403b807b0d62283432183b1075627c44fa91791a0e28543828fb906ce45ee1c78fa1064a35b44908c3922f5357604d80971aba193a8bec577017e330c79282e0a2f71af433e89f90366318c1708d2113f945e665f807900ee01ec4a28c2d22f23ee41c78fa1064a35b63b9855713ca35b469789fca2f301e403d87511aeb1a9435f8a1118ae27a2321ca210d62283432189e49abb17fc6ae8a008c873714198807900ee01ec6ae856b0c8645e4490891f125630e45da80fd1002341c3dd8a150ed61e247dc853f13ea0d9c1c783e31aea3e828bccd2f13fa1af42c689f8a2ef2ed45a987bb22eb1dac5bb5151a2a2344c6f55169a2d22802016c02d0c6d45ce17580a71b9d060e0c18632a2e31d5c1f2516f84c20f828b6c7d70f5945ae08f8362a2d317fc6be516797ee27d28b2c37f05b5458e35e8a189b971bbc6e55161867608aa662ccc51439457e1b382e0a2bb16cc647515b8faa28828acc69d1421455e1078226a2ab1fec6be50f786aa43da6bbcd7913f935766bb8d5ca2a3141c28488baa29f1124349514d8806311c3ca4d5d9aba45348a8893f22a6284404d809508e610a48a78bf50ee5454e04d80970bd617bc3278a08a2a34534508809b012a206c239847513fa10a42019153114224a48a85153a29a284404d80970a7617ac2f78a090c9e16bc28e8bbb124245463b9914f996627928a6c5350d0a026c04a807b0d5645244fc514b83ee089a8a4c47320ba11d28a3c36f14ed451619c8778a2870e3c1ae51418dda1b3a3d9c7b30bf944fe4a5880107c125ae182896b060544f61d282c512de3efe7df834aa2770934373513385d60b9c0a59132a2730b9c89bc38b071a01a289ac2eb05ce19f433f814b096e44ce13d80689ff728447fd867c8b530d8c2d486e6a2630a0c81543798f2a1e6437f8379101944be19d804aa25b1654895c04b08dd44a6541869d1509449e28985111259449625c814f00d1448e1c887aaa2432d241cb87aca23f07ec34a511d93e200540098017125918ae3158799223718a43128c288c5724dc49e8c2d10021dcc31583e2a2331ee46108a05050a2cf288bcaa11b222a2a88ac3fd0d25444e34a86930876080c021511180c20b1c3f6510f876e2d1461ec2f50e3a30f2886c0cb019a048a639c5590182441c639851ea21702bc4ee490d93ca005400b80131219442615e830d05e9438e27785b121c5441e0c485b50c654416180830502ee03ca836c47520da11c2881c0ab01a544063538a60a1ff1c7c53750fd9d862a4a87dca4114da29744558a5e8ff71f5c3fd50f985662d6a5cbc3eb0a7500360068b96a0d300348344bab801a2eaa5f9c00d17e541be006906e9c6f003471b4ffb801a3fea603c00d180d3d560068f548db3003436c4c8b801a322a744c00d1d1101fe006807e970f00345c3407d801a01f201fc00d007d02060068080808300340204043801a010a4d2c00d1349176e00685da9bb300346ec4df3801a37ca6e7c00d1b9d2d7e0068b5e80d300340344b65801a2d925a4c00d16912d9e0068b669e8f02fc0c590d3020e3d1c4038048a1ef35f43fdc09b012e1fea87ac8f30d422452211c4b7084543ce254848a84e709cc15c50f182820482877c26b049d43ae00690eaa1db050c0914f2b89823caa875c71d0e4e269448350e985d20bb419d81d8a1cf06840f750e58bf20ed43df50e38bde18c2870c7d70f5142861bf879e96af103c2048b5689931504264853e98ef037429f815b0201264e29f899302012ce60db82c105b9261e06f810092c72ce45cc402b8e824282010c73d0f9900460b880f2801b) (ReplayFast.packedGroup 6 0x6e44fe85fb13f216343f3864e9a8b04d41f14d1d8a06280268dc1b913fa163c6344d13839a19f261fc37f057a0b6a2fdc5810bf628843ec91628bf7160467081b913fa056c04d809700ee01ec3d887dd0b1e193c2fd85050c4117ee0dc850313f916060ad8a1d0136025c67086530bf6180c5108781037227f468e85810b1e28644f285eb0aae30fc48f8bb50f6e1eec39383a314222e9c8a889f099c306e46b789fc99671eec0b1853e994f0e0c411c5bd0f311ffe2dd840b0a391ece18c82fa851f26740458957042f0abc87c41b993ca0a3c6a28217144206e403c807700f643da147c1b90136025c14785eb0ca60d540ad8a1d0372085c510892117d20a3c2f5809b012e194c2d787ff13e237145dd89e50abe147448f80fd104615041f5851f017a2d4c68e85350a2e188c045895714321664227831f0f661e643ca84a304ce016467088a9058e19bc208482381be1ffc4f8428f923e03f44908be9042e28840dc8dc513ca157c0ad8a1d0136025c68b89f1051e194c2d787ff8f9e0f148b3428f994e085e0ad8a1d0f0237140dc89e50abe026c04b8217143230fc490891f17762fa45da80fd051e1edc29d871d0e4e10a43498a10851f17ac32985af127e3264623851c842f056c50e8dc50372347404d809706aa164c32989e50abe1e044fc85eb1b3e284403d80770a2e01e410b8fa10b5227c46798dc6842f17ac3d8853513ca01e403b821713ea0f541d587bb128a232468b87ff0a7d085e03d80770c4201e402d85130a22344c2d380d11176112410b82eb066e1a5c1eb81af06c9085e03c8077035a06ac1b28b9d07ad06e66e289e50abe056c50e851700f201dc02d807b1a3616f42dd8d7d10460a3c50c87d9144206e44f883d70b5227b410b836706de27d41af835d023e034417681ad16c3144445d421787620c5c06f899d0116255c10b8be90f2e1bac37d8701141a203c5ff89e9056a0f8444b889310fe232460b82fb22a6426a10bc3b1062e037c41a887d112a23444a182fb07c2345c2a084c90f720a041598727042d16a618b80bf06fe0af45b787fa83730a3c50c87d91442208c03b807900f6056c50e8d1b1afa16ec2de85af1b8a27942af862319662d845088cf313d235fc7d080bf06fe16a47328937127224c436088751192242c5da8c1705c2454c0dc91308b53056c50e87d9144201ec03c80771f4206d44fa805b00ba0e844f4809b012e1bac37d8a0d1aa21bbc33e8775142a25442d4864e9aff0a3c50c8b61142233cc4f483371aa31df42c98d4f8d8227e25b0c28f1432353c19c8b610ef932ce04c809506160cb419189e913da33cc508869d1afd0a3e4f28cb31046056c50e8d1b0b7616f46e289e50abe188c4ce808b12ae1dcc490891f125224ac5da8b5301fa20ec4008d5113e2037c68b8541099240bc1c08059101a204447290470eda4444218821700e20eb42fe82fb051e397a10bc08b133a255c4069047058e205442f880f1eca2cf417d8181042e07ba8bcc72f077a397a898c99d0116255c02c880f11822cf4279872f22621d9a817c773123e03f406f84c91a2e056c50e86231c761dcc4958801123e2ed40458957205e098402c880f11ca45e42fe8181075e30a28bcc99d01160ec488c83e2a05f267404583e1075a0ec41d787f711ca17f26a8cdc502b628744f2855f0ee624ac400891f01fa1dc4411807700f201ec68d8d7d0b7616f42d785350a2e026c04b808b12ae45e42648c1701aa2884301864f22fa1664407880722f640bc71d83e10dde0e8c6a88a14a05f247c07e84c901aa3d84493890b06fe1e4c4f68767205e130429d517b889e157c15a89e9009245ec3b08e3aa2f70f641ef855f0ee624a441d8107185202fc1b789ed13ea0cd41e28302a2f337140ad8a1d13ca157c3b9892b100224a441d891f01fa1dc4411807700f201ec68d8d7d0b7616f42d785350a2e026c04b808b12ae45e4301864f0b32113c8be880f100e45ec06e81810a7e04140b38dbb009145f61c087011c7545ee3d8862311be17f429d84290d7e27a43528b2f142145e63b8815b0fb945a605f82e0a2a703742fc853ea05f10cc50886bf189627a27b0c4cd1ec1305e07e8bb5182d360e289851101a222ec694c1cd05d9208e03b807900f6056c50e8d7d1b8a208c4f247b38ed6267404587b29a3737144f2815b143a01e403b807b1afa346c411c76b0f021e143c18a2113ea285430187d914320cc4697891f16a634a46a847b381be345c78c8b770992059c41187b29aa328646c187d29a530e8c1e28b7713e1346e4f28d1b1a5228843ec8d459a5e2862694cd1b1aa227e46e289e50abe026c04a8c3f14320d542c9915308ea11cc20184291a5132ce6598d449aa301dc03c807b1afa37144f2855f02b6287428b844f1b9a28346a88795126e36fc28e8cad080627b46b6c67f03a6371a6a8c05f0dd619ec28884209a3737144f2855f02b628744908bbb17d214743ca84030dd61bec68d4d4d928a250c6df8be9229a1472623c403188d32fe2858d7c996f1e141b787969833034417646438e4236820adc6430fb628643eb807900ee01ec6be815b1aa11fee1d88b768c871fec50c864306622792321c09b012e32fc329807900ee01ec3218c1922d1190e3fd8a191ada2884321809b012e32fc32985eb1a3a155c3828a1512aa))) (q (q (ReplayFast.packedGroup 6 0x1dcc4908bbb00b61bac02f89f9008e283433d8b79083a27f22c1cd570b0628044f28047141a36bc50e805b0dd61f9c33e4daf808e283402f89f91a2a27f41aa89f11ac2025c504807900ee087451087d50f5a0d9c1c78daf13ea1f3c1d285eb1bcd087606f818b0bde08745b04d6180be27e40238a0d012e28246b08a19219b345487b89fc9aaf355c68ec047141a017c4fc841d1a3939360e6867e9adf43342a04d579ada28646ab83351abd355e0238d57141935b60238a0d00be27e468a83371aaf33e41584b79808e283404b8a0900b616cc3758b791ba133e600c81cd1b9d22ee1bf8839861a355a209c0b30a49056e726842080bf011c5068d6d00be113c41c867d0a0622ea02fd163214a017402f871902b6113c03c807b1ade1f543a88cf9214a01e403d805d00be1c646b787d50ea2056c2278047141a1064281852708921a4c2094d6f82b61ddc2938d6d82b6113c02f83fb084133e621083f70d2620e20add163107233e45008d6d22ae35bc0ad515780ba017c0238a0d0cf6429438c867f00f201ec76d81ab0d2e1a543a887d522a3151c3bb4d6d808e35b45064cf9808e28346b6844f0a6a1a9c5088047141a19fc8b1915100ba017c33d90a50e3201ec76d8cf907fe112267cc07900f61a5c349821f19f21d428a8c07b003a06ac2248696917701ec2848507089222ec0d58696a29717bc68350a5808e28343758705214944c61e28300a1f3150c5d08c24819f006406750c19b9e45cc00c896aa14b016c50e4caf92422eec04b8a0900f601e403b8fa10ade32ba7cec5b3218232627b2c6bf164627a2795c9371f3a24ea6c1c0971e46282202dcd7913fa025c5048f651b0624dc616805b1e46286202dd0a51af2025c50489fd0b663d946c189371b7e24ec476893d1002016c0238a0d0fcf0734158c07900ee01ec3f342ad8f022f1202dcd7f13d227f404b8a09133a022c4ab805b06ce27942b8818b12a6147c28e86390c660f8c15682b1017a126c4078f2a80b7016c17680ab01a1360e04b8a09214a35e44fe85b300b6011c506807900ee01ec3cf8d7d06ce360a7b2d0a50616011c5068099012a43e450c832f1ec943e66bf89e9065a279285ac32313c9429685a90a4a1ef15c44f250b580f601e403b8fa11af227f404b8a090b6636fc49b90a0a14b01ec03c80771f4235e44fe8097141216cc77589e4a1371e14852502f92422fa48504f659aaa27a27a6c78506ea4322727c0bf06220b6a6e3c36f211d35fe0238a0d013202546634d1d964634726b7c047141a026404a81c72295331e0e98cc69acf0dd43cb4d4f88922cca68ec9e91a3a1afc50c4d1d93d2011c5068d151a9d34361d8910897ab077c5ea4d0192be423a678c1ad03b1223e447838899df09343724047808e2792670c1f5060133161d28cee93db0e8c85a8632927f026404a807919d2455a023c04722b1056e287850d1175011e68086b313f235e40ad8a21127e1cf402380b31a1a27b43368ce119e21a446624cf18136025403c805f0d2e11bc213801d19e2081a670c6b313f235e4336809b012a017c670846f07f6109a678c337132d24fe6bc86b313f234344f6893f02b62884336809b012a017c349843b084e11d46708d1d13e20c5c6784d1d8d2a19b41019113066e02ac4cb4cf18d261a544fe8d431402025c504857100f227c410380df003206ac6788dcf11b21dd444187cd19e70e8c17d4ce182b628846708d7913fa1acc4fc8d43140234344f68097141215c449f8cf3067627c43bc831701be1f546788a1d11a223642d98be911061e543b582f89a1b025c5048d7913fa15c435989f9127e056c5108d0d0e7a347450c8d4314021a4c35a89e919e627c418b80df057a0be46958cf09a3b056c5108d0d0e7a35e435989f90cda1dc404b809b012a017c3498c4f0876165c21384749a1b35e44fe80bf0d6627e468080478cda026c04a805f1a8628040238d1d08e9339e15e82f899c3056c51086eb0df61bb450e8a150e7a343249fcce7127e27c46708d00927f24fc0ef80df1736280249fc1df127e0af44f68cc51a0133c621484410a822802662ccf1013202548b0493f83be025c5048d7913fa15c4680815b144219b449f805d00be350c50086950d2e1cf42148a150e2e150432d88d1113e1e0c6624d61812e35826aec2bd1c9d35466b387b89a9316cc64c4d1d88e60fdc2134d1b84c2099c1f4449f894a127c31c44eb8be613aa0adcd0102b64564670ccf319e12d862ac8f4c82b7056c67847e79afa17ee2898b6082b734042c1815a8b1b18dc3b283e68b0701e403b807b197d08761d888d91192200447589450439056e0ad89fd13e2025c5048a010bde15644f285819b36345c3b581b9919225145e2415b93e2025c504815b13f213c42818a010ac227942f783b103160c5c8bb88e70c6d056e4f883b1012e282404d809500f201dc03d859117723e84239830d057a10a44f28d1d0bde15945bb8d2b1d09025e04d809702b628740dc89fd19c216042fd89f90b1a193c2f5858314321f6468a8a21141a1e043f389f1174e250c35a8be913d22d0c5dc89ec8fcf06e44fe85fb13f2160c50c8d15141a346c6784583837227f42fd89f90b1a338404b809b0c9e1f9c03d8077144235743108d490882160a6a4c1b913fa17ec4fc858d1a911f9e04b8ce10136) (ReplayFast.packedGroup 6 0x134425384fe8ff315c43fc4c6f83f20c0262fc0bf06464342621c33906ca06bc1044b858ab223143b784330862220c5c24be3931e30ec78b4a21879628825dfc3c906d22a825b7c61916af1d0c3e54a218e8a1f3250ec2a70e9d28661868559057a037c05f818b16ee33940804993857a037c05f855f06222ddc43e8881177620ec450851f0b5e264a50acb6f16ed28460238015002e004c4924a0d88e211cc257842694131acc5574a0182ee2cb24fec2a500b527e616a8a2e80b7011c02d49f59f321e523fdc6b514a51d36162910e8007084400141b58f6206d23a5c3170ff50fc615e83f08bc71d2c043874c8bbf177c03285e293e31db488849e9817e406a001c7b1000527962b28de6933b1e0c6e5497b804e2d5a4acc03b20d5255e2af8d80836b0b3c0da481b8f0a3ea236cc7871d7d1b263c48e6e8bf70cc44bd44c5861a34221f8c31117c50dde6278f4486ab26247744333868a3a5216bc65b22810b56191895885a70c8476a42b18f0a4082147c78506ed098e1f884c484b7138c73c421d8f0a359a10dc7891cd1026e3c48dec8133096c3644097853a3d0204ac1ad21dd022e0568f6680f7011c00a8013002e241a03ccc5f00bd01de023874716fe017434b4011815a004202fc0470026005c00a89a480bb011c621405b802a1b62023c07b00f201dc1998fa1216a01ec03c8077008e32fc500404780b628840238a0d00be27e402e8a191a2a27f404b8a0913ca15c404d8095011603f42f780991c2a14ea02dc05d1432016c50e87d50435022e0238a0d00be27e402e8a191a2a27f429a807b00f201dc1998fa1043a279405f8097141215c402d8a1d06aa022c04d8095118621c42908d3b05c2100c15f8367056219fc23789f51f72006400e81ad089a3ff43a891128133025c5048047141a016c50e805d143201ec03c807700be27e468a89fd043a2ed407e821b0faa1dd4510914b16c2285406a90a51afa19f404c83048437025c5048047141a016c50e805d143201ec03c807706663e8402f89f91a2a27f410e89e5017e0d5404587790f5a0ce41b389e905c20ad461c895680bb01746bb4099835617ea02ec2b100ba011c50681c71abd017604b807b00f201dc1998fa10ee2022c10e805b143a011c5068099012a017433e82d704c6429465e8caf13ea086c16c83670f5a1f847fe8251035e089c6af421b80f601e403b83331f42098c4958801125223b448f80fd12422eec10e8047141a19fc2018097141215bc290851d017e030416985b11afa142c50085fb103630a414785f102c63672045c21d00f601e403b83331f42017c4fc8047141a025c50481b30cfe100c20e89fd05ae086c16a82d1133a28642b7808b0b6a328a4cec097141233a44f289e90ae20ad46378957912a254a16bc07b00f201dc1998fa1008e283402f89f90cfe10744fe8403012e282443b8bc713ca15c46614263808e283402f89f90cfe10746c189fc843708740238a0d00be27e40d9867f083a27f4201807b00f201dc1998fa11e16086c0458a18843701ec03c807706663e8404b8a09036633a44f289e90ae2062c05f8c6f106a086c083408b808e283402f89f9036619fc20e89fd012e2824201856f0ee624845dd851d00f601e403b83331f42011c506805f13f206cc33f841d13fa025c504856f0ee624845dd84031afa142c500852105ae011c50681b30cfe100c03d807900ee0ccc7d0805f13f210744fe8097141215bc3b989211776330c6be85b1123e24ac40080fd043a022c4ab85fb032e206c13183e910220ad486a481b832e01ec03c807706663e8405c82f1012e28244ce8957030a18a429d901b085220b467d87e90862284210ecd79043a27f2147c0971412375c14783e8843b0ccc10e89e500f601e403b8fa113e20c3450c881b0aae1dcc4908c39057a011c50680bf1a7606cc33f840318dd206e10e8047141a017c4fc881b0136025423a840300f601e403b83331f4227c41868a19012e28244fe856f0ee624846908c6e843b27940238a0d13e235840d9867f08062efc03d807900ee0ccc7d0805f13f234544fe830d012e282405f818b043a162c50080df0a42350e080893f907a233210ec047141a27c45df805b143a017c4fc8d1513fa01ec03c807706663e841868097141224fc500821d22b61dda49fc047141a27c46b081b30cfa025c504805b143a01ec03c807706663e8402f89f91a2a27f404c80951a7e350c3bb833d127e1f543d18227035e28841eb835d07623ecc4fa4d61977e025c5048047141a01ec03c807706663e8402f89f91a2a27f415e830d1afa279405f818b1a7621dc41d810101be370a5dfc0971412011c506805f219a27e202dc05b0dd635844fe8047141a19f40d989e500f601e403b83331f420dfc04b8a09064602fc1708bbf1efd358602f89f9008e318c5064d558cce3dca657c3330b5e32ba2c1c5ed0a750cce6b08a190b0635544f4833313c935562c1830b008e283404c80951aa935866bf89e90b0635b418a89f09aaf0edc7474d1d81660ba22c1c5831b891f9e2d98dd08b07160c68e89fc8b07160c50c8047141a3d942c18a191aae27c46b08773123e2d4c4908bbb0fce28740238a0d00f201dc02e807b080614840598d7d0bf6073433e82ed214a0e3c4fa8253074a06c45bcc1df1d1d1f9e2c18a191ac2)) (q (ReplayFast.packedGroup 6 0x48763588afaa4371ac45355219872601a290bc465242b12bc2105213822e052c1b14b8197020bd2908c69d11e53d9689b8f64a41f0a8c1eb45ff8ade157457985ff15b1479e00a91e69bcf07146f3520d8e7a1f4a905c0bf14b948260e38b8ea40f100c5915205865e3b5a901c4410d3148061e6860f0fa547fe1018343060147a60ba83651c7209b41284553840a0c248f485531cf547f67d7834c83f307e418451fb87960f3400b51f98c1a42aa8fbcfb3146d03ae1e680eb0611465e3a39196a3eb03bc39b51e99b660c24076873723d200fa8f9c5770ae628aa6d9c3cd1b6547c61bf83e2a3df111c6ed83c10786017a8f6c9fd0d2d47ae37d8794a3d3111434d51e78026005c48c51e589c605ec1538014a3c72eac18251e190aa20428efc0ef079a37ac286850f00f9385670a835ca3bb0cd46f751db828e06428ecc0170026005400f51d78d7e294a8eac76507d1474e0a680d0a3a308ac11482710571473e3a187d2a39b0cd463751cb828e053c27e864e9f6f373c068806303b11cde3a3874917551a2e52d8a7516462bf212cc3c50fa506660cc828704b21a2a39ac7370e693c5e2bb8caa84270dfc14083e105b20974109868b83de3c5c0e040318f020ec43458663006109861bf8781112e24dc4a2903707c6399464f8261223204d47db50bd86fe225c49b83e3193e05fc85e51c98dd2256c04b51c78a2247162898906a3870f8461d82d8a3830ce40254e35872238d28b6c5d322d946fe3eb8e30a37b164463451bb86620c6451351b9866228e2821c657208619328dbc78b152946d688281f5008146ce1b3836918aa2a6a018c37f061a0af43dc89451286252c43a887f17d2200417a82f7193e2d0412e82db0ec604e42528030a36309b412951af838e19fa8d6c2b5202d46ae0e282e69d771a5475d8696a35325144a1890110420d1c36851a7849200528d2c1c9072a0bb28d0c7490f9939fe8d08395072e39fa8d0c2ed234214b45f987aea3470d8c0b98122a3430334176519f8f5e46761c9839100d1466e3d687a923330e4c5f94e7f80d22fcc73f516f96e21b945b3827b095a1c6a5b1cb6305e94496133916e83c30c5416381e12139011e0239124a25f011c8975139808e44e2896c047225944d60239134801b011c0065069808e41a25f9c04717e541be023906e9c6f011c71b4c07808e301a7aac0471ea9322e0238c8a9d13011c7444015808e0052009c0470025005e02380168bb7011c2ed4ddb808e376a6f9c0471be531ee0238c7a96bf011c5af4b7f808e2dfa025c04700950136023804c965b011c5964069808e01a25b2c04716c92d260238b4896cf011c5b350ed86c60d740b990eca17342e48625197887e1a628cac3650282048a8c9c3230169464602390690f5609e41764f85808e005c7c24d47808e185430b8d46a31f1f344fe8308a31b011c2ed8718a267011c0e98bff0cfe12dc899518b9502079457551898ca2195425884fca30f143c0785137808e44da8c2c14f073d460e13d827905dd46067d3917f92be32da8bdc5b31a4544ae023912aa2cf2c9c75fc3a51d7d458e0238b490dc94586023839307220d5c0348b5f090216b27c3c047002e3e1a500c047060a1a5c5008694a2b70f1c1ae82a10fa538e60bd8e388bab1a5c34982a5040d174602385d10baa01a24f8c76b13e145661d887bea2af43fc2898511124a1e0448c51418ed617bc6cd50ff95ce1e0457249e5808e40ec83590ff0e0a1e9c5a4870d028605344f28363049a43a4890cadd22231ac457149e593ca40ec8358a94a1ff011c81d87ab072a41a41c784ab21fe443e37386e30542093a87fc04721fe27943d5838f207641ac74b8aa320d212ac1ca85db0dce1b8c1508743219a1f3c30d8d96a1ff011c4f287ab071e40ec8358e97154641a4255800d0dc60a9c39e8a9b0dce025434090f78d3a2a62866c047002a004c00b88e293cb011c81d906b1d4e433483487a70956279457186e321df1cf46ecc6a515bd2796023903b20d63a9c86683950f4e41a42558dd915b6176c1b390ef0f9e1f342f584e30e8a35f40bc861b17fa2b2c53f83a513ca28c2877c04706ce0d1437386e3054243443a1873d012a006400a8adf079a29fc4558a4d0676373a868c29f049d433681d906b174a2b743588ae30ef20cec85ac6b5149942967ca8a4ca0d7011c2e685cf20d238da81dc04722421ea2810c4d907fa122a076c0ed0611406e0e38e7c9fb3006c0794fa98e921f4a7b9c6ef14dd3d9e2fa8b3c9ecb045c1b14f45848a1b927a0c69d14d53ace75980c29e2f21644284ee9879a0f2c7d04ed587020acc1f04ebf9256200448f8b531242221c5f4878506de0b145fb8cb7051e3a3c1a6834b094a04bc377880d050206847ec4e95a07620326ccc3b7058a366217ec3b7058a0bf273cc6b5148135963c08d649cdf185c7d0495792ae18ca734c6b314c1385611786d09bdb36845f08cb69bcf07dc1144dcb876e227c4a187c09b8b1e0c6b18d229b8702743f24daf996e360e5f08e709b03297c1628a5c9aff0c3466e4d79a0f61e526bbca990d3a2a6a6b6ca99037629126b3ca5f06de43ea2f4c0630bd1358637d8a989abf29745128a5f1a770c5c1d28fa49a4344045364bab808e004c5d54d15958234265368aeb1efe28da674d0ff14d932fe7cc8ada995f) (ReplayFast.packedGroup 6 0x290a91dcb05277e48ea9e2cb0514b61abc55b48ff8f061bbc47f8e20837706ec52c53c380fe020403e92b6a783400c40e53bf87622a126a1c0df1a8548869108ad6a77b1e0c1bf8e20a777062c51b53b99a2229529dbc24d06c94ed60e281f724cd4ece2d98ac2a763169c1b253af823a18142d653ad95822bfc997899ca4cf499c00a53aba27602049d4c6e326561d4a355c6ab15114e9e6ee93a595324e8e35a8a44a7434d9c0794cb1810e32c29cfc07f010201f49945399a7322c429cec1b514d54e6e7618a42a7332a8c5828a5b209a2a329cbcaf514a6263c536539594a2413454153938d4e2aaa87ed0fd14954a261d28a849d933b24553928915714e469978ac0a71f4cec56b532fa65e2c0a853c7d9214d4e361ca937e9b07360c5fb538b97ee2f846d053898e4e36829c3c9e10f320dbc551909914bd369e0f28da6a70b1e641b78c9f14bd4e0e1b7837f14bd4e063cc87950dde37029bfc51318314df62858a92a6f73b146d0537981be3b02985d30b12fe15ac553537587562a3a980c7bb26ea4c029bbc05b17560c1a9bac73126d54dce3648d0715394dc62899356a6df2a740da8a6e9e6b3cd4551536d95422a5c2d98a90a6d70eac54d536782f24d9a9b4d22d161d4a8e5518b11254632da9b3c1710b594d9630293650b594b966d08aa125ca2a5a9b2c1690ca54d8e1928a74a6c30cd4173535f9c4a3e229aec34b02be042a9adcad11a2e28da9acc6a914454d5e184805b268601029aacd11149d4d4e5168ed314914d4655e8a69198628ca966cdf715aa2b142af8a3a9bef4b346fb534f9a22294a9a6c351069a0a2411e534b9a22292a98ac78526294d26549933b1ae54d1e5318cb914d11aae53c86ab15092ea65d48964a68b29e462c8a84a68707fc18453419cfa49e299fceaf140d4cf654f8a5716024134544533b959a16cc55c525ba4b6297a0dfd1e1037d4ce61d28a7aa66f0ad45285335858a2a224d2c05f1cf62692999c1eb01c22562998c0a7007d00b60c5802c82431814090532f8b662baa996d319157d4cae37182a10dcd4ca6009807b002a4842993c1f303614c96009807b002a1a7c4795323958e29cc6618a3ca643070c0d8411b823601f298fc6fb043904862d6864f02d2048298ec1cf05cd4c6e34e8a82a6331a745605317876229da98ac37506a14c4e8d386e48487090c373524fa49e0bb26c0cd4b1b014c465698aed26023092987c303060200fc0ff8baaa61b0edc53d530b945e159c515530995de28ec2b88ac4a60f2a841db8a8aa60b0eac54c530387562a82980c3ab153906ee0dd8a72a5ff172c64152fda58e1e646918dc09abf357c53452fb8e4e1c8457f52f98c02139297bc2450dcd4bd635e8b0e9e3b3c7456752f395ae29cc5458d5d14794bc692c824525df1b9437392ed890e1d4a975c17717554ba63778a86a5cf2d7c1c88f54a5cb32ec54952e3986246b26b3cd6714e54b862e48068a5bf2a9c3538ad0a5bb35cc96dcc8f14dd4b6615f90b0a5af05340a782eca5ab0cd417552d39526037c51452d1854e1f2a967ca91159206d453152cd8aee157451752cb958e2b5c5458a73132628f2964c5ef1ac94b1e5fb8a98a58b44dc17652c38a2601f2960c76304254afe3cc85b31c422b0a95eca5b0d522c1295dc6a914894ae65518b1114ea4a8c10e52b78ea2017a954d2a915414a9e9538ac89eaf3d5c53a52b589520fe421052b396064ac63528b0ca55f1c9c54d52ad953e2c3c0da8a70a5572a8458892a9836a29ca953cab70ab62b62952cab30d4e2c02000c00112b94a8e3778b0aa5432a943538ac0a53f0afc1b4834ca53b2a3c3538a9aa53737745515299857e4a5e1b490b0a52b021c1e74d6d9ada297a949ca8d062629d2948c6f51c754a3e1fb8448a51b2a64945c6b1153d4a262b68acca50f00fc4b55285864a0c3454452838a22144c040528195fa1acc55b527fa4fe1e243c38a9ca4ff2a8c3c58b0aa4fb1ac4587524f8152493a93dce7715421e2c584522f962648bc58652798a22144c03f5277938a1e5a93acafd156e1a845825273956215cc5615271954229cc4c78a58a4df0194033839ea4db0dfc5355059a0b22bf2935cab50d562c0a931c9c524c62bea934c2a324cf091c0d85265878e0f2400a52638dda2c22930c6b115f91a8e55f8ac10d46292292bd23324ad497e4f08789154149763dd87b90e4e48f292dca9f152242c45145259854e0a7c3725257a48e2c422ffc5ff1591495652191ad144d494e0bd81730b5949461e683cb0029493e09f81208ffb0afc3fe524d95d62a6c5368fd3146d492e561866115813eee5868fbb14b1462e8c58a4ea44f489c55f52498c2a16b2923c7810f0e2c227bdcf7b160d46ae19d91aaa46f48dc55a52458d4e2ab2921c33b05cd490657d8b030d46296291fcb1115ae17bc5785229a4522b3a91ecaeb0bde2b42827d04f15f948ee5828aeb15a2294c57f8a37229648e676291aca46f1a9c5815235956e1a9c5824d0b9a162bdc3308af4a46348c456c52338f021e0c585523195e61f9c564522f960e2b1490f8aeea45b2b542f78aee9f372bcc7cd8b0ea457487458652298bde2ba2913c5b315d148963588acea447488c9128a2d0aca2af2912c5590abe28ca911cacd157215c45175221959a2ae4569921f8b662672809d01314e1))))) (q (q (q (ReplayFast.packedGroup 6 0x2adaa8fcbab173954760178b9d1eee05dc92c83d4a97f004ca5f551b8d3a2bf2a8cc7432199387657b8ae9244e2b3c70e914aa1830cdc2898511273e43040d59104aa2f228443755158a26144486091052a2706ac0205511885a23da986d30d1521543e56187311591543655a86af14b143d603d80150026005c87a54938e1e524a187c30f14e1542e06f831b05f1542636e81b0aa0f027c1b787850f3224dc6df8931057e4154060881f0cca1fb43f48843102220b4085870123fa0392a22c2cb2889090e5af859f0e1a090aa82c3a51f6552a606094a8a0a7038405c9052aa07531499a882096e7167c5b989a0aa0316cc6bc51fd858a1e141b78cb7074a47f2a62cb3b240253143e954ff8e22072c34054fd997a29baa7dc4dd091953e657f8a871b4e2952a7bcad316ee28e2a7acaed031628e296ac1d325a953ce3eb85c72156537c2898cf70f9e43c450e84dd0b5953c63588a98a52b021494a54ef87961f4aa76c277028201a2a75c6db21c121ae1f083e304fe055443554e9950229ec52e8eeb144d539ea1f84810dc55396535865914d9256e5af859f12b5538e1d2911ca9c31afc52a54df810a020c3a754dd838e06c2a09d06f0db61724a0952058746481272ac7431ca9504e08885ac89631984a36446d879a1444289844d00fa165c025846d195e13fc38384b10d0206aca0954db8dd641bc36d8795022216bc2d654d9839a01f2736c6611cd9535e243895aa9ab04f465454bb8f9e0a9ca5d54d3890e2682136cb6504da0e7aa68d1eb258d533e57a8a9b27221bec3c2879496e712045b954cd80ca12e465454cb958e2b5c82a8a72a9932b04997945ca83f1e14a0f54c78dca02543404fad86de1e145f48887196e0d2c3758faca98b0f2c7c2546d8f1651b2a61c2c5113d5306563855d15ad52fe00a801711e54ece9d98b08a96f2bc45458ad7296e28f2a5eca9b1526316454754bb879a2842a5cd27b25fa4db491393b30dea32daa5bc18b130d52d61e38e8900fd52ce5a982faa9631e7c3cb878526d952be30987caa95b2b5c9c78bf7152552ae1e49265002e004c49754a9817225eaa53c157031952964a2887f0e95528e5a485cf29432d9c3d6549f901622a2a4ec57d0aee2af2a4dccaf09fe135c371549994be0cac5145497848a45aa75ec7891d7a3aae3c48eaaa92b0ecc74354938b9a1ea2a48c5ef22b1523e1928a6ca12f1e241d58369057e425aa46c50b290d522e23e847f089952260599190a0d741ac81d54878a22144c8da548586263332a41c24d0361520637f947f8b6e3262a3ec32514494e269c48aa0a8f728a45fb8a3ca427306490982eca8f342c451f547783b206b4a2a5475987220e2a39c0050596066c1a583510752042aa38c43107e951be14f835ea8db0afc40f4ca9995216b2a35c0171ef151a600c80d097f32fe44904e038f0e380aa33c369064a0f82a32ca93057e2992a31ca97057e29a2a30ce7114bd517e5378375153951765fb8a9aa8b7045c970941b028e194aa2cc4812275515e49785b3123951567b284810dcd3d967b28068a8a7167c97b5451865a3e8aa27c24516bd51363c0893704c2512e1d98dfaa8930f0c1e08f84a88f44dca1d5445859a2562a21c08f01220f9aa20c0131f0d4866a1d8e35243150fe83487aea87b4cfc4fd856f140d50ee1af835d022e50da381c7030702386aa1cc7810be617d459e880f0b720e0c3cc5437848a01a26a2c92b100224845f483831a8a1e62a1ac4810975208e1c3882299e309ac6784dfb994e37ea8f9c5ef149d05a60b491a9827a0642710c943235238822bfd1f3145a15fc5525433865e0cc45115431971232f2a17d42f03aa2d7c7dc542f84ee1c140e690690902443aa16cb5f0f5d50ae6d08a90a85348145215427810a18146965425920a251aa11c5bd0b762032976d2ed0dc950864ff89bf0fe14bbe3938a84805f00bca1081ff25dd425e444894506961ee41179096a84306bc017541f86ea0afc1a5541d84662032a0dc5ad0dbe0d8aa0cd4170f022c0c545872722b1505e3dd87b70e4e4efaa0ad2fb0f71504e9d08308a7af4f5c587541180c641441c5811f183136e63c18db8a7e309dc97893f11f714b9e97387a8a81f0e445af540d87860f0400a540b98da07545af54098a26246aa03d13b049a06c424386e5054a1d4a5f6cbed0f7138865f48e209f0b004c7c253d58a224b0a70cd2591c314b862e292e08907120c00b45e980ce17a22bcc5790ade4f52a02c35f06c60a7c128540384ee0e82a00d297145d4ffe1bf8a70a7fb0eac79a53fb8b4241429fcc6a9149d4fde89b8c18a7eb2c2c84c8a6ea7e721d445d53f1a5ee168c82853ef959a29a482f8a32a7db292435a8abea7d72a3c5238aaf1b4e29e25c8c39117214fa635a8a58a57f49ec95f8aed24f638829f3c4e30ea14f963008605002d4f8e55a8a590d762bea9f0ca810b6629ea9efcab527bb1acc57d53b3a7662bb29edd3db154e15d451753db8ab6157c515524fa1e2493a9ecc343060515e655285791579333e53d8ccf14594f4e1d28a98a6034c043db5273a4e62ac2683cd0727a54f5e1d88a88a7ab15cc555527395fe2b4c9398c58963f0c6458f53d3974e2a1a9e8ca8715a60fc451c435986b21b9a9e7c3b1150d4f3608e8364a797499c1008014a79309040d853c78d6a) (q (ReplayFast.packedGroup 6 0xc5c06f85130a22238c0e68cf90cfe0cec8978403148a4d2428e81e50eea230c3e78b5319e53bd665c8a9126da2a5c52f8a291efe0b546df876b126e4e1265cc77b0f0a3bd4acf836f236a144c2888cb9257e544c88291c11dd21dd4836841b0cf2526c72a844d08e54afe911867f0cfa100c37594db296216cc49b8dbf26a132e695f89371b7e32e4201867f0cf609e438c84ad09725334929952c9973488c65c9350ab3f0cdcabd51b586de2af44dd89fb12ea3bd43c28a63057e46d43be8339145a4d4c44b889510ea20845f491930cc619943f29022a36b0dbc77a877b0a261444acf91b50eea3ba677487caa36b24bc55e91b5220a4d4c0d588950cfa2fa437594b0ab3f298c1b78ac324964afca3689309ef33a1c31c4ef58ef63bd47fa8f790efa4e549a4912f111154264b18ecd29b5538e2d99528a9b737249c24889a44622229cacc9109fe135c7c3534988e611d482e84e11f0f4a543e94f798ef63fd477a85570eea2224289851119f244cc040807f00fa449c1b788ab1f0d359e38c867a91131e141b785130a2203d49a488890746222c3e98b590e8a538c03e8d670cfa41bc36d81110b5a05240be4d679b02071c6b382d52a5122263c2836f2692440c2888513111236041cd834b069a08bc08493950fa62d643a294db121a3e847d98f78a9b73604444878506de0d3408480f502fa01f40ca81490b5a1b6c33e867b038e100ca9485b3197231849c253958f8a1ba4372859f20de05440b68192a693360495f8937127a21d441088010cc2357c922c28b1471222e1d28a2691131e144448887111621fc44a893d1abe4e149a485b327c242f66718a329feb4ce453d8a2d062e3fd277ac77b0eee1de43e787cb2a5e155c18583a3054e3fd41e7816d02e63bd419d820d0a26144403e81cd2a1219f277ac78507360cf42898511220601f40e3867d0cfe41bca6d840302a224dc2d78ef4a0af286452f4ff5957a2ae453d8a2d1f4a3d066188ce28ef7533c2858f41265a1dec57a8acf1fea164c9224ff595ea2a641b78785141626147a08ff50fb22bf4a9a93050f7237b49c5894512861bfc38085bd110e1fd440a884510da415cacf8a82a0af21fc162809b10420d2c7c6809903d60bf27faca9906de1e1457a8f410efe0c2c9ca8c030672415c51a8a6b14a2429c15f8ff5074621d485e539586162a643c28a83272a0b149e9833b146a29ac5bb887f21791dee6bb877b2a2b1a74504477b9e82164c3c2932d0d3a26244e78a0f15a228dc37d836f0f2e24dc43a887f19c62a143bd87d9160a4dac9cb8a6d066e2ee4a8a539786de0afcac4477b8efe1dec19c939699c70b1418b8ce2ab3f1df482bc339066e415aacec5930ef9566e52286bb151d56161d595889fcf206c7f3834c9a230da415f830b03163ecc05f83a505b62a2c61c8339112a344452c4f419e82533a802c04906d64012a67cafb0d3a2c0a7a0cf412b0a0cdc19d94cf0d3a4e52a67ca9b15d6533c51b8a85127a200469d55859e82566c91392c7127a200449d88ed15d22a643be8557146a062c69d8639150613c4ac28aacab3756447a0877d0aae4c642d9869d1536533c51b818b127624f447688010c7234ec2788a85155e561669f957aab072a6c560958315d53d067a08ae915d63ef4a318a690cb241ec5a14f419e82561454d4f419e821dac3c28a912b33297c16a8a289e83394c7a0876d0cb2539416a8a349e83394cacb90f7057e3d02acbc5b32add565634e9554ab272ba4ac8c69d15d5563e34e8afaab1b3dfc51f558b90420982ac4c323017e3fe67fc8260ab0f0b1444f887d0e955616560958394da0afc16a8a36aae755cc53a5581857e55caabfce711d56250aabbd57715f553b6abc82e905d649bca76557d84ee01a2abdc5130a224414a898dceaaf302a409f80d0aaef1a8455a4b7d96fa0ba2abaca652ad229caab9c2d5147d55c66308f7e9b6b02fc6da556fa0f64e12ab6ca290bde4212ab5c2c51b3555a62f78d82aacf1f54a498f550f9e2d3c3d485110e0a2fcca7d8a1d02824922ab2ca9315722b347d98a2eaac729b453586a114c13fb65248fed149d55863ea8b4f0f521b6c2d6555f959e1ad452555199cf229aa774c7cf079a0a9c1d195190e863ba48fd92511ef2004c4868fb3125d55762888c82aa8f1f543e787a91bd2551aaadc5cd16be41a413c87aa89a305040a38d2d0b5a134432955599eaa524c834555786d22e52aaaca9914d62bf455f8ae9146a0eac7d9555394ea2adc5648af3147e1034aa8c4f1017e062c620554f9bba2a6aaa6c6b514b5552e35a8a4ea07f40fc28e55498fb6171c67b87a920d212b425993652999551e9298ca8aa8b2bf49148a830f120b140f29543862a34d2aa0c2b5238525064a09108aa331f3c3e58a21079a5462a9fca5f1482298c534836f0b660ad45fb893d1002254c512553d802623ca82bd0f72a7a415c57e553d8d3a4e72a9dc69d248954e6151820eaa6f1c9c58855358e4e2bf2981caa1158e2c445788a3d14e64c0c7d954cba99628f2a99c4b90e3554c65648ad9177a28fa8c1c1d523061a02a97c7cf0f964a5450e552da9be1f4a9cad395153154ae97d871f161554a6527904d15014a1e0e69286aa4f134425384fcaa4b2f846a454c78d0207540e6910f090e49e43a994c6aa474cc44cb5521881a) (ReplayFast.packedGroup 6 0x12c43ea87cf169e56fc1e68b2d0ef247043bb850b29e628742ca84d708de551c7aa94932ace1e9e3d38c06aa8f2d3c26e955d2a8d56fe25887d50eee142c3bc830b169e1f3c15383a32b7e1d0c1e781732ac216bc2e685cf0b8e13fc71b8b4906ce301c6c085952b9255945488a5f2b8e29daae4cd812aca570c79b95c714d2341451255c7942a571651b869d1469570eae18a7aaacb559453255c3957a2ae45318a2d2b833f4c6188d5cab7f12c43ea952eab7b103454755bb9506290c35d8a789e6f29ec52e8a811e6e289a705ce0b157112c628584b0aa9f553c6ee92ba9f4f2fdc4af8fa6aa1b54345815581ab022b22adcc6a70d52291aadbca8b1b4e2962adac2391995560653a8b111546560457955b3851628caad6c4ad0cf556a60e99360a26b073489a55a18bde255aac1c6a9149155b625a867aa90f521c6ee5323946e41fe6b98c6120a91b6651986d91471170699184a10b81285605f831114291cc63989027128636da6d5c6a914b122265a28a808ef72b4439cc6a914951b662f786d889631dec44484b115422c0c56b907f0e722c44a9b8da1128a21fca878a8b066e36ac3be550f99c628f283fc4b116062b1c550888914e60afc1b48a3d051621c45da907f27122c4283fc7d90eee36ae2c99236896312c4acf877b096236ac54d9245257536ae3bd888909621ce44f088ab248a4e641d5907f150a294c1628dc7112a224c7d68bb51b5541fe4e4907ea7d71aa4521507f8a26144439383ab06de36846f6894b0dd6200433e83e1039a41fa922c33b226537ee2c98bb898f71c9c6f648abab5e278445592fb1b4237b44a286eb25d20b145ff95a491572a3458592a3058a56a239cc7d9180655b2258c77b18f62784ac184b1145225b44f98a9b152226cc5518a5f06460dfc40b8937128a098484c83850e720ecc2dd8dfa902f02fc2af8dbf10ea330c76682e089630dbc63d877b1156560c2588513248a29b45318965135627ac53a8a250e4e157c6d08ded2716251437586ff0e0216f46df867b0cfa20342888403122614840cb81ad016e1f9437384310cc611dc40b524599d206d46e1c339290d33a615f8ac927d628fa258c36f2a1e33a415f95af09624bec6d08945128621d48139244915731ec4f088890ef63604455896d13e62a6c4d98aa314be29dc1d895ac91570dbc6e188ab12f227fc4df8a7d14ca2b6439383a5061a37b413086eb10ea4d7e33e81b31071370e4c489cf141e568456048ab86de36044f0862326be56cc4b289ab13d629d452e8727115636846f6938b1482251437586ff0e0216f4410867d0a2220343318665038e370c48955b38c464d7c1b78d8127d6278451f83ab2b63289c4ae89a313c656b6186826110fe20840189108a6bf0dbc4ba89fb13762b245318a7b26721c9c64a830d04c237b425288750e024d7a674ca7519d256b453755af960a2bfc97d95ac89634a8c58584b11261543e5608ac91586543cad6c6ef1bd931ee444877b214e1f643e587790eee0a9c2c9956d079a0ce463d51a98ca646a42d6556d8fb21ddc2c990a70f960a9ca9783cf282619ec33e92b52ad956865368b05272e28daac1cab9152625e44ff89bf14ca2b649cb8a2eaa7f4ad47ed552d9b022ae4549897913fe26fc53e8a6515b20dbc1d29589145d4e5e1d59396aa130c3418b8a24a97b29dc2d48a2891131dec44494bd15e22b1c56b85591542567c5458a3d198f0e940c580df062e338c440887f1076225c08291ad07ce011452c82ab198d34162ac818b01be0c5c671887d11022eec41d88a11ba204142a08403008a3412a5ec889154229cc563939595ae2bc450d89db132a28f465cc369057e15640c580bf06463ecc1458f3307520e9c4388877187203f447688951bae0fa459e82b31df12226444939128ba24dc43f8ad11536560cacf8a8519c628da444ccb91d9222249ca8a91152e4db45498aa3151e17bc8445395a97a22243ef8c03272a33b4a94539599722224a5e87df18064e54ad091b4a97b222465c94bd1bba1f7c8a28889197252f4a969394a97b3b2454b936d15262a8c9c385ef126e2324a5e539593c23b2455e8ab915922a9499c9510a7274ad433d4889997222249c983370b2a1df2943d1330a2614449438b8ea72732e4ad58cb9272a4e4aa83cc590a820594a8353eb817e0c8c623d05f188e3d329cad3950b661dec65c8889272a3b242ca877d06160ce4a84953e911332e4ad58cb9272a22242ca8bb929c62fdc49b887f0d4e4faa444ccb9111256ae3538a8eab53198483d55098f0a5422ad3c6a714f1569643f88210cc253e2444d39519721dec2ca88890eed568e0e68b8eab0b4ad4995d32b2adb025437353959bf232e63bd8cb913c24e54ab69585152e4db4551959f152617bc2ac8d4d1cd556169ca959f2b0956862d98bf7126224f45da88011a7629f483a8a8cab0b488c3bd8cb9272a55b44f087df0ef20cec9cc94e30756353492e556d952255a6acf8ff4a72b32e44f093951bba1f7c77a91452a5b46d46c092bf0b664e1c49b893d1b7e20047758d5ea72b2a4454b936d15262a8cab68a5ea693421451452bf86de26044e38a0714d2561457951b5946628bc51f85b32ad13bd655e8ab91592298c51683ab19e73f547628c24997332e477a877b2b3e4e5453b8a93152e2a442ac936d1452))) (q (q (ReplayFast.packedGroup 6 0xda43c2879717ee129415f95d102c20ea494f55d782ba2a7c56283690f0a0afc40f8871051628eaae8c5fd11be239440787f7074e206aae4c0c10b6a147a75ec7271d79567e0ae8a9f059e5722ac4c37f2b1138863778e2086f30a3c1bc45638ac65742ac3c7892b0d285615e8a14aaf7142cabd45538796154a8f4c17b23d152be39e94af0042314c3e5861b2b3d575639e87d90f96180c30687cd02f6567e02e869b00be0a7c3749259095a40825c0c2f701c603845c04f4786463d1a3f5c4cd0fd5512e3c0944a9c431e2c7104f6981263da29c6c06327194c9600b932486f31e141bc4121a75e0482018c0390061446604891189e230c8c7884451807611424a0c30d128152c63c694b0aa231584a88545b80c6516a9a8d22326a14e0673b9380a5fb39dc97e51678632459a7fdc1d31ff554ae2c79034a11315b48444f5f88663d7aa5ac5592b3d4ca600b93288aa71d242a9516f849a45ba8f4c08323d14646033919098e716d463950e38ab2438a001c2cf0005504e3029412a6e314449b85141803a482262fc57118bd3d3615f8f4ca0eb15948a04d7f857a35fa765c34520e9322e6458eca98b3156c62c53fd8e8a52d298ac6852a554c2e15f93148ffb1e143fe518d8972463292fc34527f9442e30190aa892b1dc498543ed892a0fb2879c7b124bd153e2a7910a87f30fe4879404784f6011aae9c2bf0b661e1483d8d72aba30ea40c28c28ab9f13b431855cd818216d485655cb811e02441f455c982ba26444eb8a17158a2bbc56a8a712b7f32e451d559f818216d479955858be20614319555d8d52295a926c6a5160528262f78e02896302849a6415d89620574926850b14113d9e77c8f66a9374dd45558a611f6628aa926c7db0b8e552467b87a91baa2d240a081470eee16b43298593143b121c27e4a098962057450e91f7141212c40ae8a1d2a7647de3828cc38cf6561433e4a1d8962057466193ef249a2874911959f22be2a6c54b8a93145229dc39385ef1c1245628afd2230f124ff4882925d247a2a144a288c926b5441663f87271b42251443f95c519c64c6a661d24d143a12c40ae955d0e2b1c1433d841b293619f40d9840319861e2438a8ef51eb21c9c1d591f715d5330e9118a91152e2a4c5148a5f0bde02fc1918cc30ff223342d7887922be3ee238ac7050cf6106c603867d0366105420195bf0a26544c88291c106721dd44a884730e2a138482e55bf8f123bd49118da127fa2514ab28dbf10ea2324ab08cc3144e56561b48838aabb2874aca8a9b1312273c5078ac115d62b44aa7ca6d290f32e451b4f1b8f120afc78d524d943a05742588b05249a546c9f7c705285e19f2802c18b143e26645518f35151a338c18b80df10fa220443f8bbb1076225c74f810502620f8c8d69004a49b28749f74a0994122bd2848cd0b113d370e2888b8e82bb142c258815d0fb6287493f92231b864934acf948715362a4454b8a9314522a7452f85ef2296062c05f83231b3e25144a48a8f1b7e20dc46488ed1986041c29d863708060114848548782ba12c43ed8a1d1b86521c19c8ddca49b370c50e84b102ba1f6cacf93ee9b8712c40ae87db143a370cae58aa29b8728746e184b102ba1f6c93f93fd2aba49744a58801249a2b3451795652b7e46b41b38a4b268b074c921524d943a12c40ae87db24fe4ff4aae925d128a232443f894b1002488c6e1924d268a0b1467186d9146d4d163ed8a81144e46b42f78a43268a074c19d82e71c7f1e8c71f9068a49b49fc9fe955d24ba251443f95671296200446492fb1b024934ab0954f0db219846ae8a86aac329a45128a5d01be2d82aaecad9160a28fc5858a8d0cc255726e1c50b1b86567c258815d0fb6488c50e8d0b24fe558497d95cb1b42251443f95c9150628d46718aceab9336844a288c92b91572e9118a97152628a453b8a9d0bde38248a555c98d3a48f4ae3d35b150956fe5668a7d145e0c5c7d15567957228b46718a7aaac32b645518a3f151a55761629553a0ce338a6e1c50b143a12c40ae87db1a1649fc9d393ef25f6370caa7d3ef1b023c6c7745547895a1c5aaa2c1d50cf94fbe56486a315453c6e7508da08d472b644cc89df143e28fc53a8cb915e5057650e84b109a2057460187790672553a268c5c72a9233dc3d4827b1baa13441cc415d943a12c435187a90f5a142c1b387790eee155c78d94932ab22fcc0a08d2d010e4a0c8d881971b020c2c93f833d1dd2071c9fe8ef50cfe06c4ab2840303be4fbca9892fb1b4217bc4a289431292252c41b887f1192221c476880100020bd45b0853b069a0d2c757924d144e2a1c06c815d046e2562a98ca3f1f6629d2a97d53114e93c6e25887770ef21ea43d6827b0a22142c6f48717171a12dc2598ca9010a11346ea833b22591a8e25885cd0b9e1a8c5f98c068d4712c45af85cd0b5e2874a978ced1e36488c91d86a321ed5226aa28a508d471a8ca95951b1b4225146df94890a3d54be2d78d0b143a49fcaaa952f0eee155c2c595532a8e1acc5475547a5f628749fe8da11296200434e924caa5f36049118ee91dea4ff444f881f1286230c92e851f147e02fc53a4ee995222a5c5498aa3145229dc2f7908a943b12c43ea8779143a41ac19b952e943b12c45a787d50f9e0a9cadf83cd143a3ba43a185c719ee004c8789560943b) (ReplayFast.packedGroup 6 0x1c1458543a98eda1da430186010c0a188c2f5888b07522624507807b160a2c0c13e936b1b0636bc3dd85bb0b7a250c5f488871036507c216c81510da02621d4c5eb0c46180c445876d0ed2180432c8661085a0ea4738847b128a232431d8ad718b22ad231dce7112862fa44a2887506ea35cc65b86eb0cf619f495a81b327520b7c5698ab10a32367a1d4c88b0ed22b644ef8999143e2c4455b92a718b20ea44688be9194d11ee9828acf155a1eec5d08c58885b19642f586230c06222c167839b0eda1da43008593085a39c40da8945128621d45f4888708f6190431d863f0efe26c41b4828b147926c61ba8cb70dd619ec33e841b20ba10540d981d1038e11cc16f8069007a02cc08a81508eff199433186590eda1da41678afb260a282c4e5898513620dd4411881b0b76575a23dc8750b260b3c3bf830b0672497c23d8ce92a5a2b5a674d48d06ea205cad8447b95f60dd4452442d95b22c4457e836919d100c6018909c880b130422886030bd6101454d957f1609101626084510c06180430285eb1d7a2a4c8668aa31522101400795aa880b09f44f9896d13662a848798ef5151e10b42ad8c59118a3d7c46888c905820b0c5dd89450ffe1eec70183b50fee2cf445c87e908f610141fa4ef595420dfc879859321ee1c9c3db89450efa28a418588169d7b130422886030bd63bd43ed85c70f5a0d9c15f8fe7001e3fbc75e8789156e3dbc75b4fef857e2b64517872705162f9c3de4fe795921e241d587270f8225144a5887f10023f9452491452acd3bd626084510c0617ac77a4ebd9fce3af49534fe7857e23142168ebd156d3bd6311888b057e50241ba8785103e21c4abf8eb7851628fa452c28b1469222e15f89fb12ea2b2456383690f12360c1d58daf1ce212944a18be9110e3f9a228c4c1111611449a546d994a61b045574451914a198432c876d0ed217ac1678eb708a226cc549896d152e2a8c54c8a9d0ab21c9c6cf87b7151e253c38a936c88a3229465886610cb217ac73384511e4a2b3c5698ad70d471c1479c80950dc9114645282cf0ed23adc33086590eda17ac22882cf24461a8caaa8e711b3e25144a4949b1b7e23244768715181240a499f8aed19721b62228c2cf0ed23adc32c85eb0eda0b3c9ca91b508a24afa75bcef51521229630b86150cc2196475b88a50faa402c7f78a99153a4a7c866500b959e2b4c94f91d89fdf1f5433086591fde402c574929f15d9402e330865920164a7c51c89d3131a284c65c529f8e0a1d1492c87cca01728d44e58985141632e27f7c013002e51ac00a890d114600cc4488cb8914b3adc30b86150bd6229494f44518ed20b3c2ac85b3270a536c7f78937005236fc46484510a7522963b6922326864e5413e88a513f22b32452c8a5138e26045038a33075216f483f48a58cca198c32c85b320fe402c7f789e3134625740c28189114a3a1aa46ca3d15160da41f85343a8d6243416a8a109d6f2a4475b9343158d222e445934b95a22a6c5608a0f13122bac4e794869dd3286451b4c1f8d3a2b3a5deca3f1a2e2a32472c013002e541a445c4c1111623945508bbd183e4aec652c3392919307e6a58ee8977b2a5c54885eb14522a4c3ea8b7514ee451495d488b8982567c44582cf194a1a8a5c2c013002e005448a488b89822394acf82bf0bd60b3c9ca87d5183e3d54a49836711162b34ab28a2f03160e94191828b14fa30e48a288952695222e60f87d524460afc445914526b20c8c1458bbd004621c443b85af01fa51b447687a920524cfc3828cb915d9222e91182bf0ef20c2c01195b31466278c4d1888b144e2e143c593d12ba31c146034c1f8faa0b3cae89565074a29f48a2955e96eb0fc460f8b74aba31a744e58ae9130a282c65c8a34ab870c8c51355b386d20fc44f78a81135e32e2acfc2cf2b3e2b243c48ef4ab3f239475b8ac6aa0f00544974eb78faa0b3c75b91452b055026abf8b109edf21c407e8c589d6f4ce4ae148e591ca2a4c548878d1edd2396a0488e51d6d50264729342a69312cc27f53438c2e18547fa851313ba4d0c288892ea68700549289342a53f2a4c5488f6fa6da2a5c2f593489e4b1e349c78d8315b13ade3c282bf0bd63adc56448e586de1e1415f881f2ba621c4ad948df947602fc8318f2505bd1306acf815d16020b3c26085c711be19643308af9160e1c1479c851121c24ab40e3940891bf567c26085c702ba2a7c15f8b0111be2be44728b070e0a43845878ca59d561c9c5ebc9431b41239654f8b010d8e1e2c38f94f310422c3c4a28da091bf05743368b148d0f1444a0444c182ba574458692cd098117f6a6287451f0913060ae8b01153e1e14acf862315aa2b144eb8a1713220ea406085bd194a329a1d4c6650cc6198432c878507521c04159828f126e24e449888c91216221434385410a76130463d85fc8983133426087668bfb05942fe88df11ca21043fb8f8d074e4a7a452c28f126e23246df80570a3e3d8c28e87e5114a1044216950687531e141b482bf1ede16ecaeb83a910e20eac5eb4f6f8f0a0da415f8c9f126e24c46df88c9110a3d8c3f6884310d24d347c6810b02c214fa1d4c78506d20afcaeb87f5101a21c443a884510ca1f9444280fd126e4d347c68f6f09920ea2aebc80d10221f9442a80b905b60b7c19081c0aba30574aeb8b0c8753)) (q (ReplayFast.packedGroup 6 0x14ec871910701aa0fcc5fe8a8501c2026c57a8fef14a6078484787ed06d6204204dc65f212a1fb4406884306d63e3404d409f94da17ac30a861700f609f47f38aeb0ab2283c4e7932f1606517449b893b1b7e2324476851f0a7e441cac286310c66027c276818b104d195e260876902ba17ac20286590cc2195c5498a5f15222a5c54c8a9d0ab21c5455187270f6e4fbc550936d1a991c560ae85eb1b3e29dc4ee85af26da1f5481d46578982198432c876d0ed205742f584051e4a32c46e987150cae237c9f7924b15a62bb45859301128a23245b080d517fa3fbcad248df9962374c2f58abf159e2bf49828ae91ce254444a28aad11922d8406a8bfd1f3d195e0ae8e670bd61f7c32b8cc7180619843b6925f11be2bcc5768af11ce23eb44a148df8eda40145888a8b211628f238aca7514c6237ca728a6f0e2a47da792c15d0bd6185430b8f251ede3f9e3ea906b2ab2342a7b7c15d0c2e18542f58fe7159a2b5ca56904d127a3dbc53e4fe79fce402c826c3370a261444987805d0796547a805c6610eda402c5408aed28d62bc41d287451f5a21f485e500b8ab240145458d2b147940162ac86650cc619643b4836f0b661e6449b893b1b7e232447687e71812147c62c90290a7e18c404f849d097d3f9eab48ac69e4b19844b289eb14ca298c53494e514de3e8413e8f2514e61f5494f4f258ab219943b4836f0b661e6449b893b1b7e2324476851f0a7e14ecac2809f12b1331e7928ad6898305742f5840509822bac5608ad1153629b46638cb1160a374c3c48e71128a250c4648b6101aa2ff4a618a84998f2b045758a6d153605742f586150c2e01ec663833707963f0c8e34cc795a215645428d2b146d13060ae85eb080a13045498a5f15222a5c6638d9f19622a8c6e9872717fa03545b088c9128a1a743db92e515324fbc93f4d9f866e057430a8617219a0f2c665cfc324f1331e5498a91152e15640ae85eb14ee331c551872707621efc4a288c91a2e28a2663ca77152605742f58cc7148a1ad454c89dd26da1f54aac49dd952e2a442ac89dc998f2a5c5498a910ab20cec3bc87d526da27764018a288983057420284c1198e32c46e98ccb13ba299419b8bfd02f22eac34e8acf226a4a0a4eec15d198e32c46e98d9f1bba3ddc5fe8209003227726cfccc702ba32c46e9833919c2367c5fe817925062eaa6cfccb11ba60ce42f58a7514d251844a288c91d622d82674c94511922d82665c4050982331c0ae85eb1996299456c8a7d0f12505c4a2887f1b4e292c7f78c7e999710142608cc702ba17ac7f38ccb15e62a04527918b0f120b14aa14ccb9fce10140ae84c1198e367c674925f0bd6156480293ef24fe4af498a94171ebe25144a18949129621fc464890111da2004a7c8b61205214ec99f90e310e610c466589c917024952665c2cd05961fb43f288b7220e507466550059fce10142608cc70d3a52227f3c40502ba13046638d9f1fde3f9c8af8af29fdf0cec0ae8cb103a644d41078225057209d45ff4fe7880a1304663953b1f3f15642279105147e401457e4d9f8bd629d46c087891d425182674ccc719d20572663c15d1b3e331a729c3cb2399367e2f587d51ca6367c3ea8c029b3f17ac30a86170faa394c6cf8f818d522902729ce5314ca556460f4e539ca629a467693f89ca7394caac8ced0ab24c6c69593589ca7156452e8a251a57345c6958ce2998f057430b86150bd6331c7298a7314220f2c8e68daa9ca705742f586150c2e331c7298a6523b20f2c8e687389ca7057430b86150bd6394c77a946b079647349fc4ef58ab216cc3c28bf7126e24ec6df88c9104223b460487e70a3e40a45cb82cd0596441c31987e5031620940614e538f0a25944f58a691f420dbc2d9855904fa1e64ab7893712760b3416588c911da14ecac289589b3f451419c87c718de4dda663cd9f14e62a2c5788ad70ab228f466394ce9b3f367ca718e5314fa41345254e53aa5215647298ef49b3f367c5668a7d295a24f47b7c8011a7628ba6cfc7851b3e2ee42ab8e5315024f8477aca2717ee3af60c58f809ca71e1416289b1103e28cc4988f9e9b3f29a46c0959699d317ac9118ce915ae2c44545956b147933a69118785236a3c944d88a8d27c2360a4d8c2c52a2e345a46fca7514d229cc2d99574898305742f5840514c613046588ac91ce225146e9869d157e1dfc19b8f7717fa44d4445c20903a645ca3bfc87f2acd195e56387df18063fd2320cff5158d1306ab48ac70faa55647294451866e55ea202c399098210143018b0f153e0afc5628ad5160217ac1b484510cb21984331866515f22c1c3208705212e36fc43a88de8c832c3c1d58369057e275c50b8991161a36bc6c18e71094a16f44a2894310ea2fa4443881b2bad1146abf8b0e880b0e645628ad5153e0ea65778a171322275cadf4399898217ac2288603080a1da43b683991536196433086630cca2a6454e863b15422a8c54889f312da26cc39387b7128a250c43a8be9075118ee2e387db0e0a1ea21d4c37f1cca329c64f8385094a575a1ccc76d0c0618042f582cf0752171c3ed8cf70f520d9c13d8dd50732051c31d8ac1160a39c44a28875051628da31dc7db0ed21964330847b0c76003c27e86570aae3fbc32087051b3e2ac2320c6590ed2367c556463ba4961c1455f447b95fa) (ReplayFast.packedGroup 6 0xdfc3cb876b194a29ec464887f145a333c3448e849ab313bc2db86311ab24282830cac70dd61bbc5618b6b1caa369c826cf6f11c931f63ea8b819eaa23cea49919c80e73e7c039932d18fa2bf457a8ae9245254d48058b81128a45643df8a8307460ce467085110a2623ca5c0cacf18e6156450589cb130a2bd443f88c916c214ec06a843308622e04541833906060e8c51a87bf0646062c8429153129616c4806c21710020f9a63ed00d18f9007ea2c8513003d403699680730d3a1fec5758b050bde28dc75a80df01aa2a145e9851103ea144c0204eb58ab2317c75a853e9fdf287c8028a3e97030af41d8830d1701350e8ac87bf14f60e8c19c851106063384289803e80e701cc6a18af5157e2b3c5748a6b1fde402e3548a509fdf1f548a28a8316ea28d26a1cfef1ac502f60c585592b0a3a1c05e8d430a3d3fbe03995911fde31f2802cdbf106e21d47a34fefa6321a743fd87d5228a2a1451b8b7594322dd42f5908c9fcf1ea4a0787aa80e701cc7cfca6b1ac71a74536407380e6358ca674ef5a1322f8465d407380e6533a777c3c91edd01ce3b8809f265a3bd45678ae9244e15641bf8d9f138a2bdc8508783133a24dc03989349b3f3a8c6cf407395ee1e0c9de893912762414476958500e5367e6cf8f6f297e2dae777811f16d53dbe08e8f25a76e4f526cfc3c724ca0f2400b953c80e7232457a8a0b130a342c6c1882100e617b41608d9e9deb4cb434e939106fe1bec3cf8d09926e36fc6844eef8e8a092c9fe84890dd13a8e24387431bf32dc49414da7878e52aa6cfc53b1efa25626b1d593209e1e0499685b31b3e2bd491495351ac642626cfc5b30d3a2b4491e9085146d360e57b89c50d4e35de45a8e6c999717a4a994c438606310c1844cc79d1214444894c59861a21fc464902522120bdc999853a96fb24dc6df8f7f145d27763dd87b70746237e38e8e8890871e0415e83b1061a562a413cdbf2b191ef615e8d788caf1224126807c885b057430185eb085a2a4c54d8a5f15222a8c6bb87bd21e61c9c3db89451192316454786570f830cdcace46578bd62a4c39387b7128a23242feca7718f228a2216c15d0c0617ac2fe86570f7a1c542168b0516060eac6d787bb0dd6252c40095af0cfa074c529951d1b8e2a123dec7db2ab110b622887c102ba17ac3de86031ce2250c4438be9128a21fc3b687150c02181492f9567104e27fc4bc8ad723b22fdc65b836f194e206c13e85bb085a0d2a413c5eb0c0639c44a2887f0cc2180441388431157543c54548438bd639c44a18be9196e1bac2d293a8904f22ac58447c18f7a057430186010bd639c44a2894311922fa43e083372b3a37e44218c5915ae0dbc65b8e230dd6209c5694843956a0dbc65b8e230dd62ac4413d4c7256a4ea23e0c15d0bd61ef43018e71128a21fc30095670f822b5c53e8daf1b4e1bac5ff8a4a8f831f04738894317d21c54236889f12d227bc4d78a8b059a0b2c5fb8cb7194e0a3c2dd86eb102219ec9d487ed080611dca3847c19ce2250c5f4846d15164ba465b47bd82ba180c22892452731195e2fe815d0c0617ac32b8b050f7a2c0c2e387db08a240ec5428d0b08d91ef657a815d0c062c142f586fb1b5d195e2fe815d0c0617ac32b85c70fb640ec685927f2a364bec228925f0f82251441082c52635195e60f815d0c061c542f586570eda19646858afb15fa0dbc6d783ab1ce21bac4a18887069608bc2d286e68e2b1e143c48b108caf057430186010c0a17ac32b87152b1e39c44a18be9128a232419b932906de36bc93b86eb1996144415182a7173a4c4c06a952318ca14fa38ac15d0c06546a32bc65708da4c6a32bcb1115fa2a341b786fb058a41822fec15d0c06180430285eb12ca27ac5368a631f4229d413e8789075617f43b686610cca5394537863b14e63d641b78d831b5e1ef438085bb0b7a250c406888710ca40322fec15d0c0629d430286011f4209f45328a6d0bd6298c4f5896528c22514512855f0f122324410853b22a65112236c789058a3a8a118c5b317762fa48a687e6813f027c577840514e22a7c5808ad5158a11b49b482310cb219848028af9160e4fbc586423194e22b54587936916022b143c48b13075639c44a18945119214ec5778b61129223b4883894b100236fc77a8b0d04620d3e3f09558846310c44438ac513ae285c4c88af91d3e227c16682cb0fca1fb4406884306d63e341a7825704620f940c28958841f074c89a820e88db027c577840514e22a7c5808ad5158a11b432c866115f22c1c9f78b0d0b66144c5fb8511126e246c6df81cd1dde1f9a236c09f080a29c42368b0d160217f432b955d2ab2074c9b090690f461a0c20d8dc28caf2a7c54482c515aa4fbc58382298f16554c51d420f845a08a414b820e8bfb027c58a44c183160c5c6718ce5130d11b6202809f158a2a7c5898ad515de29c4580878d0f0a3bd42d98bf70bd624dc49d8dbf104223b43f3851f058a100c0598a890d3a2be432b82eb226a13040e99287250611b42fe465788060cd432b8a570d5e2aca32bcb1315de0cd451d85970096062c23a84e70c7113065be9135230649bc1cf918502824a0c696409f82ba17ac20284c10cae273c5758ac11312283c5688a9b14da156404f8cb1160a374c7388945128625244a5887f1192221c476880116c2)))) (q (q (q (ReplayFast.packedGroup 6 0x37606e8a368cc7156429d8a0f139e207433288af1ba234dc331472ba776375a332c5590a7631cc50789cf13120d5410b881d0de620bc457876713d213c42908663972e10d2203c7050dca09348e340238c4e01cc3b8809f004611ec2038a690e4e2bcc578837f140e271c4c0823f0e3a4134395872913a22d0449b893110ea21fc3318a81078a144c2888e891239198e15e830d204a207c16d881d0cc6199479644078ee2027c039802308f6189c40384071069170e02d8bab0b864472203c771013e1c74336871f1226101c5378b6b10b21854737485996d61f4c1e488591f41101e394872b0b66156438e837f061a23e46df887f1192101c049808f2b96402431c44078ab240a481287e7057a0dfc2d9830d1e6602e401294b5103a229c50485eb0fa60e8c88481e9080e1c0476a895f214128262d9855921122e5c20884a31ab1244e38f8771013e1c744898a6f14ba0f142898cc6922716cc2ac88f91b7e3dfc7b189130126023c3aa9082922723e446490291b7e1ca4395871d122614fc2f5825929d1244e1bf88d3030a56140b188e911e22fa44009171214123e649b8755214120d638e871f106922a60708540906b29cc5848835151628f406f8a19216e3ad241ac3c50a2614447448924900f189c3b8809f00e6008c23d8806904f1e042f785b30ab242648428937126224ec6df88c9176a23b47b1902916c22e9cac28eaf11a5201e39587290e4e54dc53a88270b660dfc50f89df1332156447589372b0a201c8508b3d057a0c3438086ff296a203a23dcc7d0e3a19b438f8727262a11ec41a93930dc521662438df8906b1c1463e8f390cf6106c9f883efa33a50b2011c3ef128a24dc039802314d21dc404f823f106a2bcc63e8af1209a2d0241ac771013e08fc3dc83b1150232949fc4059a0a20942011c0231f021dc404f807300b231f401183ef126e189c6d5837f0b661e643b582d526b101661f7894500e61dc404f805914ea17bc65d8a090f7e29cc53783a30e0a144c90c851128b2244a403cb11151a0dfc2d990a1051a1e643758b0b22ae44ec24385ab281a4eda3b2cb11100e28fa05ec37f1da5016601183ef0c4e156447588970d52296c4b089a7144617bc3b24023804625944d586270ab20fbc49b88eb112e01cc3b8809f00b231f45398a250b66062c31c8ca514ba542429c80bd0e0241c229cc3ad055e0f9a02cc02307de251453a85ef0f7e0ec484640238d4e189c1f7893711d6225c0398771013e016463e85590a720af418681ed0046268c4f18a3d06fe16cc85094b52b0a1d7c3b087010dfe18c41f0880f0bda0eb459e453998fa15648798539119a20f483088078b660b543b58c9e8a7343cc63e8f7f194a2a2a02cc3ef128a23ac44b862700e623e40f6818b064602fc108855900b2230c46680fd107a40a46eb8c5f18ee041c06a808d0092201440c82af07ce0e8c1d98c0d151907b60c58323017e156406f89871d6a20cc5a980fd0a72150202cc2110cda01642f78ca51519016682a85b120c61564ae48c0903160c8c05f8eb51d5e00dc06c8059020e425c0f68db1172d016641a8833187203f45cb8411097e22a416090d900b107b60249097100a201c00484310cc62164407868f06f60a040f645398d1214e46734ccf962248fc8ac48f9947e17bc3df83b121e50fbe46486271b120fbc53a86a914823294ab043ef9b121aa41f790bd149d0fbe35386a90c4e362446488371b7e01cc336855907de296c2f7853b08624d6405f83230316415483181070b62425a1f7c6270ab21a9c3548d8911f2232441b8dbf00e619b484590f3017e0c8c0c5905518be418c08385b101aa425c21883ef172e1a3c2f78ccea1e73294513508b9192156481482bd061a43cc50f908b147d43ce464887f0bde4274344853aa17b2bcc43f8ca515020af43a58a32a12f0124a4f84109b13189c6c489eb135629a435486a714822894845908d994a2972845c18b0ab2232443f88372a12037c63c8541099204142f8868900920bec40283ad103136263b8809f00e631f441b86271b122bc42ac86a914b241865788a3d017e0c8c62f94b701aa0f146064d8980e6189c1bf8d8914660c8c40b504d8dd61bbc5768b6b1caa3bbca354d899b7e3dfc2d987e708061aa45118dbf1b123294a744d8986fe21d46c48838999f2a340ef8bd29087045c1b24031857a0c3401888429133185c346c3c90f9d189e0398771013e2b0455e8a630c4e225c49b89450d1a1ca43938ac918fa2264563837f214216e42db86a9149226ec4fd8975145a3294191818b1cba29ec1f483af042d1a363469582913331f4830468d957a298c44c8ac918fa2b1c1bf93bd15862dac5168e5d07462d6482646279582298c43f88c90c4e1c9c56486a91492488c38e8a2d0646329453d868d057a42dc5bb468d945a29ec15e8e850d1a333a313c771013e01cc560862724462af45608ac90d52292444c894b1002252447685ef14c626ec4ba8a2d0ecb0c8c0c586370eca0fa41f3837b06fa350e1da9494913317bc6a14627957a298c4dd89fb12ea31f45639061211617b42f89223145a0c8c0c586270eca420c2dc85b7042d189e1bf83e9112a22645f4890b2142189c3b3508b98fa4184563837f157a488c51683230316422c49d893d11da20048ea8636a11728b419186a91492) (ReplayFast.packedGroup 6 0x29d27a3c0bf020d3cce1bf8b949e5b3cb4552857114553cb62b6857b14593bf65458c9f14b916362b8818b0b193bd62398471095e13fa737c18b1445399e1d882f69c872a8c79a8ac92a622bca70aca97157a28cc53483690515083e19d820e9c07526c5474df9973a01745fe4db180b6474236cd5b90db136ae5788aed277a29a26cfc2bd2ae536262b88f469b071bac3d18e1498df0f046374d59861a0c545204d238f5e12ec8ce4d099506333e3598a78999b0c346664cc784d61a0a622cc4518bd1ce639c93bf0e72380c9e744178cf61ebc20b919c994b173c5af8bf31c85007e285801e98fb0f041e1932898ef09dc0ee402f849a00bc89d86e50602121c153875298e709e40ee4c1f853608aa606c27b07412f46a518fe696fb00fc020830494130cf43bc49f9851a4bda4f4cff30f3127466d58b02926b16543bb407380e624d24bbc11720dd24d6383848125064ea248ec945119231e451940738e0e516200fc07315a2007c60f48f9836619da3bdcdbf1042147416482c71df9007e039801f248a1dea0f4c55915fa2a0c57d922908f628d2039c1e900e61fee41387fb15e9209e34e900a855b53d49dc41e9904e007c3b8809f06760ab40f491ab11f224661e28ce0855b01cc99641e9803e0cec0f48771013e209c48c82ad11f307a40398771013e007c41388f906ce2474ac88771013e007c0f480731a16209c47c926306ce247449a85590d3a26244e78a0f15fe2a1458193ad1a461e0c2048937127624f4a8088c911da200416482c726b656143f68a370bda207418b818b0a7124d634e932e923b498c57a8ae915062bec57b85590b661e7c3c1899d1272241451a8e6d1b06131c40149198ee2027c1e291cd12320944135941092331dc404f83c517fa00441b248f9871e1f543d587ad1bd22d7caad826f22d63062413c1e900e6007c4139593265a495c47788f91227553457e48f9a4c64bec2f787b712862fa46a48835a7d22bea413c8350ee2027c00f838f104e00642e78b5f03923062413c073106a007c3b8809f071e46ac47c81e9104e007400c8c6d1bd230640e481ad1eca551c8a184b70966494c1eb8087089a5454896846a91f3114400f48ef8fbe33b242cd54b15d10ab692182e9039e0ab241ac51300e61caa413d00b15e91ce697d87be8e57144490891c68ccb03f4ae341eb8f6e1e046678a8a83d301cc3b8809f03d22dac6cf8ea303d64f5434e807a83d72dac00a92651edd07a60398771013e007c0f4824d03d61994a0381b10e56430410682a3054a37ca395d32d0dd6490c19d836705d602ccac994cf126a1e0482746658ee2027c00f807303d207ac3ef824d038a072486094771eca54cc2568b711cce16b408e80891c020b8c3bc41eb849a00641c7914323560d8c08b8b4918324bc4a3b41e98a22144c9cf40738ee2027c00f81e903d601cc9228513093312640e686628c4f019431346638cfa19fc25b93f70c4f018c38c44998a26144447786a9238d07ae5b58663248a07ac10684990b470734a4144998a26491428890ba83d70cdc89a81ea88f716cc40142adaaf250120f5c337248a144c4b58511007d07a60f48771013e007c03987df180633b491d90652b061f7c67682ad15020ec44e481ea855b488c3ef92570bde341c4a2894311922fa43bc833b24760ab468b9358855b2a2c9748d4883d3007c3b8809f00e6114406e81e883d708fc579918b146625dc92e41e98a22144c8939157125e2474492891928ae15646a682ac81bb073412694070e121c1c7b24073aab20e3c63e802300e603743d085cf28164dfa06ec38f18da2fcc3878711022e3d94607904b048e0f5c0bd80851a5901ce011838f066e44d4173940b17e6045c82540238e0a502c33e401f8ee2027c039802315722b34532801f18fa2b5c06e8a7d057a27e206ecc7d15ae0f1406e8ad3159a2df49de40dd96d62d647b791d8803f008c55c8a65159a2b6400f938f15ae2df484c401f80462b640398ab914ca2b444df89ff12f21dc404f834508f603741d882bd061a007c56986610f0e437c4a28943129621d443f8f13120201844008f0b221209740f581e90fda21a4408823b0931007e382801f25ce1e945af824525ee4bc4146c5a306c1007e3828fb90a22007c8ce40dd80462b4453e8ca50e71008e0398771013e189c0118a6d01ba31f4581939106fe198c57f8d090519198e5b583ef079201ec3a1848716e2471a203c5ed0be220743fb88b907da1b5436781a920050fbe5b58b591ede01ea06ecaeb0ab21dc404f8b0501ba0fbc58193910f02327c4988bb5182e3094148882687df1c7497d87050dc61b94240824507dd03765828aeb01ba2c0c9c88ef481bb2c1420380dd0bc61c1428885132756167c240919e880f17bc6398559141e273c4c4949107620af41868945128e25244a58dbf10ea21fc464890b11da2004812910905ee14ec871825d01c2204420381e7055e1fb431783eb1ba1101e5078989102214ec4e783551d0e10bc6eb86310fda18bc1ef876281bb17bc6398559141e273c4c4866d150a101c57f8787229625144a38949129636fc464890b11da20045b090e301aa1cac06e82170cc60ecc3328dd11ec634dc4a78b97100f0b0425f46658c5e19948e3462f8b5e0f841f383670c5e2f443d7466586160c8418281f514a5)) (q (ReplayFast.packedGroup 6 0x50ec27b8843022e41bca0352a7a54e4b9e2898083010e144403f81f3038e499a972ca6d277a2bfa95fd01b1d114a9e06e801f0b2631a46b39243253e1abc94192a1038e189c606867f1c26106c9e48068a543362c9414c0d8c4e303294fc5930c0a047428980f502fa1ddc324864b284e4ebc20d9287a91611aa921cf6f0d5e18049215185a4ea091c1ae83651086045c8c252759db6105403f4d678b8e359a921c487122a172431e92e0a47b490c93a9255082a106c33c923d0101495692a867ea4eb19f492ac95106b9490e921867f0cf6189ca015243882a106c04088430cfa48f69e487189087254442194029c9344dc1ab80471c9148ee1af835d022e047c6788c18a46b1e043dd8be11c35489e08b8c0ca42309e49fb51e3823a144c9d794270cae1b926a8c7811aa147567a28364a38f020c04382a113fa0d941ae8227022e500a483cac915b22a344838a74a36b2b5c5638a732307285451e514d95922b645468a7507e228fa7a2c513048e1ce6288807e8d5f28448ec88e523ce447448685a91f41166e2a793708897144c0799370885b2e1403d86af2881037600f877101ba0e661cc842c81bb112c2cd80dc8c7b091483786e6889703742f5844b0c7a453491a932d225231fc7a28738a29b03742f5844b0c7a007c727932d246a31fc89494191e8b25144648c792b89393e3ed8bd0920f285451f444b803e359c06e86050bd6013431e89070896083c36c444ba4ae48d4818894317d248dc950844b1c9e3dcc3c98e2327a1393e818894317d2460a31ec01f01ba1b6419c91450c7a1df26b3c7db11e723cc3d649078a22144c2d385a5120e2dc404493b698fb2dcc33d84ad00d130163c08bec92ef0af472749158a22144c9d589770b5919160ea93f6889748dc92b91c7282a4efc9e78d67191d0376322801f1fce037486f844b2252301492b926324ea3d1493b83670a260ec48da891523561b62602d12921be1444289939f049a301404483d70dd245bc2d59070980b144c28893b71d1238042d5871d06ce4eac37592750f02386c4988bb51809112e00f8fe701ba191463e92570bc6498c93a85110a264e7c22583a308a246d2225c51309ee16ac2d0844a89ef0d9412380f31885112e288844b0a2616b408b914d25f213dc034824106ba09dc9e481f50db13486008830898fb007c7f380dd21be1444289939f049a47541d18c7d090e4eac37486eb0e3a49d422887810f72250c5f48b411a414756289939f276e380408b85ab2756114460640dd803e037497085130b42245412081cb06c64736023867ca38f250c5f49237193e34828abd3fb25c1359e7a295a681bb0374322851322ae24546b383d724d2071c36c4d67803e144c48a85110896178ca068d67022e16ac97c84f708422dcc03451b5a5f61ee44a18be9246e460e7328d209acf144c7f385ad256a11f46b380630482072c1b1867d27ee303248ac511122a471a8abc5110896144c06e85e30c8a007c7f3890722ae045c2d5918306ba09041238069002a13dc97c5183a306500c8c2cc0d0cf9460e92286d8a2af16b48288365256a091c0d680150d0211f438c514d80224d5a01fc511250600fa06ec01f01ba1724970906f28a50376289851101ba045c2d5906f2755037600f80730a22108428986451fce188c2d68487229a455c1d1920f01120f5c125925924f241c40d886eb06ce071c9e2950d01ba1e0470d89c9126224f45da880122bf28141f1515786ca1b7c33d514da29a5034483514da76e00fe01f935696e719fc13c867a8c8b007c7f3912d023a191489490df16e6271492b8d0b24ea4bec7a2927719320d9c2d78513275e509c23f806500fa0d7c1b181ad074630643dc894510420af46904f4592622ed4717d2fb1809129e08e84a7275d2dce322808501061d4c00f8fe71ede2dcc288811d0a26494c961865722de0d8a322c01f1fce44b47178f4524ae19141d19157278a4bec3dc894317d248dc8af914c8c8b047428980f502fa19149d79427256a11fc256807d1de60d927a2c01f1fce44b404280830ea604740a986230a223d141068f6f07464b0c06ec9c9278a093406e86e506c606c43758367036654343c08e1b126e24c449e8875176a2004a0b87b918420f847ac8285107250848b8ca7b102e289a7a2c511171e071c9614e2f803e3f9c08e8f4524ae455c9e292fb1c5e0e8c0b687b912862fa491b915f094e494a8afc5af0b924b8464f87990a260344690836703aa0bb2717cfe7225a047428980f502fa063c288836520a201f49708069035a4ebc2568e2ea2af453497081d11b85453608e93af284e4ad4ad64f45810a020c3a98073229a063c8378f4500d1129e32784a7284d453604280830ea601cc27e864f0b924b848378f44a25b047404183c318860d94828851306be4b8428893a100fa195c0d794271eee01941d04fe78fb6171c67b8fe7072646742598b8d0ca64ebc0c85105aaf20bb26dccac3158e36e453150f380b6478a86fd5771605436605f82de96b726344e98a1316b543064c289cb14162d6a85ec4b90e31241e48389158d4e245285dc6a700f5423625c867aa11753245815089ab6e2a82841c4151db541c6a378362a0cb1abc53050618b66400a826d0051289402e0778baaa01316cc52e8a27200755c484c4f8194561a8451a4d9f9b3e) (ReplayFast.packedGroup 6 0x198c0e693c28d5f511c20d8707192250d2225c5130896444c0418f6f0ea1195e0f287df005e144c49a914519da195c2f48e5b0d5e42f433e867b038e10549e146af8a263dbc70087390d5d195e32b842d023a4b9c35746578a263dbc28886af257e01fa2cdc449086e2e3a0f2c02f03ca021404384f70b3610fc03c84d70cae44ac20d9283233a384a32bc1f72505191626e84d90d25166e28985112a26370a27bc69509c21a5a253d255233219ea146d1412505079601781e5094e1264011828c8933120c1ccc42d022e2fcc33d83990f5d0a365e887051e7212643d28951051a1b9a253cca5093210b408e92e7256d12663828fb9082f19ec1ccc41b2339079601781e50906105c011839889074fec5af44178a2610b408b8bf30cfa19ec20b928f086f544c34b442d8b5a34b425495ac87331c1479c953f0cf5079601791410a2614440aec44900821a5a017c02f003e1f6480a801f005e180c0ae8fe703ca1f643e590a70792142c1cc842d09ba135c8d485c50b924b8428993f7039e319a216c3c9078e43d21ccc3c50c061f2c1e483a301ba1d0c26e84d724c646a486f85af0b92558c0c886552142155c49b8dbf0732147c05f8f81146d0e6653d8e0b1b710a7ea8495c283cb0794017801f0c06057485383c9078a0f1c3ec87cb009a083c21684dd09ae46a42e285c925c2144c32241e5803e00bc301815d1fce429c1e487d90f96142c06e874309ba135c8d492e10a224a0c2d08c89039609043408c0d06c503761e483c707463e846d385c314224764241890c80e70ce4637402f8a16007c3b8802f073100c6354807a805f00c401787fa807f0e3c3d6402f805e00c401f80dd03ca007c7278073086e0a7c89b871b00c6525c908429f8b8a12049d7808907ae0a7c374407380e610dc38492e11eca092c36f93af07ad10de92c92f128aa0f5c97085130cae4eba06ec03f006200bc06e923b06ce0e3c89b9129248210dc92b927712622ed471792bc886f490428984370dd6413c894878107621e5c4988511176a4e7c46f87b8886f144ca2c872a81bb00c401780dd03c90e863548a5485ff198436841e58a26007c6b3849881bb01cca23403f805e007c3e080dc806300bc00f8dfb01b900be018802f007e0e8c06e801f0c4613dc0b485c10b3649b41bf8d62806300bc01f83a3003e03742c98d67074227440f2878105fe10dca0a85af128a250c253887f17d20f5c9728087053e00c43cb836722d649d400e9269089a41c40e5811700d213ec20d846a80634ba47b986ef131a274c509803083cb2c145468a7514b60dfc15a81e512810bfe1d1878105fe4964375906f022e41c41b38e1b126e24c449e8875176a200493c87b92b3a49a47ac830b03661ef217fc78100e60e8c1eb820d010a181408e85110ea60bfc375870925c22454a0d92c30dbe0d9cace81b11c360c2c0d98937126224f443a8bb510021ee47ac87bd907240dc15a8a428743007c6b380dd005e00fc1d185930c4605a41d092570b8210dc2d784a725ce0f5a253c60502da129a2e0cac915b22a3453a8a3f09070dfc50a4437a82a250c5f493f50dde32621d0d2e700e6007c311803f074600bc6b380dd02d20f5c0428605023a14443a982ff0dd61c2497093af2586506c36f81c706ce56740d8830b03be241c3c08e1b126e24c443f8bb50f723d64884917114f90bfe97892e123c505a656b8ac7132a2c4450d8a8b14e628f42418d5d0abe0df41bd887d17761704a65402f807e0e8c00f80dd0b2631a427b8169005e0e84827402f87860f0499483a30a22121c017851325060bfc9d5824d18e606c20b4c01f01ba13dc2c98c69007e0f041e183a3086e495c4e892bd009650544a18be91b2632642d787bd0c0213e4239864f09b205a42d64d9392862fa44a28dbf1ee6310c27c847508061bbc5618ad320c628e2621c017002a004c9de8916886f144428984370e124b843de8601090e24523dec07b0d52510221bc67d2756254497643a1a4c64bec1d09240805f121c9418b71005e1c74375924120b20e863c087b912862fa470d837f2a3100fe1d0803f003e037427b9129265a10dc13e904f18fe1ef49238d0b188657141d880df0abe50544a289431b7e21fc464882117d201846048d5d22a613242a09029058e4b944f58b3d08621fa2621d24714e638bc15e8ea08f7b00fc827843704960e8401f8e170b3519266c9874a8b3731fc894932d2b8a0ec450a8f9e886f007c06e84f7074200fc2c9859b0bc61924994860109f2144c21b939f0f7a0d7c1ae816904824b8432747bda4ae498c685912906ce476c32785af18862c443de8a74988744a497d848307623542241c3b1236910de27c843709064be2324c593010a181408e851301ea05f43bb86490c9616b4a1388cf250d166e00f80dd09ee00fc7b79329090e144c288939f1c024edc913913a874300fc00f80dd0742020c2cd88438a2603ca2cdc083010e4dc227bc5930fb6171c3d68393233a13ec82143a18b2631a427b912d2652180427c851301e6310c184811702d2082470983a127f6193a27bcfe70c0218142cd403f803e03746b392a7007e144c8c2403fa54e007c6b380dd007e13dc106929f0d5e144c91e44f78a26359c896859301e6310c9b881690b42169c27c864e807f4a9c00f8d6700e63dbc9218513007e))) (q (q (ReplayFast.packedGroup 6 0x4a0a090cdb902d200bc09081bb2796020c08e875106c6088e0d78694837706ac0d686951b4e0d72090c02f03ba142c6dc801d02d22f4422485930efa00647f38a51037644dc1c682e3225e171427d93cb0242233c23a41bba4c60d9c185801d17a2112400c9257044631dc9e580830ea2237c34a91130746077c0dd85c10f2e24f440082730e42358a111c1f70d2a1d4414d8e7d1b4e088c8e34a5183ba164c00e80191fce00bc3958c0d0cfa19ec0e5940308b24b840a3864e935b1c8455847bd9e3e2bf20b4c02f03ba3f9c6dc8dcd049a142c6c983c3023a0d8c1b38e170e3a38bc0b48e4928b244da0b4c02f0746007400c86231cb2164c3be830b02d206ec2e0c5c114ea1ef453545c18b8255343dec7810f72250c5f48dfc8b832bf45418a510f021ef20ddca8b14b229cc57d81bb057a55020b4c1f7036205a40d985c10f021ee44a2894310ea2fa470d89ad05b21bec4834e59874600bc0ae93e30b821e043dc894317d2386c37d8abf159e29ac5418a15146938be0178dcd1b2605b4285801d0032166ca098593227619f433d859f0356193c22c86969c2f09346e68d93023a0d8c0b6850b003a2dc4349869522de167c22481ab0cfe164c6fdc4590c9d37367b789f899fb396c6968c6f80ca3962462caf10ab22b5a3fdca81221229a23ded09f0f71109e3de8ae883cb121c39f8b7083bb0774213802f03ca021c04283d70d23080c27b4241848216b2331c4dd09b233fa120c5cd16be46741208362884f4a0c0f2c1dd1b72007421383a3005e364c08e87df0a161ddc3bc830b03ca495c6d38bd10d2a112422d81f7035606bc33f836324c620d41b38797126224f45da8801055a33f4139ced714b507960178d93023a020ca0683a3049a0d8c13981e524a6011c37341e586ce09343ef802f0ef20c2c3bb85570a1632bc24091371b9a45bc1ce871d18de10a434881b1036623140f287fb0b8216cc331900898df1a5c59981df225631bc6fd87b9128a250c43f8be91c2e0bd448382bd1cd1385e54593e11df937ee3c08a8b14b231cc5394dcd8ef21ddc00e80190b360cf459981f7038e118c1134db99aea00ba6c9c44b00ba2cb434a442783ba00bc6ba8d931b4e1a5402e811d084d369e1538750884f00bc0ee8d750a16364ca0683a303be07dc0d7836306ce0e3c8ce85cd085a16b423b842718df29d45468c7314b5109e2138c6e9ac7358c5434427884e366e39087870dda196c36794251b6d364e8b08243049a1ebc1b18117169135d628985110081359e7bb8c8381ea06540be4c3595da2b4c58493b3259107a69f094e883cb48fc56b8a8b147a0fc453940418082010c34b41dd8a160774043808503ca00bc61a843f00f2135c0f49283003a2ccc641912a8b43542466d442795862bb456993cf150e29bc50c8a3883d307740178087010a30d403c84d70e7e13dc0ef843f03ca144c28880810b42384c59983672256100c21384b71ace31b43ef87770aae07a45648af31616487c58841e9a44207a49e381e924c60ec441a92350d6a47ca0f4cabf03d22ba26b3c91318de4f1c6b1865b0f0e359c15e8e789acf227c43e8d592139358e6b18a6e98df2a0c4838c6e9ac74f3c52a8c73856a2502637d22915ee35643c38d34986b144461a4c679666320261ac02f03ba144c0f287c10101241e53582bd15051f0627b81f71901168667f8deb09ba4e820eec1dd0a26079401787c11996241c6338bd108764f0c46f85a1186a1d42633c5131ede00ac5e0c017122b00540218914920f07940ee87c11996241c6ba8bd1005d241e28981e5005e3dbc0158017120d1f060ee85130fbe00bc5e087c10ef22f4421d93c311be1d449a091d51e8a045c1ae82e328052f4634b8693054a1d423e0cd750a0207740f28bc10e26144c288802f278610943e0875123aa3d149a081170b560d7425d957c9783144c0178f6f0a22245402189f99d121d0400a4915a3da2692483cec9089226943a088e5170a51ac8f38a11297e16cc3c08dcc83bb120c0ee48e18e422b0a32bcf4915e5077632b81e5005e144c1ac85112786237c3a88f4526820d741c8914303b9237e34a8201035e4f3402f47c18d3626940d793cc8caf120c32b47538b9a46745af85cf169209144fc4657805e1abc32b844f0422079428983590a224f0c59981f708521a5438e8751010647547a2934105364ed408b835d264206cc03483672446124c39c830b118a1fec3a987bd11be198e3e082bd14ea198c53247c1aa5e198c5328bc1145d1d4e3a992230ff61ef446f82bd0f82299246fca7d151a29744f78969150e289c826914a8f7b2b3c57e866315051d4e91187530f7a231655c8abd1592198c53d47bda4461ef43fdcaf3159a29a45408a33076228523dec7bd0f822b645328a2f07623c423e0c5b50cc626644ef8a1f229a29d42f885ed0c523fbc10b889707d1198e2f786628f7b29f45468a870bde1e1c32d88c48ea72b3c57e92291506366c51a47398efa118c1154359a4321c2c24087af06b216b2357c3391bdd195e32b802e8cc72384a4846578a2614440ae444b8d2e27f4349415d88922ccc0ae41e58a1600bc0f287df0a261de42258085010e13dc49a843f250601e4599820303561cfc331833c889700bc0f287df0ef2144c49a865708960cf4288872b288e1abc20d908c8e57) (ReplayFast.packedGroup 6 0x31ae1988a2c9723248448f8c2d17d203f46f28cb70df21bdc406889f0a760b341658b9098bb248448f8be9211631745768a9d14de436c5844c5da4f619849648c5d0b664e1262eca6928da2a5a5c8c4310fc919063208a908b3b2b145618abf158e1e0c94844a78b3a129a499c93315e123ce5378cb91471237e54b8559152519969e38a828b3b14142b1802e894f184c2828563094e167404f44a78c26158c2538505162617ac35286bf14a6394c54283190ee6199448f45638e92158a428d12d152d158e34a820124f1129e25385631602184c2828ac515aa29c457785eb147607b475a8a8901aa4c022b1c613094e158c2d3c6a515a1158e28284a70b3a2c742f58b150cda2cdc59086a50d7e262450789cf15fe523c54d836918ba158c15f878b1972248448f892b113e30e407e88010cce19a482282db1b3a02e43f287e910a220b40e080e5074a09722cec3c70b4d129e3a484a70b3a29c454f83690d2a077c10281fb1512295c1d28c728b3b129c3a485050c262c4c30b86150bd61a540ef820503f6112c6c08b191d3a10a448f8b5301fa31dc17a83a50bf9129e1e384a70c2e185446f8c6b1b85129e2828613094e167491d809e8d571eb481c87a88b3b1d2430a86130c2e36e48f6859d0d264a3c76d459da3da3202253c6170c2a184c2f58505078e129c3e1874913fa1aac2ce88f28d572c4c80992a50d560c9418492df0ee6035468748f391e62c52355cb1320264a9435582bd24d62c9c490891f17d203f4972902724e5129e253923b254916765af859d1721169e2d391d4894f185430991ed078e1f343f18693251e129c640532f957a36745665329901e0e9c7c5531b820a278a8cbc1fd232d4c661e487d29d3b3a743b9530187964c02987ca9f24db49b456a530183f24f62669ca9719a628a297ed2bd1f094be69428b1914e107e61e581f8a5ef130451d52f1991a017a86ec1cd0d013d167a290dca0a30f2408e9050a5db1ac457b52e783160c5c4c34c439422310c7d047698d5a510236ac6a500f512863b486d48937128424d8630a5932c24550946d14e54b1e584865b15f54afe6ea87aea57b1ac4a5f52b794de388c53952a79dde3e12782c1d51e09490654d92411509408e40c9022a53f0a3c4af8ed4a50f2a6c03d924114422a1293ac87f24c949c651b836f0dde0cc471d526d951249966718a3aa4ab35ec5cc4f5197e601a47a887aea48f0f1c3e752438dde47f2920c989141e459c581523d8d4a2bfa91dc6a50d7a2aba81ccde92071489e13d95468ed31da436952218c8a233c33d862718f9487e8dd8772a4331af455652118fa63e1c6c94d4f9a9e01f28f9cc3917d24bf49388afaa3db1d2488f51e394f2423c523512d9b4a2a02827cab30d662be2821cb0715f21bd45864d5fa09e24cc8218931127a3e0444288011abe0dfc72e912d14513d065788a8b15ae29645508f4114792f8e5458d5917c53fce5408ff314d1476e0c483e2a38f2dfc225438ba58a0e2c1358362a38b2bc45458ad714b22a8451e91b5874a3d067a091ac9f0f1d1c7c35199823a320a7f9c2bd06fe3fca8c2c3cb234145c60fe91d097c7296457d8aa117c629ca82ed05d1de945be33091c4a2cb0c845114fb79f6e1df28a6c6150c2e005a7f9cff3214144b61bf91f1283e1ff40c4819b014221aa60fcdb113fa307a499cacd15022a5c7de8a3319c60dbc499887ca0b32a2c1d290589b572b345408a97146636ac87acff719c5437e2c88bb8a11b3d0469d5043a58e1bec8214f819b0224dc49e887510023e046af505995422bc45458a3d14e6570456b504fa086360449b893d10ea20048b28d5ea09b3eb444a5043996e428452f4c3185ee30c48f84fef96ee30c47d2479d912e24dc6af837f0f393ede19c86d89f030dfc16c4f658c2a31425e0c01317813d263a0911e9e4b1cfca694f1f8892112a77ec1fd06723a865008dee9cf7543c56b4e69951e1acc54c4e5b94be52f454844d18fb6134272cca8f0d822912724c64507fa112a717cfb7132d17f654985fd1521359e375867b24c533f63a086e88f8300bc0f287c1010a185c1e4811d1132483485387d50a2638bc1af83650a1633f40d7838d1acd38be08e83c90e5536e600e801508921d2473d41bb837629aa3e0c1e50f82185401788df1b7131ae2e08c6a8e730cec39c48df802a49943a488de9c2f0f1c8d04e07a97e1acc5c24dc38e92381c03f47c183ca00bc5c385130f812e1e1e38fa88f8300bc5c381e5002a1d1c27b80790356370c5c38015005e07943a380790f8137f699b83e09b9b4d4c55e4b8783ca00bc528c0410886364c7d4801688871d1c221869293f321fc666472b810601620f2c12103ca04740bd8f25024207940bd811d010600bc02c8083010a1d4446f41e5824200bc6e685110a26142c3958b8703ca187a395c02f0c02364c22589f90c0229443954dcd824200bc13992b71b2617049d84d6387622a2a63bc53b14f930363a8869480b301641b24a518e82092c3748c6b0912010a395c60527ca004c020429785360a5c34a45c1853a0a8434a427389be138c34941dd95b229d45468d5d147d0486139801d003200bc0ee812102d2021c0428fe709ee07dc10181ab07ae384c2e0872b181a19f22e0cc810b2610fc0258a0c84e74a0c09041bb957e241c452416983ca)) (q (ReplayFast.packedGroup 6 0x21cc34a8f3f2ab211ac3e28eb90ee6247c5a982f701aa364401c892b1002248444394e1229a1e2c11b82290a713cfe3b9892b100219b434284991e7e43f45324f3f8ee6247c5a98d91007224ac4008921110e30e4a70914d0f16078c0cc8a409c0f08147c383a51c0e370e2358dc29c0f12646e1c6bf14852946009801514a136261cc8241040a3e1c86681e71b863624235cca517fe11ac2164dc38932362635f8a4489333294216811117e64afc7a8446b82222fca114c35302fe04240be419986d232f476181990695079e12081e715aa2c1c5448af9153e0b1432d822886930b143c58821120621bc4508bc70ede200444183a505ee11ac07086d10d9e08dc11c82630b060d220f3c5050482392c0f392ec88d70b141d28e2b1ec20d220f3c1e7063224520f3c5050d0a2c4c3b98921123e24ac5dd888716a620043588acf1532272c541898508d604c43c582c505ee0bd48a690b901c208dc0f386671e7e0d4a235d3d315050a366d68d74848308142828399051a0bc412c83c50e3a1d1c3e785c3023a303c62a836500b246743d1822f035a06bc6f58241095244c406a868106160d0c10884771626184c227846b085212644c88a1715de2b145838af914e228ec37690051206128224cc7731242247c4948bbb187203f441d8541000227fc55c8acd159e29946c48a2e851b0e64282849907460f246e18b810f8a017c03c828d23c646645778e071589478e28285112b464a0a8ccc6bd0d7e291a6e1c49907920e646e184990792184c1cc8078a09f07dc27b4fb1a5ce28b2703cad5151229c450c8a3a893308143e987471c0e126428982050fa60e646e1811d06be0e4c8cc4f2f939a3cbc52b4e078a26144410287d30e8e14142cd82050fa61d1c28884490732381c08e872b06ca06bc34b4dc38e8e4bf2309cdc3209d0e662828399005e08143e086128b2f165c54b461381061d247d483cb24210e661cc86131f6147563f187cea25b1a0c0e9955ca17f2c4c8964e95954229dc4b994b88deb49ec4ba89fb158e2a445618a7b06de2c9c16283191242247c6a28e3b110e2d4c37b86f9069a3a5417b459795e22a045768ae90dea47f2235c39d195e165c23546138a16184a720ca97074a2a026e1c6b12431184e1cc82050c26169a30ac50b15a10e6613e85050a6a0e6430a8e411602027c5b58dc292b32c3458387830cc216cc50b89d713222be4821917b2a0224dc16482c711921dec764881d12b2160a6e1cb0d160e1e0c5628aef142e275c29a8dc3245e457437785ed0be224e43fb890511720fb47364e418a0a08141cc86151c822c743528535217e1d1459d50bf9626020c0439013126e30b43b986bf0616294c59d89fd053608940e98a6d1e2e28da809caeb1606457457f4ec98be242fa2cecac7152229ec1b78319164e0b142ce8d9d9f5a24821ccce410732020c043874520250e6628285350c2a36741cc809f1c823b24352827d1312273c57f8a9b0d7a1afc5578a5323aa55640e98e3f26c22a1418c914d218947564e78a0f1312553a8a6c91f16a624843c58319074a0b146c882f7113e038433386690fd2216c81cc6bf03dd3b2657585350a0a1a9404f49838a26260a1a4cc0906922cf21ccc615010e08145b58ec916022c5435386a915660e6452b4ec996d6185404382051c821a9435e86bf155e0e645294e418c2a2c526cec5050c2a39021cccca50731351e43e9264869304c469b425786d60f8412b83489a6f510c10b880f06d60f82680c36b101d325e1518694922b1ac45414615840a184e7d48083010e364a102c6130c2a185c1028015229a004c0218505089600ba309c2050c2a185c309807b0d4a351a309c2050c2a185c8a684a78026245224dc05b0d2d08163098505094e08140178c9709363b242898d9c992f141401787451f95126e81c84a7040a14140178f4923aa00843ea8b6b04fa185c30a86130bd647b424d8c97295a29f4525836f1a01325e8f685050bd6184c30a861704fa129c5b58205005e475401087d52072126c1b78505005e3d243a2904d0b662fdc49b893b127a36fc46488ed10021f9c69b86310806478c2738c97225549ae01b88d2a09b2a0452782c5074a41346e3449b952e26cc4f98a9326da112c214853b11a223245dd8be911d6573c24d51ed894e0814282802f1e92475401087d50e8a2dac30985eb15ae2a845458a59058a0e9418a91ed085214ec46c88831fbd47b6282802f0c2e185422551d58a0a00bc30b86151b2541163528a9aa073129c5b586130a0a40e458e809ea073129c3a285c10b4a1ba2102c5050c26129c5b586170c2a081404f9039208944b6a56897314f9436e84589731509411658987e30d4a4a1a63bca8b27c22fda24dcc09152e2a849b691070fce5614318849b1d0e31dc38094b0a073129c10287450c2e185458a90138e0a4c4c93c4205894e185c30a82050fc6364c0104205894e1d141028f490b82295c37287051399081625385050c262c4c3a290130ee61a5418c82050402449a809c91f01fa129c28286131626185c30a85eb0d7e112c7a484290a76292a729c3191d1d370e5838b0d0f062b1456a8aef162648bc377915d0d4e24dc49c88c9120a14ec736869d086622d26dcc505163936763a48c8d1b85343e6978a3698ef16cc883958510320e044064c738ee6) (ReplayFast.packedGroup 6 0x8140f391d507461a142828b1300162b545778ac5161a16cc1cc822911d2561444a887d160e1e0c50b89d7132229c464f8937126236fc43a88852b923d8c0f68a9f094e0f34a0f8f85046e08e411984bd1e85129e15f8a89250a51b46c883a50cb619a41094229961a2c1c3c18505158a16cc5dd8be90a3a1e5420186eb0cf6410a005c50503ce282c528800b295a24dc61680e59a5e28ba005cc6b1416129c52882290a0a079c589839918ba222c6e1800b0d3e34bc3568a35155e288a005cdc3097a1dcc93d82f10a0a26244e78aeb2722422c54d8c731a5e0cbc49b893111a223a45298dbf2b0a42b428e80b325aa342c57a881f0d6e102416682cb00161fbc4588831086a03942a0488b96261dcc1858db91b8644d45be830111160c0a5bec3cd23f6004c5be4dc38ee634bca3e4db99a1e1a7c652cd2f146931765288c6b1416129c0f382290a0a248462e8be9211652e463985b3155e1ab45274c7397d24e02635c1e7094e49325c8c67f039a4a0a557c3352265129e0f38229073208143f18c510f9e47ec1e684a694a3079c505927b04521414589897513f626ec55e8ab9158e2b0c5488a511582492c55785b70b7231ac1b787731c762e4437c93290c552abe5fb8937185a31ca528c505073208143f1868998a21a243e74a0b8452079c1028973878a475248dc1d30d051bd654893390de922ae08e83c906bd1a3e098868e905b413c941468f97d22eec74f907308121fd4408882b13e20bdc5bb80e101851266545887b14790ea60e68d74845314140f38b1304521a9458e8a8512e6404a114c1e70fc6141458982050f9e07b485f8229075226345098b09150e459c54e43a9875214141d186f509321a3c3b9830b16320c6489a91268d1f248448f8be916a645744554499954229dc4b9915c875326045038af1152e459c54042299d2a48743588a83130a282c8b341ed83ce1f8c1028c510732226452841e783ce0e64102850503da08a4580809f04b2126426e86a9162a295c65283a88d130f34472422983ce169c0f3822903da1a945758a9b0d7a1afc58a8aaf14a61a24536955903a638fc9b04689939e14145608a0f1312521a114c1ed03ce1a941cc820504b21d3c1e28228890709ac12842298d7e2c542418a5283db08a454481ed0b070c5c51d41ed83ce08a45448505013e2c0456a8aef162607b4538858311b220f43548a57162a074c69380b325ce28ea2c1ca710a0a2c0457786a9162a295c0e98d27016628ecabc80df25ce303c2a0883307461a24a5941ed8a0a2c0456a8ac515de07b451d44998e9e4c647c2446b9632360485c42878d1e0bd421889f08453079c114923c84a710cc2c1422983ce141458982290b4e2c743528989139e2a6c54292890f160b1418c90b9218a199c3348921123e24ac8a68bbb110e2d4c4008071046e3c64098835301c23aa4085422983ce169c0f38505162608a41c78b150d4a1afc58e8b3716362a1452990c503a624a4693883b01664b9c51b422983ce2c64102850516261dcc493891f16a608a46dc825301fa25044908bbb181219b449588011216240461c83990d4a1af435f8b21150a294cae68ec9057a11ac25e849909060e8c884825d105a0abc14082870c5e0d9c28e8403116a128437587af0d0607445af482d941e1dcc49488ed124e242c4908c39167a3ca41aa8e871df21d8c378876707be18e2241c7d309ba120c1d4c3a90b591266102871d0fa60e8c774446b8e9e4c6403d43a9a542045c5f9425395d608fc5408a690cc2090615e90b884532c540f3c1e7048208141cc822915aa0ea4129849914ae11ac7c2874700f23b7a235ca570a260f348ff86c108d62aca1d3c369057e1e2c1d382371f7e3b0a235d08312350ea61cc83a914e23cbc8ee83cd08d50ea654f850507522b1224ccb2f18ae138424c8b7e845308a4129882d11e70cc4a3e425383ce144c120820507321444129928300fa2942129c505040607340d8938d04a508560e98214905b0904282882d158626344e98a1315da2b4c4798a9c905b1414589822903ce0bc412082050732370c042815309323c0c41690110d7e3fb4522482da0221dcc48f892118721afc07e8941148a293c525896113ce0afc1b48cb9074e20b26e1ca510e8e2c7e03c8c57233108a60f3839904520cc4192832f114a0f3490d8f2f08d7312c2358baa914b28948ee8a22845314140f3824116260e6411492bd29e2392c35883cd0ee6248461c88a5163e29aa452c2bf06d2229258fd1dd1e5d250601d80370a8226fa416d46d05b6199c33480b90fda1fa440e882d01ca1322114c22903cd11ae2828215038a4a0a114c613232e3cba10acc4b066a45ca0f3c205073209047c381e714a208a45448215250a0c54538846b14ad0856114824115122bbc10283991f0e079c528821508d62a7c4a08d75039a06c433e871104a5250652b8a89074a077c747887f112e46b451d4215953e0e941628a7109320da452b82b5128208548e14229840a0e641208f8703ce29441148b1908d62c7a6c4c8190fca038426442299b1208141cc82411f0e079c5288229058a370c6c042299b121414589877312562004102839904823e1c0f38a511c0e08a46e184991e7f4e6c52e42298a0a2c4c12081e7040a0e647c38a511b12381c3b9891f16a61a146c882f703be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c931805f0a0a1f0410281e90b2e190449981490b6653b419d91c48b2f4db43208dab0b6641620f4c50500161f0424d805f24c6144c33287c50e3a1a8c102878b03d2488c499814929da1dd4897833b238a4e0449b8939127636fc48588ed0a3a100c23a84e70ece18e415a8e6e83d3141400587c10936017c28986650f8a08146c081e90212052604280f5190605f403281491a5907a6931859724f619043d390590f3a47f46df81e88f4f2a645508ead2a0119960058505005e1a8c02f808509361f0410287d3051a0e8c1e681730a22144c34a81df2a261e9c2d7936d1a5a01949378c19106a1994a5c8ff70ff51e9e931878b0f4e488c0258dcf1e821dd49c089371b7e147428f8403016611d4176926f09fd1e9e8f9887d112a1e9c79f87fb9ab23a3a3d3ca772212297a3c5d27b158e2b0c5488a7b157e1ade162865b1af11a8e005805f010a141401785110a26057464046919ab221f4747459da5ae30621fec3fd0891017e02f859d00161414017820518a2364a02fc50500161f041cc859d079e1f1401785110a26017c34880808b3b002c282802f073208143e987471781126e282800b005e08143ea8b4f0f9e314439e849b02e616747aa94930f4e10b22cec49b0b3a1414005802f040a2d3c39e87d518a21f3c288851300fa2ccc35185cd25fe13fc8958505001600bc24d85130a2201f42ce8c6689371674282800b005e08143ea8c510732126a2cec505001600bc1028b4f0e7a1f5462887cf16fe142c0b987770a22112422d859d16e62d7c216459d8a0a002c3e08429040a1f543e7802f169e1cf45bf850b079a1ddc2ab8c510a22112423c845f02a60e8c342859d0b861a3c34385af0d471ea43d6922724a51a3e5418a271f66297467693c68d0f113c3bb85570ef20c2c1a486870f1634145694687858a341478e9565113e33b444a91ad14950d261628a2f147228d44ae89a313c61e2c32d86ed207e103c1a445c3959a2a045768a3315d20b143c58ce30cb6419a2ceca97152629dc54c8a291432297c67693a288f32ae45488a7b1c1611e4ab343f591421502005c50b00150fbe7d98a3a86a353f454e4241a93a28b42b78a32837b4ce435b400b8a0a002c1208351013e1cf443d800b048208142828351013e48341d1873d153e2b545778b130732129c54482c5037a2c341accfad1a8d06f62538a89241a3e140b9816d07461cf454f8ad50a0a2b141f7847709020fd41ac81bd14e10d66834895b29ce2d240a880b325ed06f654482c515aa4a141b494b506b2414c0de43f58d462be20dec36918720b6416d8bbb142e275c4c88e9f131e295c0de81b72952203434387e5212a07dc60d83f486b30b1443e8c1486a3002c102835906a214141ac824100160e64102859d0b86129c2d38b13163a1a945758b0327222a6c34789210ee60c2c35f8a531ff64c8c536468f8f0a08c21bcc28f28460de22e1c50506b2090458985c30d4a436a2e1c00b06b2081439e8b3a8b3b002c1cc82050b862c5428283590482002c5898205241a1cf41d1859d217e1a540ef87fb059e1a3c90f8921123e2fa45a98e5318ed1a3e54b896d136627cc550936d14ee2a6459383191242247c4958ca317762d4c400868f0fcd1fee6c08b190ee6248448f8be916a6445c3fd82f50b662fdc53b488b835e081a1acc00b06b2222c3828e549117222c58a48b7a49e4922445c00b06b21d0c120887b890e535c418c6e9012e1a5235bcabd14c63f4c516435986b2002c10283990d6e129c2d346b78a0a0d641208a9300162c4c53e86b706321dcc4908c3927de3ce453287ef836656523a9c73d0d291ade912835980160814120850516260e641ac84a70d6e4fbc79c81b30d4a1cce54d948f14da50c43b946b780160d6410283990b872c54253d20d0e7a0fb61e6805e86b3002c120850516260e641ac873d07da1c149f78f3923ee19ec6c08b190366100c20a87730daa24845dd8c39163a14742d78fb906ce144c16c807d038e43ea1f6c00b1cc60d66120800b07320d643518b1486b3090400583990d460fb41ac82410746245418c90c5123e2d4c34a887b03be3a3c51443ed8482141458983ed16390fbe4ad925287db141453d8a91058a0c643b9891f16a630521acc2050fa5095e16282f701c21fbc0f388450216095a120c00b0732090475192a684a70bc41e28b591ede170a120c2410016081412983518e862cea129c253079208141cc800b02d21b52129c20500160e640b486a507dd0906102800b04a609045c087c50ea60d62129c205001609043e9870522c21b94a278fb8848308140058399162a05a6906873d079205a402f4239875219fa119c67b16e642f2114c313048107b635f8a5883cf204440687ed1b12038478c412b82160d42005c1e7040a1414005812b013e07b44b98a8883db1414589812b00162b140f38aef15aa08a44688b0104a62c1c58685b303da19b48ae8937127236fc482851d0f061a9c3778d7683db2c1c3308b0d0f0616cc4eb899115f225648bd8733126e24e46df877b120a147445b83ed16a104ae10283990a0a2c4c0f3800b15de08a443e8b0d160e1e0c56285b323aa0e8c11982cf03da2a7c1b78bf7126e24c46df88850a3e04ac1e68f850e8e2cea095cad513ae26445448ce3058a0d341a58f130256028411c8eb28467) (q (ReplayFast.packedGroup 6 0x1a3c9b083988d1f03546258b2314ee100c06f80e101861482332c6ef042e206439287670d7a3da202cc66500b248f2343c6ff2185016633280590b4e14142ae8b1c80b3016433280850d0e0c2c18c8b25078a210c181468780b20664282851325061bbc3c18e3b06fe19941b3878d162a1a9435f8b2114a607342b9cc190c4e2ffa2b3c747010a14142b38ab90ae601e455345678e8e0214282855d0ace01e4552466580b21d1c0428149105a01e48cc44999a3e3f3417d40598016052430180590e9e4c6436a40598a0a37dc0a4819917821e3400586030792047424c8c5506ca01641b39157035e509c216913118de498c18591dd1c761e0c57b86b514a912660cc814917820f2408e84990bd24bb224cc3c9023a126435885e915051266593892117d207b6711836711550666285814903da1264926850529822b5c563800b0c063d943e587cf142252ec1e481988933002c301849929e6126430b814917024c941abc00b0c061f3c2e3910b09ba49241ab8cf68933185c00585c70292180c7b28499002633dc87885ad171a34b230bc00b0c061f3c2e3817324a62e34a1344999eca052444c8b81257907b600587d7249a052424c850b00161f5c5508505158e180c56b94c10332185c3e28665057e29cc8ee81ec8ccb141456381ed23ba28f494b8a728c2f002c3018505158e2b5ca60819904af315c0f64199954249ec3428b0913b6265450d8a8b1f0e0c6490e82c5074a2844862866d2172054c490891f1256199c3348bbb1872221c5a980fd1002338c66e9117026203840cc82570fca20940618f4a8933052430b850b0931185e00587d7161214145638603078a096438e874714220474828836525c228f4117842d0b5a34bc93192c708ee248448086d28933002c3eb814909321f143a38a11023a48742f4c00b0c06455c2164563856a078c7e483e68933002c3eb86030fa60e8c24c8ad68937002c301910b054e1f3a0a4c00b0c06052433285970c2e158c24d8e770bd22c1c5808a89153e1984162881f12621bbc65b466587961f3a30bd2d11c6117a60a4800b0c06165c2b1878d0a0a126c1cc45638016180c0a485970936158c95945978e921f2a2b1c00b0c06442c3a494f2893705240058603248d0526285814888870b040e082e084270dbc52f4205a16228da0a4c00b0c060524a7782a50796020c4c141498ac6002c3eb8213160e2a245808b0d0f0619843778149153e0b1483d8cb68293158c1098b01160e002c3eb8b0d0cc21e0c5448513040a052449b88210d520af452b8a710a2201fc0e293408427158c282800b0fae084c1ccc5a7163a157435292408427158c2d385050ac62c742ae8205162a0e6458c877312422fa410986a525c90e6693c81cd2681084e00587d70ac64932102c3c70016180c3e941499c460d9c7a241099c961574912405f8c2e354a005c505040a0e64005802f00be1cf408486930426129c28581488693566454b42138a0a00bc21f83488293002c0848505005e017c39e86930f82081490685110292112434a83990426081c0d5867f08b61df41858403035e1b9437583a3093619048e2825526da16cc82642558c82488c28e88c31b7e2d4c49b94ad196e1e54a3d917514ed084e282800b005e017c39e87c1040a48342888399079e1a540fb92c28213142c282800b0f820e64102802f00be483439e849b03d20f3c28883a30d2a077c10992532586120428981f7035e06ac37286eb0e360954031827b18321f046c086c717c604249b693e11f5a1a42084c10917c5084e2f48ccb012e1b920f4d20d094e0f342438e51299a3c92084c9c91abd017e2858505001600bc24d805f24421f0493d839903d20424911851322261d1c22183cd1aea3bf46f5820326ce3ddc18085af0bd242f433d840304264e1449b893d1b7e200428e9351268e0dfc9a94213958e2bc45508a3d1a2229ca084c505001600bc02f87c1093608140a48d750cca084c2d793b3085a04249b691c524864f82109c505001600bc24d805f1aea19943e082130dd619f40d981cd24f6471497493851ee60dc69f9893684271414005802f0936081402f81e9073205242218d750cca165c38e819702a619b43e0927b0d0a1a1c8e28795126e24e449e8dbf10ea21fc48588010d1e0dbc10982392446272415684031339084e6c0836f042629f454089af12d22a1c5218a5d06420ad41b883a7296a3a1c3b34213874a35646e38a4104264422347ca97152629dc3f384030cfe08e40d988bb14bd1a1e5638a9114f629241b78dc712be1e6a332c1f7038e46bc33e81b1096e09bc38c4597840a002c282802f0732017c0f484430a26144424d92210fa61a5492995130bd242f433e4443a38e01e20f4c05f001607a41a4c505005e110c27b8b8f0a26544a0f4c505001600bc02f85110a26166a0a4c5050f823e1c017405f8a16002c02f8153093614143e0802f040a05243e787cb07460f3493181e91aea24cc1a485970c8216cc67691c486931de4185926312661ddc2ab844f0d0a1e2c33291c5297224f440093a50d1e3e941a44665a4c61e2c3bc830b12661ddc93d868519da2ccc6c0845f0f4e1a1c79b41e98a0a002c49a81498016126c28287c1005e19943e28d7502923bf467d8deb08520354aaf8835244652e481e89368293144c33287c50936) (ReplayFast.packedGroup 6 0x1cf40a4816914fa29dc53d836f033224844958be91f5a200465b8d8128521bac37d8bff150506668dd90c482d3141400580590fae03940a4800b0c0648341d1873d0c46141418c81690ed60b1415e82c9058e3604548896d136627cc549855d218a45f4490891f125635145dd8be916a620043438499101e203440880e301be21243f28829031a030c1f38521056a100c2048a4516462a620b4c3190016180c90683a30e7a05a40cc8a931f5a21f45fd8e8e83330c640058603241a0e8c39e90c5123e2d4c7ef41698632002c301920d07461cf42828a911f5a1d4c43e8b7882931cf45458ad7158e2a8418c82c5218a247c5a98bfb222d0396005860316d605a477786d480b3142c02c8b0701ca05241798b0d0dde1e0c2828f65160212f4562800b0c06066434787cb153e101465b846b14e224dc49c85af25c236fc48286a70d5239b452b869d066a073c45a8d3105d5066602c8a8900b203940a48f65160e0bcc58686ef0f062c04330800b0c0607b454f82c51af216bc0cc41ed80b203940a48f651602557402c8991142e14145628b0701ca05241798b0d1eca2c040f682bd14e21bbc3c1871f010a002c30182391272241458a86a71cda0bfc0e98ab308ee08bc27c8399226e17148d442398a0a03940a482f300b22c1c5868f6504710bce7b2800b0c060d5ca79414980b20524580955d00b22c1c072800b0fae2c340a48b010f061bbc38f82f315120e9c49c890505fe08bc34e8af9250607d4a6e43a780b2002c3eb8b0d160e1bbc07293bd196e29c454f833512324a0a179c05902922c04aae80591322285c2828ac5160e039400587d7161a052458081ed057a29c41628a9f0e3e1e0c37782f31272241435382ff156608bc34e8af903a60e6489b841b17210e66282916b24250bce02c8991142e14145628b0701ca002c3eb8b0d02922c040f682bd14e208e671183670a264a0c0e28573162907b638f86610f061bbc25e800b0c46409c4108d791212240c49b85bd0b761a9c17f8e23196e3da41c092830ece20340cb8865172504a60aa81291f910526072874700b202140a481ed209e01e477041eda5060396285805915aa05247c280e500be226454f8a890c2e49ec5868b0706de1bbc3cb9275126d03962858059160e002c3eb8b0d0f061bbc0a4860301ca2a7c65b893703da2c043a786612a0507b602c800b0fae2c3458386ef0a0a039454f8cb71272242c49b887512620dbc562878302923e140a98a1713ae264430181ed298a1c741798a57056a1ad43b38239057e21d4a368f130cd20e6211cc05915f20f342828ac500161f5c5868b0714e2144c91082391aea4b342018deb133a16bc9d0439986423c2c1cc82db074e13a405c8b3e85e70f348ee8a3b14e2084e15f828a83db016400587d7161a2c1c3778cb7126e21fc93640e580b2002c3eb8b0d02923e1458381ed1272241430183c9023a1f4c38e85e915f237c4117836480b3142c02c82130862039202cc21301ca3d9402c85a6833311ac3e5405980b2084c0728f6503321e3493d85050d4a0bca235c4d709ba021400586032492535432942f395822a6c2ae927081cb142c0cc8059042605240728ad306a22a7402f8a870a0a2b0c2ae8a13131a459a143ca2912ee297a072c1990f1a016493d82130a0a052433280e500be4334472801700b62eac00a91d900f645bc182830b21720afc7d083350ed10396282828715722a4c5688a7d058a409c49080e4850f002c30187cf0a0a1e34348855d0d121c7493d83a320f20a1c53b8a8506de1984235912705e646ec71d42f38dd6344c74142878aba0c645938921124e247c4958bbb17d223ec5a980fd1002316c814944305e61a8c3308287204d1a8e5f4800b0c061e3493d8a9b28ba0b142d7842d21211a2600586030f9519960cc8059042614140a4866512f227fc8ec8a9300be29f46fb91668ccb05240cc850504260164344800b0c061f3c311855d0d464944332830b16f91a8e2ae862323761992344c00b0c061e3428286890d2337dc37a40598a160162218cf6524790bce3c18ca705e638ec3ca83810b762042179c6f70df22042143c55d13e20a1c21882f31a3d1a3e1e287ce842b43142d342138a1606640a4805904262b4c10a923c86a3005c0098015122d08568dc8a9d131a002c5098505158615748b38dc10f1a49ec30190c51c7645f4490892b24c61bec37f8be91872221c4008ca706f2204441f886510aa08541a8868f28e61d1c0e092050fa508565438505042a5382347cdc1153a1e3493d8c4306a23dcc0a99473057e0b6c783934c842701640cc821315260dbc7118937185a14140728ab887330afca3682db01723552109c059033205241098331065e0e641f6c6a5146d0e661cc80850016180c3a38f870d7a315c03c8a46842705240cc805907321bbc3c6927b07da15748628e3b12420dbc1bf821317d24e0435885af153241142b3c0850016180c7c385132506073433188b687db1bbc2828a9106de38ec352856715810e6600585050d1e0c2c1f6878d0e9e0e6490090f287db0cbc1988325237622943e283ec8d1f002c31185051bee1996377878d24f638ec3b9917d06ce0e0c1b7837f1242249c48f8a9112da26cc4f990cd04262eec5f4890b01fa054c3438811101a20a433284c90d7e1ac45228a9903a6))) (q (q (ReplayFast.packedGroup 6 0x28325f1c3191e452e4e56485b316212e4655b85170c46380c0f28aa896f3002c55440a78406029a5b5c6b315512d662208d41189e135c5e84b3ba2fe3a2a592c1d30cf22c7e0258474950b2cbc22281fd09ee315c07680411bd6406c8054a51952628a447d907510fe251461241e3951a2b645648a3f1546157c69541bf901a411c1d682bd058e0bec0f181be948f280c0058a1e941717bc4feca8d13f3002c53f49f193de25a44d78a2714ba29ec9cb8e5b133b1f0453f495d951a2a8c162895c932f002c518499586da34024c7c2030d2916062c08a3c930718cc4b9c18b1461257e5408a3319c62a5a2c0c581151525764818af3151a2c4456c8a3f154627247f74645a22a19148a7495b8a2235d41018eba814f265c0538e2e92b31444289804103ee3aea2c0cb11247e160235dc6bb15b924d60058ada8b87170c54b493389ce350248cc9bd0a811aee35d8a4c922f451c545408986c60d740b9808892130e8c1ae89039e6a497c98b48fb9d1e4b4c17d48e5937a2b2a469cadd1dda293244cd59b1531095612a8899016655e446988e50bd616b474848e583d625144a1883717d2352453d8fb11571234e51e8a8b076248fc56b94b722ee20ca44cc2ed258a0d9c32087fb1286252c5f488011a92226212ac40316222bcc56483cf1e6a16cc12a48b7945e349456648aba4be3a3a452c18b1459226651e8a5928a22a8243dc7fb128a21fc1d882fa90d712d4034482d857a20b2421c37f219120d64fc8944905b0da47878cc08fcf1f9c54047fb9b424c5c3dc47e794ba289c7ea8a768f4f1e1c570479d8f721e2e1d88a7e8f073b147e9470d8f5a1c341b94769805e2b9a3a9c1ab1d751cce20e85910a6602cc33f81b305c11bd643a8ac905160afc36ac3cf15451b4e3ed86a38f561ea41c883728d2319a444f468986fe3fe2332c645091918760bc85728c2f1fdc458853f0a76234c00384348c2310ec20a846e8c0701a45f98df48bd32b7c2d3c69d15b915ce30e800b0c3d159e2a5851e89eb10fc27a846e8a9732fc57244e989ae138c32a44bd956e12ae3608a5a894f1f6c3d587a90bae41a224dc77d09330ce457381e51e6a0cec53a8a8d159228fc5518369142a142c56c446b8d4a2c3a183c46b01aa29d45518369057e28fc311802f15923adc61c88951c860c8c0c58f1107d20e8c15a830703fa296a235ca7515460da415f8f01147e311475b442f951a28fc18b818b01be287c4ef842f074e2a8c6718d2b110221fc2f685f11076228444b81050a8214e48d6881d10121154024443185d244e4066827900d110be1cc8f34879f1f0457343a795ce0e6628281e486b307bc42d885f0fd201d42f6842f0a750d5e0178a9485e70b3c9c3828f80162a5212bc32307621d2c129c87f04c108e63e187c502f907b6837868103aa073488784ab00d107a68b690e102962fca0ccc00b0c22152c5e84159863e28f20a4c15902ae0bda072c6a51609028e6168df70ee5017e4a28c2d21890166564952115f9002e02c800b0c061f643e58505005e3d9485380a300be27f459686968147141402c802f00161f647b286030b2e1f04aea90a720f2028c0058059214e14143e086030fb200bc2cb83cf1eca142c28885130eee164c6a78c8081471ddc21685930b8a4b84288842116e50166282805901460394751850b029210141ab8a708293016405180e51d462a7c005874322162c343018087033224f440087d3010a0f3c1d181e918ae535c52b92e11d86159c53840e581460394005860300b2326c28585050f961f3c3a28f8507920f341298405161a29c4147933c81cb028c00587d701ca141402c8603029253140f682390a163e142028a71162a504c17941498a16002c05187d701ca2c340a4933d04ae3e1454f8a89058a0e94282805915aa10145388359051f2c54a098bfe8293142c051800b0fae039454f8b0d1512016416283a50e7a3eb443e814884af028c00587d701ca2a7c54482c5074a2c3402c87451f5a21f4285930e8293499456a40e5814601645b592a681470164005860302922d5c02c81490a16095c072800b0c06326c28280a31442017c36a42578016180c885849b0e7a1f3c36a82538016171c88594eb24a505262858148833332dc3758e5482931a9402c81491d46066412b8a9b15a20a3c15f8a6d04a61ac457a428f8a0a2b0402c81491d462a6c3a18b5907460a3ca47835784a62c52147cd9d2189095e0438ea3010a1d0c5ac8b1f079d066600587d7010e3a8c0428b59079e066492642539d46002c3a18487010a3954a6b8b910a2619e497088b683331d0c12b41498a16002c30180590292066412983570d4a002c301823903da188c2828ac100f62b442ae8d0f12420a3c5f482bf196e29b437586fb05e62bd2147c153141e26241b78785124224ac5f4889f100232dc1478687194e1bac37d880f10222bd4424885505e629b4399948f0bf6067c0e0818d04224d3a1abc00b0c061f5c0f6924c85e7144428994d90cf9094e0f6904484731d14a7741eda41a0f2c253419996d6094a0a4c0590292141400587d701ca142c051c6c7249a2c9405182c52089028e58e8319042a24ac400891f16a6248444390450f0a0dbc1d2929f1b2233746a2834b069a0684051886a82d3248486241498a16016400587d70a0a0394301920d0746) (ReplayFast.packedGroup 6 0x8247bb4d89849a0d8a6bcca8104362a5a60fd1d10106307a0e1c5090a0e01f420e91ae807b070c01e93209aef004c10091a70e820aa26a7c2011cfa1a5224ac49515aa28ec2b48ab292ff15fc6a78a3b0a12141c281807d12fe07347cb8ab29abf41bc33e4d4f9a9e15fa6aac67d0cf6075420f80689a9f1424283850300fa12540e68f968aff4b342bf850d0a1e01f46a78b330d7e288c2bb8a489aa728fc3908a389a9f142c571424184824c226a5ca3f246a28f26a3c273089515fe96684410aeb15fc51d8ac50aea2aca66ec4ad20423372698c795162134b64dc87969a3f1cfc3a080129a231a5427b87509a17144c682c51100f9340674b87b699eb1ac456e4ce78dba1a5203fc50700fb01f403f408181fa246203fc08100fe004a66ec6db0d25332e4558ff7196d32162d792e121fe1e5263bc73f00f131ce3c48c6b95b2319e0058aca988b42d456e4c438efa47047464c1980162b8a4aac9550435301e54982c514f92f9e62784410e3a1a5c0ef8b9e97830f2c1e6919700252cb662b8a8503fa2cbc596817706092eae0058bab0dca1b8c868806720412eae00587070e12408486886e8970b186c30c801296af00dc01c8ce7135d0a463db82910f752846009860d16ad1a8e3518bf30bb20e4c3d6492f805e29fa496ca8d122e240c89f87fa924b307420e8ba3225e11d43238cf50a6524362b587728a5f352c3fd8be705b1056e33e867b043e14bc25a815a91c71c1446dc7a90cf6200e25a8c068e2f295419c8a868cf31d5c1f445e9801e1f6c21883670066352c145887116a6188c3598a8f14f2338c64290348b971a7456f4515879a004a218c7ad0bb238da211d2950f9a138c3e74399824a064c0a8414d810e0f5a054c14d0a1e0e640548aca87430cdc17440a9815214240a640a9871e053405480ab05d102a605487db0faa0e64573833707410fee19b8a8c873302a43ea839887430fec56d41d98aca200a0a6c0a90faa1f6c1c7814d18da108c3e083a103b20b9c17480d12af237a41b1824d19e22434218850d208207f42f444318f8214345658adb15ce0fee55d8a7f037228c20ecc0a90742108c3e0814d18da1f541c7833b066e44bc3ba81d905da3064abc8de906c641c436e824d040e1a54486850d07f641b464043ff8e4e1efa0ecc38f04f233c40ec914306c60224471801d02e601946f483d70dd2021c24543a181520e3c1d082e90eea0ffa1d0c14d18da1c44382838f268a108c3e086eb01521f54abc836306be501411783a3003a07340d78b8f0a2a2e6c56f8ae70f4e4bec3dc894312020bfc1d043ff871e4d14025814d18da0ba46938337039a19e448683ff0baa11c436c4423829a31b4054838f08462fcc38780cd0862349c3ba86790a65108e2e5814d18da0e3c2118925125a236c0348717019a093487448db896e12cc28288db163d24b6636850511b63202492c0a9052a0e3c3ba859105ce10c402681ad19e21c2c128829d0455108e054814d18da1f543ed838f22860d8c0b9842305d21414886442386c605cc19b912f0eea02241eb920f010e4d2428385030a0a1a548a4910d084614ca2e5c14d18da018c137850511c5053605487d5071e1e842e590ed029a176c135852d05d905362ce81ad04d62434492814d07f619ea492c0d100d255b487440a9871e1eb405489250016172e2e581e481530e3c3d587ad0972228c00c814d1c6e01a482580a923210536031814d21d124961c787ab0f5a12e445190ed04de176c034859d029a06b4874490d810201fc03e803091c70e3c8d1914291b70e3c19d91ab263a0ba421880cb019a1c2c8258123010605cc128914291af3a3477a48a3871e1eac3d68ba517e61c440a192d7039a5012448cebb07fe1a5a386cb050b7f002c56f4351831615ec31c42698b761bdc64c42578d0e203a03dc7051fb9016e5f987110e0a0e4c708403380661a8a021c8db094a20342df826522d101061928260807b09a41134017871e56a2009c0311f0a005400b80130086016c352869700f500ce5b3870c80632eac0198fa11bf200540098017008600f4a2085d5006100f60198fa1002e0054009803d067636c2019cc6723b231148f3804128d6005c00a80131146224401983510fb6284446b8b85223a0af412b890c91af31148f3804128d60d443ed8a110f02005400980171756016ca2082b50642235c1d8909f21d61ee246bc781125a0c2487583a30f723b1481b435198ce476462291e7008251ac00a8013002e2eac02d8bc128820d4449690eb121a24bc6d088e306120e8c3dc87bf11ae1e042f58fe7124924be4968321056a25144a58dbf10020c241d1903707c224941b387ad2a5616bc82a892e97832e1488e8351988a479c00a8013002e43ac48682bd188a479c1d88c6723b20104a358017002a004c45188910066357412b887f124a25146db8b4511ae0d4472788e2970b0ce487940418026005400b8bc1170a01043118015002e004c021803d1dea16446214bc1978242ea633c5031782310a31fc63f0eed06e606f907503722d8262ec2bd04ad1a261d8830d057a1a22622c00b1af9310e0178d7c8c7f18fc2394c1b80c609148b14c158cce227a275c4eb07620f8c1f3825f0a7213c431b8f670c7116063118ad7147a15942c045e7829e179a257c4af096a194a506c44107f6)) (q (ReplayFast.packedGroup 6 0x6c413882ba83b7393c4998db91eda12447d4801303b6080c6d941db83b6140c285850f0a1a0cf4469877d171e151c21b44918a1e14342a6861b0f8626920edc9331b721f64281850b0faa177c2a58f6d0a0201342868e4f22822ccc0fb8efd007a10942a3854d0d2a1df47d4920d16fe0c2c15c84910e26089c25d81b303b601a45c8810f06c92e469ef8f81270124ce72789330f8a2f746d68b9097bb49442238cfe972324cc3e28b911b7903c622380f10aa92e462a386929267393c62992511412393c8a88b3290a3142c56d482d97222a92107c0ed0a061c1433d8f3923ee4ad40548fda81db143441680ed1f0a21443d8893317be34fc10f820f07a20a8ca9c81af17e237e2107c0ed1a7e087c5ef882d1c9e06bc1078cd90cf924ce28192091c9d21467c280ed0a0600bc2338ae70faa1de410f8b8e905b140c7c2802f15be0ce469f85031f0a00bc14cc6a715510a565408a69057a542470a8bdd10a103b62818f85005e433c076829515b503b619c8d3f009a08ac8e882991f8603b403e42958a063e14017829514fd083e7c2820f1b02140c01781c71e722e3c7b08ae108ce4bec3fd89451042198456f42959f0a083ca8482951c72140c0178a671462062c05f882d1529083e107833b126538e62818f85091f00bc55d446797be1f5418342958a063e14017850f00fa071c0d893c91e7219fc5c7867d045e0a541238bdf1a7e162c301841b0dd61e8c11387d50932123c22e84670bc64bec3d38e39002613942f590311286240456f82ff15c138e60878e3906be05dc2aa4dcf8faa373a7c2cf8518772ccc72741bd94c62a441b481bd1876232a7c2c4410a063de68a08e4e9ee7008439e8c9b02f615cc211825b09be33fa5bed25116f93dbe9868ac88f07240c5498acd145e299453e8783174d3d9e1d58a9483773d6c0dd865b14720a2c5614f379b023cdc53b47e78fce2a32143ca77050e2a427adcf5b14d53d9655182bf14e93d868db8ae09007200c3d44f55801629327a5c6a514a53d160da8a449ba729143218a5495632ac49ba88dc87ab374c1ea864f010a13f275dc18b062e3aea1a7c00b069d129e253804720753d0651a8ae9150606e4567858b08822ee402588d69e6b3cd457e4f3fa07610c402384a69e6b002c56e4f2594ca299c2f7800b14e9366606f831b1b32345a674cce9229501ee03d95d09e2b002c5334ef5809a08b619d81d317fe08b413a8ef49e231df43bc85890fbd3c3e7448e4e9deb074c84948d791ae3bd42aa8085230d35062c58d410882313c26b8ef49e0f0074ad14f01856a2932777c7db094e3ba41cb8bf29ddb3bbc1ca839717e63bb2777c7d71dd13bb61b990e08bc3002c3eb85e083db228c382903b174a00340a781ec9dd31eac3d6871106e50326064807c9dc31c44aa2460f88b24852306c60d0c1d3b7e727850d2b46162c62784410e8e3bd2762c7d50f9e1f34a6f8ec389c615ca5c6c7df0e17002c55d4611a94a1ee225ac611087613fc26b869280f71c2c3d48b8d096a01ea75dd0770ad9183e30780129d67137c437c17900250fd61fa886e9d5b007475d4ea98cf619f499589511d470fe426e86e49d2b093433d8e5507f244ea747ce011d1b05049db4b39803a0064a89867c85c3434c16e8b3905c20b0c1be90809d17006467d911309c21d42741c7db0f5105ae0b6816b061139f619c8e778ef21df433bc5930fbd095e44b89371daa329c12b41bf862e1bec2af8945128623d443f88c917d22ddc2649153194e1a1c381876d058e0b244079081167a06fc33b414d810a0532737c9bd098a29fa731c2c520ce3a3a72bc94317d2399272ac6e509ba1b9a729c73f1cad3946286850b0c331b9437484ad0915022e1ae83631bf205cc04580130c321d0c5b787750aaa13643744e4f8a1e143403e4e4382f6004a717c37f22d1266e17883b10f72251456d887f0a0a1f044af47398782435a217c45115b202a431181e3085e3a4a183cee70a2e126428b8739001e2bcc57381e5060d1ce619d87790e72437c56447398fb62bcc19d8d3f15b202a428b85590e723a4c00f81cf085d1ce619d85170ed234fc05481e3039f312c8ee81fd22e605dc0e783d513360a9c39c86989b870e8c357440b8f82177c0548a670f82102c56d49339a7e0132205cdc31c221f042ef840b0faa02a42d78ae70ff228c42b88323017e38bc56f89331dd538c633d8adc9267062c4668bbb107a23a4083856d0c7201144998aa89c5f02fc191818b0ae2270c4be85f50d4e2aa42c58c6914fe1e2c15e8f1106fa0dec28f88cd1776200447485391ef138463e085df08161f5405485af1576381e74987f89bf30d8c1ae817307ad37de5548df18d4e2b7a205c7c10bbe370c20580a90b5e1fe65338adb0ff228c26e7cc531b720f241e380129b73314c6dc4dc38f822aea6dcc7cf2342186c009440b8f822aec2f587c10bbe02a42d7840b0d1e1f3c1d18adb14ce28c42b88779061602fc77588c3119a2eec0c58b53107a2004474810116ae00040b28e5d0c720f9c1be8f149b633bac518440b8f82102c573456d89e20d42205c7c10bbe02a42d78e9314ce451456d85f50be629fc18682bd0f162f7c554856d1386280c4be84f1146202fc0c58f1106a231041be88f1081640326d5c6b315b936762fa90229b230cdc4b5808302ee) (ReplayFast.packedGroup 6 0xa545288a7682df142c005850504e20b5c0178d75003a10945e88429052e07949d0922302de10b408880131b26353c6f581cd120611e43898ddd2aca3cdc5149057152d05be1388505005e0b5c6ba801d084a166c22e84ad2446002c5e8842903ca016c2f58573196205bc08893e71d16054434a890303c611e405995131de21eea256c505005e002c0a087a30b5a19f465881ab27ce1a5222ec505005e09c416b8d75052e002caac87ad0ef2050419e85ad19623a2a212c02f0a161f6c80a859a852f1414017800b1aea007490481c7209e07dc59991af0d2a11743a88297044d0b5e282802f04e2002c0f282d70d561f6c2128de90f5e05042d6850b0a2232c403e93e71b5a4e9a212c00b0a0a079416b86ab0fb609c49d38505005e002c0f2850b09aa35d482781f718190b5e282842501a20b5c217c2ad1a0910960328de9287d0b5e682850501a2012c017850b234a01a416b87ad0f5e0ba417684b709661dd40d584751d590b5e28280d104e246940348505005e002c0f2850b003a0b5c21284b71d06488c22889030b8610bc26a84ad010a09cc65444ad80b62f443a8842908b61a5447b877d03be0c2c25644d58016020c6588ca885af1414017800b03ca142c00e805b05ae12cc3d18c030eee1de4481830b05c6353c8d881b103be12b427a8557001614140f289030096016c2e184d5085d13d680a954926ca180478f44d58aae188c66f88f6895b29f478e84f485af1414017800b03ca142c0258e830976488c228890327da170c21782d70efa0c2c1718d4f236206c40ef84ad010a135465444ad895a016c5e8850108523d0432d88f714fa13d67318a92895b2b4c51c81b9150d0b5e2ca845f09ea2f42138c505005e002c0f284ad0f5e165c032847f1baa034403e82ad095231f413842ad86762caa138c00b0a0a00bc2cb847d08fe01f45e88429095a3a0c3d781e51baa142c91185ab0b4a01941b3847700b611441e88c830026170c2e0820104e210bc38e87fb084e250c4a5890110020b5c4e482ac895b1414017800b095a165a30dc505001607949d345978b2e4454332459789ba1d44a7d80831c9113a6139857280b7016c005927f015b14143e0405b8ee23d842a6812301521f540568dcf0aa217ac2cb91a10c1a08fc5338acb00b61abc3bb8a7f1462155c1f8818b157613a42788b8a8b2f3d842a681230faa02b42a883c70792004c26f87c9078a17ac6e780a914ce2b2c53f830d0eee1a64472855703be27622a8c7cf18a2165c1e4801289d318dc6b88d1687e31f545ba405b949a016c35a8adc80b7373c3ea80a90d42365c5048edb230a0f1402d880283231b0455441239ce62b92056c0ad0a9a2b7c3ea861a815b3d842a687d5015a29fc0548a6715be154455d854f02462b740c8840b0f5a1acc1b38aa917be2b2c7628a31074628520c8c7d5015a29fc0548a670da637a451881910f9e1f348df85eb0c1a3a0456582a107e20d9c1b04191946202a453387d507460f241e38191002647e426b84e91326162456545519ec215343ea80ad0aa229fa350d19b0bb61c44891455195be153c56f854d0faa154455d861b97460a622a8cf610152299c56f854d0faa145c0918add0a1e2b2c3508aa9001e28c411f8ec507462862091c0ed0d4638448cd40ad878a1a3c3e684e329be1d3c8c782a11ffa0d941c980ad0245153e3548a4c8a9b1e9c573452f8fb61a8a275c2b915510f5643f88210cc253e454e42a38546083215cc6c11499076e3938cda807b142c53381db0a06142c72783d51e5a20b4573803d15ba153455d840d12fa270c5018a310646062c05f8521119a2eec41e880111d2317c27580d514fe07d45e9403d8a16140c0ed803d07aa0ae4076852e8573152c2a782b91591153e2a58abb15ca400c518454d8d7620b2297c5030a1a083c5c781db0a1e143472795130db21a5c34a84f70a8e15446d3877d1bd60cf21eac03d10a10ae651f876501173184775403d8b12076c281850b0a1e1434727803d0a9a153c3058607219e351c3be808b0572186a045c5030a1a393c904833901150ae619e940d26ad022e0ed85030ed244a4ae28f9f0a06142c87f808a807b076c1ea803d0b12140c285850d1c9e433c3be90ff067a482424c8f9f2b8a44a4045c2b90762022c248ce4f282a1ee4126871d1ca205346f942b9a65a57147cf91291206022c24880f1a7122c0a045cb9506fe2b9201ec3d50b12076c281850b0a1e393c07890cf0efa0c2c19e81f70d2a126438e803d1b4e1d442e08d4f036626941ae852e807b393c1ea85890efa0cf40fb86950e3a140c0ed8499009a00f418590cf0a1e03c42858f490572089c0d981ad134a022c297c90921fe14bc51e8a7315422a2caab8b44934b31bc8e594028a5f36042978a3112fa270c501958914cd14be531837f0a5d03c604280f091a705b48c443d591a63bf472782030b12076c281850b0a1a433c67d84f70d2a15446f58d9323de0a9c6d3816d14621c4c1ea8c80926722547f243d5a5562e3c75481b303961bac38383d50b5e321449b887514ce38bc4b18a9091a716247db47138e264594512471386460cb4520461ba5564b3c518849192fa270c5018a6715ce4e5c54a41db8a16140c727850d03b62b7c35395b90d3a48245564437947a2a2c5398af1158e541455042718552)))) (q (q (ReplayFast.packedGroup 6 0x39d22c0c4050d2e116c8d78d748a032a5c5348af128c628cc55e821d06ea02fc49b8f4d10ea0c2c193831121b21df45278a8103662cb45978f0908c6165227bcf49095913d60058705002a1bac27a8a7514e629a45318d49126e30b46978a2489eb002c00a870500ba4c0c005801500ba1bac27a8aa315222a5ca4c8f9c89eb1bac00a877104820c9484d446b89ee307a202c705002a01743758405249a4114590821d126e30b43528aeb1f0628da202c505002a0174285809e802b1414235830b0a16044400a805d09ea2c042028a710d5244cc52b44f588d60c2c00a86a50d7e294c7fd948e822b045403e446b802a04442358b01158213d449b8c2d218a185227ac0150e0a2c0c02e8a9b0dd632da235c11100ba13d4005811108d61bac382811118f64ac227ac6a5153d116638a89e1154109260e39326802b342c00a84870db64bc400a86db0a0a342c00e870925c241bc0c786050d2a06ac5c7867f0d26116422d864e802b342c384805d049220c4685873f28260052124c24919f90486090801488bf2a445318ac91ede117a26dca6515b229f454983b708bf0dd491a43138aba2fd486241118a26044211fc39b02a104466828111047d058e282802e8223017483781110a0a00bc2d581630e7e472427b423f8e124b8483785050a1600bc11f85ad090e1b6c32286950d2632342c981ab002a19fc0c78dfa847f181430085a502c700c4090d1a719f90176056812120de045c02e86050c02004c2d2814f24f1017600581210dd60174282816315de2c3c5628d490f0224c45da85eb13ba342a0b1c50500ba002c38284f5024217ac83786eb02c60c4c91a823f0bfe24dc61693630ee50c4e08b83671b12002c619817b2506142c30f4163a0de045c1d18c3320de13d409085eb0e0a002c02e850508be1bac11f8937126224ec6168bb511da058c53a8a690f0216cc2b783130f6d08fe3cb8e1b0f3e2e4c11f4163a0de13d409085eb00160174282845f0dd6058c07283251f3a2cda0b1c3a30bd6136c3c08e1b126e24c449d88c9176a23b43db871d02c5136e00585ff0ee63b7418592931bde296a0b1c7810f6e0a44a1e86bd0e5a058c2d9856f06271d6431841638d0a3c5c4e38aab189e2c4c5948acd265e0c4c0b1861688bf002c3758a631592117c1d184db1c3624dc6168abd1f0628b226dc1171865117e0058ac914c60dfc91a414fa76e47945b8405d89ea1c14090906f15e22c3402e8505158d0176539811700ba0d9c26a405d822e342c9db824d23ca05ec37484db064a3c8ca06805d24ce248454581b328e9048627a906f022e002c38286eb0a0a048468593b71b120e8c1b3814f0b5a142c243940d0a0241bc08b8d0b276e36240a785ad090e503436d800b0e0a141409087070fba051c1b3851109ea1baca2d865109fa117c2ab9217235e1a4c33f89c91f7606cc2c08781161e2f3453a45819c7629c454482bd02b9140614f8b130a022c3c9498af30ee62e4c6c245018f0248d49b481c9063238ea27ad06f022e1c1c89b84d59b12342a268c55d182d010e2dd837f125620044908c39185a513440c8d1b108e010c0c644b38aba304486244ad98ee004a21ec587087911762b7851e888b0b742908b971ee101ee02d89e500f5094e1299108885f10bc1c88b670bb61ea2217c7ad0bba38da216c26106fe3912212c01d088a17521d4c17b1b250d262208cfb1c9d0b5e35987bc853f1604578422baa12289c1918a5c83cb0ec453a41c99502282c53e40d18a0a03420dec7df0eed06662c9849a81a3144c068415d96820dfc14f8d6881a31444017805924c6034400581e500b601f482781f716661a543a88da7010605740cc8441244603cc6f581c91b021904981836f06910666005802f209e07dc34a8751053603440f29281009a08ac1138efd061606cc0de842d2aa90576285802f00fa07dc34a871d209e002c0f2815d01e6164c6f5849b12061ee44a2894310fe2fa49798cb71cb62a4a068c02f00162ee419d851307520344139819917a21654231843b1bce01f2068c51301a211742d691d3085d0346017800b0b2e0b5c03280d1084911762899579085d1096156807c875300bc5dc85930b12256216bc00b08fe165a0e4d26303922c2c5798aa315fa2a345888b930d6d072693181c926e625144a188c917d217f493b92c7147a2a2c4d88ad6839348fc3cb8931176a07242f7865711122a5a0e4ca7d15a62a4c9c78721192905be2c9804c80b314140b78b5f05ae01641ca81c885af05bc5af8505005e1c448078d7480b305bc2e385af0a0a00bc00581e505ae01641d48efd1b010166005849b15922bcc51f8307156e29d402c85572aa10ea616b821102de171c005850503ca55541d48a9d13e62a445148a9712da297c2b886b3200a142c4a2914b15250ea616b816f0b8e002c28281e5005e016c1d4850b084910b63598e02884b55541388943129630e444f88011c2a196c7ad8fd314710ea61d186af12050b5e0b785c70c35072628885130b3a072403e42978d822a3a14aca9114522a5c53b81b9152509c646e931082df144c0b741e399da32020b7c505005e002c0f282d702de2fcc7a887af0cfa0ea46ea416f8a0a00bc16b82710016079414b8d75003a05bc13984f709a216b40ef82032a26142c09f814112060bb494d8ddd0e26) (q (ReplayFast.packedGroup 6 0x299a1f7cac315da28e454e8fb314dd0a1e8378e54835303bc18183cd0a1e002c1e28125060a393c92883a30a1a544c1018503050e0b9c0c98b8f02aa1a945628a7103522a7a143c0ef060a393c1819251078a0e8c287850d2a2607d4101850302960bac0ae8193158a29c454f8b8f035310f41f78aee832734fc01e415d8d4a475a077ce4f0a1e002c077815d078a44c40d791951c2505760ae8e4f0a0633e41478503001628c4005870b2532299a0aec5490efa30620aaca6d16022b0451b91b325b22a6a06ec0150e0a1bac27a8255073203740ae815515ca43fc6fb859318d2299c5738adf0e4e2d044988bb50f720ec44f88a7c82ab1bac382906f024e005427a825507321b1c06e815d0c461c1c5ec87d90b02165c2ab8593228a08ac1d192951b0213f496589b9270634b449b8931127a36fc41b887510fe2084442880100020a1cab3834d0696510c1f183e10352055415782b3047a21b44278815031a1ffc1458a6082bb05743b58abb14ce2b9411f8ada82bb2aec2a5815d15ca1e5449b8dbf2446147c5c18db11e4905762a587f881bb095400a870515ca0374634858b1bed03763828015073205742a584f50dd61194533822b01ba064c248c9371b7e3dfc5184465802a0e6455d423f85aa28c20aec2550732084427a801520de1c14375866d17b6162487f8f1118d20c2c24c8e4f032e071c2328a6702ba093411f8e570921057687f8a671b02240c9c18d2d02ba24dc498893d10ea21fc5da880104ba2d5c1f183e10382214c88c446594e62c0c5459537147a093c15e85a10f72077c5ca81b106d20934550439984aa070c00a8df686e31edc73892ae81a700540698ae684b70054573424f9ac62c420f2c1e514b908fe1d18e8d121103765348a33017e3fca069c0dd01a613d46de4193a142299a075ca6715ca29fc1b890a081bb037436c4031970a1a3401840dd8c36162c2ab80d30e0a00542ee854b09ea41bc375833d0ef203ac6cb8edb0806119422d841500fa044c06e83650dba2e343e985eb0ff1037637583a30f8a1f1c06e84e50dbe0d8c1b38b8d0a3a230c6df8b53126e1e7c97940eb8a9614242e194e881a71c1400a85dd0c36177c27a906f01a61b642c58d971db6105403e9103016202bc4b587751442082418480eb078a064c11f40d38bba186c0698705002a152c27a86eb00962b2c1278adf15ca4404850837f126e24f46df88011b9a4154518424f802a186c0698d970732177427a87091db64174043874304b6093c3e986e9175632bc239439981a6186c2ee84f5002a0f146cb8edb20ba310c8e740d38c36177427a801520de1c1401e8e4f01a60f1474740d38a1e034c025854b0bbe1bac1cd8399010a4d2423a84030c8219149c18615126e24f46df88011a2a373428e852301fe4d62322caf1031628f2320c54b13a21c4c9c18615126e24f46df88011a2a37349aa851d0ae24d6230dc5030c361b6230fc10f276d186e2c8841d009641b230bc33d183918564dc93830f3517fe05780f48bfb28841e68a108bbb1f643bb85930db1170e4e48a4d0b862a845818af1147a42241d292e28b870ad459d8a948b3b2a5c5408a331a562b322cdc6a915bd165e3ec858107920f1c5084587839a06c22c0c7d90f9e1f343a2860c8a13152c4618dbf16a624dc845908913721e5203fc50900fd144e32787750ca504f609e818f1855140612681cd1c0249a46fc44f5802a49140ac440596222a845458ad714b2366451e4255802a0562078cb03211234cc07841598a9e2b7a00ac01502b20954282801e84ab017404581590a0a144c285800b0e0a005422c906f0e0e1bac3ef8ced0ef21ddc6018c27053e0c2c2ca890312ba144403e81cd25ae19fc22d86930e3a1b6c5f6825527c2266c9c741598116056420285130a2201f426dc1cd0406339c0d844058e0a4acc00a808b0a1626a4005870500ba1164375809f080a24845f487950a0a117e65b936c880b1dcc18586bf22663d2a18ecb9315e5027e282809e82b30564005801500ba1bac28589a9063a2c3c54f8aef151248b410d894317d235247ba431d8116002c382805d08b21bac18e84050f2a24dc61687730d7e0c2c8998a5a880b00540058af30e0a14145c9431d802a0174375831d152e10147ce85051521101653b831f14510c7604584050616117c18f831d011644cc511445f8d7e44cc521440580161c1400a805d08b21dcc490891f17d22ed42028a8113de26bc4b490a9205a42cc81144058dd6002c382801500ba11643b9892117d2247c5a98bb5058a0edc4aa8b45077e3b046108e2b006e14142028981140e2af440c8378880b3e744ba89fb1b3905660058705002a01745888af1161a2a845458505158e15bc0ac89550a1648fa045c5050e0a005402e84f501162c3454f8aef14e22b1451d82bf05a9022e005870500ba117c95586eb0e0a002c02e8015080a140422c84db26da2a4452f8a2901161e5226dc00b002a377422fc705002a002c0de845f0a16165222fc7050016005420281bd00ba1bac2808e7d0b16160426d81df08bd136e22c8b11247e4c1c3dd8d3325e5117e22f8aa317262b2451f8a7520fe2b6222fc45909b616cc9c785ef08bd136e9118795126e21fc26d8f250bde07245498a2f076e0c4447d44db8f2a24ec4768931176a24dc22f84db12ae) (ReplayFast.packedGroup 6 0x3c2288a9681972a5414a82f30fb605dc54887eb01960162179c29511c61d4214ac5d30bfa2a841478a2902ee2a4422987b1052a2a5c2b881bd0b162a4c11885ef11d2349214acaa1051e06fc53b8a2902ee2a4422985931762297c9c380bf126e36fc43a85231d9a0fba147c357037e29dc1438a9484430ce40fe846b18ad083ea578f72837f18441478177152228a4549855f25a60bc410785fd15420c5c229896d13e626cc55189030ff206fc6a68a98841f28a417881771522083c549872b152e40d43ed85930ea247dc2188a990bd2129c52f420f852a0bc41ab90cf041e162c22088d7009608845cd420fa19e2a5c14a828f1452114c547856d11e220044738bb511d636fc178817715222a8c48188dd235a2a74522820f06762a646da8a5e852b0bc40bb87790fb61f54551861105290a5e0ef909c82ef1b7c514817714be0c8c2298297152e163c5ec952b15462a8484c9383126e21d4179841d0e662dcc2e842f385e6396214bc2f3009629141ab86df0c461cd414b42f386ae1b7c51482f301da54ac5498a970e5629dc38ad1bd03fa315c19c804d08d50bce550845302ee297c38a8a9705e624ec47686df145215b40e18a8e8e2b05dc52f8aa1145225b44f989b30e291b7e514817714be25b44f989b3274a1b7c550884f0e2b163c5ec8c69154629dc62e8714909f05dc36f8aa127064e9452f8a2908a62a5c179893d1002397473491bd109d1b7e9d28a290a062a4ca958a970e5629dc19c93a506ae1de43ed87d50dbe3bf453b47358b2210742388475087e1cd23ffc1b31f2d05de0bb858f0ffe0cec9d289251cb1213e147890290630ebc0c083e68fff1ffc0bbc17714ee0a3c36f47ff983a1ffa0bbc3571762161403f833704060c045ce801982ee00623ffc58f0ffd1b7e5518a970a061b7a229c4531522141454a482d856a062c487891111da200431b8953235a0dec6a141d78356075a3ffcbb91cb1114e2298451952a002c55183570a162a4c2f7862311be145c51482951dfa29142288a5f1d6a03546858cfb1bd610a41d1853b185e46b23f5c35700b2002c55185171f724fbc1b387eb1f0a3bf414a47eb94be291415a83210a162a4c5148cd3102e225a229c357152e160422987eb0b2640d45d88bd914522ee45508a771392240c5518a950a162a4c969855f0ff2251443f88c911f6363c2a047f994ee0d5c4b689f31366190431d87fb215e2cf438e898b04ad1fae1ab84531cb20cec0268de71a162a523e3c0d9016e1e6e290893f0205114e54b8453152618462858a9488a728a43088a8f14be0c8c3cd8aa10fb61de43e3833914ee360406f845306ce33dc54a47c79132046454a479b8a2e0d5c54a800b15460a1c72d46118b2640d45508a9500162a8c2858a930b76297c2c0896d13e626cc3088a29064631a43b28937128a09841c2944b0f0717dc5f7476594be36fc43a906307de100c0d9867f1ad9184654a800b1546297c4b689f31366240c6c0958914510d5e30883568eb3318464f475180b22a52269c47508e2134c39ad34918c5184654d92bb0c221c562818a928e171c9c5ca87b88c231c2c38a833b1b0228a454d8a770e562a5c2c0858f17b22a8c48187270c211cae36b85d28e2b307494e470b953646f4ad546df94522a4c36bd075178a15942f78e088b0317f42c086158c2a3d822fecaa108b2002c4dc45818b0217f455187d70dae2a7c3d495d50bae2a6cae890f68daf17f455187d70dae0dcc3588a99174a09dc8e646d78bfa2a8c2c090e08bfb16043c68e970b8e3a0c54f86d70bfa297c36f93ef15311b7e74b85c70b023a0c94545fd95223a5c19286df26f916063828a990ed616042fe8aa31d2e1c2c54f87db0a0a10c44f28a290a162a441b38a5f06462a4c80a95bd20bd1c2e38294f08b031c1454c928b0e0a2a643ed89e514be1c2c2c08aa31d2e141454885e914511c2e1e8800b13722a842fe8a9913ca297c3588a9f145254ac2f48a908dbf2a84862892118721dac54a800b0b8e49fca788f391bfe3ee236cc55d15251b5e2828e968da703f476446bb83fa0c2235bc4cd050a2062355c58b1772012c22084710a06283234cc1d106e51a3673f81cd00fd1996862892117d216ec25984a3193109a66538269101a512c39a87b88c830ed46f0463b8e5e0ecc3dc461b8bea281431941838bea060a30ac00b24fd17f63eb85fd1442177630687ce8ba70a3c55145c390be07ba2d0d06f1aa9165e10e8faf283d128625086d70e4a1c8c9e0456789e22bc22b1c3150ac5026e01b809a8a933c343f54253861a094a287c7b10f05117e3c6845e839f46f40e7450d8a2e159a284c2f110f513d615e8c3083d71ec40f544e58bde43e2260c6a52259119617888aa887b518c70a43ef864638ba143c50b12b5090e285895883d3309c58940f581ea1caa0d4c5650981064e2e981e882ab1414abd411f8e7a1b8a08cc63b00b1032e1218d0a80fb032c03e4113822601f2086c10d00f903d608c807c81e7047c03e40b1816201f2055c0ab00f902be057807c813b027403e401b803603d200cc01901e504961b78a9481df393c89a8e4f01de0c140d7830324a206a414383cd0a1e002c1e28125074607d4101850303260554287850d2a26140c21e8b8e82ab002c1f78ae304821c4c00581550ee6198448f8a9528da))) (q (q (ReplayFast.packedGroup 6 0x1c743f588890bd613343e98a4712fa270c5708a3111ca2aec1d18725131619e2444c1d91461214604380830ae62e1a3f5ca870392289c75e8c8e8a7b1b343c682c906ee0a2c3ef8ba3079e25721e6c6cd0f1a0b2414583cd00161f7c5d18c030f8256021e6c28b15ce0b24305871d0a7a0f2c1e680788a7b182c164871d0d9a0ddc3e985eb05e21c7402d86930d2a3f2c03c842908763acc1018153013a2ff48f4938300fe32fc911938515c224dc49d893d0e4a1c8c43a88c911da200421e853d1d5e3b4c93546cd85161fac3664829978247723fccae70fd7002c02c8b108d9b2b94164860b05161c74349843f15ce1b2e5a783a9169913a620e807f035619fa164c3770ff2002c1648aca89431bbc38e8351057a24dc49c882110fe232448286690d961b348128693094210a445442c98ff2002c3f583770e3a182c2748ae515520b2442885950a960d443be92db067613aa164c04d0c160ddc3fc87eb00162aa4428835114ce1b04526833b1bce01fa063c0df062e204440688291032411c0c082c9018e261a428c00b10a121ee29f90b71315214649b88c9106e2b6c53f8a3111ca15846ef83170316115408244e9969e2d340bd84e8909f155c5c5835b14611fae3fc800b15521fe438e860b18ae1faa3fcc7f905161d441bb8595037903460688ae68ff30a2c7ff44df89be2d3a3f5c00b05711f667aa8a5a8edf2b64a858a8c8e2f24d432b43778c161c742818e4f0d2a313c0fb81ab06ee3202348c6c114b1182e145869100162b7c14586910016182a1a8d3bd15c10a2e390835115da0a2c38b8a551772164c77a80d10ec91c5e390835115da0a2c38b8bb10b261f623abc6411742454a38bc7210f62354c196871711c21dbc5848a13131a274c396872f00b62a1c9e7867910fe1fac44a8be9194e1a1c3fc875716b51fe606d8ae11d821b7a3f5c721150e1dbc58487171b8e032c3e087648cf30cb415a889704ae20c459e428b8e2e238439087b11aa61dbc584872d0e5e3d5c57087c10196517c15f80bf06460a2c7a68c39112a19e23f3c0f723e11d5e1c087011c351c5e2828764876b0ed40c091f08cf31d5c37f87010cf241240c08b5a86a31ec46a986230e421dbc58487b10fbe1c5c52a87e71eae1ddc6018a87279e1b5c8d68ad311362f7c25888ed135a3b441a847e78e421c5c52a87b10ede188c3ef8b0920c223845d187d98d8226b238bc7b10ede188c3ef8721161208446768f5720c223846b5877915a61b5c38b476f80b21d963908ae08ea301645734691a62a2c12305c71f15c112c62c285890961181e3608a4e8963142c65f40c5818a001425844d3883a164426942fd9b1a0bf22eec5031dbd08963b8833f16320d143038921123e24ac2ee8c3916a620040058cbd12061f9c6ee84650366519c0ef82ab0449181e3b8921f0482140c4d445dd94fe248461c8b19123e2d4c1a28d8106d20b6c49588011afe330407b8a308b7f40cc5214569a43e2a2217dc56914e2289452e8d5914ce182c17d8883125616fa17dca5d144a037c538856b001629d42ee871d03ca0bec0ef8607123e03f4730460b94ca15a45388a4114ba3564533800b14ea177438e86c3189e29822b4c33d144a29746ac860b0d2215a401e8a648e57377436fc7c1019515a6512856914c63c545128a5d14ea1b5c6058a688ad329743488a610ad2037c28b8f1514ea079453387c101961e24662888110fe22844a285411c1e1ee2348cc1d0efa1de453185570b16164c5328a690dae3c9453a847b0faa29ca305c60b005e299a305ca41067a29b460e90648bbb1ec40f285dd0f7225146168607944a34bc531921f0ad63b622eeca5d0f620794512876b14ce177448f8b5316ee3d4a2eeca250b7f34bc7ae422783a2089a27ec589177232021e3c08511a508ce15392ea83c71bec65b41bb8f9a1f2c1e3860c82b72f640dd815b0b261f640f141bb8e56056caea86070b7e164c2c785890fb21de477683370dbe4a546c983a909fa4a3c0b682330a25056e39585bf0fb2056c1e583cd0c1a3144009415b8fb21de40ad86070e5657542df85890b1e164c311899703762a9c3598c868377155c02d830b019634246c083a301be2ddc348887d1eb630e41b481ba82b71cacaea86070b7e0e8c2c4858f0b261f640ad929509fa4b2c2ee860a82b71cac3ec87790c0e16fc2c99295067a364c1d4816d09fa144c1b9871102b513f664884fc8c0f181c395c00b1be21caa2eec78d0196002c53f93830ea2177451290f5256d1d4656195671fee388a2eec3a5142a28c22dfc5dd0b7d1cae2c98b788bbb164c00582988b7f17742df46df99da3c1c2ea46918ede0fd444184291c0917763ec85dc8ce70b6c308ca31017e2aea2eed1a10bb9182e2c48c668c0f1f642a88e170c1917f63d88ddc8bd3032c9ce81b51cf1174e1da8e268a370ed48af44a78706397c6a8894b026a2272235c6070c16004a229cd33182511466ee80ca88630b1c34843578bf232ca179c937185a1dcc57142958aba2c9a147ca01060106fe1d8804082ef19cc28d40cb952a05dc14a8aa108a617f40658d610f2a24dc0df8a77051e28a4548800b05e6164c6348bb10a161d9454942f3954605dc14a8aa108a617f40658d610f2a24ec4768937051e28a45488a97037a15c42c595a115250a5614781771522) (ReplayFast.packedGroup 6 0xbb40ea932b00d22c94323864b02a103fe0258593027a0194078809701a61f0489b85010baa393c21d809d015602c407f413d89f6106c23a40ffa1fe2724167913707160fec838835f00d2081c1d1813d024e1a540a8871d0dba16bc3dc867b128a100c6df80ff158e2b5c51e855f0a3903fe3dc894b1002510c4a28dbf180a3b5437f8abb0a3a148c01287f51056030c2af80ff1b76292a078cc030cee2ec204bc2550cfa19ec0ea81cd080e106c0348415029a025c89b811306bd025e03282550cfa19ec0ea81cd080e00bc02580d30196025c07886e50e3a138426b938b08e6164c65f4407805e0fe49d44097819600bc069822f012e43447bb89c901e243fc1b78a4d056a44f4977892c864f0dbc203425b8baa1a5c349844b1672504c6cb411984aa00bc03dc67d0cf6254420d84150915019608c8065149a003c0258d410b35019606980650232096c21c828b00b6003c749807b24460c9c56d8713157616c42da8a0313862934565897d15c2299c5188611056a20b48a58ce9128a250c4a580d91b7e21d4464890110021114831862f0eda100c33d83a31b0510e679c870512a20f5633d8ea30dcd01ee08c800f04b6034c471919b00f60a2c2d78326874325244768945119236fc6e885591812438c5cb8f63100e253a193ce9300962b6c3db8b6904e3488c3db89451292232447688b70c6618c429d84e7085211bc201851d1149096e03280cb001e377208cc06502321caa032c0a900ca4fbc02c40659dc2180c1cb806519d602a433f841505da032406980950516032c3c4804b1dde365c6a08adf0ff625141ea82c527d50196770860300ca012c0e682711dde12d412d8bb1066e36444b5858b1fb1096e77780a9012a012c19380d30516032c4e4825a864f162c21c88d684e302a47708095039a180c1cb80c905d20e8418581cd01a60a2c05480cb1dde393c12dc9030f12488c74982710b3a251c4a4894b121623b4400825b1e0218ba12dce931305025679c8705265619ec1fc841b082a021c04a848a81a7244c068825b0cfa0c9c06980a9285e2b9a069ca5b097a244c06880d30b2e14f2193c913097a034412d867d036619ec20a841b01a6165c52d8b11063a182c53a8951147e0c9c4b180cb0f82122a305c91304b619f40e68d0b15cd096e489825b01a1165e1d3870518c514f653a8af3147e2b9c3e080cb06d21bd444b8ed289d31f0400a8cc285930b244f044ab819611641ba89e88943062c196810481a712f42508b0514b63cf425080d301a112864898a5b056a03442c9903516221df418584a114ea2ec44928a8d09561bac3838b3b019644dc28083fb0dba170480f44ab95922a3451f867d039a1754214844115b2037c2af854111b2220c67186d4894303442c990351622096c51f867b18c619f42018ac903660fbc43b8ae7178e142c8318ad881a7034c631876889171b9437384dd0915101e1d58da1036a252c52088011dad0fee1ae8089192e37e21e0c35d07860f0400942d7810e020c31042c98f8243fa141c02f02b103463a88fff16220344164893715ce2b2453a88750f82032c7b283751d6d09fe5858b110dde034453a82c9127623b449c8905121624dc6df80c700b62bcc16b8ab709e21d9c0de85571ffe2b2418e8f631a7200f45798a1f1332277c56c92311d261f0420380cb04fe0a0c2cb42d781a229d416489371b7e0e9c5648af32b1a2c42068c0d114b63cc40688a5b200e0b5c2c889250ea20e9a16bcae7147e0b2449b887f0f82142c56c83fb06160cdc16b890316ee2a321fdc0591ced034692280d085930b2477343a78fbe2e8a1bbc04b09a50b2616487f885af032c16283fb1ec90b263c6851709d1031e14580c702b60b243c683a709d2031c0ad828b00b60ddc58587250e460b2425084ab14ea14f452d8bb90b262adc77a82d68a7b24f440080c702b60a2c1d382c90942371c36a43a78516031c250853d058a0e9a29ec28b018e056c02d871d0c160ddc58587250e460b2425084ab14ea163c5dc8a5b05e214f444b8dc7074f032c0ad83a68a7b056c2c78a3f1772296c43f8bfb0edd12ae0ad8ad90dde287c4ef93bd06fe0af41868937219221fc8128b3d1ffe26644ef8ac916da2082250c0c702b60a2c54682c91616182c38e84ab14ea2ec42c984a089d30f3c95144ab82b62a343c693bd06fe24dc2558e7d122613a437a8a3e8957056c250cab718ae12aa164c28b018e056c3fc40c786ee0a2c63582c905161b343c680c70e2e128473e8a8d0fbe2e8c6768d9f1591128606382c90c16002c1e68a7f0c161b34063853d06761c5c145800b00b628c42b28ae1148e25f44e184a114cd14f630582c9018e0f3400587170d9a0ddc38e8c1d197e488c3f58a31062e22221e6cbc10d5d031e14587d9079a14f400586cd0f1a0b241bb860b05161c7402d89c90cf2145c60e833d059e13a4931889b11321c7457087250e46031a44dc3cd126a14f2274c4e90d29031e15a85b90b6e291c4be89c314fe28c44728565018e1e5c1c0880d10320ebc664898b112d031e2b28937127a20dc43f8801018e0e0476948998d9a0ddc30589351132289c2b287ea9133002c38e8a311113002c2b280df03162b8464789371276262c47689ec90f7232443d4679879a272429e800b0d9a0ddc305828b00b62b6c0058cbf2446)) (q (ReplayFast.packedGroup 6 0x215c12d810b05b60ca40e0800503364d72085cbe90f0a208c10e8887057e02e444f810b02be092a062cbe90f0a0dd40f58799043a12941c28e2303d2221c61c82bf059e232c16f830b06520cac01281391d361fd440a8811108a20ac43680c50172227c12583a30132277c9498def17862c1204cc3b907760264095424ba83e1ff4125809884b71e141ba82bf069a4c2c1448c7484ab275c4c88b3e83d70954005811918722fa410e86eb15ba2b8c0f5800b065628c208cc11917d2087412d89c0839709948f081ca8227096c0508ae704b62fa43c6815b0225096e00581190142095457e411981421e34138827700160464017858f04fe00bc06e825a823309dc00580a118722fa43c682cf068a28fc14f8a8d06222e640d9811925710a7e0058efd01a50a0e13983a884ef0284573827117d21e141ba878d02b608743cc86eb04b6152a138cc3917d21df418592550439096e293867a84ab2fa498f41138a9635ca050cbe92132221c1d587fd025e3994252941f057e206c0f48c390f0a0dd4089802501422054406886d107e042c0388099113d092e038810a82270b6c16f8321004e066c40a8b430225081e19189e283d307a44fd82018a0a280a0f5cee3173107a661c89e306ea084a0e5c671133d06f600589c2835f3bf4017418f80162c4408687c1095500ae015801282a3110461d413d8d7a2ada086cb0f15e6043497a8ab7027a063c93e8afd037a06bc20e8ac9063a37245648b111a622b9c919801502a106be57e8b11035e2c3a0dec18f15fa2c445878403035f06f44908be915ce06bc282831c837b1dcc192832f0d1506be3ca8ae72466005433d418f961e2bcc2b78f9b0a062b2209ed2f5156e04345888b0f15e61bac37d8afd027a15bc6318ac8827b2c4437d8afd0dd62adc5878af3027a2b2418e81518d7e296c5ff8a7526c60dfc65a8f23179a24840d98bbb1b461a0a09ecb110df6313457e4119802a19f2086c10d15cd044632f82cb103d04360868b0f069e4982086c10d14ea3d940888ee68227215c0e0411195460da4a3c8b0e821b1f8458786b115fa2e0457340ffa9421ea207dc02123d21a3a078c277029601a2058c0fb0fbe2f7c07880fb00ca034c058959318fe44a436b95c4816303fc07d8e930a961f7c03d806501a607a4572810d01620a2c9318e1d1b8a30d2058cae51d26152c03d80d31b2e02c42ea871d085207ac2138da9128502c63498695087602c4103907104960e345b2410da9a22f8473540ff81f61f7c03280d3005e1f045ef80f107a203fc38e828b1a161a542ff81af0402472437284ad090216ac2d2871b02fa018c0ca40fb81f60194355804b01e240542c980d3021a1c74145869502221f0468583d10bfe08048e484ad073a16ac2d284750c9605f2088c0651889043607d80650d5603c462280ff81a603fc4e4807b0f82032c48187fb1286252c5f4880103c60dbc6fe40ff80f628f41278a8b15ae1ee44a2887f15ca338c36f40fb80ca00bc56e802f0b95025e18d937880f743fc3e0845880cb025c0328d3f067a01ec1a4811880f70194025810c80cb025c389806500f603ec3e08ae514ce2b2c55d837f06a224dc40b8a3081f7034c14580cb064e4aaa03dc0ff012e019403d802f0f82022c1cd867d0cf6440c685895103964cac20d8cfb0dca01a42d5859f08b61d040a881bd031e12b203dc09701a601ec06581b514cd01ee03290ff01fe0bc404b80d31b2e01ec76d86eb01ba41bc2018415022602740578739095a054c1e1836506be1b741b381470d2605f421485eb0e2603ec53381110f6e0a4409e40fb958e292455c8a2d056a1e5c49b893d1192200429d854501f60fa209ec13d0f2e24dc464825513c628bc2a2872d24d5095640b8aca827b2b5c51e855f10c2418a088c94512862fa43cb8a31158e205c56b40ff812e019419e8e76812f012c03280d301e2272404b828b01fe00bc3e08b590196240c6d089451286252c43f8be91002044473d8a8a82230dbc71183e1056a295207fc097009603fc086cb59050503fe0328ae500ca03c4069804b012e03fc311828b00b6113c086878b0f72250c4a38be912162934565897d15c217dc37782b51ed21d9a086c09701a60194078805b1a0e2514464894317d204345708a4d0b5e252c40089471216012c07f85930516272415a86ef1c461aa453f876706ce049456f83b109ce56741f3847302fe10fc2898621075205d4041836111163442086c79525d2323c5618a3918f22b4a07fc28b00b61f7c2a58ae517be3a4c6838945128636fc5f48271191e2bb204bc06501e2012c069809701fe1f7c6a087770ef204442ef810d0196365c2ea843b08b60324058867b0cfe41bc171907106be05440b684ac821b488c14f810d1fe9044600a8d131a1504363c0854b1d26353419940ff80ca03c404b89c90096034c2c980ff08b204340e6867d1a9e04442568085027a1a5c349825b0c7e15540ef871d01aa142453f413d839a19f408884411b2d043603280f101fe240c065804b0b2604f404b959d202a342c2ea843b088210fc810838b01920bb412a81d500d2043400987410b821a5437281df0dd62b944e48ccb14fd032617280c91abd0956025813d04a90e2e069836705c6179c33f867d0c1e1bac83781470a2617ac91a84051a962b1c2af8ad684ab) (ReplayFast.packedGroup 6 0x6ae01d8faa831f00ec4eb89bf0aba250209ac03b13ae00d401b85771ed500ee01d810b8a0a270a01dc1ab137e00ec07e89bb1282157c4d1403b906606ac4df810b135e00ec4e389a3006a00dc0c583170aca041201dc10b135e00ec4db81ab0c46056c2c9903513be276c09a89ab1772269c0588925040104d602783b110e2224c4988039006e253468690991cca0af4186837f0332220409a9125094a0b6c4508f890a322502085c931007626dc0c7810b02b6164c81a89df176231a44ed89ab00ca399437d89ca8217063c4dd88330126273c01d89b7035626fc01a8037138e156408589ab066e268c25089a7079a23bc05481ce8217063c4dd8833006e042a0c7c833007626dc0d589bf006a00dc8de8591134e2ec44d189ab031e271c2b284a0831f00ec4db8c1d0616269c438893102b6003c4ef89db0d6a0dfc84c89cb0b5e1cca01dc1ab137e00ec2b0818e8077268c0de89df035626fc01d85ef031f271c103858f037a277c35986c12a56272c4d389db02561bac0f5403b835626fc01b803b0a8623544598243135608744e386b3031e272a10ec2070b1e2ee410e4243807606ac4df80391c3e26bc04989cf0d823bf44d342079346113c026820704860cb419189a7045a26aa121c6b31395081e227804d035626fc4dd855b0d66272c10389ab045a087636089a6840f00d401b80bf020620cc07e902884031ad44e541eb806e31a45dc89af098a26aa0d5c50b1385063e01a803b0d8213c44d3920708ad057e3e687cb24b22e12085cc5f134502565b2824d04d9024e04989c2801b074c00686828127024c35289d681271a140b1409194f6157453e408f9596406455d408d93722b92037c67b162901b634994d307fa2682035c79d0f821fea029c73d00da002c572899702b61cf462b869308521a540ef81f71c9e01b4005805315b62b2c4728a7f062e15940358a6700de21ec49b406b831601ac0cc85eb07464832037c07f248a27044fa405394622b94029831714fd01b634984df0d9501ae2b28e1e80a71dac7de8acb11ca29fc518856513aa2462028c6fb15d1013e5018505009e042c0c78a16809f291c3d8809513ce042c50b808d011e27ac67687df0216285c04a89e7011e27ac5dc806f00da01ac029804f00a2164c77a8090811f02544f3810b142e023c4f7833918d207f40498593009a324c0d591d08127042c50b809513ce023c4f78c690aae057c4ff8a47011a286c3c08a071b86024a047ca4702be27fc0468a1b011e0ec40cc80df13c5066618684f482bf142c501408d948e02544f3810b142e01bc036806b00a6013c028808d20fa1df45038557033227ac05489f307561e24049815f13fd024e047809303d631246124199840e06620d5c29b18ad066604a89e70216285c046877d0aae41f45038a47011e024c0cc89ff03d618dc47588f11192200429d944308520ec459789ee833302544f3810b142e01bc036806b00a6013c028815f81da34fc048d0c10d6627da046ca47012a279c0858a1701220234047830b06760ce44f589e313de0ec415e83e7112e20dc43f874b221227fc0ef90cf0a062e6c50389fb1e5a3d1a085c05100a601ac036806f009e08040cc809513ce042c5ff89eb035602340478c6313f6278c2bb8cab017e30da085c1ab0122024c37586a5141e1af44fb810b0ee6249c494890b10761d9c38e8c4f02be27fa104cb391c9d080635890c083371f5c46d415f93c6066c4f781ab011a023c0af419b83560244047810b0ee624a4495883b10020f9c1d1819b011a023c1008308833702544f3806f00da01ac029804f00a207f40cd410b8216278c2bb850313f5042e08589fe8403035498d41eb8bde291a0f4c33503fa28048ee41ab8662278a0cdc6a506a9066635e89f6831f00bc501412f99d63ddc0d58209010e0a741e0409580a2014c035806d00de013c04a8feb0422080464e812f00c9057e06f8104825f1ec452340958d6a4302011cf3900463b84382867b2656025425492b50bb650fa011c023285d042e2b589e281a72bf493e80d181a2034c7ff819902150346069928101a23bd453a40d1947e4a040688b1106fe0b3c7ff80d309323c4456c8ac9017e0c8c1e78aa31eca311a068c10b0fb6238c068412b8cfa071c03f410b9ffe042c24d80d282173ffc069812b060e0c7403d8b11147e162c564855715e6042c57e812f14ea3dfc6df893723d504be0698307063a01ec5888ad915921bec3ca89371b7e232428f80b3055a1da477e8bbd1a163a4a085c0d302560c1c588810b248a29d2095cae701a6090c017410b818a2a3415e878d063a2b2451f80bf0622063c57340c58f1a1f7c8a24099946242c455d40038006145c5f4878506ea07ac3cc821d094a0e140f48c39059e02640628027021608441948ddd1c4a19aa085c099018a2fa410e86fb0f0a0dd43cc83851c46221c097409982323f3c001cbe903d20464095899103d62b141bc8865107e1e144118b0f06ea08744438c39057e000c0af82df0172042c44f8099069904ae5f481eb043a1bec3c2838506ea388c3cc8887018a04ac5648003025f057c097930b04b6066c86a886882bf009c5f4821d0f0a0dd43cc84a503d20afc0e5889e825703140138be9043a1bec3c283750f3212941c28e2303d2221c61c82bf10460de440a883f10ca))))) (q (q (q (ReplayFast.packedGroup 6 0xce01e803318c613aa019c0730b1e1df401e8a4d0dd600cc19e8925032100ce039858f0efa00f4526803114620cb4025803315ca0cdc533837f1cca24dc43a84ab083a1ccc323847480e700cc3d887df006100f606e803d1dea299a01ec03d15760374554803315ca25f4518804d0c220ff453f8339069e032c03991711be100f60198ae50f6243fc518803d067231a45578be50b1e299c5658adb06fe3b1c1d18ce100fd00f606e803315ca00f41758a66807b28c453f897d059e0fec01e8aca81bb00cc572897d14620374533832301f629fc3c582bd07fa10b43ff861081f703745338a3100662b9419c91bd2b3a2aec8308ada81bb28c40198ae50f6243fc19d8bb921be567469f8bb30aae2b6c2a58e9306ce062c6ad4033806200cc06e833b03a63bd471f8bb280671ec401980ed149a0644076850300c900ce0198adf1596037401887db15b628c436b8efd14fd03763d880310fb629343608aa906ee0192019ca670a9e1dc456587b100621f6c7498adb0cda08440198a7f067231a451880dd11d6251442783ff15760e8c7588eb481bb28c4191818b0aae36fc41b88c90d4e2e2c55d8611210a418c08385b1172e425a019c0310fb62b2c56d86d7146100c63b8803101a2037417883b101f62b7c0ac80330a9e1c9c0768ced0f72239441a8a6682b300c40688ae521fe03ec56f80dd14620ec439387b90d5229346768f3314cd03ee51880dd006203443bc877702b22b2c36b8adb202a163c5548abb02be2b9407d825482bf0374518803101a2056456586d715b60c5c1d888e30a5e2b8406584df11b905665ef8aa91f0a0ae207dc33b0571037653f9145149a00c410781908063057c56f815902b62b6c0af8a31031603ec3e587cf054e00c43a78adf07462b2c06e8a7f084623943548a4d19da299c0cc8a1915ca1a8455d40dd81ba057e07d87cf18a20f2c53f855101961de418587770746056c56d8a3102be2b2c5ef8585009a2aec7d985dd14cd057e0c582c516ee46d443f8a4d112e33b46608a6681f703ec53f815f0eee155c3bc830b050617ac0ad8adb0ee21f346dc8ec3159605d44de8a31031609cc6768a671d6a2aec5c5884f11d620dc464810508aa3a12139ca3114fe293419e91b501960d7c17191370cfe12dc33e40fb82be1de4185827305061ddc0ad91451806299c51887cd1b723b0c565861d1bd603ec76d80cb0806149c15f836920be2aea0afc5eb01ba2b7c2a781591596056c56d877119da1ddc51888e514ce3ad43538b8b157505665ef829881bb45140ac403180422b7c01891450a9d00c601080dd02b62b6c6458ae514fe0a4c0af8bdf16de1d145548b8500621f3c28180cb0746152c1b78ebb146100860108c9a85272b2c0ad8adb19162b9414987cb0f9e1d0c25e83c901964234518429395be056c6458ae50bd60a645658adb17462aec518922308f500861418020841f2e8c032403395c6016c0198c8b05262b8c02d803319162b7474b80d1041e172a019c05b02b600cc74b80d0852703fc217840b1889021e7728ade8107021c04185728347068c0d3829289c31d4c33e44df928a21fc9bc44d7883a41b225fc73f0dd10d6e517835b154d063e52e818f14c912f62b9801325a21f3a25ac5330bb653fc03f44ad884e096a255c07f0a06080c44844a5894a01fa254c71d18ad09d63038aaa844f09d411344a583ee3ab2175c1d317720cec591853105d50f2e1e585148943061410b449b94ce450c54a446f818e11ba24cc71d18ae4bea239c9c50f2911be3908b0688bf1e5415886f90dee06aa22bcc1926d10c3e74c8a57061e2a221bec37d23b5112e13281aa84ab16a453341cb848606aa027c04f04a906fe02781ca806b00d402781be874300d41d04445806a013c5f54043809e00d40214439809e00d435b4253806a013c129442d809e00d42164269806a013c1344427809e265212bc04f04ad101e01a804f1b390b86027803505c1010602780350081101601a804f21010d6601a804f06b10ff601a804f0d110fee027803518b904a601a804f0251079e01a804f03cd0f3e01a8d36877300d40278f428753013c01a856286f3013c1bc439d809e49aa1cdc04f18b10e2e01a804f2bad026e027809a86c300d425f4355809e00d465c4353806a1dea10bc035009e085a1a7c035009e4e5a1a6c035009e5132194c04f006a1fc2193c035009e512a190c04f006a50e2130c04f006a098218ec03521290c460278ebe860f013c4474305806a013c4bd42e5809e3be216fc0351e9d0ab602780350a910a7e01a804f1e510a6e0278f88851300d474340e7806a013c073427f806a013c7c54277806a1fca138c0350fd109b601a87ec84cb00d43f2425b806a013c59e424b806a013c40e4243809e00d440c421d806a013c3fb4207806a013c4094075806a013c03a4201809e20520f5c04f102106f6027880e8357013c406418f8dae289208cca4102322f5a09ac45f0f2900661828019060104b699a8a9e82171afc526409393ca1e9a01dc34b06a604b47c640399d72431478140378f0227f201ac10b0076275c04989cf006a00dc4dd81ab134e268c2bb83310ee6247c49480fd1076063c0818135016626ac01c89af25aa272c3598151136d00e601d89d7037a277c4dd89a30aee0cc43b9891f16a600e401b83b10f65) (q (ReplayFast.packedGroup 6 0x57c0ba81830196007c00580d10ef20c2c8c08a2e833303ec0b18e9282bf057c0c187b11d26007c56680cb1bda1c7477d8695196e24dc43f8d0b0406257a0c8c4812391060e056804482b31b04525412f95da05d4569401f8bd61bac0ac86ef0df62bb457487790eee19f433d812f0306002c282932b003e4ad4032845b1b29060e2f5819082b31bac2f586ef0df605d45698acf02b21de433e867b0616060c0c8ce930f964cac3a183f88307032c005850501a24cec7d38a2e82eb17bc0afc0fb01a105662f58ad3025f02b474987cf0f960f243a184bc81f7002c02240eb9d4e3a5c55140db8a0a3b642b58a3080870e0468d8e3a8083431448f8bb50c8224845f48ca70aba305c6168cb5008239941d98042817b1a7c56e40bb837643fa046c6fb056a259a02dc5b90395014e396825a808b00c4622812f1dfa011406880bd155228c40468adb025e014c55d8a7f037205445654045808a02f45548a31011a2b6c097805315761ec43ea83cd08ce33b402d408d808a014c55d803115ba056c3ed907d206a40542c480d119da0ce45188aa91596299c53f840d20c60af4324405b9596299c1f88a7e808b00c456e8053008a152c02d8a671772164c5b5405b80622b745728053008a152c0ad82c9168624f44008931176a24dc43a8dbf06fe03ec56f80d1157616f47cc8a310646464c1f78977076a0c1453f86af20c618ec1d1844480a728c405d805314ce0cec05e815e80a703ec56f8efd0a062b2c0468a7f057a00c456e86d701a21f540298ae500b62b841a8865b20f502360188add15b6056c2c780d1175a1f6c57290ff0df62ee46348a6714fe1e2c1bf8e6f098a2e5406d863b088901160468abb008a02ee5d180bd155101160468abb008a2b943ed85030faa2b6c56580d1146200c456e86d714fe1a7477e8ade808b00c40ac8a67011a2aec56e897d0df628c4022893d100202ec56d815b0b1e0344634832314fe1e2c1fe87e7098902ee311808d15760564533803101f62b7c022893d100224ec4768939120a24dc43a8a3115ba1bec3c6897d06fe0c8c0c5856d0fbe39741f48aa900a60abc15991bd15c2031c53f80eb0cb623fc5a882bd1a760ebc0db823b01760a244368635098e01d20afc77117161df20acc03115ba023455d90df16d5041e5da8bc4811b28c40468a670676041c572815920fa2b6a0acc08d14ce041c57280a9067600c456e812f19da1df43ea80d10d662aa42c581cf15961b5c53f412f81f62b7a083c03115ba172c0468a67017a2aa45dc859315b6041c0c5858b159631940188add12fa014c414805b15c211cc53f865b126e24f418b81d906a620042f885ed0a72092a083c08d14ce02f45548bb90b162b2c2c98adb18ca00c456e80d11d26041637d8f2b193103ee01885a6817b00c46d5408d92fa02fc04685570abe15c45658adb02b6433c0688ae507fa31a453f408d80622b745b5808d15ca02fc167803115ba0c8c65688c3119a2eec5a9883d10f2200447490d3017a2b2c07d8a7f228a1f543ed8e0681f70c8c05f89871aba0f6c4bb40bd864625f486784671a7e2b6c0c18339031629fc3c585390c720df4144408d817e147c6df8937008b00c456e86fb214100f61de902a80631dc401980d102b6011455480bd009600c45c5841d1fc500c6018803301a202f40228aa90096056c3ea808d0eea00f420180dc807b25f4018803301a21f54572815b15b600f45338a31017a29342a58abb0ae2023419b8a7f0a3a0cb415a818b119a2eec40088e91da6412441885390c720e0414440dd96e619ec23a80dd19221c6206ec67b08ea11c43838fe0811b00cc068815b15b600f45338045155228c455d857100621f542a58ae51a7e2b2c06e80fb177608c42868dd1011a02cc201867b05d20e3483740fb81ba01145548d3f159600cc068815b15b600f45338a31157615c401887d50a9602f4526832d056a062c572897d112a23a47699049235a18e469e958506ce0dbc1c083a3051217ac0658539241a04bc53f40dd808a2aa469f8acb006603440ad8adb007a299c5188abb0ae200c43ea854b017a2934572805b15c208c46478895126e3b4c6df83671a3a143205ec03d14ce01145548bb903a608b4234867e808b00f4533844f009a08b415c403d806200cc068815b15b61f54572803d0ed6011411f8aba808b00c401980d10faa00f4046805b00fe141c74a824d0732337425f873d0c3100f6518803d14fe0af4018803301a21f54572837f02b62b6c4be818b05aa2aec06e8acb11ca15940cc83ad075e01143cc8385168238b42db82890dd606f4631827f04b62aa431b842b11d6232482d4045806603440ad8adb03160af418680310faa2b941bf8937127a20dc43a887f1002041441c82f9017a0fa402281b303be3c8452640dd806603440ad8adb00621f54572803d14fe0af416a80738a062aea01ec03301a2056c56d80310faa2b9401e8acb146201cc55d854b0eb23dfa039c03301a2056c2c28c69149a012c2698190807b00f455d80dd083a12ac03940dd806200cc068815b15b61f5457280730cf61bac5188b410646062c49e8801017a47c46e18a4c80e700f455d85350ee22b7c3538aa9171630748e084d6807b00c401980d10faa2b940ad8adb0b66124464f4033807a29342cd87b1006600f452680650321) (ReplayFast.packedGroup 6 0x1334394872d09961c8c56f8ae706262b849068609159504860c683e8823724840018a6682270c641d880f922362e9a07cc945129630b440087730c5a0f8a018c031001d031e15e8f18818b46747dc86991e71022e49488ed123e2ed430d4031811600c42828ade806303140ad80d100620dfc045858f0f0231a489495c507621c2a062c8270063022c2828030811b0ec4129408b805e123a03dca6f017e28e2017c08d0116031406384fd005e145c02281af018e03e2017c045018a056c063851701a21f04065802f138a0a2c6f6402f818a056c28b87c1019600bc04580c70f1a034403d8a830df6044c6f6407b8a2e1f04065802f018e022c3c6807b02271c74036c695032201b203dc2c5018a056c3c6851700f603440358ded128a1bec43f8a350e962b3a063c12b0116023477a80c702b22a9a063c0c502b6031c045808d27b6145c3c68ef5139201ec06880450f8213a40658903051636842df894512860b146df887f17d220847338c0929ee0de4334866701c20992063c08d0a2e011419b8cf91a150236046808b1902031c28b81a281f3022c64040c7811a031c3c680c502b6145c03d80d10456011401787c101963604481811310fa250c07c82f502332f545a240f99506289c37d80bf1085031e046851714d629747cf86fb04560514062815b01a237b45ea8cca811b01140628517011602343e080cb09d2056c06880c7036a407408c408d8a2e1f0406293830196022c274802f0f1a056c03d80d1018e02344a18efd0ff5023628b878d17d2044c95b408b8f1a145c062815b00f603442c9808d0efa0194634811b008a00bc3e0850b0196022c0358945128621fc0898a65144a338c52e408b8e3a0a2c34a808b043e19f2046c12b0f1a145c062815b0b26046c07c80cb00f603449c181211f3e29ac37d81e307561df46f6893706161c7443f808d008a290434a81af03be355c52e41218f1a145c062815b0b26046c07c93830196048428b811312862254062815b01a21e3403d8623028228d463486fb075608ac513902d23fa308409491f0828303140ad80d1057e0d3c191802920be25e2090c0cb036a034208dcbb9016103ee105820d05460a9474440c581f6031200dc1212af205f400d9330820f154c5c240ef8e8e47d41e58deb1c9d029e05383cb0e8e0412053c3371dfa2ff47bb80ef014d04165ee8e4e81f3145c11f40c58a2e0344082812b018a1e343ef87770b2a019407c8044820b145c08381050282011427487c101a216cc3c680c70236359c4818c048237145c08381050282011427480c70f82032c79680d10b66100c08d92dd126e24c46df8bb50a4a2d149058a26823705040688163003e17ac28b8107020a011427480c7005e1e3491087c101963cb403d92451e0e10942ea84211912111c24985ad0236004c13e8199168a16fa0ccc5f50be6090c2d98945128636fc5f4886319321e64158845f04ce2d6a0b1c517020e04140a0804509d21f040658f2d01a21e3403d8162832b100c20941638b66353436441078a2e0344083878d016208fc0cc4145847e032a082c78d0a2e01ec0688141008a1f04065850b003e488c2d98145020a289c73a8a35058a19bc4a1414594fa2b3c10d86fb2a4904162d98145020a2a0a0a2c21b174231e2083c78d0a2e01ec06881410b661f7c5ef8ced031e327c83090091262041c51741419302058c53480fb01a22e0c0a083fd150105060a281410a2e03ec062806482c703ec0a085170f1a23bc0584145808a05043c6800b045a1e3400580d10a2e1f040a08acd003e03e46bc891d150105064c08517028229a451980fb01a201143e0834f019505065558141248a181a0a0c0fb15d21e34477954a824305140ca400f8066003c0c18273008a1f6c2e3816300b233dc7418dd5169205040a381210ca628742d641219a16180430285a5024109ce3ed8f3f00b20112081c2f719ca040a12ac8c310e23b3a007c00f0065093e0b18044847f1f04022422d8fbe2f7a0d1c1af008900ce019812b8a160112019c12b168e01143e080fb16222b5c116803301f2068c05892aa83472d1c3e080fb16224c1c545822d0b26032c5638bb914e60da48c1412b968e01143e0802f01f62c4456b822d158e00cc57888c501f22a2c51e80df025503e63e081af016217a206cc1ab1b7e1d5c06c821704b60c7439783b31042068c202852101f203dc1f3420f841e0632116cab500664f72107c207109904ae54580fb1622032c22c9307182613944a2842910fe0bf2056c4531d8100ce0198ab50d2208fc056820f0b1e1df407d8b1102560ce4175824f25e621fc4a28ae511ba0054584420f841e00cc572828700662ad411f822d0d2102b6022864501f608fc56b8033156a2bc42b0923f162202b40658e71129223b42b38636847f140c0198ab50d2200cc7bc4231805e0112107d237006703ec1078b110a1600ca107c0fb168e083c032822d947a2b1c54580fb15ae093c9228a7315ca28543e083690195083e5a3820f067203ec032420f81f639da0ecc00b0e7a1a54349843f0876186414e888a837734fc8978d408373141402241b78e3a0a320ccc5fd0195007e00f8044825f085c1f4401f803e1e3400587de803f03ec068812f0d8e031c0c180cb003e37b20afc2770b8504be2f5812f0332057c64d8e9282bf))) (q (q (ReplayFast.packedGroup 6 0x21d418c8219043e2b943b9822d99ea01145718685063225f4336822512fe299a112c37f04a60af4960421f808a2b8c3518cf484331ec42f141678f62086403d816715bd08660228ae30bc64f9c67a8a8505ad08368ee85e283bb1f0c0ee90ff15ce1e9c07581fb808a2b8c35f86bd19ea29340628aa90e0a37d20eec71d008a2b8c3e18ae70bd61edc4a28c2d03ba2b2c35e8aa902da1afc8628cf503f62932105c2a71c8507ee0e18aba83bb11ac15281d9808a2b8c35e86a515522e6c56f41d78c1a1d246ec41c9a86e122a0dcc07b15be1ac456e81b58d7a012c5544087808a021a0d1c6a503461afc0d7cadf03f629320d1c04515c61a9434a8ade833f0114890419d808a42920c9c04515c61b0c35686b915522b7c0258adc817b02f456f4191a05a05f6121837882ef01145718173863e28c20b6c04501ba2b8a0b3c4e303fa1d04437830882372b6c0228f9115c502661b482bf0131040e55480f180962aea04cc04515c61a9435e8cf515be2aa4025809881db3e0c51840dd866228c206cc55d0b760c942598773094640ba067c1511551031e022911080f7011477240798ee6247c3c08c170cca072a004c04b089e2b24573850b151a28fc56c80df14ea02fc0688b0f0aee0af458c868504aa2d4c07e81dd05f2031c5de84c90a82059c125885d115e10d400483eb03de08643cd40778096002c067807900ee0f240a8807b1646074c5ff8d970836105405582ed20d209ec313839e80f7012c141807900ee05441e4816d0f8a0a9c06783a304221a142278d8101b2056c19f80db00f6077c34b91d108c6118432a40db95aa2ae45329401152501ee966822b1b02036c47d807b1102220c450892b0a82037c79340db9b022a2453d8a5d144e4a5c53b407ba59a185447d887d1102220c61c889f114224ac5d483f31e4e037c2648435115a22c44058049020601ec3b98ac480f702dc03d866904e1036600580450096002c06e4079819e0a0c00583a30096313c34a8693223e01e40ef81f7087e10ec0b683c90c2a02ac3e580db087610a40258b2303a62ffc89992450806183c22d82ed12fe0c2c3d1804708f2193c2a5851d11862eec5a9892111f6036206dc3c90d2610a4141800b01b61b2c85580dd952a299c1b48d8124b6089457140db8792002c1d180db02b64b3423c80dd14e62b5c51e8a8b177e285206ec22b1b024e0c571925b02361dca06dcabb01b600bc01940dba446152c21b8ae3196a299a067c73d09ee1a5434983c903ee2eaa040c5c104a1012e20e8b730cfe318c0e181770a0a075c4a886950e3a033c02584b50a6617448c684b90bca1cf406d404b883a19fc0e1817716e6075c34b804b0b220c3c2ab84290a0a2b8c76c87730102247a06dc6eb0b5e174402381431fe237741b18aa31aca2a82025c17d019e070c0bb804b01b616441a140db883a2dcc25a85330ba20372067c1c302ee033c0be8505008a0d0a067c5290386107433f817712a206cc63180cf0e1e185c0258fc1210e0c3c07683650326360417d80b3255a0b7406d8b891d39033e0bb81c30c2e10745b981c30cfe05dc0eb8695056e02cc1e9850500fe318c375830f01da03c487f80cf20de35dc30f8d812556210c17d40cf82ee01fc0678c6281e3318c0ec80cf8c4e033a076c5290a5a070c20e8b730cfe05dc0eb869507a60a0c6c98b1f02da05cc1198951192213fc078865106c608e495686bf14b603b4522417d851e080c03f4177883a393403f40ed836a290206cc569015305f406c8a43206603640548d3f067a05dc0dd40a9833227e406c819101da02a20c8c1c91502267454680d91486067c51340a983222a2c54681c9150203645218a27033a02a40cfca770f12240c91c8e6a833b036430b95ba83230364521878d005e29ec1d3903282ef003c0178a7b0b1e03645218c1d067a249435a8a8281db012c39a85bf01b306440cc8a81144e05dc545818b01da29f42b281c912d229ec0ce8a5d19da02a43ea8a7712062a343c48ecb0eae25144a3894912962324476880116c23f1c8838dd714fe085c02c83e527de0dac21380d91505067653d80ed14fa06645408a2712d229fc3e0835514ed05de0ce8a83199e00bc53d878d033205dc5d1419d805e29ec0ce81c314f106760178a7b02fa03b422784a481db27f43d8817d0a0629ec0178a8b01da2a0c0ce8a5d0d56333a0cec1991502289c2818a7b14fe1f0453b89031f650666007802f037229ea0c8c50514fd05f60dc892e82ef27e43ef4163861644cca19414992fa2aec2dd81bc824324ac400891f16a60ebc0a483e28083011457187931bb2058c55d85bd12fa16ec38081bd10921bbc570878f008a2b8c35f8a4d1f321bec56e86eb17fe299c0228ae30d7a1d84554804114fe0af445d90b1238630e41d78895024101060228ae312fa2cc462b8acb0e7a010457341638df635ec56e4159808a43bc57140b5957630e405a83ee828b01147ca40b5808a2b8c55d8577017e2eec28f85bd12fa16ec5f4832b187205141c281eb10aa148405a800908121afc0e040b5817e15dc5dd851f0b7a16ec5f4832b187205141c281eb114e21540d5815905b602d40ce826482b315dc05f832b18722eec28f81450b761484168889f02ee067c20886c3038105163b5879105b5050602286bd15c504a655d878d0a96) (ReplayFast.packedGroup 6 0x1a4a02ac0cf00aa0e8c0228ae300822b6c573805b0ee6247c5da8b5301fa020c53f8ed91fe214ec61287bf08521dac61e40839db23fc429d87bf08521c7467f405b861605dc53f8203140101560228ae300aa29fc0b98ae7019e015453f805b15ca01140208083152a2b8c3b9891f00822b6c5da8c131db1020e3f0842e80b70114571804115b625f40b687810ee6020c490891f152a2fa45da8e891c022774714871d06ce17cc3dc8e1b0f320ef437f870100b501560678deb04060354180830b008a2b8c0208ed91fe20152067c041008a3f445714083858a05b40228ae300822b6c4be895505e61dcc2f9891f176a2d4c851840680df01bc0208107010603ac067830902f23acc39b869a81d705b403783a30f9203ac495880101e901be0228ae301ba01bc075c04115b6011457186b104323c8c0788adc80df03ac54a892b100201bc3e983a301eb28c40208adb235a315c526406f808a2b8c04c8a670e8e0f2c03740eb80822b6c0228ae312fa2e1c1e2868f04b21d1c009815323be2b2c4da80cf22620c2418580d502e2315451883670fc6062c1c7919d14ce124c3b9891f125224ac07e883b1002132466a812e819f011457181fd021502d67278203049a394c1e04081848a0dca020c041008a2b8c35f86a50d7a29340678ade80830114571808115ca02d453380c715ba1afc52680410e222ffa020c0b514ce020457280eb092641a40228ae30d4a2b7c35f8a4d03d2031c56e8eed15ce01041058acb0aba0dcc7dc8ae1243e2edc46e40eb808a2b8c67a804515c6037405a8a6701022b947768ae700820114571820b159615744be90c51242247c4958bbb176a200485788dd02622b8438280eb042e0f841b38fb90b5e0dcc25984031e0903ae32090e501d61c746368c1b06e502d60408ae500820114571820b159615744be83250132431454a8921123e24ac5dd8bb501fa200409880f5018e2b7405a86a30bae1c3c3eb87af15ce0d9c8578c2907c2085c2fc81570a7d03d60228ae3092633d405ac04515c6026454a808115ca467405a8a7f04162b2c19290c5123e2ed40208ee90fae2b9c46e8ae11f721c142ec83730392091431e8485078102d60228ae3064a082c0208acb0aba43144908bbb12562004098891f16a62ed40408ae501322a5431190251aba442405a8493233a067c77487d715ce42bc46e83a915c2031452640b5841601145718acb064a43144908c391256200402082bd04ba247c5a98d5d204a15745dd8131176a0204572862312fa06f4424818d07ce085c85781a2810302040228ae3041625f40b68acb0aba1dcc05a8a7f06222a544908be9018e2b7428b81670d7e1a9435e8a4d15be2aa403b8fa9241a1f4c5708747277a004c5338b231b2e105407a40b58102082c0228ae3159615740b687731242145c35f86a50d7a293456f8aa9105228c405a8a66810301040b6804515c6082c565855d0ee624ac4008ed5123e2ed44908be90f1a2b9c87f86410c7606ba020c19f0082011404087dd15ca082c5718acb02da43144908be90746145c0b386bf0d4a293456f920d15c24ef47118a6706ce04945ff8d9706ba456c7194081841601145718acb008205b41d187d715ce3d9c0cf80810b5e0dcc3d287a109660d742018cc6810301043eb8ae71ece0114571808107220e4c67a80bb808a2b8c35e86031551020602087d715ce3d9c10583a30a2e0d743d7826f00f62b7c0cf8fb91b2e0202037d1dd021501060b6804115ca02ec037837307220e540ee406f80822b940228ae300de07b4573406f80822b94022806f15c502ee0208ae50f5a0104572820b008a2b8c56590c5124224041b981ed07462b9c7b3835d1c6a3ba41178ae10a9a1d945ae8adc80df3d9c8cd8cf48083082c0228ae3159643144908be90746145c0b3897d00de0d9c1c1838106fe0f6453380bb0d7e01042dd8149149a22fc0ac871d02521f441938ae682b3247c07e892712160114571820b15961574311876719ea1af40e984f326c226f426440bb8f1a082c0228ae3218a24845f483a302ce12cc05d87950f9e43fa05dc4030dd61bec718406f8f1a082c0228ae3159643144908be902ce388c57080bb09661e643cf840321fe1bac64d806e8177082c7118ae10f1a145c02087971a5a43fc0ac80ba8417082c10cc1411551026e32e809a841b3464174420b810e0114571820b1575064e0c98a4c8417012c67a41af82da01145718acb12fa1574653807883472b9c3eb81ec82cf01145718dd9008a2b8c0d78acb0346059c2f5820b033a08641068aba843336b403f420d9c1a0c4a105c04515c60c64197832514fe29348ee8a66835f11ac0228ae30d7e1a940d781d883f736940ef81d88347011457181fb02ce068a0f6c1ed19e907ee0bd860d07ae011457181670d7e1a945268c5715bd075e0e98cf482cf138c105804515c6059c0eb8ae683db3bb435181dd94ce026454a4167833a1c742f58167152a34047b3894b10020774572816d06de30046f641dd8e3a011457185eb02ce34044a2887f152a026453387b103ba067c0f6820d14fe0c646d281df27ce076416b416782ce29fc3c58219043e07ec572421f8bd61c740228ae30f7e252c4008945185a21d418c877300f608b456f421983ba059c53f85eb0e3a0114571878b0f7e2514616894b1002)) (q (ReplayFast.packedGroup 6 0xb3c4be83451a4e074c5188add03163a7c1f183e704be0c1c09b813b1945022e0228041000e2b94045800480430114020800715ca0014010808b95ce1f84049407392e60f8a010c0b3008a2b8c0208adb01062aec2b7802114fe2f8c4908bbb0a42100c0ce86b116462b72010c0b3008a2b8c0208adb01062aec2b7800514620cc40c58d2f125220ec08080d5033a0cd45e4802103ea10040554021979207e418183c516fa18543a191c8800f021c02280050f1a43fc0208e730fc60082002c087000e299c021891f01fa2ed400287b100822b6c0398e930f6e1c740418e0d011d01ce5188535000a01cc1d883b300b60114571804115b6001c5338043123e2ed42e9892911da20ec4908c39064a25f40c584c304b6092c417820b18be022c75280e88117317c17280e906f6464a039c04115b600140038a670086247c5da85d31256200461287b918422b2c518808300822b6c0228ae312fa2aec192837d031639741f3837b050a0a7c0cb8e4e80870114571804101da2b6a003c04515c6010456d8a310afa0cc40f8804115b628c40c5804515c60cc42be800512fa2ed42e980730766001c5728773124224a44958c2d17d223b440084c30086090c0458de51f8e06aa003cbb500e60e8c0038a95181e0b3c24d838f000a1e2c3d88041008a02ec19a80cf1a4e33c43f088a2819f020cabc40bb85d20c0cabc8171221901ce0208adb000a174c51880070f761ee405d807315c902ee0208adb0316011457183310afa00144be87730c560bcc494892b070223b440083e7050a022e190849f28fd01ce0208adb0316011457183310afa0b3c3c68773125224ac476880107ce0f8c21c825f111a0e2409d875d0c71001e0228ae301ba0114571804115b63e44003804515c6010456d80050ee6247c494892b01162ed447688011b4228c41d5804115b625f40c58fa307ce18e41b5836d050a0a22003c04515c6010456d80050756001c3dd8945185a3e4a003c04515c6010456d800706d60eac3d8897d1d2617d42f986250c521dcc48f892b176a20046d083e7050a096c1728072800f0eac07c911b1ce10016020800514ce031c56e800715ca02ec4908be901d62fdc65b854b0dd6033c0668d54819f01040038ae5000a299c0638add019e02ec4908be901d62fdc2a592d5032503ae0038ae7019e0114571804115b62a541e28a310106152c49185eb23a9033e041800715ca05b40228ae3000a299c0638add00822b6c55d854b1e4624845f4879906ce033c0598d86819f0114571816d00822b6c2b78ca281770114571804115b63e440754007800a299c0638add000e2a5402a8395072e02ea02aca31008a2b8c0208adb0662051452681d305da4d840598a7f03522b2c02a891f16a607ea02ac04515c6010456d8f2300e5001e573804515c6001c0378dd8800f28c40228ae30082031c56e800514ce0e3c3468abb15b629fc5f1892b10022c6c1a2878d12fa062c02a800704be0f9c1d1835f2af20834693405580822b6c0c5804515c62aec53f8be31256200458d83e31da60e8c526835f03a64412003c0070b6a16c4183400797c6062c49488ed12422eec2b7863909de0c1c09b845c800b011457186b115ce01ec56f805515ca01145718add000e001407a80cf1b2e05045548b35021503d656e804515c606d456e8bf3024e1c14570804515c60c9407a892b100224a4476891f16a6249c485892118722eec0378a7f057a2aec08d8121025e047c081412f808a2b8c15e832505b602e40208adb0ade015c27785b10c6218e42f5812f22120e8c1ee87d30e3a1d9a097c04515c6010456d856f064a25f40ef876305020ee42f681d91595046e0228ae300822b6c55d856f064a2b7407a892911da247c5a98927121601bc53f837b020613bc2d8863907b60f7c8848bd50ecd040e0228ae3064a040c56e400580f62b7c56e8ae700aa2b94002812f0926050c1bd811a82870114571832501ea248461c806f26be29fa097c04515c6026454a809d00ce46743d587af025206d42f041298f5e050c1b1400595ce0114571804115b60154572807b15be01bc56e809d15c20c9407a892118722eec53f82bd12fa065c0678abb113e15bc333811f000a16c45bd411f808a2b8c192837b0ce500161928f0b000a112a003c04515c60c9403d8adf15ba2b9c02a8ae501ea248461c806f14fe0af44be86eb000e027457086f30de2046c0cb8083113e2aec3338f0b0895046e0228ae3013a2b84192810381ea247c07e8b53124230e40378a7f057a01145718041064a25f4727807f159626d42188abb182a409478581e680cf0104081825100ce018c1c8826b0f561ebc340852b0bc1040e7278850813b1cf408f86931c7a4082003c6eb01322a540038ae10e7a047c372824d222a0272003cadd0dd601bc53f82bd008a2b8c0208adb064a25f437986f101ea248461c820b000b001c00283250ade3c2c7528d03071503d60208adb008a2b8c79186bd0205015608d80f500aa2b82092c2c304d9046e0228ae300822b6c076892117d24ef207ac78d008a2b8c0208adb1576152c2b78cb481e3439c01d405580aa01fa075c04515c605b43b940cf808a06d45714083808a06e4571405b8082046a02ac08700aa1cf402d808316e2472434a408380aa1cf400e84d90446186202dc0550e7a) (ReplayFast.packedGroup 6 0x26a2018c00f0481005600791bb0b062a22005c0150246002c92b4015800a002c22c80150a2203cc01b80310d6200ca01bc05d0b5644ea019c00f000e1e04586403195f61e0479a40158016116426a800b0062116400a838d012a342a00acc6f0062002c22c8d0b012a33bc03180150e3500c600584590062120424386e10db60d941b1925907460d9c89b80130a0a0f0c00792f900161dac2858d0b006e2c345398ac715ae53045458033218900de00792f90ed61e0401b800715922b6453a82950aba00ce48f8bcd16a62d8a018c00b08b200c42d68d0b049a1b9c0238d888063002c22c814f1a1500be007922a803707f4750400f8ee201cc01980a90306032c1d2802f006204ac3d8801b001e060c74985052ac900c6019801b030600bc095800f00ce143a017c033015200c4032830d0306032c1b483a5005e0844095801b1b02003c0338175182602b44a188731a6a221c1a581a1008a304c4a58801061a0da41408945119202b407080e3074a488c02c40678306032c3b8878900e501963b880730066006c095818f006101661cd83588067016428b803280b30164032806715823bf41a48bcf1491019e281805880cb00bc19c80590d0a2f94118405980b200ce118800500163bf40194059803600bc8de80592202010402c802f237a0344353818301961e240188a2b154e4dd46794059805e1c5400d8a6d005e46f402682210e1a060c065878900622b4451b936b19e500ce0c180cb001e006c6ee402f801e0104043801b8036093a00fc1890941006e041877100e6006c19b81550009006e032801b149628bc0188183019602a418a83ab0f6246b444b889310fe2ed408c846480370194018801f0306032c6398979001e0cec6768bb90faa155c068802f157200cc0e78a2f0152301c1e8818b062e019c2f58e910be617d402c93ef09ee2b3c042806b0a723e8c036825b06ce13bc2d8840f0dfa46ac31c8c41003623ac05b82ef11ea0b7c47c406b815203440c180cb112e224c43f8bb508ca01ac3a681df0e3a10ec037406d862e062c29c84ad1f45019e18b818b174e25144a4894b10fe23b440090c70c6e3f1c29c8fa309da12b2019c02f1772003c2ca402fa1be129200fc0650062003c0c180cb006600bc0368067154e2ae400f836f145e15ec1ad88e911e22fa440081e31da62b3c1758a4a80cf003c047808b00ce33b2047c00f066e300c5f280a70fbd022e4e48041006600bc018800f0306032c06887df0eee35ac2588fa7145901b600781bb006600bc032800f1572019c5d14065800a0114005806501a200c40ba818301960554199894911da250c4438945119221fc6df8535008a003c911800b01a200c40ba8183019602a4ab3802f181214fc63c90e3220e00cc23680e1013601640118a3480cb0344007803102ea14d40c180cb06160cec19b92230152240c19982c5015a25144a4894b10e6382c06f80e31b7e21fc46488ed100214ec511813108da438c0f0908f07e60dac0f340318082019404583370152003c0c180cb006201b4566895f10fe251444088a101be3904068878904362d1492e8e930a0a335c9118cd08117003c0458183019601046ee406d801e022c527818301961dc40478a6900da022c047800f14d2293c0c180cb012603447f2889710ea140c21e409380ca022c047833d020e03bc08287d2811f1dc40398065066e003c0458031149e0cb4054818301960b143c4808f1c822f9c13a408f95d6462c0ed4065801e0194045885880cb1df4020800f0116293c0328fb48117020c0458183001e1dc404f8004811701040078acd01a2060c0658efd12be21fc4a28da1036e0012043c18308a1020e285800480f741ac002406d95d601cc7f2872726f500c6519800f801e00bc3c6815b01a2060c0658771008a01ec0188a63046249145dc8abf0b12164c37d8ded0e3a11bc0368aba806301ec007802f008a25d40188a2d001e060c065815b01a2028444a887d06de0eac19183e107c60aac041819918d205bc649408386463b0407b83fc80f7003c01780450306032c524807b14c6056c06880a1126501ee007802f008a29240ad878d01622f3a032c59100c901de0d6848280e70104003406f8d2a1132033c7df0083002c020405b81e60012022c5050009010e4ee90308043032c54f400781a22c3a002c05b000a01042a6804515c6008453380c715ba001c5728043124230e4192876b00ce0d9c79d82d880cf0014020854d0042299c04c8a95018e2b740338245000e2b94382804312422eec7dc85af0bb62dec55d4067800e2b9400280410a9a1c141ea40559c321b9c3728df909ba0f02020c19f000e2b94020870500f6027456f4041810e0114571802114ce026454a800715ca01bc0a28a4d00821c3c5f9919d0d7a2aa403b80550e8e1d246be810f06bd015634a911f06ba07dc7194041808a2b8c0108a6701322a540038ae5028a2934021892118720c94002876b0cf619f40d981c703a20b640338367025221ac3d74021808a2b8c085808b00420114571804100de4b5405e404194fe0104010804515c6001c57283a5152a075c6934041808a2b8c0418abb00822b6c53f8be31256200418c805506ce01ca02aca7f011e2a5402a819e811f011457180831576010456d8be3125620044908bbb063200842b7800715ca)))) (q (q (q (ReplayFast.packedGroup 6 0x47c35887bd15323684092c945185a3292040c1850102045e0238151017502060408045017f061402381170116001c033846f00b203a403680650d6a00a44a280a7024900a66df887500c602fc19190630cea00a2092c099000e1e1c049844f11ba18ec3c190e5074602c41218def0d760494402830b01aa018c2048049017e1e6a092c7870d0a113c46e863b0f060e8c12586bb115e049406a843507e9045e93092250d622bdc55f87bd14d61e1c2ae88f30ee6247c4948bb509a220ec87281d911ba18ec12583a3101202ec2278211146a1aec02480bf1f8902d61c781ed1a4d02060d780bb1bd20e3c02281ed1a4e07140a74055871e31b4040805481130e3c05a82131c9e0934044401382ce07ec10b817102de306c0cd80130726045c83840b5871e02d210bc7410e7e085c0b8801283f7059c10b8c1b03f5085e3a0873f0026047408281530db6467a109cf0f1c9e05341268e50841b1e242c0420b8bf21904738858081c717e4071823483372d240cd41fb83f6054c8ce806903ff053c08b8d8883f72dc40a741a98e0a04ec0d48153233907e662b8a85054e068a0fbc74b00c5061602281f700de02f43608185013107de8cc8045030a02f20facbf30f46045c1af41f1829e059c3518bf30f46045c1af940d02de198c0824187830e06ba0f6d4692af2412a0eccaf715fa07645414125858204920c3c11717e5037e5378a39150e2c2c06f93cf290906060c0818683cf28fc5468aa319c62b620f0c663097d077654b86571b41076e3218a9283b30ec446e41d7866228d434f8a3683a30cc4080403f811e00fa0e7c099065a018a00cc2030031061e0c382168393021c01080eb1b9501f60668bff1646107c20c806900fa07dc11341c782a61b9a0aac1550dc506fe25784208377071c0dcc1f7290505660ac81a9a276053a029c72f00a5040e39f810283371b8c0a98068831f2ed42688de304b5013e07180e1009d06168a0814e8207056437141018d6228d206ec6a90d4a026206bc6eb031e06140c180850116035c020800700ba059c3d780dd004246746fa810080b70d9408e805b002646bc0ff82bb0551037602e871f0cc236844a18eab0d4e019403790690836037206bc6eb031e035c0c28183010a020c081819b00de06dc597928f0cf5066e0cd867b0cfa106c0d4814f1b16073405041a9a33a04ee0b387ae8207035c081813b07a6080c0a7413b820606140c18085031e04ec27c816700421bac3d7919d0836055c691413b811601743308041000e11bc0c7810309f2060c04281850dd604ec6d089431d560194a1f841b02ae12ea09dc18303520212081c6eb030a020c081813b029d06860d08212836f1b0404c41b580062f5a0d9d05500c506a60b3818e833b05c40b7801281af061404380d700ca0af411580410162022c0038787008a019c0c780930dd619b40d9808502ce067423788dd0de61bc45cf894510ea3c4c78581a88367019415e878701261be437b80ad04c202341fe88751e261d8c060838a8327219413e823a81af1bac0c780d7032606be0b38c6c81af03ac0108615008a019c043808b01260e9406b806504560da40c2866d0de61bc4020800708de23745cf894510ea3c4c78681a98ec60e2a06bc185010e00841d280eb0c2a063c311808b0dd6060c04286f30de23bb400388dd128a252c43f8f1310022ffc0438021074a03ac049809913920ad40f08e6712de04cc1f384270356212413280d7294d063e039818f00b21ec43758183010a19ec0478802834707f468841a186ce0da4ad48064833f087402788b92b69065e0cb919a833b0d9c1bf87af0109066602584aa832f1eac0b9919c8327060c04240338062140c019418f8cda06120c5c2e705d255e403bc36320e201da0c4c0951f66018a0c2c08b0dda01620c1c6ef011505ee30a9310822b157c3e34005822a00120bcc5cf0009045e08b8004823b047400241778b4a00120bac47f000905ce2e6800482e31814002416f8c0200120b6c5c90009059e2e3800482b717140024159890e00120abc47d00090556244800482a71204002414f9a1600120a4c78d00162d0a0a2c78d001638b20a1c78d00161e620a0c78d0016327a09dc01d09c100a601482e081b7519406d413782f60f1a097c02906c104b61868c3e8257009c0df41299d7201b2048c091010d048e384954482432454043411f9c96019a08dcb3701290466a608084821f2c74033410d96420192085c3f70c1d041e62d8092820b16b4002410380ba0406353806e81f30174354809881ef1e243dd40f5a49a0212007c00f1ef5036e00780da81e7003c6c340ef801e115a076c00f021903ae007812c809f003c02740e9801e3f5a06ec00f098103460078494819f003c2bf40cb801e15d2063c00f12fd02f600786128177003c79740b7801e5122058c00f27ad02b600793fe8157003c58b40a9801e4a32053c00f2599028600792ac813f003c4e6409d801e0d0204dc00f0fb902660078a56812b003c5774093801e2642047c00f0fc1022e0078b06810f003c5444085801e2c32037c00f156501b60078ad480d7003c2cc4067801e2b12032c00f14e1018e0078a3a80bb003c5804059801e2be2023c00f162900de2d987991ab624dc498818b030a36fc4648bb5182e147c29f8f7d174e0a441ce4033801e) (ReplayFast.packedGroup 6 0x2fc004803e80470c2c11591331391003600680dc802f2b041028a6c8027043c2bb83ec8013020c0098185008a002400b804900aa037c027800700ce008402e820d07561c9c3dc894510ea008c01d404f830a004c004804f002d0156022804f000e019c23780211b42251443a805b001a073a027c8f32866003696a81d32b52052c71f8bf30019012600b8013030a012438280c500aa1c4a024c0170616004c027804903360192027c017002623cc1858049871e0b9c0c38076802f00240098185008a012400380170042083402f80df00ba1c9c6d0894510ea1c1401081670276013c1b39069024a019202fc00700420eac022806d0126035c045846f11ba25144a1894b1202200402f805d0cc20bfc3548eab1042026403283472b520f841f180a700c641a47af84930301017e00380210756022c46e894510ea011403380a300b7008401dc065014206840314017802606a402480070012004c0c2803b0bc6022c022803b00ba1e1c06b806d00ce19b402d8945128636fc4808e6d0d52026400b8065014e113c7af88b520c6018a024c04900be01145648ad90012004c0698aaf2001034e55190c5124230e47b28a7506d23ada02fc0490012004c02f8184818b1c146fa80c480bf00ec072404980be083400980490e0a00240c2804502ce04ec027836720d2034c06f82151242247c61c8887176a0dc40858114824b3cec4654115842a247c5da8da12089042e39387b51eb20ab454d40df82ce1c14027813b0cf63ce47a8932b028e053c0bb8cfb08b6042c32740d38e0a011496780af9b16053a02fc013035201260098009009201140c2805f0d4a2b4405180da80bf004c0048049041a01140c2805f218a247c5da80af282a1a949b540af814602bc9b78a9d09323682057c8dd074602bc35f8dd2815f315c59781a30d760a8421d8249015d028e0a781cd013f353c745405f91c2015ca154049830a004c00480490076178c10a891f176a016c3c3923c80b700ec0b386a3282a0e8c0fa813b0722467427d841b097605d40ab814f1de6016a024c045021e00ee0f8812480130054004800700da02c4043803b0042012404580130e0a0114033818502ce04ec1b3804f20d2019450a8062809f13ec20d8152809323744a2887f19c6018a01dc0130352021c058804500ce001c04980130c46022c01d804900c900ee46e894b10021e1c4a18431128a21fc43a82bd204a33346868d5d182a208478580e104ca09dc330884710be013c0c68dbb03dd00260098045001200ec02f8ac915b22a34862892118722a8c0118f390fde29d202fc04500ae00ec106801300121fec38e87050dca053c0d68f388077004c0d4800980260614311804500121854481803b13322c2c5648ad9151a2a8c86282c51242247c49586a5182a10c45a98801198a369467180e104da09c4425885b009e40e201dc615008a015c01d87fa80af028c4a2403b8c2a0114481805f0d4a1c84396872f013e26345698a87153a3b8486280e3058a180c490891f1256014c40f8127110e2d4c400884110ce0f3c6628da50076015c0d2823c80bf2b0c54888dd0efe2512004c05f01ca017c00981850092002202fc04501a64bec08786a515fe2b449df805f1b6d034e00980450092034c3c38ac315a6431448f8b5301bd034e0c28013024a012434286a30c46011404f80d3022a2a1c53e90c5123e2ed446e83a303e9049620b813a822b0ec43dc8945185a34bc8628a2e81a725d45618ab914c629ec15e83b1173e1ee435f89451286252c43f8c1510023574a4280e10862057c136884b009d027e47087210e5a1cbc7ab8ad3150e4f3c11482bd218a038c490891f1256092c61c8b53100221747858d5d1a1a0ea40fd404982ce0e3c7708187035e303ca0290710e1e308c0a6801d091a0412009c185022e034c009830b002a02ec00d8046802704940098021009201b40228059041a188c04f80bb1b42251402c8047119201b403381fd0d2e029c214854101aa312c0148064813f00846d0894b1002251443f83ab012603ac0438b9f1042399c3a581a50cb2197407082df1092013c35a815e809f0abc29c8133294d0126092806d0026083438e87270e5a1cbc02e8049128a027c0368059009e044662b80ba809f21fc07580871042399c32f804e80931c9c02e871d0092027e00a8c57039d0126397872d0416090c423824b1012008402983ab0e4e1c74022806700b2024c1068185089e188c10980870222224c04f875b07ce04cc1e78049031a103c08a82df2b0d084e02e898f029d044604380eb00422d4c088881f1cce013e32e804e824b004c109820d008a1ac455f9305024a1ee2109c013030a011438e86b1157e2b3ca9a8af50426251461690c501760c6462b812084272bd42ae872f0e5a2a64982871d041a113c311820b0486087442388b101761d6c62b8a8306320b1486290b91242247c4958fe917762d4c07e88010a8204c43a594a707cd07ee0d281ee83370c8c031415382a612ea040c045023d004e0408013008d02060418081008a066c06981fb08de03a40328f1b004107ee08f88f30d621ef454c8acf00be36820cdc0d3008e020430a8185089e0114342819b0126022c237805901d201b401083ab1b42366c35a89450132232441080eb05960b346258263014e231a0cdc081008a)) (q (ReplayFast.packedGroup 6 0x4bc352898915820dfc0c08147002e07ac51b82c110aa07041f7400981da002404a808500ca00b403c8066805b01940cd805d0a061c9c04a8085015a019403680ef1976250c4a4894b17d223b4400803300c600b408b400981da081400481a501da08144da800911e61dcc48f8bb5029208140768009166e051447989b50ee6247c5da85ef031a010c03f42058a06002447980310ee624845dd86a51a29069647989b50ee6247c5da814911e626d43b9891f176a051408d8179197616cc7c7414994d23d6465d8a64828b23cc4da877312422fa4097891f176a2b344bc8145033e06940a441fb809607c20fac6bf015105260a4825b290206f20f8c6bd01a9040e5da8102804f3a240a74025804a009c5d74157825e06040ab81bc81ef17e41dd80f683df010406f40e18d4a03820b4c00702d229d20c7c18f14c5050e650814283bb25d401a8a7a83b743145db810682d3037c5518ac915b2000c0b441cfa76e053a03dc0850006250c44a8375057e024c030834f0756368403d83e3022a1cec10740cb81961dca0e4c003179500de01b8066831f039c0018a9081eb140c014400b8016063a01ec00b0079002600480f48087002c02141138016044a0d7c00b086106b60058782826b002c09a41a98016428a0d3c00b06ad069600585d28343002c320419f801618ea0cbc00b09a1063600583708317002c13441898016095a0c3c009122d061600587fa8303002c343417b801608a20bcc00b196905de0058b9e82eb002491041738012359a0b3c0090c4d059600492a88233002408c4163801653420afc00b1a89055e005882282ab0024951415380124c1a0a5c00b24ed052600590a8828f002c653413b801645f2099c00b182d04c600583be825f002c1c24125801638ea090c00b18e1045e0058b40822b002c6104111801639aa085c00b1bc5041e00587b68207002c3dc409b8012026a080c009161103fe0048a8a810b002404240f1801229ca073c009158d03860048b0281bf002458840d580122ad2069c00915ad03460058b5c818b002457d40c380161e5205fc00b0da102d600587968153002452c40a580122a82051c045005100ae081802a811f2ed400583b1174e1ee461081650a6e039a044c3b104490206068877280f341840314037a44600da014c07900ce019402c8081126e020c014806c810300240a4808480f7002c28d4079823e1ac453588f31e6a01e4004800b017a2bec4c28921123e30b45f48bb504c20e143438327022e1e0c567402f801200ba03ccf17146900de004800b000e025404280ef006e01b2030c00b070e16f406089e880bf002c3b9891f01fa2ed41ab807880b7016c01a8a7c80b7002c33284d1069901560818155089233fc0a7400b8012002a01fc1cd029d007e025919880371e2477b8d571d820b141db80f080130104004400d813a062a004c01b00b601140338009001a023c00f806501da00841d5818880370024047800d11c6006c023401f81fe05e40b9919d1c6d006e0068009011e238c00f8045007e2514616811f1e46015405d830b003500fe00f800d001203b4040803f1b42017c3588a99011223cc791891f16a602f405d8b3117362a0c483829680bf0024076803f01020034047805f0d622b3c91487bf00f60e8c479823501aa0c240fe80ba80bf002407686b1150648a48ac403f8e3a044400480ed0e3a007c040800d011e015448f803f16a61ac4541807b14d634340ef92030179016e0068009011e01ea02acbe3024100fe00480ed0e5e1cb400f80810ade00340478921123e24a44958bbb187223b440086b115062b3c1d88319178a1b4c871813100f61dac860825d14d500ee0838978803f0034004808f11c600245a5400d8012023c07680450076019c237801f00ba015402d894510ea1aa404c803f0d4e01bc006806500c6068402f403f8076007c02e80d7001203b4237808f0116015402d87871286240417f89450cc202540438061014600fc0e440a38f0e17cc2fa803f004203ac11b8f13033d016e6d0805e80ab011c00fc03b00b6007c051803b0162002404a80a51296200402a8099056a405c031405580b63e1400fc0a5129620044a488ed128a232443a8dbf1286016c3368685001203b401d808b0f0e11bc06b804500ce0254049808f244601b40778ce921c6441c29d801f00de02a404380b5004201541d5858d00c502d6336919b114616bc1d08064815324043c380930dae038421882630d9e1db4333827104da04bc13288fd03d6148441286c505a6030a00fc94911da251c48584f118e21d9c00f8636814b016c00480ed007611bc04580952296013c03680a383f201de04c86c1069201ba02fc03f0041016e342800901da00ec045878708de035c02280e900b21acc037805b128a250c46489010d9e1b4435a809902a21e1c03380950126488c03680ef19d214ec44f80a5034e098a02dc03b00120254076808b229601b4237804f00b21acc0378b310175013e0588db68077020c01d404991c250aa01dc04f007600244da8049128a30b43b9816311e5013e022811f009e002401d80ed25da1c846d080a8809f25146168d2f0201012607681dd02f6452c0ed403b81060024047803b007f466c0cb817917e500ee004808f007605e40b9919d0f56011405f806904f2011405a403b808a) (ReplayFast.packedGroup 6 0xc041801d030a044438e85eb00861b8c082906f027e34a40a74043aa4e01ac326401d8006007426d814e803b000c0418055029e347c59c801d21ba05c40b581be807f001409a8579194100e60018aaf17fe2c8c0b384b7009a01a403e827b01e500ae35e8ab08013000c00b80050dd60022013c0c7000500265ff9198800b010401980170096020c01f8039123e2ed4004892117d205545dd8027270201242de802b1ce217ac2d78043000a05d40824043810600cc00b804b007e00e448f8bb512422eec013800917d24e040aa80490b7a010a002c0030dd605cc33e841b082a07540e6800500d100fe0018009002e00cc5578bff12061bac0638773024a248448f8dc117d22ed446e8154801300cc00b804b0106002401c8921123e2eec5f48bb5004e00fc375906f024e010e65b802a807f000c01f8016805700cc00b804b1546010c0154009800600cc00b80251206020c0258bff0dd641bc06381270ee60494490891f030e2eec5f48bb516a6009c09a81e70c4604540159179001203dc0be9566804b000c0a78203039a1a547238586802f01040228083004a005c0228083004a24845f48cb729e100960848772802f3584041804500b6248448f8be916a6058c0128623002e079a015ca91152604ec0154025823e16cc02840178d62009400b405b806600d405d403f807e19f2021c6d9152100ee65b8aa2806b07a400140338082038407286a513122a6c9b5929f01062b440228ac1042a1574490891f02be04cc02f8be9176a01c40c840299236000a013c03b12e900965418a35121a2d549bc401794fa00261db82c5176a2d4c10d81a9022a04c41944003804a01940cd802500e60094042806500121ec400180a3005200cc04c80a1056a009c4a1894b17d2200408b903703060e8c00b4027804a021405680030f6200a400480a30066066401b806701321b0415a80a100da019404981a1035a067c12d8157127a200481b83e9074605fc0128065012602140cf81a1035a096c0ab8939121624dc6df821d1182188c3d8809b001200d408385eb002e060c3b384e709e619542ab849c802f009c00b8d1e806b009438e802708dd00a6051866d004a000c03687b100ca024c04280090d0a021c05883fd04c221d443f8225204a22544498be9176a045c0a0812f035a067c01440338012009403680650126021462b871d0066008401a8067014e016c46888c917d225140ab8042806b06640044033804a01940da808480071ec401280650126021400486850006021c058808d04c2077c43a80f50cda1a54044871d0206224a001c025001200cc00180768067002405d8b31017900a637f81390395000e00487b101360094032808518ae2cbc54281f900662cc40318d1f0746008400188951f4a02542a38136804b23cc012804114ea03c44b2800924361af4530804b14c600a453290c50aba248448f813b17d22ed40a3802b833e017a014c0250012010490d86bd14c2012c53186bf148229d40788b31189e079438e8a251cbe2edc6974025804a07bc01286bf015200ac07388f3006a034c862891f01fa2d4c5da8119005203fc030817a8053002402d802880c340940048685035a067c68690cb0495016e62b81fd165e376c2148d6e806b009400486bf0d7a02a40a880d48057009405181fb001100a600480a502ca12a46d0402591e600ac01a8029004a1afc020837f15922b64546855d218a03640bd82bd024a24840308c39025622ea012c029006a00ac4798025112a24844a1877301220ec472f875b206d00960148035005623cc5f48c390282045c09786ff0eaa01e4014803517d223cc0158c39004a04bc3b9891f185a016c0ee4079804a0dfc04883b1025a044c2538519053500a60148079006a0024051844100f61afc61d8a491a5e288a03dc00908821a5c4908be9022e1bac1044029806a00ac47980a30cda0024342807b0d7a2a9453c8971057a0ec4014407b801200ac4798c4f08821c7434b81df0d7e01ec0a88a4280f70af41d88176806b010401a80a30012012c09e40358a0623cc0518009009600ac35e8a7912e200d4616808080f3010409e403398ae2cbc6ed8a8480570104019900111e601140418033007230b448f86bf0056292c4b0855d01b2065c09d834c806700cc02280830082002462b81fd165e376c18480a71a4205e41b285af0b82068c75986e1020900ae04180450d7e00cc1bf88f30012292462b8b2f1bb6029c09286eb0dde00aa019c04501060104479800902d21afc7a28c570e3a00cc47980a701b61dcc09d81c901b2076c616896d0bee0d32019c18f128650aa015cac30056005e08e81ce8013010400b80650336005c003805d0e4e021434e80ad00ca024c00486230066019c041806d0d4e1aa403c8937127224c46df887512162ed40cf90e5035a010c12188bd00f616ec0d9407b89e601ec38082b30ecd01ee42981bd1e1603042214079802e001c004862300ba0194033807b00421c9c04280ad012602d4097818102ae1bac0c187610ebe010c0ac93a91292252c23b8801206e0c9c21985f7099d010e0cf90e5035a096a019c017005b017405586a701ba070c0374029806a0ff42fd887510fe30b405c8089199a1dcc0478892802f0384086815d008a005c3528d0f021d005e1088045005219b44908be91872))) (q (q (ReplayFast.packedGroup 5 0x6600f8047015e1bac02080050002011c00b805d000e1c9c6f68019004100a6000802c803f000407c4017800202ac02e806101b900560008005001219840338345000e021c058804f180a1cc44a185bb0b7a0b1c5f48901016a02fc1b38381045e06ac0c98df8801f00040038095006e0d9c000800500ce16cc6a48c0512720e8c482835d045e02fa006c005001216ec2de81bc80170004002800701ae003c6f640098002024a002c08500030014000802f0d7e1af405480d5015e005c02180290055000602080152866002401880270ee624a441d8001123e03f45da892117d230b401d801f000a020c01e8129032e00340d3803f0016000c0c583670df202d201fc031002a00240069199029e007404f403d802a400201dc01f002a3c0a00fc031002a007c0044031817600560208015002e010c0149155002a00a40028017015e010c015c4b700ae012420a802b02ce07b2015c005002e00240578043096e015c03581bb00d100a60028017001202bc02184b700ae012c0268072802b002400a8045019e074401a8773123e2ed435881d8802b00240028013802a053a004c04101c20114009804702ba005c087923b000a002401580310b5e056c0b6804900ae07b403b80b30052487c2018bf88063001400b80310092015c03b957920e20d7c0ce814d020a233c33f40318836010a015c047000a018400c4009808e057400b8045021e046c07680310b6600243b981431f3a24841b386eb177600ec0ca802880131a94004400b976a2b0c54393cf007a0624005400d800a00340158033013a01440a740338376053a015c14f0406016a006c005001a0194019803f00e100660a7805b049a03ec0f98019009237e200cc707038d005600a81b8801b0014281807f049a080c00c81e1290600ac1e04003801a000a03bd5a9000501ce03e800280e303cc001406ba266000a034c0c9000501962d0800280c32abc001405f9e0e000a02dc5a30005015e962800280ab312c0014053a3ba000a028ccf90005012689b800280872c8c001403f819a000a01dc2ed000500ce1c6800280570b8c001401d839a000a00bc1d3000500560e28002800b0014a198003000a00545578005002a00d40eb4009866228da002c041000a07c400280330012012c06f80a5002e03fc0a9801d0106015a00ec0030096039c81688dd1b420454080871d0246020c71e80d300d243140718c13024e248448f892b00a601d44438b531002210442f8d5719c60ea400d4017800600240028aaf03e9002600286b1018900160208033000a005c02280cb123e2ed44908be90136002401f80c3016a00ec2d783670056) (ReplayFast.packedGroup 4 0x1b1410880028017004c00580010012012c0378039036d00260008013000a002400c8017001e021c003846f00b2004401080b1009e30146cd8943092e2fa44808703029603441b38383045e08046fc886d04fa06bc11d401180260014000801901d2003c043800708de388477f400f8026002c007801b029e007410181b1048e3442007c0bb0026005c00280190016000400d8083000e11bc0748045001e016402a8053003e0e8c0b78c051b3616bc23b80110209006e0098017000a0004010800708de37b200cc0130002022a00bc013000a00040c140138026005c00c870720de01240ff4019802e19f400e814e80270104000801b010e001c01080130132020c036802300de0114033855b0242006443f809700c5008e000800b002e004c04c804b00ce018c013831b1b324de42fb887f0031006e0058025002f02ec009c0410016004c0198001000a004c010836f00c2021c0038017042202d46f691fd1b5e24dc498872f0e5a058443f8bb5110a081c03a884510be008c00d401f8016000405b80528027002c000800700260014000800b006a020c036808700b2008407581e3126e21fc0fb4019800a002449b89450216064200bc00500021bac37d80af00b10056342800b80320104002800100ba022c38f81830052005c00580150041)) (q (ReplayFast.packedGroup 1 0x24005800100be053a000c019000a00540008013002e001c237800f0162013c4a18be91c460e04602800b00ce003447e83671bda0084004866d089e) (ReplayFast.packedGroup 0 0x82)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  intro h32 h45 h52 h56 h58 h59 h64 h76 h105 h113 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z937,Z3996,Z937,Z937⟩,(R u105 (R u65 Z1684 65) 105),Z2410⟩,⟨⟨(R u71 Z310 71),Z3578,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1116 7),Z4069,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1886,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z550,Z3803,Z550,Z550⟩,⟨(R (R Z1370 u89 89) u123 123),Z4155,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z2062 u120 120),(R u56 Z2768 56)⟩,⟨⟨(R u32 Z745 32),Z3923,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1496 32),Z2250,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨Z985,Z4014,Z985,Z985⟩,Z1741,Z2434⟩,⟨⟨(R u1 Z373 1),Z3623,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1152 71),Z4088,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1923 6),(R u52 Z2650 52)⟩,⟨⟨(R Z627 u69 69),Z3859,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1386 32),(R (R Z2141 u41 41) u58 58),(R u56 Z2808 56)⟩,⟨⟨(R u1 Z804 1),Z3942,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1533 u96 96),(R u105 Z2309 105),Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3443,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1035,Z4032,Z1035,Z1035⟩,Z1780,Z2471⟩,⟨⟨Z440,Z3696,Z440,Z440⟩,⟨(R u57 Z1225 57),Z4117,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1967 7),(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨(R u70 Z667 70),Z3881,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1426 u76 76) u96 96),(R (R Z2194 u41 41) u59 59),Z2845⟩,⟨⟨Z868,Z3960,Z868,Z868⟩,Z1571,(R Z2353 u45 45),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3509,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1073 6),Z4051,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1832,(R u57 Z2499 57)⟩,⟨⟨Z490,Z3754,Z490,Z490⟩,⟨(R Z1295 u58 58),(R Z4135 u45 45),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2003 71),Z2742⟩,⟨⟨(R u7 Z701 7),Z3905,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),Z2228,(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z900,Z3978,Z900,Z900⟩,(R (R u32 Z1609 32) u64 64),Z2377,(R (R Z3315 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z947,Z4000,Z947,Z947⟩,Z1701,Z2414⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3593,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),Z4074,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1895,(R u52 Z2604 52)⟩,⟨⟨Z580,Z3827,Z580,Z580⟩,⟨(R (R Z1374 u89 89) u123 123),Z4160,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u121 (R u105 Z2100 105) 121),Z2786⟩,⟨⟨(R u32 Z755 32),Z3927,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1506,Z2255,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3415,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1001 u116 116),(R Z4018 u76 76),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1746,Z2439⟩,⟨⟨(R u65 Z399 65),Z3641,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1158,(R Z4104 u45 45),Z1158,Z1158⟩,(R u70 Z1938 70),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨(R u6 Z635 6),Z3863,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1390,(R u105 Z2147 105),(R u56 Z2812 56)⟩,⟨⟨(R u1 Z811 1),Z3946,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1537 32),Z2317,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z164,Z3470,Z164,Z164⟩,⟨Z1043,Z4037,Z1043,Z1043⟩,Z1794,Z2477⟩,⟨⟨Z453,Z3712,Z453,Z453⟩,⟨(R u57 Z1232 57),Z4122,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1976 7),Z2707⟩,⟨⟨(R u70 Z674 70),Z3885,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1449,(R u105 Z2200 105),Z2850⟩,⟨⟨Z876,Z3964,Z876,Z876⟩,Z1576,Z2359,Z3257⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3521,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1086 70),Z4055,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1840,(R u57 Z2506 57)⟩,⟨⟨Z500,Z3759,Z500,Z500⟩,⟨(R (R Z1318 u89 89) u122 122),Z4140,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u56 Z2014 56),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3909,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1482 32),Z2232,(R u57 Z2923 57)⟩,⟨⟨Z913,Z3982,Z913,Z913⟩,(R (R u32 Z1613 32) u64 64),Z2381,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z4004,Z951,Z951⟩,Z1716,Z2419⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3613,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),Z4079,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1904 u69 69),Z2639⟩,⟨⟨Z610,Z3832,Z610,Z610⟩,⟨Z1378,Z4167,Z1378,Z1378⟩,(R u121 (R u105 Z2107 105) 121),Z2797⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z3933,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,Z1516,Z2263,Z3168⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3427,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1006,(R (R Z4023 u45 45) u76 76),Z1006,Z1006⟩,Z1760,(R Z2456 u64 64)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3651,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u32 Z1174 32),Z4108,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1946 70),(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨(R u6 Z644 6),Z3873,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1394 32),Z2158,Z2817⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3950,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1541 32),Z2340,Z3211⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3488,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1053 u69 69),Z4041,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1800,Z2484⟩,⟨⟨(R Z469 u76 76),Z3718,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1274,Z4126,Z1274,Z1274⟩,(R u71 Z1988 71),Z2722⟩,⟨⟨Z682,Z3897,Z682,Z682⟩,Z1453,(R u105 Z2211 105),(R Z2856 u120 120)⟩,⟨⟨Z884,Z3968,Z884,Z884⟩,(R Z1582 u96 96),Z2366,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3563,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),Z4060,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1849 u116 116),Z2548⟩,⟨⟨(R Z521 u76 76),Z3764,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1322,Z4145,Z1322,Z1322⟩,(R u56 Z2028 56),(R u56 Z2756 56)⟩,⟨⟨(R u71 Z723 71),Z3915,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2236,Z3052⟩,⟨⟨Z924,Z3986,Z924,Z924⟩,(R u1 Z1653 1),Z2389,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z961 52),Z4010,(R u52 Z961 52),(R u52 Z961 52)⟩,Z1727,Z2425⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3617,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1144 71),Z4083,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1915 6),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z618,Z3840,Z618,Z618⟩,(R u32 Z1382 32),Z2130,(R Z2803 u120 120)⟩,⟨⟨(R u1 Z795 1),Z3937,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1528 u96 96),(R Z2273 u76 76),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3436,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1022,(R Z4027 u76 76),Z1022,Z1022⟩,Z1774,(R Z2461 u64 64)⟩,⟨⟨Z431,Z3670,Z431,Z431⟩,⟨(R (R Z1213 u96 96) u120 120),Z4113,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u70 Z1951 70),(R u52 Z2662 52)⟩,⟨⟨(R u6 Z651 6),Z3877,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1410,Z2188,Z2823⟩,⟨⟨Z856,Z3956,Z856,Z856⟩,Z1549,Z2345,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3498,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1063 6),Z4046,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1826,(R u57 Z2490 57)⟩,⟨⟨Z478,Z3724,Z478,Z478⟩,⟨(R Z1291 u58 58),Z4131,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1997 71),Z2726⟩,⟨⟨(R u7 Z694 7),Z3901,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,Z2224,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z894,Z3974,Z894,Z894⟩,(R u32 Z1589 32),Z2371,Z3296⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3570,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),Z4065,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1874 u5 5) u45 45),Z2586⟩,⟨⟨Z530,Z3787,Z530,Z530⟩,⟨(R Z1346 u59 59),Z4150,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2042,Z2762⟩,⟨⟨(R u71 Z730 71),Z3919,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,Z2240,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z929,Z3992,Z929,Z929⟩,(R u65 Z1673 65),Z2401,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3341,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z939,(R Z3997 u45 45),Z939,Z939⟩,Z1693,Z2411⟩,⟨⟨(R u71 Z311 71),Z3579,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z4070,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1889,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z551,Z3805,Z551,Z551⟩,⟨(R (R Z1371 u89 89) u123 123),Z4156,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u121 (R u105 Z2093 105) 121),Z2771⟩,⟨⟨Z746,Z3924,Z746,Z746⟩,(R u32 Z1497 32),Z2251,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3390,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z991,(R Z4015 u76 76),Z991,Z991⟩,Z1742,Z2435⟩,⟨⟨(R u1 Z379 1),Z3625,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1153 71),Z4089,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1924 6),(R u52 Z2651 52)⟩,⟨⟨(R Z628 u69 69),Z3860,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1387 32),(R (R Z2142 u41 41) u58 58),(R u56 Z2809 56)⟩,⟨⟨(R u1 Z806 1),(R Z3943 u76 76),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,Z2311,Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3445,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1037,Z4033,Z1037,Z1037⟩,Z1784,Z2473⟩,⟨⟨Z442,Z3707,Z442,Z442⟩,⟨(R u57 Z1226 57),Z4118,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1968 7),(R u52 Z2667 52)⟩,⟨⟨(R u70 Z668 70),Z3882,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1427 u76 76) u96 96),(R Z2195 u59 59),Z2846⟩,⟨⟨Z872,(R Z3961 u45 45),Z872,Z872⟩,Z1572,Z2356,Z3245⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3512,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1074 6),Z4052,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1834,(R u57 Z2502 57)⟩,⟨⟨Z493,Z3756,Z493,Z493⟩,⟨Z1306,(R Z4137 u45 45),Z1306,Z1306⟩,(R u71 Z2004 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3906,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1479 u89 89) u125 125),Z2229,(R u56 Z2875 56)⟩,⟨⟨Z903,(R Z3979 u76 76),Z903,Z903⟩,(R (R u32 Z1610 32) u64 64),Z2378,(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3359,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z948,Z4001,Z948,Z948⟩,Z1704,Z2415⟩,⟨⟨Z315,Z3596,Z315,Z315⟩,⟨(R u7 Z1126 7),Z4075,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1900 u69 69),Z2607⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3829,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1375,Z4161,Z1375,Z1375⟩,(R u121 (R u105 Z2102 105) 121),Z2787⟩,⟨⟨(R u32 Z758 32),Z3928,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1512,Z2257,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3417,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1002 u116 116),(R Z4020 u76 76),(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1751,Z2442⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3642,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1163,Z4105,Z1163,Z1163⟩,(R u70 Z1940 70),(R u52 Z2655 52)⟩,⟨⟨(R u6 Z638 6),Z3864,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1391,(R u105 Z2148 105),(R u56 Z2813 56)⟩,⟨⟨(R u65 Z821 65),Z3947,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1538 32),(R u105 Z2320 105),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3471,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1045,Z4038,Z1045,Z1045⟩,Z1796,Z2481⟩,⟨⟨Z457,Z3713,Z457,Z457⟩,⟨(R u57 Z1234 57),(R Z4123 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1977 7),Z2712⟩,⟨⟨(R u70 Z676 70),Z3886,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1450,Z2201,(R Z2853 u120 120)⟩,⟨⟨Z878,Z3965,Z878,Z878⟩,Z1578,Z2361,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3522,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1089 70),Z4056,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1846 u116 116),Z2511⟩,⟨⟨Z512,Z3760,Z512,Z512⟩,⟨(R (R Z1319 u89 89) u122 122),Z4141,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2016,Z2753⟩,⟨⟨(R u71 Z717 71),Z3910,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1483 32),Z2233,(R u57 Z2925 57)⟩,⟨⟨Z916,Z3983,Z916,Z916⟩,(R u1 Z1644 1),Z2382,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z4005,Z952,Z952⟩,Z1721,Z2420⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3614,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1132,Z4080,Z1132,Z1132⟩,Z1905,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z612,Z3833,Z612,Z612⟩,Z1379,(R u121 (R u105 Z2109 105) 121),(R Z2800 u120 120)⟩,⟨⟨(R (R Z790 u76 76) u96 96),Z3934,(R (R Z790 u76 76) u96 96),(R (R Z790 u76 76) u96 96)⟩,Z1517,Z2266,Z3178⟩⟩,⟨⟨⟨Z88,Z3432,Z88,Z88⟩,⟨Z1013,(R Z4024 u76 76),Z1013,Z1013⟩,Z1763,(R Z2458 u64 64)⟩,⟨⟨Z421,Z3656,Z421,Z421⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4110,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,(R u70 Z1947 70),(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨(R u6 Z647 6),Z3874,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R Z2169 u122 122),Z2819⟩,⟨⟨Z845,Z3951,Z845,Z845⟩,(R u32 Z1543 32),Z2341,Z3227⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3489,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1054 u69 69),Z4042,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1803,Z2485⟩,⟨⟨(R Z471 u76 76),Z3719,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1275,Z4127,Z1275,Z1275⟩,(R u71 Z1991 71),Z2723⟩,⟨⟨Z686,Z3898,Z686,Z686⟩,Z1454,Z2214,(R Z2857 u120 120)⟩,⟨⟨Z886,Z3969,Z886,Z886⟩,(R Z1583 u96 96),Z2367,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3564,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1097 70),Z4061,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1850 u116 116),Z2551⟩,⟨⟨(R Z522 u76 76),Z3769,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1336,Z4146,Z1336,Z1336⟩,Z2033,(R u56 Z2757 56)⟩,⟨⟨(R u71 Z726 71),Z3916,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2237,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z925,Z3987,Z925,Z925⟩,(R u1 Z1656 1),Z2390,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z967 52),Z4011,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1731,Z2427⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3618,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1146 71),Z4084,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1918 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z619,Z3841,Z619,Z619⟩,Z1383,Z2135,(R Z2805 u120 120)⟩,⟨⟨(R u1 Z798 1),Z3938,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1529 u96 96),(R u105 Z2303 105),(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3437,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1025 u5 5),(R Z4029 u76 76),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1775,Z2464⟩,⟨⟨Z433,Z3686,Z433,Z433⟩,⟨(R (R Z1215 u96 96) u120 120),(R Z4114 u45 45),(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,Z1952,(R u52 Z2663 52)⟩,⟨⟨(R u6 Z653 6),Z3878,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1416,(R (R Z2191 u41 41) u59 59),Z2824⟩,⟨⟨Z860,Z3957,Z860,Z860⟩,Z1550,Z2346,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3500,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1067 6),Z4047,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1827,(R u57 Z2493 57)⟩,⟨⟨Z480,Z3742,Z480,Z480⟩,⟨(R Z1292 u58 58),(R Z4132 u45 45),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1999 71),Z2729⟩,⟨⟨(R u7 Z695 7),Z3902,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,Z2225,(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z896,Z3975,Z896,Z896⟩,(R u32 Z1590 32),Z2372,Z3302⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3572,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),Z4066,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1876 u5 5) u45 45),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z534,Z3789,Z534,Z534⟩,⟨(R Z1347 u59 59),Z4151,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2048,(R u56 Z2764 56)⟩,⟨⟨(R u71 Z732 71),Z3920,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1492 32),Z2241,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z931,Z3993,Z931,Z931⟩,(R u105 (R u65 Z1675 65) 105),(R Z2404 u45 45),Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,(R Z3998 u45 45),Z942,Z942⟩,Z1695,Z2412⟩,⟨⟨(R u71 Z312 71),Z3589,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4071,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1890,Z2594⟩,⟨⟨Z552,Z3806,Z552,Z552⟩,⟨(R (R Z1372 u89 89) u123 123),Z4157,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u121 (R u105 Z2096 105) 121),Z2784⟩,⟨⟨(R u32 Z749 32),Z3925,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1499,Z2252,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3412,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z999 u116 116),(R Z4016 u76 76),(R Z999 u116 116),(R Z999 u116 116)⟩,Z1743,Z2436⟩,⟨⟨(R u1 Z382 1),Z3632,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1155 71),Z4102,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1925 6),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨(R Z632 u69 69),Z3861,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1388 32),(R Z2143 u58 58),(R u56 Z2810 56)⟩,⟨⟨(R u1 Z808 1),(R Z3944 u76 76),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1535 32),(R u105 Z2313 105),Z3200⟩⟩,⟨⟨⟨Z141,Z3446,Z141,Z141⟩,⟨Z1039,Z4034,Z1039,Z1039⟩,Z1786,Z2474⟩,⟨⟨Z443,Z3708,Z443,Z443⟩,⟨(R u57 Z1229 57),Z4120,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1971 7),(R u52 Z2671 52)⟩,⟨⟨(R u70 Z670 70),Z3883,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R (R Z2196 u41 41) u59 59),Z2847⟩,⟨⟨Z873,(R Z3962 u45 45),Z873,Z873⟩,Z1573,Z2357,Z3246⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3517,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1076 6),Z4053,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1836,(R u57 Z2503 57)⟩,⟨⟨Z495,Z3757,Z495,Z495⟩,⟨Z1309,(R Z4138 u45 45),Z1309,Z1309⟩,Z2005,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z704 7),Z3907,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1480 u89 89) u125 125),Z2230,(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨Z907,(R Z3980 u76 76),Z907,Z907⟩,(R (R u32 Z1611 32) u64 64),Z2379,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,Z4002,Z949,Z949⟩,Z1707,Z2416⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3598,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),Z4076,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1901 u69 69),Z2613⟩,⟨⟨Z607,Z3830,Z607,Z607⟩,⟨(R u32 Z1376 32),Z4165,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u121 (R u105 Z2104 105) 121),Z2788⟩,⟨⟨Z761,Z3929,Z761,Z761⟩,Z1513,Z2260,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3424,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1003 u116 116),(R Z4021 u76 76),(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1754,Z2448⟩,⟨⟨(R u65 Z405 65),Z3644,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u32 Z1168 32),Z4106,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1941 70),(R u52 Z2656 52)⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1392 32),(R u105 Z2150 105),(R u56 Z2814 56)⟩,⟨⟨(R u65 Z824 65),Z3948,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1539 32),(R Z2326 u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3472,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1048,(R Z4039 u45 45),Z1048,Z1048⟩,Z1798,Z2482⟩,⟨⟨Z466,Z3715,Z466,Z466⟩,⟨(R u57 Z1235 57),Z4124,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1978 7),Z2713⟩,⟨⟨(R u70 Z677 70),Z3895,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1451,(R u105 Z2207 105),(R Z2854 u120 120)⟩,⟨⟨Z880,Z3966,Z880,Z880⟩,Z1579,Z2363,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3524,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1091 70),Z4057,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1847,Z2541⟩,⟨⟨Z516,Z3762,Z516,Z516⟩,⟨(R (R Z1320 u89 89) u122 122),Z4142,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u56 Z2019 56),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z720 71),Z3911,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1484 32),Z2234,(R u57 Z2927 57)⟩,⟨⟨Z919,Z3984,Z919,Z919⟩,(R u1 Z1647 1),Z2387,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z955 52),Z4006,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1722,Z2422⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3615,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1139 71),(R Z4081 u45 45),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1912 6),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z613,Z3835,Z613,Z613⟩,(R u32 Z1380 32),(R u105 Z2112 105),(R Z2801 u120 120)⟩,⟨⟨(R (R Z791 u76 76) u96 96),Z3935,(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,Z1525,(R Z2271 u76 76),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3433,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1015,(R Z4025 u76 76),Z1015,Z1015⟩,Z1769,(R Z2459 u64 64)⟩,⟨⟨Z424,Z3661,Z424,Z424⟩,⟨(R u56 (R u32 Z1181 32) 56),Z4111,(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,(R u70 Z1949 70),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨(R u6 Z648 6),Z3875,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1403,Z2170,Z2820⟩,⟨⟨Z847,Z3952,Z847,Z847⟩,(R u32 Z1544 32),Z2342,Z3231⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3491,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1057,Z4043,Z1057,Z1057⟩,(R u52 Z1809 52),Z2486⟩,⟨⟨Z474,Z3721,Z474,Z474⟩,⟨Z1277,Z4129,Z1277,Z1277⟩,(R u71 Z1993 71),Z2724⟩,⟨⟨(R u7 Z688 7),Z3899,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1456,(R Z2221 u123 123),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z889,Z3970,Z889,Z889⟩,(R Z1584 u96 96),Z2368,Z3291⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3566,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),Z4062,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1851 u116 116),(R u52 Z2557 52)⟩,⟨⟨(R Z524 u76 76),Z3778,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R Z1344 u59 59),Z4147,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2038,Z2758⟩,⟨⟨(R u71 Z727 71),Z3917,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,Z2238,Z3097⟩,⟨⟨Z926,Z3988,Z926,Z926⟩,(R Z1661 u41 41),Z2392,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,Z4012,Z972,Z972⟩,Z1733,Z2430⟩,⟨⟨Z368,Z3619,Z368,Z368⟩,⟨(R u71 Z1148 71),Z4085,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1920 6),(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,Z1384,(R (R Z2138 u41 41) u58 58),Z2806⟩,⟨⟨(R u1 Z800 1),Z3940,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1530 u96 96),Z2306,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3439,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1027 u5 5),(R Z4030 u76 76),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1777,Z2467⟩,⟨⟨Z434,Z3689,Z434,Z434⟩,⟨(R u57 Z1220 57),Z4115,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1958,(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨(R u70 Z661 70),Z3879,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1422 u76 76) u96 96),(R Z2192 u41 41),Z2843⟩,⟨⟨Z863,Z3958,Z863,Z863⟩,Z1552,Z2348,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3501,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),Z4048,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1829,(R u57 Z2496 57)⟩,⟨⟨Z481,Z3746,Z481,Z481⟩,⟨(R Z1293 u58 58),(R Z4133 u45 45),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2000 71),Z2730⟩,⟨⟨(R u7 Z697 7),(R Z3903 u76 76),(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1476 u89 89) u125 125),Z2226,(R u56 Z2869 56)⟩,⟨⟨Z897,Z3976,Z897,Z897⟩,(R u32 Z1595 32),Z2374,(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3574,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1110,Z4067,Z1110,Z1110⟩,Z1880,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z537,Z3794,Z537,Z537⟩,⟨(R Z1348 u59 59),Z4152,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z2060 u120 120),(R u56 Z2765 56)⟩,⟨⟨Z735,(R Z3921 u45 45),Z735,Z735⟩,(R u32 Z1493 32),Z2242,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z933,Z3994,Z933,Z933⟩,(R u65 Z1679 65),(R Z2406 u45 45),Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z945,Z3999,Z945,Z945⟩,Z1698,Z2413⟩,⟨⟨(R u71 Z313 71),Z3591,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4072,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1892,(R u52 Z2597 52)⟩,⟨⟨Z553,Z3823,Z553,Z553⟩,⟨(R Z1373 u123 123),Z4159,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u121 (R u105 Z2098 105) 121),Z2785⟩,⟨⟨(R u32 Z751 32),Z3926,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1500,Z2254,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3413,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1000 u116 116),(R Z4017 u76 76),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1744,Z2437⟩,⟨⟨(R u65 Z396 65),Z3635,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1156 71),Z4103,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1935 70),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨Z633,Z3862,Z633,Z633⟩,Z1389,(R u105 Z2145 105),(R u56 Z2811 56)⟩,⟨⟨(R u1 Z809 1),Z3945,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1536 32),(R u105 Z2315 105),Z3204⟩⟩,⟨⟨⟨Z161,Z3469,Z161,Z161⟩,⟨Z1041,Z4036,Z1041,Z1041⟩,Z1789,Z2475⟩,⟨⟨Z446,Z3710,Z446,Z446⟩,⟨(R u57 Z1231 57),Z4121,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1973 7),Z2700⟩,⟨⟨(R u70 Z673 70),Z3884,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1433,(R u105 Z2198 105),Z2849⟩,⟨⟨Z875,Z3963,Z875,Z875⟩,Z1575,Z2358,Z3247⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3519,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1077 6),(R Z4054 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1838,(R u57 Z2505 57)⟩,⟨⟨Z496,Z3758,Z496,Z496⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4139 u45 45),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2011,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3908,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2231,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z909,Z3981,Z909,Z909⟩,(R (R u32 Z1612 32) u64 64),Z2380,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z4003,Z950,Z950⟩,Z1710,Z2418⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3602,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),Z4078,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1903 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z609,Z3831,Z609,Z609⟩,⟨Z1377,Z4166,Z1377,Z1377⟩,(R u121 (R u105 Z2106 105) 121),Z2796⟩,⟨⟨Z769,Z3930,Z769,Z769⟩,Z1514,Z2261,Z3166⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3425,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,(R Z4022 u76 76),Z1004,Z1004⟩,Z1757,Z2450⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3645,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4107,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,(R u70 Z1944 70),(R u52 Z2657 52)⟩,⟨⟨(R u6 Z642 6),Z3868,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1393 32),Z2154,(R u56 Z2815 56)⟩,⟨⟨(R u65 Z830 65),Z3949,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1540 32),Z2329,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3473,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1051 u69 69),Z4040,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1799,Z2483⟩,⟨⟨(R Z468 u76 76),Z3716,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1269,Z4125,Z1269,Z1269⟩,Z1979,Z2721⟩,⟨⟨(R u70 Z679 70),Z3896,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1452,(R u105 Z2209 105),(R Z2855 u120 120)⟩,⟨⟨Z882,Z3967,Z882,Z882⟩,(R Z1581 u96 96),Z2365,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3540,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1093 70),Z4058,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1848 u116 116),Z2547⟩,⟨⟨Z519,Z3763,Z519,Z519⟩,⟨(R Z1321 u122 122),Z4144,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u56 Z2025 56),(R u56 Z2755 56)⟩,⟨⟨(R u71 Z721 71),Z3912,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1485 32),Z2235,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z921,Z3985,Z921,Z921⟩,(R u1 Z1650 1),Z2388,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z957,Z4009,Z957,Z957⟩,Z1725,Z2424⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3616,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1142 71),Z4082,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1914 6),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z616,Z3837,Z616,Z616⟩,(R u32 Z1381 32),Z2117,(R Z2802 u120 120)⟩,⟨⟨Z792,Z3936,Z792,Z792⟩,Z1526,(R Z2272 u76 76),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3434,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,(R Z4026 u76 76),Z1019,Z1019⟩,Z1773,(R Z2460 u64 64)⟩,⟨⟨Z425,Z3665,Z425,Z425⟩,⟨(R Z1212 u120 120),Z4112,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u70 Z1950 70),(R u52 Z2661 52)⟩,⟨⟨(R u6 Z650 6),Z3876,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1405,Z2177,Z2821⟩,⟨⟨Z854,Z3955,Z854,Z854⟩,Z1547,Z2343,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3495,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1060 6),Z4045,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1821,Z2487⟩,⟨⟨Z477,Z3722,Z477,Z477⟩,⟨Z1286,Z4130,Z1286,Z1286⟩,(R u71 Z1994 71),Z2725⟩,⟨⟨(R u7 Z691 7),Z3900,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,Z2223,(R u56 Z2863 56)⟩,⟨⟨Z892,Z3973,Z892,Z892⟩,(R Z1585 u96 96),Z2369,Z3293⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3569,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z4063,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1852,(R Z2566 u58 58)⟩,⟨⟨Z528,Z3780,Z528,Z528⟩,⟨(R Z1345 u59 59),Z4148,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2039,Z2761⟩,⟨⟨(R u71 Z729 71),Z3918,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,Z2239,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z928,Z3991,Z928,Z928⟩,(R u65 Z1670 65),Z2399,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z979,Z4013,Z979,Z979⟩,Z1736,Z2433⟩,⟨⟨(R u1 Z370 1),Z3620,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1150 71),Z4087,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1921 6),(R u52 Z2649 52)⟩,⟨⟨Z625,Z3858,Z625,Z625⟩,Z1385,(R (R Z2140 u41 41) u58 58),(R u56 Z2807 56)⟩,⟨⟨(R u1 Z802 1),Z3941,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1531 u96 96),(R u105 Z2307 105),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3441,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z4031 u76 76),Z1032,Z1032⟩,Z1778,Z2469⟩,⟨⟨Z437,Z3690,Z437,Z437⟩,⟨(R u57 Z1223 57),Z4116,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1965 7),(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨(R u70 Z664 70),Z3880,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1424 u76 76) u96 96),(R (R Z2193 u41 41) u59 59),Z2844⟩,⟨⟨Z866,Z3959,Z866,Z866⟩,Z1553,(R Z2351 u45 45),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3505,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1071 6),Z4049,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1830,(R u57 Z2497 57)⟩,⟨⟨Z484,Z3752,Z484,Z484⟩,⟨(R Z1294 u58 58),(R Z4134 u45 45),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2002 71),Z2736⟩,⟨⟨(R u7 Z700 7),(R Z3904 u76 76),(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1477 u89 89) u125 125),Z2227,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨Z898,Z3977,Z898,Z898⟩,(R u32 Z1601 32),Z2376,(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3575,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1113 7),(R Z4068 u45 45),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1883,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z540,Z3801,Z540,Z540⟩,⟨Z1353,Z4153,Z1353,Z1353⟩,(R Z2061 u120 120),(R u56 Z2767 56)⟩,⟨⟨Z739,(R Z3922 u45 45),Z739,Z739⟩,(R u32 Z1494 32),Z2243,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z935,Z3995,Z935,Z935⟩,(R u105 (R u65 Z1681 65) 105),Z2409,Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
