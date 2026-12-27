import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2471306 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507192107217) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 3391859) (lf 2885984291) (lf 2885984291)) (lf 8389107771) (lf 12765570287955624935450)) (node (node (lf 9961593105864873607174) (lf 1720444884026638398) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826474012186542088) (lf 139271) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033746499) (lf 69825498701903)) (node (node (lf 30238247673875) (lf 3195173) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695672361) (lf 10200875032) (lf 62125695672361) (lf 62125695672361)) (lf 120410282221763) (lf 130307766132963)) (node (node (lf 981886983952629915) (lf 3195211) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 135802505322663) (lf 126458065109076) (lf 135802505322663) (lf 135802505322663)) (lf 8855446076609906966672) (lf 130857723248810))) (node (node (node (lf 1597603) (lf 9445818464106941382832) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 3416479) (lf 15235113123) (lf 15235113123)) (lf 139100906021045) (lf 990912328639266970)) (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 704519) (lf 3288703019) (lf 3288703019)) (lf 55531042021443) (lf 6510338141)) (node (node (lf 819742003801809030) (lf 3260715) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3959840803) (lf 12482723880) (lf 3959840803) (lf 3959840803)) (lf 7315497029) (lf 13208364209916567371846)) (node (node (lf 12684861595) (lf 3178841) (lf 12684861595) (lf 12684861595)) (node (lf 31339772715033) (lf 131956025983066) (lf 31339772715033) (lf 31339772715033)) (lf 981901281160872082) (lf 16980517101))) (node (node (node (lf 1122439) (lf 136356019617974) (lf 1122439) (lf 1122439)) (node (lf 810742502000967812) (lf 1089553) (lf 810742502000967812) (lf 810742502000967812)) (lf 4228309023) (lf 68725987057693)) (node (node (lf 12013707411) (lf 3244301) (lf 12013707411) (lf 12013707411)) (node (lf 12684992677) (lf 1032199) (lf 12684992677) (lf 12684992677)) (lf 56630687883331) (lf 1013431976714698912)) (node (node (lf 88520954912905) (lf 3359031) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608782372) (lf 123157382692916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436465223) (lf 9076870067985174806694)) (node (node (lf 6375596059) (lf 3490145) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280857) (lf 136354877866086) (lf 136901614280857) (lf 136901614280857)) (lf 990909030104334484) (lf 1957999))) (node (node (node (lf 1417361) (lf 208915598639164) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 14630469637) (lf 127005338427555) (lf 127005338427555)) (lf 105015575691422) (lf 139103322218709)) (node (node (lf 83418980732527781374738436) (lf 3211543) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 14630469649) (lf 11879702699) (lf 11879702699)) (lf 14027366537) (lf 1892579)) (node (node (lf 50031738740763) (lf 3473729) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 138550679928886) (lf 846776247694688404) (lf 846776247694688404)) (lf 14966972615) (lf 16175145191)) (node (node (lf 1318945) (lf 3178861) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 8120967255) (lf 16040911055)))) (node (node (node (node (lf 286739) (lf 132507192074417) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 3252619) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 122610379350219)) (node (node (lf 1302663) (lf 141304224686305) (lf 1302663) (lf 1302663)) (node (lf 1342097980676988962) (lf 10200743943) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 97322144410151951708749891) (lf 69825364451407)) (node (node (lf 47832447000599) (lf 3211559) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849709) (lf 116558433779736) (lf 132503030849709) (lf 132503030849709)) (lf 13893198019) (lf 130307766132901)) (node (node (lf 2214830107) (lf 3178833) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361651925142) (lf 14228111444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 5704933443) (lf 1941613))) (node (node (node (lf 172037) (lf 679987) (lf 172037) (lf 172037)) (node (lf 55528088969251) (lf 3539325) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 53332555817037)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 15033171975) (lf 4094042157) (lf 4094042157)) (lf 14295802051) (lf 53332689952801)) (node (node (lf 1677910037) (lf 3260721) (lf 1677910037) (lf 1677910037)) (node (lf 12550840499) (lf 15033172008) (lf 12550840499) (lf 12550840499)) (lf 13758980293) (lf 128108608643271)) (node (node (lf 14832378013) (lf 3391835) (lf 14832378013) (lf 14832378013)) (node (lf 3825639449) (lf 125359358771296) (lf 3825639449) (lf 3825639449)) (lf 51132995624981) (lf 15906676941))) (node (node (node (lf 1122313) (lf 141303956299961) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 327685) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 105181121517887267174711324)) (node (node (lf 14161207443) (lf 3162383) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 327697) (lf 1433647) (lf 1433647)) (lf 12027736550504854511622) (lf 1153045214430625952)) (node (node (lf 720660063086346376) (lf 3506487) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11363464596172608667668) (lf 136351522422836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731147) (lf 57731273498665)) (node (node (lf 86441664369572614550798358) (lf 3309923) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136351858458776) (lf 138554572243056) (lf 136351858458776) (lf 136351858458776)) (lf 120960574849172) (lf 69826572574799))) (node (node (node (lf 1679493) (lf 141304224653501) (lf 1679493) (lf 1679493)) (node (lf 1035923583015338118) (lf 15301640197) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4094107697) (lf 139103053717709)) (node (node (lf 99516339626131) (lf 3162395) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 15301640209) (lf 11745452199) (lf 11745452199)) (lf 127556637982856) (lf 1859747)) (node (node (lf 87421711769747) (lf 3391811) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835947558) (lf 119859250413626) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1712209) (lf 16712016101)) (node (node (lf 2214830105) (lf 3162479) (lf 2214830105) (lf 2214830105)) (lf 105015911276699) (lf 6510256153) (lf 62129856946281)))) (node (node (node (node (lf 1204357) (lf 141303419347153) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 3449251) (lf 11208532131) (lf 11208532131)) (lf 8389107765) (lf 121510733373595)) (node (node (lf 1695903) (lf 141304157569248) (lf 1695903) (lf 1695903)) (node (lf 11611234467) (lf 12080021511) (lf 11611234467) (lf 11611234467)) (lf 15235326147) (lf 105784551419033653416149022)) (node (node (lf 84022336846697872777953286) (lf 3375401) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 125354526933016) (lf 1466419) (lf 1466419)) (lf 1679437) (lf 1062977070778040484)) (node (node (lf 2214830101) (lf 3391829) (lf 2214830101) (lf 2214830101)) (node (lf 1515577) (lf 15435874390) (lf 1515577) (lf 1515577)) (lf 5839151123) (lf 68727060930637))) (node (node (node (lf 1220741) (lf 2023603) (lf 1220741) (lf 1220741)) (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429847708) (lf 68725718605909)) (node (node (lf 5570207763) (lf 3547567) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 15435874311) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 6510223393)) (node (node (lf 18143619751945) (lf 3277107) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388643) (lf 16643981352) (lf 12282388643) (lf 12282388643)) (lf 14832771277) (lf 131407277777063)) (node (node (lf 8117414157133615939732) (lf 3277149) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119897) (lf 138553498501216) (lf 66524279119897) (lf 66524279119897)) (lf 5704818709) (lf 139104396091621))) (node (node (node (lf 368657) (lf 1153058410315186360) (lf 368657) (lf 368657)) (node (lf 56628003282983) (lf 12214255621) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 139103322218715)) (node (node (lf 1220629) (lf 3293455) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 12214255633) (lf 7449485359) (lf 7449485359)) (lf 127007486173379) (lf 6778806307)) (node (node (lf 828750302635262088) (lf 3440955) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103915996995733) (lf 116560447045686) (lf 103915996995733) (lf 103915996995733)) (lf 100949364644900102929465414) (lf 66528037642341)) (node (node (lf 14966595743) (lf 3457381) (lf 14966595743) (lf 14966595743)) (node (lf 11584834534455804051498) (lf 16912466044) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5839052823) (lf 13503521126143398363182))) (node (node (node (lf 918828892453732484) (lf 140754468700348) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31338833174565) (lf 16107044869) (lf 31338833174565) (lf 31338833174565)) (lf 1441185969645944864) (lf 9298167940976811344028)) (node (node (lf 117108525703317) (lf 3293467) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 16107044881) (lf 16040452263) (lf 16040452263)) (lf 43435877294147) (lf 59930162520101)) (node (node (lf 120407060603027) (lf 3195205) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579116744491030) (lf 131953878499386) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 12396716465226540220432) (lf 16040960171)) (node (node (lf 123705863954589) (lf 3342703) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844221082) (lf 1549304248956256280) (lf 13577312605488510992464)))) (node (node (node (node (lf 1335431) (lf 9445818464107210014928) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 120410684874907)) (node (node (lf 139273) (lf 3195139) (lf 139273) (lf 139273)) (node (lf 12550791339) (lf 12482723847) (lf 12550791339) (lf 12550791339)) (lf 14161633475) (lf 123160269373598)) (node (node (lf 100615985504407) (lf 3522857) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187603) (lf 138548666662936) (lf 3557187603) (lf 3557187603)) (lf 5436448837) (lf 1892455)) (node (node (lf 6241361941) (lf 3408215) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136309) (lf 1032278) (lf 66524279136309) (lf 66524279136309)) (lf 14295916739) (lf 13429734148748914294828))) (node (node (node (lf 73735) (lf 135255098540210) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 57349) (lf 99517413499043) (lf 99517413499043)) (lf 4228341807) (lf 53332555767885)) (node (node (lf 5570256915) (lf 3227913) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 16643981319) (lf 15906218155) (lf 15906218155)) (lf 125908377247941) (lf 141302345490593)) (node (node (lf 84626873552489231146975240) (lf 3424565) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 6863008549520194945170) (lf 102266661453876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15906611405) (lf 9076870068535266394310)) (node (node (lf 4228128799) (lf 3342687) (lf 4228128799) (lf 4228128799)) (node (lf 66524279021593) (lf 136354743648356) (lf 66524279021593) (lf 66524279021593)) (lf 121510330785941) (lf 139104396091565))) (node (node (node (lf 630813) (lf 2072701) (lf 630813) (lf 630813)) (node (lf 88858040197222780681601030) (lf 14227767301) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309471) (lf 121510733455517)) (node (node (lf 29139004497941) (lf 3195157) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 14227767313) (lf 4228243495) (lf 4228243495)) (lf 13356277897) (lf 15504023779)) (node (node (lf 32437539397651) (lf 3350935) (lf 32437539397651) (lf 32437539397651)) (node (lf 103915996881045) (lf 125356540198966) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 132506789404901)) (node (node (lf 12819095703) (lf 3424615) (lf 12819095703) (lf 12819095703)) (lf 11584834533905444192282) (lf 12617996332616565440534) (lf 16175194319))) (node (node (node (lf 647175) (lf 210015244632158) (lf 647175) (lf 647175)) (node (lf 57728185999397) (lf 16912449541) (lf 57728185999397) (lf 57728185999397)) (lf 4765294659) (lf 1826911)) (node (node (lf 7822122132367603810436) (lf 3211553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 16912449553) (lf 3288719401) (lf 3288719401)) (lf 1486237360290627659) (lf 13134568226422340206628)) (node (node (lf 120409073901723) (lf 3211591) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505339063) (lf 14227783764) (lf 135802505339063) (lf 135802505339063)) (lf 15101206733) (lf 16040878251)) (node (node (lf 1008894837821505680) (lf 3457393) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1548349) (lf 51133398278171) (lf 13577312605488242360368))))) (node (node (node (node (node (lf 155655) (lf 132507192107185) (lf 155655) (lf 155655)) (node (lf 3422855203) (lf 3424627) (lf 3422855203) (lf 3422855203)) (lf 33539064504365) (lf 12765561280206010400794)) (node (node (lf 1302673) (lf 1720444884026638398) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678582280) (lf 1187847) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5570617411) (lf 69825498701855)) (node (node (lf 47830433718291) (lf 3227941) (lf 47830433718291) (lf 47830433718291)) (node (lf 7583703085) (lf 98966247473176) (lf 7583703085) (lf 7583703085)) (lf 13758980291) (lf 128108474425541)) (node (node (lf 981886983818403986) (lf 3342667) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 135802505322647) (lf 131955623329876) (lf 135802505322647) (lf 135802505322647)) (lf 1728595) (lf 130857723052202))) (node (node (node (lf 873787397950718084) (lf 9445818463007429755056) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 3441021) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021037) (lf 999919527894007962)) (node (node (lf 1319057) (lf 3293443) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 1106006) (lf 3020251173) (lf 3020251173)) (lf 55531042086981) (lf 53332690051153)) (node (node (lf 819742003734659206) (lf 3309867) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959840787) (lf 14227767336) (lf 3959840787) (lf 3959840787)) (lf 7315628109) (lf 13208364209916567371814)) (node (node (lf 14832345243) (lf 3211609) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136297) (lf 136354072559706) (lf 66524279136297) (lf 66524279136297)) (lf 1744981) (lf 16175177933))) (node (node (node (lf 1237127) (lf 2039929) (lf 1237127) (lf 1237127)) (node (lf 1026915284114751620) (lf 1187973) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8523341879) (lf 68725718556749)) (node (node (lf 14161191059) (lf 3260685) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 1106046) (lf 15906218149) (lf 15906218149)) (lf 56630687948871) (lf 1153045214564941984)) (node (node (lf 101715631349909) (lf 3408183) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363464596172608782356) (lf 125356405981236) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6376005711) (lf 1908841)) (node (node (lf 4228112407) (lf 3514795) (lf 4228112407) (lf 4228112407)) (node (lf 101717040857240) (lf 138553901154406) (lf 101717040857240) (lf 101717040857240)) (lf 120960574963860) (lf 69826572574823))) (node (node (node (lf 1679505) (lf 1711436585126035516) (lf 1679505) (lf 1679505)) (node (lf 127005875298467) (lf 14630821978) (lf 127005875298467) (lf 127005875298467)) (lf 860289795624386718) (lf 123709890928797)) (node (node (lf 86321931657363) (lf 3227927) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 14630920282) (lf 11879702695) (lf 11879702695)) (lf 15637979273) (lf 15504007363)) (node (node (lf 50031738707987) (lf 3506497) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 12214845494) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714439) (lf 16712016103)) (node (node (lf 2214846493) (lf 3195245) (lf 2214846493) (lf 2214846493)) (lf 103916399648923) (lf 6510272537) (lf 16040911023)))) (node (node (node (node (lf 548883) (lf 141303419363537) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 3375481) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 122610379350171)) (node (node (lf 1433735) (lf 141303956250849) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 10201653272) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 69825364451359)) (node (node (lf 47830836371475) (lf 3227943) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318457409680) (lf 10201251864) (lf 97318457409680) (lf 97318457409680)) (lf 14698537163) (lf 128108474179749)) (node (node (lf 1946378261) (lf 3211601) (lf 1946378261) (lf 1946378261)) (node (lf 9076626847213796245654) (lf 14630469718) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 5704933395) (lf 68727060930661))) (node (node (node (lf 303109) (lf 203416228479026) (lf 303109) (lf 303109)) (node (lf 55528894275619) (lf 3359103) (lf 55528894275619) (lf 55528894275619)) (lf 851282596235411612) (lf 68725987057755)) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 15033491552) (lf 7315267629) (lf 7315267629)) (lf 15369543875) (lf 6510321745)) (node (node (lf 18143619768329) (lf 3309873) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 15301640232) (lf 12148170915) (lf 12148170915)) (lf 14832738507) (lf 128108608643239)) (node (node (lf 12684861589) (lf 3440987) (lf 12684861589) (lf 12684861589)) (node (lf 8120639541) (lf 126458870415456) (lf 8120639541) (lf 8120639541)) (lf 46734814781461) (lf 15906676909))) (node (node (node (lf 9739988966106397196292) (lf 136905775456441) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239321546787) (lf 1089576) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148511) (lf 105181121531399715324264476)) (node (node (lf 12013756563) (lf 3211535) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 1187880) (lf 3288719403) (lf 3288719403)) (lf 13893165251) (lf 1859683)) (node (node (lf 828750302635278484) (lf 3522871) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916265447603) (lf 138550545711156) (lf 103916265447603) (lf 103916265447603)) (lf 6375989319) (lf 66528037642343)) (node (node (lf 10805829787) (lf 3375461) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 16107159664) (lf 1531963) (lf 1531963)) (lf 5839151127) (lf 69826572574767))) (node (node (node (lf 1417373) (lf 141304224522429) (lf 1417373) (lf 1417373)) (node (lf 1035927981061849222) (lf 15301910628) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 4094042145) (lf 139103053717661)) (node (node (lf 117108525670547) (lf 3195163) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 15302008932) (lf 12819226795) (lf 12819226795)) (lf 127557309087880) (lf 1876069)) (node (node (lf 102815008792731) (lf 3424579) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835947542) (lf 123157785346106) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 62128917192783) (lf 16712081641)) (node (node (lf 6509830173) (lf 3211631) (lf 6509830173) (lf 6509830173)) (lf 105015911211163) (lf 8120868889) (lf 62129856946257)))) (node (node (node (node (lf 1335429) (lf 141303419347121) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 3473785) (lf 11476967587) (lf 11476967587)) (lf 8389107757) (lf 122610245066955)) (node (node (lf 1695919) (lf 141303889133792) (lf 1695919) (lf 1695919)) (node (lf 12550774955) (lf 12080701492) (lf 12550774955) (lf 12550774955)) (lf 13624729795) (lf 123710025195727)) (node (node (lf 84023517438318590189256710) (lf 3408169) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 126454038577176) (lf 3691421747) (lf 3691421747)) (lf 5167996997) (lf 1044961022799544484)) (node (node (lf 4093911069) (lf 3424597) (lf 4093911069) (lf 4093911069)) (node (lf 3825655861) (lf 16107044950) (lf 3825655861) (lf 3825655861)) (lf 6107586627) (lf 68727060930605))) (node (node (node (lf 1351813) (lf 1859795) (lf 1351813) (lf 1351813)) (node (lf 55528894341157) (lf 3473791) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022027194524) (lf 51133398294557)) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 15436144742) (lf 11879686315) (lf 11879686315)) (lf 14295867589) (lf 12986944728738600452128)) (node (node (lf 2214797333) (lf 3309875) (lf 2214797333) (lf 2214797333)) (node (lf 12282388627) (lf 16912449576) (lf 12282388627) (lf 12282388627)) (lf 15906513101) (lf 135805324288167)) (node (node (lf 1302559) (lf 3342685) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 15033417824) (lf 3825541145) (lf 3825541145)) (lf 51132995510293) (lf 132507057823949))) (node (node (node (lf 630801) (lf 140754200477880) (lf 630801) (lf 630801)) (node (lf 56628540153895) (lf 12214902838) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672815) (lf 123709890977949)) (node (node (lf 29138736029715) (lf 3326223) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 12215001142) (lf 3154468903) (lf 3154468903)) (lf 1035941177349128326) (lf 6913024067)) (node (node (lf 1269787) (lf 3506491) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 12214517814) (lf 103916265447589) (lf 103916265447589)) (lf 14027448523) (lf 62129454227497)) (node (node (lf 10671579287) (lf 3539301) (lf 10671579287) (lf 10671579287)) (lf 11584834534455804051482) (lf 52232641470535) (lf 13503584177088541343790))) (node (node (node (lf 253969) (lf 139104060407996) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 16107217008) (lf 26940786663433) (lf 26940786663433)) (lf 1441185969377509408) (lf 9298167940976811278492)) (node (node (lf 117110136316053) (lf 3490079) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 16107315312) (lf 16040583343) (lf 16040583343)) (lf 50032947060803) (lf 55531981545509)) (node (node (lf 120409073885339) (lf 3227973) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107957927) (lf 136351925076026) (lf 101717107957927) (lf 101717107957927)) (lf 15101206735) (lf 15906660523)) (node (node (lf 123705863954585) (lf 3375473) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 1794139) (lf 13577312605488510992432)))) (node (node (node (node (lf 1597575) (lf 9445818464107210014896) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 3219847) (lf 12013854883) (lf 12013854883)) (lf 95509714816837451367415836) (lf 999920078253867210)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (node (lf 12550758563) (lf 12483354682) (lf 12550758563) (lf 12550758563)) (lf 8338874188302428700867) (lf 123160269275294)) (node (node (lf 100615985488019) (lf 3162411) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 10201579544) (lf 3959873587) (lf 3959873587)) (lf 6241787981) (lf 61029808365639)) (node (node (lf 6241624093) (lf 3424599) (lf 6241624093) (lf 6241624093)) (node (lf 3825655849) (lf 123159932829786) (lf 3825655849) (lf 3825655849)) (lf 14295916691) (lf 13429788193594314162220))) (node (node (node (lf 188423) (lf 16712130791) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 1105925) (lf 125905692565667) (lf 125905692565667)) (lf 4228341791) (lf 68725987057749)) (node (node (lf 82814444134824463330082835) (lf 3293449) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686309) (lf 16644104312) (lf 11879686309) (lf 11879686309)) (lf 8412670172895966150788) (lf 141302345474257)) (node (node (lf 88520954929301) (lf 3473717) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 9076870068535266394278)) (node (node (lf 6375612447) (lf 3375457) (lf 6375612447) (lf 6375612447)) (node (lf 101717107974297) (lf 138553766936676) (lf 101717107974297) (lf 101717107974297)) (lf 117112149942421) (lf 139104127590605))) (node (node (node (lf 630829) (lf 68726792364093) (lf 630829) (lf 630829)) (node (lf 88859811084653856798556166) (lf 14228168788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015844192430) (lf 139103053766861)) (node (node (lf 46732801155093) (lf 3227925) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 14228267092) (lf 7449468967) (lf 7449468967)) (lf 15638077639) (lf 1876195)) (node (node (lf 50031738724379) (lf 3375425) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163571364) (lf 126456051843126) (lf 846777897163571364) (lf 846777897163571364)) (lf 13893198023) (lf 136904835916005)) (node (node (lf 14966579351) (lf 3457383) (lf 14966579351) (lf 14966579351)) (lf 105016045559987) (lf 6510272597) (lf 16175194287))) (node (node (node (lf 385055) (lf 210015244632126) (lf 385055) (lf 385055)) (node (lf 89462576903014139050622984) (lf 16912523388) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033730115) (lf 53332690034775)) (node (node (lf 7822230218758660702340) (lf 3277089) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688745) (lf 16912621692) (lf 62125695688745) (lf 62125695688745)) (lf 113813212455107) (lf 13134550210374361710628)) (node (node (lf 120409073868947) (lf 3227975) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 119860995244116) (lf 101717107859607) (lf 101717107859607)) (lf 16174948557) (lf 16040681643)) (node (node (lf 1008894837821472912) (lf 3482023) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4094124085) (lf 52232909905947) (lf 13577312604388730732592))))) (node (node (node (node (node (lf 286727) (lf 141303419363561) (lf 286727) (lf 286727)) (node (lf 6644080675) (lf 3473779) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 12765570287405265141786)) (node (node (lf 1433745) (lf 141304224751857) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678565896) (lf 1105937) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644359235) (lf 69825364451415)) (node (node (lf 30238650343447) (lf 3309861) (lf 30238650343447) (lf 30238650343447)) (node (lf 7583703081) (lf 100065759117336) (lf 7583703081) (lf 7583703081)) (lf 14698520779) (lf 128108474425509)) (node (node (lf 981886983952621714) (lf 3391821) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7010591510958326464662) (lf 136353669906516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5839167571) (lf 129757540335786))) (node (node (node (lf 1089541) (lf 811091) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 3473789) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 1810525)) (node (node (lf 1450129) (lf 3326211) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 14630469639) (lf 7315234859) (lf 7315234859)) (lf 11953868503918561476612) (lf 53332690051105)) (node (node (lf 1253401) (lf 3522863) (lf 1253401) (lf 1253401)) (node (lf 92484965266054652776169490) (lf 704552) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 100344827939109294114947140) (lf 13208337187768711561254)) (node (node (lf 10805813397) (lf 3227993) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136281) (lf 138553095848026) (lf 66524279136281) (lf 66524279136281)) (lf 5704933445) (lf 16175177901))) (node (node (node (lf 1368199) (lf 206716307046456) (lf 1368199) (lf 1368199)) (node (lf 1026919682161262724) (lf 10200743941) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 8523341871) (lf 68725718556701)) (node (node (lf 10403111059) (lf 3293453) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 10200743953) (lf 15906349229) (lf 15906349229)) (lf 12027664488512300269574) (lf 9445746397716005126304)) (node (node (lf 101715094446217) (lf 3424567) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363446580124630417428) (lf 126455917625396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449747535) (lf 62129454243941)) (node (node (lf 6375596055) (lf 3162467) (lf 6375596055) (lf 6375596055)) (node (lf 136351858475188) (lf 15436071014) (lf 136351858475188) (lf 136351858475188)) (lf 117112082825364) (lf 62129856897103))) (node (node (node (lf 1286277) (lf 1711436585126035516) (lf 1286277) (lf 1286277)) (node (lf 127005875364007) (lf 15033171973) (lf 127005875364007) (lf 127005875364007)) (lf 4228358193) (lf 139103322218701)) (node (node (lf 99516071190675) (lf 3277079) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 15033171985) (lf 12819243183) (lf 12819243183)) (lf 127557309087940) (lf 15504007331)) (node (node (lf 10404224882845128286226) (lf 3522881) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 116560715481146) (lf 1499191) (lf 1499191)) (lf 16040845519) (lf 136905372803301)) (node (node (lf 2214846489) (lf 3309933) (lf 2214846489) (lf 2214846489)) (lf 103916399583387) (lf 8120885273) (lf 1080995317645164718)))) (node (node (node (node (lf 548899) (lf 141303419347177) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 3408249) (lf 3422904355) (lf 3422904355)) (lf 4094074925) (lf 121510733439179)) (node (node (lf 1695879) (lf 141304157634800) (lf 1695879) (lf 1695879)) (node (lf 11745468587) (lf 327687) (lf 11745468587) (lf 11745468587)) (lf 13624713411) (lf 69825364418639)) (node (node (lf 47832446984211) (lf 3309863) (lf 47832446984211) (lf 47832446984211)) (node (lf 1080961229026328720) (lf 119856968712216) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14698504387) (lf 130307497435301)) (node (node (lf 4093878299) (lf 3244369) (lf 4093878299) (lf 4093878299)) (node (lf 9076653869361651826838) (lf 15033172054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6107619411) (lf 62129722662989))) (node (node (node (lf 565253) (lf 2023651) (lf 565253) (lf 565253)) (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429913260) (lf 53332555816989)) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 15301640199) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 6510321697)) (node (node (lf 2214797335) (lf 3162419) (lf 2214797335) (lf 2214797335)) (node (lf 12148170899) (lf 15435874344) (lf 12148170899) (lf 12148170899)) (lf 15906480331) (lf 135805726957799)) (node (node (lf 14832345237) (lf 3490139) (lf 14832345237) (lf 14832345237)) (node (lf 31339638497305) (lf 131956428636256) (lf 31339638497305) (lf 31339638497305)) (lf 6241820741) (lf 16980484301))) (node (node (node (lf 684626317392527492) (lf 141303956185273) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56627600613411) (lf 12080021509) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705591) (lf 123709890978005)) (node (node (lf 14161240211) (lf 3244303) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 12080021521) (lf 3288719399) (lf 3288719399)) (lf 15503777987) (lf 6913040483)) (node (node (lf 828746454143238280) (lf 3359035) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973740197) (lf 12080627764) (lf 101716973740197) (lf 101716973740197)) (lf 7449731143) (lf 62129454243881)) (node (node (lf 10805829783) (lf 3391845) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399027) (lf 138555109113976) (lf 34638710399027) (lf 34638710399027)) (lf 6376054855) (lf 69826438291535))) (node (node (node (lf 1679517) (lf 140754468831452) (lf 1679517) (lf 1679517)) (node (lf 1035927981531652230) (lf 15435874309) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1441185969646010416) (lf 9298167940976811344076)) (node (node (lf 117110136283283) (lf 3244315) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 15435874321) (lf 16040452267) (lf 16040452267)) (lf 127557309071496) (lf 59930430972003)) (node (node (lf 120407194837147) (lf 3457347) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437233557518980268054) (lf 125356808634426) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 62128917192781) (lf 1117024664621465828)) (node (node (lf 6509830169) (lf 3285391) (lf 6509830169) (lf 6509830169)) (lf 102816351084699) (lf 8120967193) (lf 62129856946225)))) (node (node (node (node (lf 1597573) (lf 141303419314385) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 3506553) (lf 12013838499) (lf 12013838499)) (lf 8389107741) (lf 122610245066907)) (node (node (lf 927837191354318982) (lf 3162371) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 12214255623) (lf 102816082649251) (lf 102816082649251)) (lf 14161600707) (lf 123710025195679)) (node (node (lf 87421443301523) (lf 3424553) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959857203) (lf 131951596797976) (lf 3959857203) (lf 3959857203)) (lf 6241755211) (lf 1062975421309026468)) (node (node (lf 6241394717) (lf 3490133) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813353) (lf 16643981398) (lf 31339772813353) (lf 31339772813353)) (lf 6107586579) (lf 68726792429645))) (node (node (node (lf 1613957) (lf 1859763) (lf 1613957) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 3506559) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 68725718605901)) (node (node (lf 5570224147) (lf 3178761) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 16107044871) (lf 11611234469) (lf 11611234469)) (lf 15369609413) (lf 141302345490653)) (node (node (lf 1677893641) (lf 3375413) (lf 1677893641) (lf 1677893641)) (node (lf 12550824099) (lf 1032232) (lf 12550824099) (lf 12550824099)) (lf 14832738501) (lf 135805726941351)) (node (node (lf 2214846491) (lf 3277151) (lf 2214846491) (lf 2214846491)) (node (lf 8120639529) (lf 126459138850916) (lf 8120639529) (lf 8120639529)) (lf 12544200348022960848916) (lf 132507057823917))) (node (node (node (lf 368645) (lf 136905708339384) (lf 368645) (lf 368645)) (node (lf 56628540137507) (lf 12482723845) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672799) (lf 121510733455565)) (node (node (lf 29139004465171) (lf 3391763) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243499) (lf 12482723857) (lf 4228243499) (lf 4228243499)) (lf 14027382981) (lf 6913024035)) (node (node (lf 32437673631771) (lf 3522875) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447573) (lf 119858981978166) (lf 103916265447573) (lf 103916265447573)) (lf 14027448519) (lf 66527500738601)) (node (node (lf 12819095707) (lf 3359079) (lf 12819095707) (lf 12819095707)) (lf 11584834534455803985946) (lf 52232641470487) (lf 13503584176538181550126))) (node (node (node (lf 385041) (lf 1153060608667254972) (lf 385041) (lf 385041)) (node (lf 31339370061861) (lf 16643981317) (lf 31339370061861) (lf 31339370061861)) (lf 1441184869865881632) (lf 9298154428528259072156)) (node (node (lf 117110136348821) (lf 3522847) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 16643981329) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 50033081278531) (lf 59930162274341)) (node (node (lf 102815008776339) (lf 3293509) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091751) (lf 138550948364346) (lf 105015777091751) (lf 105015777091751)) (lf 16174948559) (lf 15906463915)) (node (node (lf 123705863938201) (lf 3408241) (lf 123705863938201) (lf 123705863938201)) (lf 846779546229620890) (lf 52233044189259) (lf 111225344864161882050265136)))) (node (node (node (node (lf 1335443) (lf 8892402629997261095088) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 3375485) (lf 15235080355) (lf 15235080355)) (lf 103916399665325) (lf 999920078253867162)) (node (node (lf 401425) (lf 3227907) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 14227767303) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 122610177917086)) (node (node (lf 711652314142883974) (lf 3195179) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3691405347) (lf 12080021544) (lf 3691405347) (lf 3691405347)) (lf 7315529805) (lf 61029808365607)) (node (node (lf 10805813403) (lf 3473751) (lf 10805813403) (lf 10805813403)) (node (lf 3825655833) (lf 125358956118106) (lf 3825655833) (lf 3825655833)) (lf 14698569923) (lf 13429788191944442740780))) (node (node (node (lf 319495) (lf 16712130743) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 1089543) (lf 125906229436579) (lf 125906229436579)) (lf 8523341883) (lf 53332555767837)) (node (node (lf 10134659219) (lf 3178765) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 16912449543) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 141302345375905)) (node (node (lf 84122774184073) (lf 3506485) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661834773) (lf 12080300084) (lf 33538661834773) (lf 33538661834773)) (lf 1695823) (lf 8781695141208057757862)) (node (node (lf 2080595991) (lf 3408225) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297269) (lf 15301853284) (lf 136901614297269) (lf 136901614297269)) (lf 121510330671253) (lf 139104127590573))) (node (node (node (lf 9887797121271134814212) (lf 208915598770268) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 88859811120685952352403462) (lf 704517) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015844192414) (lf 139103053766813)) (node (node (lf 46732801187861) (lf 3277077) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 704529) (lf 7449600047) (lf 7449600047)) (lf 14027382921) (lf 15369789635)) (node (node (lf 32437673615379) (lf 3408193) (lf 32437673615379) (lf 32437673615379)) (node (lf 846777897163571348) (lf 131953610063926) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966972619) (lf 15638257893)) (node (node (lf 14966841503) (lf 3506535) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 8120885333) (lf 132507192058063))) (node (node (node (lf 647199) (lf 210015244501054) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582308) (lf 1032197) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5570601027) (lf 69825498701915)) (node (node (lf 7822230220957683957892) (lf 3293473) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583703087) (lf 1032209) (lf 7583703087) (lf 7583703087)) (lf 120410416455883) (lf 13134568224772871192612)) (node (node (lf 837756402579759250) (lf 3342663) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 135802102669479) (lf 123159530176596) (lf 135802102669479) (lf 135802102669479)) (lf 132506252353741) (lf 15235375275)) (node (node (lf 1335331) (lf 3539313) (lf 1335331) (lf 1335331)) (lf 4094124077) (lf 12765570287955625001034) (lf 132507192107241))))) (node (node (node (node (node (lf 548871) (lf 132507192074449) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 3539315) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 122610379350227)) (node (node (lf 1695889) (lf 141304224751841) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 1187975) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 52232909938719)) (node (node (lf 47830836387863) (lf 3162407) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494582086001678942224) (lf 102264782405656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416439491) (lf 130307766132933)) (node (node (lf 1286173) (lf 3457359) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925158) (lf 138552693194836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6107603027) (lf 130857051963562))) (node (node (node (lf 73733) (lf 811059) (lf 73733) (lf 73733)) (node (lf 29139809902627) (lf 3506557) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 53332555817045)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 14630838362) (lf 3288703013) (lf 3288703013)) (lf 13758931139) (lf 6510338081)) (node (node (lf 18143619768341) (lf 3178801) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 14630469672) (lf 12282405043) (lf 12282405043)) (lf 14027432139) (lf 13208364209916567142438)) (node (node (lf 12684894365) (lf 3359067) (lf 12684894365) (lf 12684894365)) (node (lf 3825639465) (lf 14630764634) (lf 3825639465) (lf 3825639465)) (lf 5704933397) (lf 16980484325))) (node (node (node (lf 1630343) (lf 141303956300009) (lf 1630343) (lf 1630343)) (node (lf 1026919682631049348) (lf 10201636888) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8523341855) (lf 105180088500219139439820828)) (node (node (lf 12013723795) (lf 3326221) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 10201735192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027736546106338197510) (lf 1153045214564843680)) (node (node (lf 101715631349897) (lf 3473719) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464594523139899412) (lf 131953475846196) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5302214727) (lf 66527500755045)) (node (node (lf 6375858207) (lf 3195235) (lf 6375858207) (lf 6375858207)) (node (lf 136351858475160) (lf 136355548954736) (lf 136351858475160) (lf 136351858475160)) (lf 990909030104334484) (lf 62129856897071))) (node (node (node (lf 1417349) (lf 141304224653533) (lf 1417349) (lf 1417349)) (node (lf 819750800901554310) (lf 15033475168) (lf 819750800901554310) (lf 819750800901554310)) (lf 4228358177) (lf 139103322218653)) (node (node (lf 117108257235091) (lf 3490073) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 15033573472) (lf 16040468655) (lf 16040468655)) (lf 114362498449544) (lf 1859779)) (node (node (lf 10404368998033204142098) (lf 3547567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772796967) (lf 12482953274) (lf 31339772796967) (lf 31339772796967)) (lf 8781650092566125297862) (lf 16175145189)) (node (node (lf 6509830175) (lf 3342701) (lf 6509830175) (lf 6509830175)) (lf 105015911276715) (lf 8120967253) (lf 1974385)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057856721) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644129827) (lf 3424633) (lf 6644129827) (lf 6644129827)) (lf 4094074909) (lf 121510733439131)) (node (node (lf 1433759) (lf 141304157634784) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 1105960) (lf 102815948431523) (lf 102815948431523)) (lf 14161584323) (lf 69825364418591)) (node (node (lf 47832447049751) (lf 3326247) (lf 47832447049751) (lf 47832447049751)) (node (lf 131953275027600) (lf 123155503644696) (lf 131953275027600) (lf 131953275027600)) (lf 981897982156300482) (lf 1062977070778040516)) (node (node (lf 6241361947) (lf 3342673) (lf 6241361947) (lf 6241361947)) (node (lf 9076653868811560468630) (lf 15301640278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 5839151171) (lf 62129722662957))) (node (node (node (lf 1122437) (lf 2023635) (lf 1122437) (lf 1122437)) (node (lf 55528357437477) (lf 3408255) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429913244) (lf 51133398294605)) (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 15301927012) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 53332555735073)) (node (node (lf 3825410071) (lf 3227955) (lf 3825410071) (lf 3825410071)) (node (lf 12550856883) (lf 16107044904) (lf 12550856883) (lf 12550856883)) (lf 14027432133) (lf 131407277777095)) (node (node (lf 14832607389) (lf 3178845) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119913) (lf 136354475212896) (lf 66524279119913) (lf 66524279119913)) (lf 6241820693) (lf 16980484269))) (node (node (node (lf 237585) (lf 140754200477928) (lf 237585) (lf 237585)) (node (lf 30239724216359) (lf 12080685108) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705583) (lf 123709890977997)) (node (node (lf 7748434236364146507923) (lf 3260687) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 12080783412) (lf 4228259887) (lf 4228259887)) (lf 15503843527) (lf 6778806339)) (node (node (lf 828750302635278472) (lf 3391803) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101716973740181) (lf 102266795671606) (lf 101716973740181) (lf 101716973740181)) (lf 7449862223) (lf 66527500754985)) (node (node (lf 12819112095) (lf 3424613) (lf 12819112095) (lf 12819112095)) (node (lf 34638576115739) (lf 16644030584) (lf 34638576115739) (lf 34638576115739)) (lf 6376054807) (lf 69826438291503))) (node (node (node (lf 1679533) (lf 140754468831420) (lf 1679533) (lf 1679533)) (node (lf 26940786663461) (lf 15436128358) (lf 26940786663461) (lf 26940786663461)) (lf 1441185969646010400) (lf 8265136760400524181660)) (node (node (lf 99516339658901) (lf 3277083) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 15436226662) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 57731139264549)) (node (node (lf 102814874558611) (lf 3178821) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835849238) (lf 126456320278586) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 12396644407632502292496) (lf 16040960203)) (node (node (lf 87046200935750735069642768) (lf 3309935) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844221098) (lf 1549291054145634328) (lf 62129856913457)))) (node (node (node (node (lf 1204359) (lf 141303419314353) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 3539321) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 122610245001371)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 11745452195) (lf 12214919222) (lf 11745452195) (lf 11745452195)) (lf 15235342531) (lf 123160269373646)) (node (node (lf 100615582834835) (lf 3457321) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187619) (lf 136349643374616) (lf 3557187619) (lf 3557187619)) (lf 7315497035) (lf 1062977070777794724)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (node (lf 31339772813337) (lf 16912449622) (lf 31339772813337) (lf 31339772813337)) (lf 14698586323) (lf 68726792429613))) (node (node (node (lf 1105927) (lf 1728691) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 3539327) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341815) (lf 68725718605853)) (node (node (lf 3422773267) (lf 3211529) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 16107233392) (lf 12684992683) (lf 12684992683)) (lf 15369674949) (lf 141302345490641)) (node (node (lf 3825410069) (lf 3391797) (lf 3825410069) (lf 3825410069)) (node (lf 12550824083) (lf 100067638165556) (lf 12550824083) (lf 12550824083)) (lf 15906480325) (lf 131407143297191)) (node (node (lf 2214846487) (lf 3318163) (lf 2214846487) (lf 2214846487)) (node (lf 8120639513) (lf 131956697071716) (lf 8120639513) (lf 8120639513)) (lf 121510330785989) (lf 139104396091597))) (node (node (node (lf 368669) (lf 140754200363192) (lf 368669) (lf 368669)) (node (lf 56628540203047) (lf 12483338298) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309487) (lf 139103053766869)) (node (node (lf 46732801122323) (lf 3178773) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 12483436602) (lf 7449468971) (lf 7449468971)) (lf 15637995717) (lf 13060754226330580041762)) (node (node (lf 50029859676187) (lf 3277117) (lf 50029859676187) (lf 50029859676187)) (node (lf 101716973625493) (lf 123157516910646) (lf 101716973625493) (lf 101716973625493)) (lf 14966989007) (lf 66528037642281)) (node (node (lf 14966579355) (lf 3408231) (lf 14966579355) (lf 14966579355)) (lf 11584825526706189451290) (lf 52232641372183) (lf 16175194343))) (node (node (node (lf 647185) (lf 69826438225983) (lf 647185) (lf 647185)) (node (lf 57727649128485) (lf 16644087928) (lf 57727649128485) (lf 57727649128485)) (lf 1597507) (lf 9298167940976408625308)) (node (node (lf 6641530511650192507012) (lf 3178785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 16644186232) (lf 1450033) (lf 1450033)) (lf 1486230763086635074) (lf 13134568226422340206660)) (node (node (lf 120407194820755) (lf 3342661) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091735) (lf 12483280954) (lf 105015777091735) (lf 105015777091735)) (lf 132506252353743) (lf 16040878283)) (node (node (lf 725166411895472272) (lf 3441009) (lf 725166411895472272) (lf 725166411895472272)) (lf 855786745484361882) (lf 52233044189211) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597587) (lf 9445818464107209818288) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 3391869) (lf 12013887651) (lf 12013887651)) (lf 103916399665309) (lf 999920078253801626)) (node (node (lf 663569) (lf 3260675) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 14228185172) (lf 1417261) (lf 1417261)) (lf 55530505150531) (lf 1843297)) (node (node (lf 819738705199775878) (lf 3244331) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3691405331) (lf 12214255656) (lf 3691405331) (lf 3691405331)) (lf 6241755205) (lf 56631493189671)) (node (node (lf 10537361557) (lf 3490135) (lf 10537361557) (lf 10537361557)) (node (lf 8120639543) (lf 126458467762266) (lf 8120639543) (lf 8120639543)) (lf 14698569875) (lf 16175177957))) (node (node (node (lf 581639) (lf 16577781943) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 1187845) (lf 125906229502117) (lf 125906229502117)) (lf 4228309039) (lf 68725987057741)) (node (node (lf 10403094675) (lf 3195149) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 16912539772) (lf 15906250925) (lf 15906250925)) (lf 56630151012419) (lf 1153045214564942032)) (node (node (lf 101715094462613) (lf 3522869) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140480991253) (lf 119858847760436) (lf 29140480991253) (lf 29140480991253)) (lf 5436465227) (lf 9076843046387410583718)) (node (node (lf 4228112411) (lf 3473761) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297241) (lf 131956831289446) (lf 136901614297241) (lf 136901614297241)) (lf 120960574963908) (lf 9298240007367613317292))) (node (node (node (lf 1286289) (lf 208915598770236) (lf 1286289) (lf 1286289)) (node (lf 100617059360931) (lf 1089622) (lf 100617059360931) (lf 100617059360931)) (lf 105015844126878) (lf 123709890928845)) (node (node (lf 83417800140907063963435012) (lf 3162391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91277957943850287122169894) (lf 1187926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15638077637) (lf 15369789603)) (node (node (lf 50029859659795) (lf 3440961) (lf 50029859659795) (lf 50029859659795)) (node (lf 828761849185206420) (lf 136351656640566) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040714443) (lf 136905372803303)) (node (node (lf 8191210140627843104918) (lf 3539303) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 5839167513) (lf 132507192058031))) (node (node (node (lf 647215) (lf 1720444884026638398) (lf 647215) (lf 647215)) (node (lf 89464347790445215167578120) (lf 1089662) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 6644342851) (lf 69825498701911)) (node (node (lf 1237015) (lf 3178789) (lf 1237015) (lf 1237015)) (node (lf 3288703017) (lf 1187966) (lf 3288703017) (lf 3288703017)) (lf 13893214411) (lf 13134568226422339960868)) (node (node (lf 981871590655615122) (lf 3162443) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 125358553464916) (lf 105015642742935) (lf 105015642742935)) (lf 16175079633) (lf 130857723248842)) (node (node (lf 2617548835) (lf 3359091) (lf 2617548835) (lf 2617548835)) (lf 4094124061) (lf 12765570287955625000986) (lf 141303419363565))))))
set_option maxRecDepth 524288 in
private def p2471306 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c453e8cd1086a110c21e8a5114aa20f466a4d5b916628ac6894d519ab2356c528883d10aa1d0c3b587690ec629245388a6914da324468a8d509ab731bc526802b00520c4c1a28935116628ac6ab8a7c9ab331bc526812f148a00ac01483bf109221345288a4906260d1449a88b313fe28ac53e8ceb0886175465a887b1056092412987c10d961cec5364d578cfe33aa6aacca3069133ae221887c99a728444cd4997945a265a637c12f148a334c6378a7c99a70f044298857107a20ec5288a6d19d6334a637c12f148a0f0407f8c6f14a220f463c88550492334a637ca5d0b9e00ac013844310fa28ac459891118de1d0c5248ce599ca0a02637c911025e29141e08855107629b46378a590bb629944458a711492354601580270e9a3542637c831147e00940798c6f06ba354e160835e9aa30c141424d3398e2272a669c7430ed21d8c6998cd29a9f353c5364d3394da34cc5344d4f992229a26a6c7a110d9352e36d88389a931e7c3884d4788020f4a682c5431a0935162de83609a8722c450b48d39372229e04088a711a5350641e88529a7f101c1e94d3d906a1e0269dc17b0c4534e618983449a6f0ef442a412f825a04bc52e4d35884221ca699cd15192134c60bd83f69a5f1ecc038491991622462696c7cd10f134ae50889149a53347c4304d2793961bea692c68111013246016802b1921348e3d88d21896e1c3a67fc7b719fd347e5f989389a3b1f0c68dc6cd0e41346636687249a2f1b343e187450e45344e33f887c825f042452880ff005600a42f285e30b9e04bc53a8a651a2e221c4458d1314f229c421a8ccb149a10441a48937149222a4182895d08e9345e41e802d0056009c42787430ed61d8c3b48a4914e229b453483050d9a0a1437d8d159a02244a689c88b14e229f443e8a2b1166256c2398305149126ee43c8c9d1375344617780949a1f1d944274d0d8ebe213a685c3bd10a53426681895c9a0f16d452c4d058a8a21e2669c02b004e1d0c6694d03944224da678ccf110f1340651089cc99ff1ee40384cfd98122442473c9c311cd33ee5f787c3194133e6676884499ef1dac4274cf58cbe33ce25985be92832504516895a915722ac5074cf1993e2fba677c92711d328644744ced941e28444af4ceb84a62922674c1dd08c1339e43e854f10f5232e0408167119623ae50d88ea99cb1d0c015802704a60a1453683050ebe29c2671c78b0e8a31aa670ccd91269337e286862099bb327c43e4cdb8f9221e266cc8b3145621f266bc42107e13356197838899a70a045244cd1805600a42088349126a24dc49c88b3115222ac515895d144621ec23687ed10bd333e50989db0e45333625c8070999720f419383bd071133262008860998f22b448b4cc5905624d451689fe998712b42df4cc18f7a01c265fc935197b22cc51588789977218465cca0d196f288450f4cb5805600a4189834506d232ce6048934996319f443e4c8f991e245a657c7c10e7532ae2cb8caa995b14343114cab8c9a1872654c8b1127d329e4598a2b10f532965068a21126e0d124cac8af1329264651089909947310449d4ca190f6327e5058c9d945a28aa64dc78b14d132666388a0a992f283c50889f6992b22840b34c938c562182648c6cd0df5323e4fd8a12991b225c48d828899170ccc1988022921728244854c898fae1cea643c3d1129b22cc4a64c85805600a41a24c83896e13b2640c75b109d31fe3d3886e98fb23344bdca0912f531ee04088cb113624741444c4f8c4a17f2490cc4f126d228647788a112420a2263cc327107a0ef41c54c779116213a63ac9ed124131ce18a8407068131c651689d498df20c441785c30b8a0d740d78c6d8a6a01c2635c6cd0df131a60d786730a5614e43c24c558a563152633c313145628c445988ab126a256c4a2834308de049c1b54c658e261c4429b87b500e1316e2b18c5a98c70a6c3c34c618fae1e1a62fc22506c1317641d883898b70bcc04a4c598dca008a62bc52d0c413156296886c87c720dc1f1861c98a71b7c41c4c51939a313e5108a0c989b043c0868bfa98970da4391894713b727ec4ed4c49844a1c52063c0c71071311e0d783f0988b0fc40ee861c988705ec30e4c41915a274261fc10906d530f61298368987714e43bf4c398ee620e261bc8a9126e0d0a61ac6e1107130ce416877e986322640074c2f84821c52616c743109d30ae2cf859d004530a632d8070984f10946014c25866a0cdc0114c238f021e1c162852d00e1308624e85c4983f0bbc1114c1d919622fe02e889b117d306e44b80d7183322540074c178dce14343c24c158dce1ba40114c1381ba3046007805d112a286445e4c0f801e262450c8894981b0da4605ca0b181328b44a04c078ea21be2602c8c914322622601c7af0f5a01c2600c44d10f52ffe3c58bfd8822217a5fdc25504ae2fe600780811132286c4654bf7919602025fac85d17e722ac5114bf1892212343bf4bef8e9621125f6c75110892fae25b871297d303cc2e24be7968a1d2c5a34be5873e0ed458f4be397021d2c5c14be197aa2f7e25b85be97bb0e7c1d58b3697b72f6c5dc8bc10e8a2f1a5edcbdb176a1d2c5db4bdb8e8e1d445df4bd9971e17845d44bd597aa2f5c5bc85e116f92f5e2f385dd17192f565c28b950bb62eba5e9c031017e067c0be808300e1) (ReplayFast.packedGroup 6 0x5fc6e1801f0a1e1b6c3bf88390f3e20f44464ddf9cb2377c57987671bfd377e72e8af71bbe19847314dfb993e21126edc6850b1a28345078a0b1442284451689a91462376a6efcaff1cb22b8c02f80630c4a2b9c3378c830e861d746ef8aee9bb7376c2ff887d0622054c21a83cf1bf5377e3e180a7014219f443c8a31145e284451089d9135212dc27384bd0e421b2c41285fd09de377a72ece591cb9399651987f91cc327ec4fc4e5f910e1b1a6e2cdc50e45397604280611486021c03187a70db61e043bf850f0042123424c829d0e1e30bc19484211072211c4374e59810a018402f8a43150e021c0318e590db6397c57b87a70fca20ec3ad870f0e22213c72e88870cde12c42db850f10721e14612829c9cbf1b6c3d38e5f15de3984731cdcb15b539863ae8d209cbf396404280870e321f9272ec08700c60084109850f0f09396645780a70146017c03187b10db639643378e5b8ece348272cc8890d8d395e21e887a9cab007401085a09ca7209c1b44c4d86d631341b448cd919a0202728c51309ed36f63e08dbc9c9f1f5c6fe49c193862702726c8370a1a305c1f686229c971934724c5dd15b5391e14d83f69c8b1e2c37b4c15950e290c60a4e4395ee178456f4e4184622b2a71fc0a301420f0470f4e3d8f121c4271dc40710c1320e05380a1190538e63a18845076a2b2a71bc76b104138d62f28ac6915322a450f885c915f22bc04380830d36193434e4e338f8621e25facbed0f162fd26cbc6cd1b2d38c66388a1c9c5f209c3914e2d90c208c4715ca2919520d02714ca2b1c4f28b44f94e258fca1dfa459cad315fe0214041846119d628ac4598a1d10c20fe42088401159e2b5c711c32907e1388605380a10e861d5427684b715d5387e07981509c3b31bc4304e1b90ba386663788789c2f029c050874309d938565fa88449c271f0c61a8aee937b32dc4de4e118b7a139a707c313068130860688c209c1b03b41b04e0b878a03cc1e34e0983da2b1a703c23118d5381611886fa9c071de41fb4e0195ae2b4c19783f09bff029c052882110ce20726fec0a7014a22143af88209bf70fc456b4df984de1fca6fbc6e115dd37d63c486f69be7131463ecc7d010137c606d83449bdf1d0c3b48aeb15961b346f6c2530e4537ae2218ceb1bd30da46f3ca311bcb28444a24de39462378650889d89bbf1e9c3bf4ddd814e02943d088229bb7269c4ff8a2b0bfa20ac43c84ef0d961f043bf4dd98dc21dfa6e2c253159531665438a430dc631626dfc3270db220e2457cadb15be36fc56d80a1115e028c6e2814f1baf2b1c2ef8ade9bab0fe44304dc5915e2b7c56d80a7014602840438a8700be290c6e486b51b8a177c563814901fa007c6ea884f1076134c2754dd5814e02840438a8700c6290c3b484bb0ec6134c2734dd384620d226e2c3c11b893746221836e9b9f0c141414dcd897a139a6e4cadb12922b7a457cadf15b622bc4a4c5db15cd22be56d8adf1b7e2b6c33c86b51b922b7c6e28acf0146028402f8a43115e045c1df80fd02a122be07f8adb15be161405380a30142020c543806314862b4c0918313003e02f40a883911b9a2524457899f0bb212f427587690976139a6e6c36b08862bfa6e4c0a30142020c5438dc91b962bdc6858121078205426e5c5dd15bd372656f8083150e02f40918dbf1a1720f46854dc7932e282a6e2c5df158d370e041805f1b8303340bf4dbf8bba2bda6dec7a1103d36ee5658db9860a1fca6dbc59f02f936d61fc88729b67314437c4db184c61d026d7c2630e7d36b632888709b5710f4658496588de22c645889649b5319fc43c4da786360daa5f9cbf3139d36961de832706b5368e31285c69b430da4137846c9b3f163c44b4d9d8212366e21b836a9b331e244394d9784a61c92618c32b065a008a44cca1b1131226e44d84a11861307660e80809b2b0c4c1b54d9383ce11042394d9181b20d0a6c7c3fb08dd36361d58d8b862a0fec1a04c19844a1e2463548bd917a01725facbf5141d225e44b8c189b1310444304d8781b60d0a6c2c0810fa223444db89ee90ff10f443f497f943225fa217c48d0a5212ea216c42f00d610b26c1c21106f60d7a6c0c5970c3935fe438886f0cd633fa6bec6cd0fae2f026bdc5330a5e1c3a6bcc7df04c21cea6bbcc550a1d35d629a84ba9ae71b643894c298cba30a26b8c4cf0e7135be41985c49adb03c433185c8922f1f5c39c48ad922e22b46b5ca131089350e079814a927f24fc6a188449ad316f42764d6790460b9c40c4d658bba29626b1c2c300e1358652c85dd14b9357e25b85c89abb11346894d59858201c26a8c6cb04921cea672c3c110a533561e0885084ff1b8439c412f825e09fc1d38a4899a331bc42e4cb587222152637cc9d143909fe0978a7504fe20f46378a5084ff29340978a75072221543a180ff0056009c6378a5118f209243b58a7114920c1413f89131152273449b4c6f873629224e8c7c3194d24de3a187690ec6353a097ca7519a231bc526812f148a00ac0148937196a20f441d8a5114da0c4c1a2893b115a274442b874319221da45344cb5825e29146378a4d10a624de0158029077e29445248313068a24dc454891319aa213c41d8a6d14fa094c2218cb499ab00ac013874319c9334653a8c6f149a03fc52e8d591aa22994443888b14f2)) (q (ReplayFast.packedGroup 6 0x1ed46974eab8df21bfc36784a493b328444ec87229d531d4c6dc4ea7863611341e94ea584c60e3a751c5970cae21c46c08ea18c360b140d08c5500e1117636c845b899e1cfa1c6c45d011e116a1c2c38d10620e1274fc4551d3b1a3c43e4daf8dca20fc6d74e13904e384c43d4e9b96522eb45d98b6b1d330c1421e846c9b830cbc41c83ef07ea11646e04e9788b2316a74ac92106813a4e335866900e13a46332866700e13a3e036806f08553a360ee845e9d170d7c1ad81ab01f13a2601a87129d0f0e6c742c31b1d0710dc1b44a01940220aa625c253189534460228d109d0300c401a85c49cff1d9438b4e7d862a0c4c5a74e7b846239ec70348c99432232273dcca3068139e63908d330ded390e01880350b8d37361a68af715be04d46e68e4b15cd37361a68e4293d328644f448b395be22cc09a4dcb8ca22f52686c0810222233c4f688e4939b0c541a048b38cae22cc56d434d826a0d3432b8adb15be22ce3288948869b2734579834d1166273e3b58d0c939b0d3457789cf1399372618287fa939b0d345778afb1166372c72c8aeb15961b343c58dcd1b92127437b89cd144227d46dc4dcd95f60d3457786251166372c7188afe9b971d0c6864dc9814e02846e64c618e8a1bda618c3570e2522ce57d88af014e028c02f80630cee22cc36349cf8f862bfa459c34d15de029c0508a87010e18944458aff15e622cc57586cd0f161d14718885d097a288c2738a11093a273c37b48b38ed213b427584ab09a50d3609a88b30cae0d346e44c2593262b7a4a2ca43150e30c2459c945069a2b9c370813510762b7c457805f14862a1c031862515f619dc2cb883918c230946458dcb15fe19fc4594c618dc20184031850d0c46372c1f68e4d18c21efa4a2c34d15ce04d456f894515f6195c4c9c5db15b525161a6805f00c6216472c8676869b1d8c370813510762b7c45780a70146028452180630c4a19443268afb15b6161457f84eb09da1334363849d0976222c5798855069a0e445118a11132616d42ef80d1158e05241df80ff128a2b4a1a6ca43150e21746c48789159e0d343884e779422264a73ac3ed107130ae50889ce869b0d3411e8c2b1071384e7098a329ce7110c7354e7187862152737c77d0c4539b618284729cd70c4c6c483931cbd39a63b288549c0b1b343a48e049c631e2c68e8e3110b9397e5118de506d5252e4b3894a9c27276c3904dfb8efa0fda6eec7c31bed372e041805f0197032c0be4dc58f4e3932645ca43150e322a6dec327107136ee3e087809153275c3c588a8943f10d42394135915e029c051805f00c604d456d866f0cea397c6e58af6826b287c3308ae7026a390a686c0a701422a1c04384eb09da12a42694a0f993e21e24cdcdfb10f904d657f8a1f0cc22b9c571867d1336283c575813515e624545158aef0d9a21e45188a1113b237746868c3915a534363a18dc4987320f467b4a2b9076343248ac0a7014a36f209acae30cfa2bac61c83f9026a2b4c2218ceb146228ac5088a2d13b2256c48a885310ae20ec57787c31bdd24561c88e1308d904d641e8d0b10a6213c5678391077e1d0c5638acb03da0c14118847512be284448a8939050a04d41a44c3995c619f4575886f0f1236ec21a8443087a38045698ad71b8620f41978c3907dd36ee7048aef0e8a1f0c43e8a3313f627e46dd4e13860a2b2a704c83b0ec6213a4cdc99b15bd35a63a28d1d1bc621f24cdce69143e19845738ae315fe19f44428af310d6029c05180a10c4a16347098a31145e28ac5088a21145a266c4d4895b0bfe054c7008e09097a176407f85e3158e053c0a4884d1ad1382605380a30142139c27585bd15960c14239884d02a23822709cae30cfa344c6ab8879087a38045698ad71b8620f41978e129cd3287c3308ae715c62bfc33e888515e6283c7348391014e028c05084e70b7a054456583b3158d39a657584bd1cd22bbc3a287c31a3a378c43c4e69872238fe41d8dd98ec6215250fca0f15c622bc05380a300be018c31286730d8e287c6ec8af69c2f2b1c71f8ace943f2b7c0518a1f072202842f28ac702a203cc1d58ace943f22bc05380a300be018c33986c7141e2b8c3128dd9143e2bda6eccdd915bd287e50f8743014e028c5718afb141e2bac05086251c2e2fd43a385bd15e62bbc27584bd15fe2b7c342858d1cce21745118a11133617642f280ff02922b1a733c0a7014a1e246edc7d71039287e45780a70146017c03186730d8e2b8c57d8a0f0c4a2b7c6ec8af7108a28345108a1f15fe2174430878907f2376a6ecc58d15f62bac030806311162bcc3df8aff0f161a1442e8a1d145a269c51585fd10f213bc3e087c31bb22bba731ccc91972211272ec7c110f538e61948d4a928b28745168a2b144628444a2844306de21ec12487c10f862bbc36d8ddf8eb61cea507caff15c6017c0318ddf0cea189471c8a0e9cb31da46414e3987f22b7c3428afb10c228745168a2b10f2320c3ae876715de37fe3e18af2941f2b7c57186850b1a22bc05380a300be018c6ef86730d8e19d457d86251bfe28c45178a111442283c50f89a90bfe054c4598cc915ae0cbc6c48acf1cb22bdc71c8c829cb320f41de885506ba0d6c2dc87051071380621a8443087a38026ffc08300be021c031887d10f233ac21a843d0f822b4c56b832f07e2) (ReplayFast.packedGroup 6 0x3cd637386e90045286e50d8f3510b93cee79c86730b7d3ce62e281ad0b7d3cde196859b10712a7e4578655153d3cd642f8407168218ac59f4f3385661e02798c5e10bda2c2a797c9fb0bc22812796c9a90c5627ea795c48d095a2afa54dc01d065a2a6a794c78b16853c9e5d78b950bc62c5a790cb41167a17845a44ea5880e1e2c5558d1f10bd39ee036817c9a3b00cc01883629587011c0228740957f1dfc53d87be95771c5451dc21314752ade3ab884495672c0c1df8b36955f1b6c3c08711043e28ea555c23118e52a9e3a28b2c95472d641df8b10953f182432c8a7b00e12a6e0768a9786be0d7416082429437286c42e4a93862a0e9c547c23106812a2e21b839b08d92a1e286849a950b1da442a4a7b8efe0ae43c34a4383da0ecc23a4a3b856a0902516c31b086e0e6c1298369144325042364a1b96d618ac5b44a19845e31aa4dfc6b3137e1fea508c3131e4128263a48e7a940f1d1468e402394e6008a502ca5f1409280e52d8a029403294c50049ff94f627fa4fdca6713f527b653b89ec93c729fc4f149c9949e27224e3ca47138d271653789c4938729ac4e149b7949626da4d6ca57135926a653189a8934f20fc75249a59486269a4acca41134901060178040806f28f401b4095804a2562026c02f0099012e04c80390095006e00d80948033006404a4017802e0252011cab700452816551802294072a7c0114a01952e008a4ffcabf004527ee555802293db2aec01149e39586008a4e4ca930045271e5458022938b2acc01149c3955e008a4dbca8f004526b654d802293532a9c01149a7950e008a4d2ca850045022e0458022811302240114047808e008a022c045004501060208022806f00dc01149599476008a046c08d0045010e021802280bb256402e400f92b2003a487c959121d02064db8080914726dc45148fd936e23f245dc9b7117523c64db88f0918727b446148a593da229244fc9ed113d24a64f6892891a32824468489d941222724cfca091349240e504890291c7282447148db9412236a45cca0911711b5e50d86d6930f286c4f149819436260248eca1b1239240650d890091b3286c46c492d943224b246aca1911a9246e50c891a920f286448348df9432237a499ca11126523ce50888f2930b288450045259442149247aca2111e902ee51080ba92db28844d4494f9442253a498ca2d1261259e51689a685bf259c16f41c992ce07224aac96712a9231e4e188c692d7270c4d649699386267a2a8c9fb0aa112264fd84889057281c4154933940620aa498c9ff105524be502882a8daf271c36b492d938a1b5a492c9c90dad15464c385508a4b2614292448992da122247ac969091123ce4b58488864b24c419248d5925a0c92468c92f0649233e499832485bf249416f41c991ea0722463c8f3039102ee46a80ba8103234404048c3919e020202ec8c700b92306460805c914b230c02e400f914a003a451c8a3001d227e44f800e913b22740074f258e963c8e3a78b2e98c71ba46314e318e8a38c2633c39718cd39e63668e7897f700f45fd4be190862f8244ac02b11293bee36d8efa9b070cc46c14e97808e3a5a22ec75d08b93a961988ea499af0ca466b4dbf907e36fa703c7491c0d35e63728d78822700ec0894307813a0c1a0f7c09b03dd038601480e0846b00ac11a4237805608da088c03b0221096e01e825a84b300f412c425d807a0972262c03f0989132601f84c8898f00fc26344a5805a12922b7c09f0add012e013804a8ae3027c2b840df8052037a6bac0351ae9134e02384d28b03029c2c040f7806203da07dc03101f503e601880f881fb00c407e430d814a0c32185c0a506150c3e052830e83ef028c0fb41fb814607ea026c0410099316e0238c5a823b010c08e41218086048208fc043023d09b6022826c84cf011413341238086048a123c033048d07e605181f884d701141354269808a09a225dc0350975090e0198242848b00cc122424180660902217c035085d225636686d30daa003c11b8895143223fa790c827063a08d437c4f1f83da0ea42374f1d835e19dc78dc06f08653c66285861a9e2f142c3c24f159c5221ea789c5650aae2082788c81b0ab2208a787c50b0dc21f843bf4f0d9a262de2785c50b0acd3c2633f8b789e0f0e5c61f4f058ee21c42781c7750c413c061a08939942224e277fc68516f53bf63d484b50e2d3bee3d4877f0a521c3a77cc1a307e13bde0eb83f09deb16345bc4ef38f461e940384ef1980621ba777c29307dd232646480809ddb13fc3bf4eeb8c823ba620c88609dcf0b7416d83689dcb1154771c68310f9036606c841906853b8614982c69dbf06641a148c580ba26dc4624edd9156211276dc7890e2927e63158b7a937f27e44fd89be9d6b3ad43f84ed98d9a2dfa44cc899001d25d64db89749a7b34f41f74973941225ca4b8ca1b12e13b5e10d821907dd3b563c48ed38db61c42768c7c11d9f1b8439d4ecd8c562172765c83b10a93b2615a83ee84ff1f0413f4ec784aa1b543914c05980a0202762c29b07dd3b0e24e86fa9d8312ac3874ebd897a3af275fcb790bca2c2275ec56909cd3aee3c5885e9c4f1e2c75b49d59c4e275275cc58d16f53ade3f98eb590be32dc4fa4eb3896a1c3a758c3f707de06846114eaf8f121fea756c7a70f0134be3c487808f6b))) (q (q (ReplayFast.packedGroup 6 0x3d9282bc5970cae170a82ac2531bd5414e36986d517f141464aa8a36a09f1d6c3b2904d97561f0c5d6504b8f4e1c52824c5e91635411e1d7901f862a407a2d5c345104a16ac37d50458f863002821ccb3152541062c4858b112d40fe2ca889ca07b10f41da899aa07719ac60150398f3601744f3503795da2ac460e5035846240c2819ca4315162c6c1df8b62a063340468186fb18420d12815d02b0e2140be2c98984a05b09441268bf8a05708946c64a0f941e2112814cd8d04ee11b2813c7130e1e40961618240a0472cc48038bc6a0430c14236501f880640761168340a0370a1414181ff04b940361828a429f5b1e9c7d68e9310d93eb63de86db10de0b0415b87150f021e14258855f1aed298e7d68a63201a40665c39017976240562ed8b96a01b40345ea5013976640465cc900f8bb62e22806c7691ac5400e24e82251ae536861c8831507960efc5aa8f61087a0fec5188a37127237944588da11399358e36d87a710da21bc38785351a4706bc3374a639f5a3e846918a6316962ccc5e887691c12400c5e18d6316c1402e6898f1f200b22c451b4d639ebe11341ca82532009298e5318a7f15fe358a804c6db0f4e1c44436886f05823a4a531cfa10796298c58e8b41167a178c58187691c12215c5a28391077e2acc1298f61087a40166f38f9e94c73e841e5831514c62ca45cd8b8d0b1a10f41fd83a710fa28c451b8939126622c44e686cb1d360894571c7b10eca1c42531c3151f42298c5928f67146228dc49c8de5116210f41fd83a708da2734182826f2009298e2f1900914c62b8c6b1c4b70ed2213c416882f0e261c3c79c87bb1ac5402618a85a30b1a10f41fd8d13146228bc51b89391266253c45883d107a6083c0ad81630ed2215c1c8846d06860b2c1508ff2a00f0c141d3846ca00b2e4c1b4876516a6400e41e884ea00328c45178a371272253c4588fff86860f4c78f846f031202b40da8ffd82ce03847fdc8db11d93fe6226836a9fef261451788789fdf235c0704fed8f4e1c3a769c7651da53fa636c875b10761ce2691cfad1fd23c846918feb979e2ecc7f2c5e11731348e7d08d23172a2c941d78f67146222ac42287430eae1d3c25b8b931fd62e42691cfe51f423fbc3658f67146222ac6918ff71fd9348e5d783af108a2adc3a18d2317593fde51b88b11fbe253c68183150b4610f41d383fb1e3e0d0c1e983d1139a11b40ad8163040208b47fac2f91fe7038464688d69fe303c42e44fe59fca2ca27f7c3151fbe26142c68b9b1fdb17845d14feb8f623f5636c870e9f5b3e847d68b2b17522d0c5de83151faa2ee47b38a31146e24e46f288b1087a0e9c1fd8f1f139a11b4137836916b22a8c6a04fd596563e4c7e3ca0b193a3d9a7d6c3cb1f5a3f547e34fe997622f347edc5e1172d3f1e7d08fc71fb63c827f3c451089e30727f2c5e116613e4e1d78f929fb73f6c7d08fe50bc22f3a7f2cce116623e8c7c9843d1ab6282a7edcfa11fb53f567d08fc71faa2e9c5938ce1167d3f8e070889f11b93f562c68fd51682178c5818e09168a1b347ec8b4d166e3f867b38fdd86363eaa7eac58d062a3f6c7ee8b351faa26147efca2f1ecd3f7618a8ce1152624d449886cd1c122f127edcbb319c22ca27ecc83d077e214a7ebc16318213f565468a49062a168c36686cf0da22cb441d843d07f6344c5188a2f146e24e44a788b107a63c7c0ad8163112e235c42980e107220d0a7e9c8db118131f60598604898f00fc22788790a9a31f42634fa99f522dea7e8cae30036005c00c89a89f9f3edc5bf4fcd926224d45494fcb860a28b27e4c31513093f1e5cc8b2519c22cf27e2c5db17513eb67d68fc396d62d947e0c5db16cd3efe7d281649f5b3eb47decb3b1f772d047dcc5db16793eb67d08fad17122dfc6708b229f5b3eb47dbcba90bb62e3a7dac44f1a19238e47188cc9f5b3eb47d9cb291f63176c5924faf866209a27d6cfa11f5a33845cc4fad8bb633845d94fab930a28ba7d4cb9b1f4f176c5c54ce1887a33845494fa591d62fda7d1c3b507562c72549c3fb15253e867d08fa317361a145c64fa38cfa19fc5c54fa197662e6433d8ba69f3f0c6c1b44f9d851a1e0a7cdcbaf0c562e8a7ccc5570ac213aa7cbc437080211b27cac29b1d613e4e4228bd90eaa3e465948f8f8bc22c927c6c56d0ad630721d2c3a5163e0ee458243a5874a0e8c5804f8b905e16f424686209f13075c0bf4f87976618ac5d34f85977a3e0e3aa8b349f031ed40388f7f89721c527bec2ed05e2088a7bdc2610e813de614d8ef30f013dde779877e9eeb024c2ae8f738f0e29ec14e4f718ec21ce27b7c5610aba126a7b6c1db02413dae0f686b29ed315842694f619ec23d9e21e887c9ecb075c0be4f63810e020c34d4f6199d62d3a744c0331d113d7e226887c9b2f2ef459a8bc51b2e2d8a7aec5650fca3d6e047869a9eb300cc018835e8d331ba419588388d2f1a6404886969eaf0234044869a9eab2014406877e9ea716647a8c6e710713d3e0ed811c9e6312a42734f279e623c9a7a6c6e30e713d2e3a9875717713d261ae83630656090a7a3cf47163e0e745804f4787660e6c5824f458b2e1b6c258850d0b8e1dfc53d86210f522f4a7a1cb3116e62d247528bb89e832ea42f68b109e7f2ea43158b9c9e7b2d645558b369e633cc45c685e5161d) (ReplayFast.packedGroup 6 0x287449c894d20ed43be2f98f0d9ffe3c32876c6810d060c5420390eb1446287449c894d193a0d0c1e983d110f6034c82f50eb8d021a0c18a84071c76217c31f8c87117e23145fb89e521d621ec5188a2f1272253c84b83d2a1d70c5420382d70f960f443cc895112722aaa643c315190d3f4e7e980e0a1d308041518288a1cf1dac5ae50e597e6217a871c22d068d3d165c2859715ee29dc5dc90d30db63d1407880e70b7e1e044f684b9052201c2870c67f1729437e41e8a84a1bb089c14450db8bc22b7286cc4b70b89435e68286b2a1ab41d45fb50d3970a43462cb85c2a19b049479350c1939a407c1138c10a14f12c42df5097862a407c1a188a5015a23bc0b34c7598ea3eee8538bb298eb0c542788407087a43045328ae518ea01ec5c685850d1e425c43e4c7598ea2ca42f990cd074e2b945328315080e433c7dd887aa19f0c5420387cb0f9e0b5c5d68bab07a21b843af895112aa24e451489cd1556217c1128e3d1751433659485f32199425e5188a2f126632dc4a78e3b10be0f443218645041e0a9484b50cd9552299457283a7218d432e18a8a23143a24e4499894d07a60f44107828900ae08b40b390c981ae0d1a863c315080e43146738fbb946228bc49c8cb7129e41f480f8e3b07a6190c7dd88e91179431618a84071186232447790c51c76217c3218645117a321e80f82a5190e24d2862c3151446287449c894d1f760f4a860c315080e18ec71d8a1d129a32741e983d110f621f46898683164a288c2f98407074e0b5c49c90c0a18703741a350c1939a407c450cfbb044e22827ddc31520fa0d0c06b816694c70a241eb44f18796298c2788acf16963eec7518b3aa17f20ec3a050bd8946307285dc67f167942e65a387c3168942ae438886f0f7a30a2571c6d10d9e2262278ca63079613c45d88ae715c63a8c5be4ae397662ca45728aa9062a17cc1e5843d07f60e9c63a89b9152627345d48225171a1614855887b146228dc49988b10d962b8c74d50aba09e400636d90aa93730e9c1fd843d062a24d4681894d193a25741e983d110f621f423781c105ae153c0c488c9114e23dc4dc81ef0bbe1a42278d00109e2405285bc5890b16226285ac67f1c6542ce24e8712a163086414e4fb588a23ed2857c91304f913c680084f114c542b663f87a70db61da44368711058230a2278c4f1214d42ae3d38710a15316145cc50a78bb62e62852c43716c54286198833313c5427604c809d0509426e1e9909382a61872846c2870f01422e16882db04f9362e23f898489e313c463a48e386d63b9c471811298eb168c5ea44f189e20e9c2788c7521160f2c84d90930cfe21dc84e8d8b12be423443883f9212b1a9c237508da12a1e2418a865d07f62824850908d19fd42761e587c110de21b41fc865d139a10ac68182bd12ba427485050a38dc21e02850c46d213f0c145c9509d8ed6206a849c4f12116362c5188f66a117422c1188f670cfe1a0c84a9092a137017c030834d085621c284ac7a7171d424e1e5886f10da1974215886f057a0fe443b867f04621f0484a8d0312ba11b45c7830521262e4a84ac86f057a0fe4116822704621f0418a85f320fa0d0c06b8b8f21262e4c18287cb08da25744a783d3192a0f42849c7651035422e84584512129422e2f9908a98eb31d48498e56a1331da442750939462362e49c8d8a98eb31d472b4fa58db61c5263ac4f121261a04341843d146224e483e82310be631d451b88b107f611bc236809b060a3e9455687b1156931d6518893920fa28bc4a7822d044e0c542f9886f07f20d0c1e983d101ae059c4778c75146e22c423682f90511424e43c8a371162424c2288928a12f323445e5095946e22c449450938be613c443c908b946228bc4a78a371162422a848c7a714d5423e3d3886ca11b28ac537508b927241f418a843d07f611b44e6834307a60f4417c82ff044e035c64a44f189e2422633f8b24a10f34241a150859806420e374863985221e02278c43d10fa420451b88b1145e253c518893907f610f45468a49159217cc4e689290c7213c2494c3fb03ce11ba31cc403062a0a8c21e83d08a4b042458044f1946224e483e8a37116228bc4a78315087a0fec7d2846d07a60f444e6834300fe02b4100816711da23bc481889d1252229411b84a1060e18e4278878d0ada1492840c391072641fe6a08b1ea0fb0c54202907b81ba0d0a7d2ca37116228bc4a78a3112720c5421e83fb07a60f441a1846d015a059c1658fa4a0f3006c00b8044a0ef0d0c0c583d2a04b1c4c3878211204941d6475891d05120f5c0568166a0e724745fb506f8db21e7c83750718db61eac38a506f8eb21c42836cd13172d41ae3d38bbca0d31e342b687f0a0bb0c5421e83fb20b924fe1188755127e2732833c1ab0b854196680906384621bfa830ca311272416e1a180d10b85400653185f320022f4482d867f172d416e59983a71ece3ffe51b88b1145e253c5188939062a10f41fd8ffea0030f2c8008aff1d462e22800d05b16463c24800505f85ae232a82ec34307a611b478f846f015a062417c80e111b62332750c87110da3a8430e5001862a17cc21e83fb074e400443e4ffd815a3ff282dc3cb1d46195c438886d058a0f2c02f842aa0b341441e94ea38cae21c443682c50b2e390c7519057035601c462a8621017e)) (q (ReplayFast.packedGroup 6 0x2fdc44b87c909ea15427f6c4b71fd93c7e21e83fb1e3d3e3e7c78be1146222ac51b88b112720ebc42283af087a40a61fd90289f272f847c985a30be62cc4892c3a71ffd448e2268c3e9f273e3c2f985a3075e3ffa5f0cbd522462ebc7b38fa117622ca432b8597075e2f848928f92a27f0fe46cc513d82b617fa28ac5ff0a2a1812891d1231ecd44ee4b68604a273075c3105137918623ea89ac33122671ba441c513184be0e1a897c19f017e03da891c67f22462e52896c19f0b8d44ae18a83fb1e3e0f4c894c94f12b9449e1188bbaa24719fc5ea9123172d302e3a78253108a302c7cf51238cfe2c9433c83af224a21143ab843d1f420c541e585970cae448c7218d810c3616fc2e1893502a614a40cf894d07a62f4c1fc806110e633fc5c951258cf20c541e58a0d1a063e84891c5970cae390c2e18d8101a2067c05f817d0686020c1fc8c0310e53b7e18a8edea1bb43741eb505f862a0d0c1e983d101ae070482f511d8f4e21ca76fc4051dbd445e29188bea20b089c1a24d91862a10146c84d47a11a0f5a278c005051104a62788129169a2d046a38b3f0c56441488d8a2ea20b2d046d58b3e9a8f04a42788b4d16822c742f99105222e28c45178a371bca378465b894f2236447459b831b089a44846a38b3ca243102442f82a507a1351e226831b0c8218fc5668a91149a22fc45e88e91236351c429885710761d0c5a2825306e2043c88183d90ba244843e787269a8f0c6c1c8836b2206351a890cbf705121f34763511d916220f47ec8b03223a214a88fc451089e2fda88ec3912225446e65b8cc8a233178c59e511782522d345a090bb1ecd44563cb8a189ff30c6c7fc5113887a3682882c1291e413eee1e883d50646059a606c74f04a630344224da1880235060f6846e9a1f2b3c00b801b00322722557caaf107131d67cf8b36825313c463a8d41166a441459a84071f0e38ec50e894d062a36845d383d302b6058c7dd8b89145222c44b38a231156379449c8bb3139a407c1a18aab044a089c5de8fe5179e3e848898d0f16c604a41b5511395fa2b0453e80e111ae23745cc8897114a1634886c4f30bf93f9642287430e9e43b45e24da197663f945e78da11636442e2f18b989a1f20f452183051a1e2f2a6d0cfd92149350663a84f11b420e448858b29164e44242268b1f1f223504598510b874e36824fcc63b13f1368663a84f11b422ca4593843d2211368663a831509e2101c6d08b9b087a442c49a8ca9129a327451483d310fa17dc71d510b887a442c20389cd203e2aac11282271752444c50dcb9b15ca29945548315080e0f2c50d8e3b0f12148c31b88c11f422e3443e858d146228bc499894f0d960f4c38881630eb622743698baaa2172e6c18a8407175e24fc5d48bd5222638ec8868935129a442a889ca1d193a44467d0887ca21b101c18a834301a2273411283cb143638ec3c48625221a21143a185c310661c42886ca0d1416253c885cc9d07a617dc43e50f78db23482876c4b71ae543ae4a790fe9b4331d4278843d20ee44245308aa515c244345d18da1126a32a464e8a2921d621f26d0d10915c22a94530907722160c5420383cb139a407c1138da1161a43b443e8a2f196e253c50d8e3b07a60f4429190f69b4344246d08a1d193a344c5c54da1a2122b845528a6120ee4184875882f1b42214a887cba3221b17845c5510b862a101c21e910914c22a945708b7b0c7638ec50e894d193a0f4443d887d19ce0b5c34190c4a21318ac33e8e3b220f31bc43e4f8b97021f0c5c14a8189ee260c02e8a81001d31d67c58b3518ea44161ca83af075a2d8c5e78fd91635440e0de80b302cd416e31285c298eb31d47c58b890b2e2cd418a84f1080e416c511893906862aac5de80d121b22e2282dcb89166a165c83f8bcf080e38ec82d893b188218945c485bf093a2f7c7048bbd1c0a2f12880c6cd0e921bea82dc62520b543c60df9096a0ff2e2418a8407127e2ef48788407127e2ef483f8b88a0b70c5482d50ff815a0f5c877c2d505113e2e63a85f309e23e2c5948b7d0b2e10f41d388cb95ca29945548315080e43bc5d790fb1446287449c894d193a0d0c1e9887b10fa339c0c580ad219e070446550fd91d6059a87dc315080e38ec42f8523190e191c0c7819907a60d0c49c89508c8f191c45289b0a1df2df418a8407127e2ea487790f1944624e41a180d121b143be5be8407127e2ea483fce3b0c4a2f7a7c5cc750be60c542788407087a43bc59190f10722422443e8a31145e24e465b894f1c760f4c1e8862502a60a1c7c78b311f162c041cb907e9f17165c42985c30b7e20b4418883b107a3e2c06880e71b0218844db90fb068d43ce00c89b6a1e329245648315080e41dc878887d146228bc49c8cb7129e27341a18e3b07a60f441518201015a18fc46288a5124623bc8798166a1e341dc5468ac9062a101c341868121e2288c50e8939129a32741a183d307a221ec056905ea1df0e9c87750fb8aba089434d8223011e09b287cc0ad01c143d600c89eca1df43bc2cb85f3062a101c83b90f520c30c542038e3b0c4a43c4830887ca1ef231487b5077862a101c83b50f7a12e248c87950f59446287449c894d193a273480f834307a60f4443d887d044e02b416b8683192943ce03d8288a1e31a8471d50ef874e43ba83bceeb1446) (q (ReplayFast.packedGroup 6 0xc541a189cd01a2089c82b8ba71abe189443390f112ba256c4b1894f12da270474d81eb02b603542a886b307a6164c2b5843908762fe274dc3a707f60c541a185a315fa2b0453e8e9b219d43c659a9033951640cc86f8b62a19f0e9c1fd89cd044e089418a8343060a259c49885ff0bfa1b2c0b184870e22430444f87430ada145c46e89bf03da038274dc0d10b0643625f0c8a11fd5286e3668bc493730b3c14148cb8b2e195c5ef48a1862a04a45f088a1155229945728b291d362ec42039161087a0e9c4658b7d143621f4673887b219e43c44dc8a23143a28a449c894d116241f41e9846f03823b4e89b81ee93732b941d38407155238ec42f86310f1226e45498c73175208947694a1b874e101c18a8a31145e28dc49c8cb7129e22c483e8e3b07a611bc3188643036a425a465c3a7087a168c50d91591195286e2d183a7087a2b94532887d19c228c45178ba9127232dc639901f21f6089411385f314354586450812917c23a6c44850f1880e0c541d690f1126a32a44a68a2907a638ec0e086312189457e47789230db6456c112834701ae16a40b3893300f6442610782889197232c2f98fa0a19324e41a1506184624324571502b8c8619147f385af08053ffe4628923080e0c548304ffd880e24d46548c9d145221e471d885f0f92190c32287931fcd3ec63c887f09d372ca45728aa9062a0f2c442843d07f60e9c74d895f12ba256c49c894f193a407c4e683d307a221f4786cce710f6089c0e082d718f522867868fb11e1a228442c8be102520f2c21e91091ffa2cbc216902b164e165c2d18a4b1596101c18a8a31145e3ffc49c8cb7129e0e441d483931c76217c1e983d116022c7c312878902a60a1c41e85c30b7e215406880f1102e0d1c11282c700e2457629486209ffb44247fe902aa19732dc4a14ffd964e165c5248ac9080e0c545188a2f127232dc4a78e3b1dd6217c1e983d12242189431f87890f16054c14388c1114a2cac48188ef0db61e046c086210abe3ff40b38009015a08dc1a34ffd83661a6a786c8a1080e0c547fe843d22123c3431d8e3b143a253464e83d310fa344c673887b0382432a786d109074e3c32865caa115ba0c5450e894d07a20b5c1e98a231272453404088c317ee248c47790cb0b1642dc0b382272185456e3b48710a2af347c71d5125907a4542878c3ad1b0d437631d8b78a0ef347c1a1506198e643c486e4ffd9142101c18a85a3224a19f4341843d22b2455c1d3907720c2288c50e8939129a0d0c7fe83d2a2af0eb48ab9060a2b3165c7d05157875a28a44588da0a2ab20f48a9c3bf22a31dac42a51258b4610f4884912510f93fce3c9878b1fe622fa8a7c3010f261fca8a6c02900560d1a8a5c7430e9a3fd442a51499cc21fda89eccd30bb1131e43e84511ebe131c7da85d8a2572f7c55650a3850e1f043e58289124623148518aeca223027c7c6505b93ca1e627fac83b107a2d6a7f9ca690eb629b278fc0d120b522864508f1f1f633ec45914f1f914242242d188a117c22ccc21e831510fa28c45178a37127222c478f8b011fea2c9c7f99111163d3fce18a83fb087a253c1e9816302b60f441c98deb139a0d0c169820705463fca888c83d077e37645428b2d16562c94366906d8b1a26127faca3711623c7c580831507f610f4517894f07a6054c2d185f30b2e195c7ff86210b8616fc1c9848d01ce2c7c4db883d226922865f081291fea228480ad015170d36ae2c28b9691430c5444288a11b5610f41fd83a7060a11b44af895d12b624e44a78c9d0686273480f83d310fa21ec673818b044e070433e87cb154a2b8486a4dab862a2e0c5d08dab0cfa161c313843d07f628bc6708985129e25b45db86cb07a217f414384ef0f4e1e12450c5f320da28c45178a37129e22c48a38939062a2e0c21e83fb074e24a423689cd07a60f4480f82f9114141b62f9831520da3d9c341843d07f60e9c182887b08da1f2c4af895d1272253c80f8343139a0f4c1e880ad0316089c64a506d887a344c5c94ff5862a168c8369111174a19f421e83fb074e21f45188a2f146e24e44a788b1139a0d0c80f83d107a63c7c236822702b6058c7fa51118b4644ac8888a31145e28dc49c88b12279451e21e900787f6401a89ec94f062a10f41fd83a708de11b41a189cd07a60f4480f81eb05f202b489e5111887a44426d5cdab174144ae0948be1225628dc4588f1ea2570eb4442843d062a21f443d8ce70cfa1a0c5528ae117420fec78f912b0f96257c461893911de36441a180d302cd4216370883d109a1cec1b9826310723d4c2cd8044a0db168c2f9843d210a44948365085887a17cc2d19085224a21ea842c5f30b460f2c3e091250b2e195c721887d0cf2186c6c085c30b7e14a4246912f01e2039c5e9817d00c2421404450e39eca1882201c3150806438a8a2c3f9068544e689c861aa2871e7c3874be197c204a442c888ea057344c5924f8f997238ea5f0cbe1146224e44558f8f17622ca45d783af108a1d0c3aa874f0eae2ea45d58bad0db21ec481551418e2a433651d8784a0bb28ec3884f8f9f1e2f527c9c59f066620e27c7cbe11f263e3c5988ba3219a0e9c57a8ab90b4628dc4588a2f129e28c449c8315203e10f41fd892920ba0f4c1e889cd068601fc0ad8163227b089c7f945518c5a44f227ac8bf117a) (ReplayFast.packedGroup 6 0x41fc4e88abd15f22f2421e83fb074e45da4e8d1a1110e19e41e5919b074e274486acd0312ba41ce21e917493a3435444389d120e62a4c5c750738d161a2480f8887062a320421e83fb22ea27344ae895b044e253c64e83d122f221ec3e1828915622bb483949d1a2ce10f48ba8c8112b627445cf50d5862a1a3c3468685154a2b8421e83fb074e45d44af895d12b624e44a78c9d139a0d0c80f83d322f2089c0c590d4a343221c33c83cb23362e848cfc685172546763698984a3371944361886d10e2069c162842aa303165c32685c291a7234c3484c819076320283fc15d01aa41fc8bf8bc8a0ff41fc8bfc3a722fd41fe4438315079610f41fd83a719c221f45db8a31146e24e46f288b1139a0d0c236826f1f3e2d745398af31fb22c5406d8b831d463eb247ec83b109d057606a869f02ba2ccc5648a8d16622cbc7d1843d11fa21f48bc887b19ce1f043e18b2d230241fc595518187f60c545f68a0d1a06253c6c683d107a608ac119918091fb0fec18a8a31145e28dc49c88ab129e22c46c6834317da0f441e9846f04020a8c0c581b5026608dc0f788fd120946664c4856ea2ef45dc8ba492f988224ba8cbc039007a2ab48cac231050145ee04f809d0ff145e622787cb10f533063dd8cc0a17742741188ae89fcb1b6c8cb48af915e465263ac031006a296c33085c8915f028c05388af0d91057606a83a718ea2f240ae843d22f131d61d38c75217645ec21e8fe4a32f00cc01a904aa32b028c05386c6a327198443851919192463e45a804aa31b17745c1518b8ade01744c751718c0a17f40b1815b0c5e3042861c07f0ade45c2202c315080a430a60dcc1b11794626251878d20c5461e25b8bdf0db21d746b99027105e084439d51859706460e2ee8b92a1ef198425b90f70b921eec3de80f100e146060e08c7aa2ff10f48ba917da00a21f27f2cca91a06285c4ae8fe4a2f742ec21e917b10f628c451b88ab11623f9655b8fe4a2f742ec21e87c10f8645e455b8bc1152641fc5dc5179942e22c48ba517792be25744ad8939129e327480f89cd1e1b0f4c78683d0a2eb0fec810516795262e7285dcbc7075e0fec814c93f176e2e4c34285dd17423a6c5c150238bca2e4a74dc64d1d3531d621e887d146228dc49c88ab11623f941d78845075e1d5c63a4fe587f6408a63ad029178d05765e68bc902530ebc55b40d5825203545a68b4102ba3f948b390bb087a2d0458e8c7510f945ce41d875f10a91ab6356846ea10b0ecc8894c75945e32dc664862b167e18ec59d85970c7e1894200885f22d628dc4588a311bc23794615843d159a29343b58bdf168616fc3cb849d117e421463a8b450e921b34880872304de09c42364c758ed61f5c63a5085887a2b3454887c118ea2d143e687cf22022fdc0f3846f04ea11c263aca4f107638fc370873b072242141248c74a2e31f2c17d8f8ca2df45948b588bd22db18fc3c8885ca2d719048b4c40b10c144c61989130a2cf057409488591121459620491638f26217a6fccd170f1637e463550cf85a20b6c1414fb993e21f420aec0d5169a2d040948b4b1fca22145a390bb02b93e36732887a82bb2c745a0815d1f7136d63128db482bb0e6c59b883d07222d0421e830510fa28dc4588a331cc228bc4a78a311bc230ac51a8acd152229346ec8a8522962d145a187c321e235a436690691a2e3aa43fc827104a21e3c2b5910108f2057459d8f8d03ce11c41ff88bd2082225c19189329f1b15ac1288f8d205a0ffc0ac832307a505765668a91149a2d042d184a5167a25bc464889703ce057408588c69f7310f443e8a3711622c74182847303ce11b41fe83ff22c228cc7308a311a56433c8b18fb91675458e1828acd152229348b187f90ada3e3445f88b700960a0c1278251156638fc5a25163860a2b345488a4d0e9a1d4c5a28b43107637643538ab30f120c6c6f587f7049e3e32867cacd1522293458e87cb0f92433c5fb9111168622fc3a9878d0ff545861d981ed08e544de1298f9ea1e31b541268722a19f1f043e18b4520ff1b843d3875d20ba1e02819c971117e08bc7554639905a18e27f2c0d51e41350689785c697c310f46a046a78eba43da06ac8a1166a03541d386a6937b0e445424963937a1aca353cb350d4e2f3c2038bb317c22ef4752823115562f2c49d8ca91a063104514895d1c76217c3128f870c761e245c4859712c62c6c6d0843716c616fc41e849d095244048508c351789258e7c38bb30c762e242cb862514fe258c2df80e7093a44045e2883b0fae1b8441c8bf10f02087c5614be197662f846548a291c7618947c3863b17123a6e2cb8bde9adf0a241e84be19766404459a86a7179e31cc1128407062a0d0c06886b092c718948688f868d631da425b8d6f0e251a9e2038bb3075e24fc2f38bbd17121a9c71d8a23127222ac63982251fc91a9e5d983af0bce2e247c3859720fd0356450812917a22f845d980d5166a22145e58305074e0fec3588d0312ba1a9c23a46b19766035459a83a707f60c541a180d12022415c7d040d5966a22145e58305074e0fec57e8a7d01aa2ef41188a930ea624ec6818e61198e25741428a4308ea07ac35887fb00961e343c788b9118110e632b85be81ab404459a888517960c141fd80d51a06257481940d5966a22145e58305074e0fec57e8ac114fa))))) (q (q (q (ReplayFast.packedGroup 6 0x24b65788a71233e43ea201d17f080512163c587fa8807101c18a8a7115e210f443e8a31145e32dc4a78e3b10be44841e983a7031e148c46289e512722aac3cc40d982ba035406c83a7087a100c2428af5157229d42038315125a1a24345899f1446287449c894d193a31cc80f83d122f2089c63d499f8d161a2420383151c7645942fb86350c6e0f4c45f895517ee28dc8bc492d8806121457a8ab914ea101c18a8ba3125a288c50e89390dae0d0c5c280d1230124b6201848515ea2ae453a84070d3e38ec42f90fb0f22191436b8935125a254e3478b94925b101c18a90c7212e41648bc46d7880e0c544a68c9d07a645e467381c1218913ce3c587f0898f1a345ca4485880e0c541d78757156e28345098a0b196e340c4a78e61193a38ec42f9165229a0d048bc8edf0f121e44113848507a221ec3e190a2890b3b7c18a8407229a21dc8bd88bd1ffe246c2fb8a628807100c5e3447f862a101c2d7834288070ebc203902884f3148c13ac8c520b503660ae8407062a035434f89d101b209d443e8a31145e24e44558cb7129e38ec42f916507a20f4c3c4879104f2063c18a8407229a0f2c6398ab7044a089c57a8f43117e22f436d898b12361c441448743218509d613a8279875e2e5213ac275146222ac55b8b9484eb254c43c8add172a1f243e1901f062a3214227844d080e1d5c55b8a0d142632dc6638e3b10be3b7c3c887ed11823f9c48580392035036606a815d13a2101c18a869f01b20ebc1d6839514ea2ae457a827510fa28c45178cd3196e253c71d885f22ca0f441e987890f221e2c143818f117e22f45dc88e111d2246c36d82790c8e440c3c085850bb21e142af8933090a083c49682890e320b243f2427999a616340b081631266044410785d9090a225a13ac0d9075e0eb458b8af5157229d420383cb04ea24d46548ffd193a28a443c8e3b10be45943e087c90c4a1e243c584f51e8a2e8a13ac44f01b20ebc1d68af5157229d41ca8407062a13cc5c28585080628c45178a3319a632dc4a78e611c76459423f86450c861f2445288c511de248c2d78631068e0c5413c822704ea0a243fc83d70a82440c2ec44038b0a0c5443c87c30f92100c06b8fb508fe288c66989330bb21214263447f9c7645944cf4403a23e101c18a8403068e089c118899f1c76288c73b89330b6a11fc36b499f8c8a190c7f344f381b20ebc1d68af5157229d420383150d3e168c2798ba30b1a267c5188a2f126632dc4a786cb1c76217c8b286350c6e1e243c588bd114a2ee448d88dd1f1e0d1c070800921fd3e3e1128d47896e1c524cfc44f08a221e43e488cd133e17c227ac6350c6e3f9a279c3af230203441a382311d362ee206cc407062a254c1a180d909e621f45188a2f115632dc55b8e3b0b5e2e12279d0751a8e163427a84f3146228bc4558cb7156e38ec3188b8489eb2bd456c8ab70c623e3a279c8790f9231cc113901f062a101c1a18c851d4a447c27a8ab7170a41f406b86311fce226471d84f31dbb28744b385fc89eb21e43e4911f123a1f0c2278451062a101c1a18c85141a284c65b89851c76217c36b84851dbe18d43f590eb09e9351e227901f062a32146a38a31145e22ac65b894f156e38ec57a8b850c8a190c7ff4d47889e1134228907510f23b743e18d46a0eb2ae4815c5dd1539351e6398227203e2bd48868ab704ba28346a389089dbb21e43e4844f08a231cc113901f062a101c1a18c85223e351c5068ab7170a41f481590751c76371e4aa8a289a8f0c542038343196e253c71d8edf20e9254e2038315079624d4654894d193a28a450b887d10f238ec42f9165156e1f043e487890f2229d455c8af51e861b6c7f3818f1a8d03662038315079632141a180d12302036443e8a31145e22ac65b894f156e38ec42f83d107a62ae457a8f431746189476f86350f120a1c0b185f90b86172486089331066166425c86d30f0a1e045e087e10a1d036618a8407068603441e580d9146228bc4558cb7156e38ec7a186251abd0366227844d18e6089c80f8315080e0d0c2d18ea510f21f0c3e480d91dba16344a9890904ba443488f803f00762ae42ec8dc7156d443604c809d15ea1d5c55b8c8f0505254e46c891d051242041eb895112a624cc4b586d7090e1812840c16302b6038276ecc73044e407c18a840706862e8c76e8ab71dbe3e3a06cc8790f92113c2288c73044e407c18a84070686321406c80d31dba16348408a23143a22ac4b38ab715722bd44668fe7113a18d48865081862a03643e487c3080e407c6428ea51c76217c31a878921022ab45748fe6a103407c2278451062a321435390369dbb113c2288ba3154a2b8455b911f141a253c83a49d1978e2e4c8c683af080e24fc5db89d1075e24d46548c9d1452285c43c8e3b108a1f04312874f230e2efa4e8c3af080e24fc5db831518e60d0c11280d1096e17242e28625106638ec3898a230e863b720aec0d502ba274459990810cf2221c1e5919b164e46863428b249b0f0ea46c35081910e42045928b2f07f610f418a887d145e253c1e983d1146e22c45188939110e2a3434f8343139a11bc23680d1031602b410082a303c206d417e91771646161406d8933160207bc44a8fd911ee2c7c483825b1bd545de44386610b92170c364882f09be213a83fc585164527460ae831501aa) (ReplayFast.packedGroup 6 0x24f46a48225068224e451185af10c524f61c88b990bbe2c6c2c28343127a26542da85db0c4a2ecc2bf86c90d7e051c7b484eaa3833a0c24e883d10762e641c88c70a37b15fc27551b98916134a8c8c58d126531c65e286cd0dd62d8c1898afd15822cd412982310e9244044e589d318e2302448c8d970e460db414084c31dce043c08491909d0720f45b18313067620ec5e2884b109220c441683911d062f4459a8253237210441a0893b126a331c4ed8c0906d210d421b8b77237a2ef43668a090e921e243c5827d0e462f2c17b91bf8f82206a8dec713204e08ec51d83ef07ee403e0d084329d0720f45b1831310762f144258849105a0e4459a91b9201e2ddc8de87891d0631fc5de83fb14113a0e129831307f20d0449a8c091d0546f659a91b9178a2d8c129831310de1c3c1fc8bbd06821d2449d8cc713b646fa8dad1b51b2d403e5cc884915fe29fc8de886f10da108c7488e93201e2eca8decb35107a2d8c189883b178a0e4457f8a7f0f1246f41fc8425141233045de51bd905a212c41d8849107a20c41c888710f122d8c19d8bc515fe29fc59a8253237246f45de87491c0e272c4e98c71123246fe6cb91b5050146f63898cc11476068c1fa51b9844a08c48dc51bb86d630de61b8942a3731c4c5de51b790620fc41fb82b7086546d625e804909d146ce1f882b707ed46c62ef8b88a35f0c4c2088a08a35b10047e551ab83961b028d4c3050eae1fe28d3c411074e08c48bb4ffd8d9620cc7fe86f69cbf110c1898e5f17f9467e3a9878b060a28bc5198cb71cc2467c3fd51a59d52468e68089f4a06715bc819898aa34310540f48474a12f0dac84b84411191467e3c5885f08261054200885d230e146c03e853f0a8215142a18647117a3aa42c688e913ee27d4669896d0c0a059405985d8a30f217c42e84150826146c8c55177985624e48afc6f9229b209c1a0511f90fe38a475450ff8cc221b443882c521fe01c4299910d8d7e1b240e881f6a1ff069c0d59176a1f70ef41dd8f26925f24bc37b50eb95ce006400b89faa18b1b4418b8932922f1b8448b4e79882e1e5c42f4e318da20c5c4c24df98f161b343a287c31bf221e486287211cf238c44eb8de1005a147c6808cb713ee31ac42f917b0fe2066c156805d1a0a1a8c4c7856ea18b1f0c6fc88790e8a1b343c5854b218a27dc4fa8c2b196e1bdc42e847921d625e42e684c4a1d7147c4b885ad094943561de8386a18f00fc86350c58f8637e443c854b007e21ec86281c70e8a1b343c5917b0fe22324453898912fa435437b8c41144a217428d86a30add43562a584790a32131433f856e9bf31f0c3a286cd0f1628c45178a331856378465b8e6118d61bdc6488d171bf2217442f917b055a07fc28f819b118a24145fe8234a18f22fc86150c58f861d143c582d9059e345c4ea87f2a187152c851c1c717ed425e1b582d906d942060698319068533362e185c5035e33327b9c8351ee541d63aa8844a0c3006400d8042a0bb1a24696493f875e24fa82dc5e5171d40a601880350b91407e3a788449fff44047fec49d0b7d3ed61a28ca322013e3e3428b8e9e8b15fc3644f43911221b2786c5870bfd3a965d28e3d8d0a2e5a557ca0d1089267e4448870841f19843268ba482bb03540ae80d9165e10f410746d7a1d20f42107ca8d1592101c18a820f0dae2cc4557887d22f221ec67387c10f862cb471e8a23143a24e44a683d1133e0f4a71ec6e1080e217c3c4878b16561e043ad905c955f29245648407062a28c45178939196e253c71d885f22ca0f441e986310c8619143c4878b114a23148af8b2a933f07045fb88eb123a43a41a3840501ae46840b3492d92420d0a36bc403041f2a345248ac9080e0c5434f8b23125a2cc410786d7145e45e443d8ce70f821f0c596899f1446287449c894d07a20f4c0e088c30102237449190e918e60d1c056818b075203824cfc83b0dc22a345248ac9080e217c4cf87890f162c9c59585970eb62aba107ca491592101c18a887d146228bc49c8cb7129e38ec42f916507a20f4c0c787910f16191c45288c50bf223744828933041e08dc6398347026e4202496cb2314922b2420383150d3e38f443e8679125a28744a683d302a62c943428cab164d24b65468a491592101c42f899f0f1624b45934e3d880e0c545188a2f127232dc4a78e3b10be45941e883d30f221e2c0c788a5118a191c46e89050bf224cc107823706820d1c1d89080994f17745914c7b8ea22caa496ce9b16550816102823688ff2c8c201c5dd164903660ae80d501b2100c496843d08fd298e6538a1c88ff0e9c23f49d1a0c22fda36bc407062a32dc4a78e3b10be45944cf83d30f2213c60c7864688ff31ec53189d11c7a13c449a847e89e338ec32291650c86231449184070c620c544a68c9d0dae0f448bc84f088ff274423f8e3a93a338f463d89d09c7b0c5486a8c8498f73a942038ae918f62bb43ad907312be257436c8939196e31cc42f8c87844a38f263dc74d0f863c548bd49d18d3e2744531ca29116241ca4e8d0fb0d0a2a844cf492d880610f45788a71156a24b41d38407062a274420383151c76217c3218645190e231445f89e50f322aac49a894d193a0f441e9887b19ce070416b8bf6925b0e9c5788ab5080e0c5434f892d13a3288c50e8939129a3274639901f1e19)) (q (ReplayFast.packedGroup 6 0x54009801124b226dc3778a5b0b0a0c4c1c980332122168492589c504a60da44a189850d961b348f0524b869620ec61a5091a4b2221c5298443002a004c00889b706260e4c328924b10da1e24848836904a629bc6408a2b14d647bc0115091910e1944436924b1286340c1a082312121497e00a8013002249644db8a5306260e4c21f82f9049e0da46f2895f14fe496c4ff925f13521944925846ca4bf0044009801514a60e4c4db8313049e49763428deaa4b7104423652598dde296c00a8013002217744f6525786260e4c220810f06d541ee207907a9b1f0e4c21b8d8ea4ab294c189839306960054009801101fe048c0e9836b03b210dc913c3f113591bbe00a80130022168c63a89ff205219344d4858d1d0240a4312841114a60c4c1c98d290dde0d02905ca2310c11bbe529839306261bbc53b8833082236245118a291bca22c49058a6b0462292a905ca5306260e4c01a80150026004401987130eca1d6c01189c5136e0c14129847524160db2377c833082200d40198d89144624e44558933068221143a186ef244d494e43e8ce711a5493e14c83f69cd7004400a8013140a39ac2f18a669cd7297c73585df18e939ae0088013002a27fc5298a5f0212493c3128e6b24a3110c53f524f94be00d401885c90bbe296a926c3c310a5492e00a801300220fe420889ff110e21c2924c9c70bbe2812923c5db140901a60328035006201a42e290290b2e19ca922c713248720b44275241a0ee217a91fc2670e8148a601a80330e861d3c914523d92de22d402580db094948ee682856e88ab11541b581c510f948e63ca9063246f147c42e5163815a059220bc41722c53cb62f28a049c870054009801114ce390c79652358f123e92919c6db0e2548c62cb85c6a45f19f443e85ff086a054c1f84957914a255a903c035005e1d0c903522d8c862172721c0150026004431d8e430b2e280a6eacdd507e148ae2ed8a5ea45335cc53752278e2629aa912c5e3138d333e12983a3199e2ada911cf59149d0c36173830c925310ec494522188a23b8a692c7c91a49487e3e4868d11014876905846e832711cc0c9846ca4371f243408878a4331f044404ee785fa3b9c3f951d3806a00cc8e95217846610341a05215940210f419789aca427114c773887aa4230a643c04e43802a004c00886250c76390c501520f9e5e27b2906c9c702122812905c1e101fe00c4017812d0292291a904c44306d147f62d98344869700540098011106e0d2c8fe52078afe13b2902c755046236ce6d98844a40707740eb83f2869700540098011069648064f691ff8bba28128fece81140547ee46189b50bba1a428fcc79f0e2947d62f689eca3d31ce48f1c73f0fbe099a8efc6cf0da2225a7dac2311f69476e129827ca39b1d0c00a80130022222c011878b17fa288c8d389b69d130c1468ec7c31d6d0d2e00a80130022297c8e68a5b069647a252bc1e10d810d2e0098011002a0d2c4ff883114ae213c3b5802321321d8c8f18a7e94af004c008801523b627241a589ff14ae10444db83bf14a6477c68e88351116213453f80231d12110c535878b23dd295e8ef8013002200548ed89c9106200c4017885302a205344458a7f03e6048c197815d14ad476e1a591f523b6291a8fad1cd23ea296a8fbc305151547d62ef8a5ea3e71ce48f8c73f0fc6099a68ec34b00ce01941c891e7149e0ca468e51e7874e292a8f1ca6b1bf227121a5d1df1062221c42991df110e479c43883f910da1e241888015002600441c8834b1392478c53589b71412382453751ef84621d4c182917712be11b28f6c68519d547a62ef89c6a3cf477c4438a5f002a004c00886610ca2296c4d491e71c1227144db8391062247a42ef8a47077e294c1298deb14fd47ae1e08a46a3d31a1453f51e3906a478a8f3d1df110e472a8f2c151029a07340fc51e380661bac848915aa3c329ac3d3915aa3bf297c53391cd0bb6296a8eec78b0045476e033806506520f0468ec4311a39476606e91d78946128460851d5860a26da8e9c7890f161c5453551d1926228728e7c55d0c41473641b8e80a39720c442951c98cfe3d828e3c797082621928e2c7ab0f5201c28e0c3c1236303cc1ae50ad8ed613b2804c4950aaa134a741c4c109862fe2638c427085201c2636c86f10da109c2148c6c844f20ec41e8b9910962124416839115fe29fc741849d044e402463890ad17793566437886d0e2206bc6ac50ada15a1e9c63f8d6310da1c441608e90a013127457f8a7f18e240245de4efd8846109477e500f929620aa77ece9300e214dc4364a2d9d46195c438886d0846109429b8070844f20b48e08bbd1096089c3c48711044a2f4441e8b6306260cec41d8bc510620e4459a8a3b04a610441a0893518120da421a843716ee0fdc1f7893d8582403a113d1c1177a2f4441e8b63062620ec5e28b99109620c4416839115fe2bf45608a7f14fa24f45e591c51226250c4ae89f523622cd4129874d08220c141b68369145a09f43f9828308ea03fc086810f086a10fc5bb8225044e1f043e2804903c23ac43888efd1f2a2fdc0a482b9113201c423b80e313c546c68e08bbd1d062e6458d84b72361471665b8bfd17a1470e0b98620932b177c58d493d9d0647045de84b7171212ac5e8849d107a2d8c189883b1096212441683910822) (ReplayFast.packedGroup 6 0x297e433888713f6170c50285db1405293e00887af134a300c21487a72396221c4fd8f4901de03d44e385e91405292e00889a51cae26b419484210f4e1ebc6018a4b11023fcc33c89a902e60fd43ba8c290c3d292e2108329086a335c0cf8a4784860d8239ec68f088e2202117c01113c602240228047011626943e087c3138a1b843a08c03107e2804230844319ae3fcc0b989a880d3104443240338dc21f5c39e40318d9a009400a802f006100566358a19002900c68168bf704fa0aac45f402f84a2422c3914025845e00561148c10802708ac18b83448023009400a8013002200bc5278031077a0eec79689ec806300c4017d1e7002a004c008802f240200bc9158a6700d2009441e803314d60054009801110aa214c44391cd13fd01a60178025002a004c00883bf249100be0198a6b002a004c0088a032052189401789ff00d2291c42e8a23136e469c3a9920714e5291e5238a4a80d301a4017d029002a004c00886611e5e297c0178a7698eb455c6394a47802200540098a03205200cc5358a4713da1d544228a0d196e3d647974a47802200540098a03006629ac52f802f18ea27fc3c58a7311163a02017c02514ce178c52383bf005d4a0e37087e324214a06342903ca4ff15142b7527d83a6047293dc1d302fd49e640086c4a4ef103411983489eb3005400980110c4a19847ac416182c210ec0e4527585fe08bc13e52738dee145c27c523587f60c5450452338d1621f21a5c68d1a5901966fc802280630d2c527402f80ca00c401791e4a3a7111c60e4ff38d0a21f27accd8913fd0d2e1a58f589fcb186c53fc5650efd06ee0dc81bb10f9294e13482f11fe500ce7f28032806b0bbc13440338026004400a803514ee00cc4e489ff14fe294c011923323a61d0c3ad89b7138a1f0c914c30508223ada019c025069600c401983bd06bd488e236885f23d732dc4ae4035806a00cc91a8015002600444db9229244621145068cb723d63f9442f89fea3d700540098011069600c401991eaa4e30c644c2526f84d20e3a529c6db14a5488e1a58391075e488a919c035006648ca8f5c3f906c2272420891eaa4a3242412c42cd85b20b32906c20903fe0d02166c2cd08d947ae7f289fea0971b6c8254e4381563042537c24906dd294e01a803323f1019e3288d4c804b0044009801500ce293c5298a6f063626b492889ff241a0d2c018803314fe110c0128a6706be0d8472183f910c2288c51488ab116249bc2378a7703da47aa012c011002600540338a4f14a629bc18d89ad24a227fc1a5803100660d841fc8025004649c48e9885ea4e3294c53f8443241a28a4458846d060a292a012c067149e0d2c018803306c20fe45298a7f08860044009801514de0c6c4d6925113fe483401288611446287451488ab193a22c4937887d08de29dc33c81e11116296e2bf86c6804b019c527834b006200cc1b083f906be294c53f84430022004c00a920d0c4a009453b83c1111628ac4db89c7138a094c51e867919d6297c520ca31021237941b74a3d8afe1afa012c011002600540338a4f14a629bc18d89ad24a227fc312902914b6190c3228a7f088648345208a3d004a49bc5068a0b142e32dc64e88b110be21ec673887d08de11b416881bb05563072928c34b006200cc922c42106c129be529925114dd487630b8782a3a71e2c8e986db14d529be537920d80ce293c1a583911eb129be0338a4f069600c400a8013002200cc9068943128e37944a58d011322276c4af8a1724de29dc1af836107820fe44db89c708de11b417c830505fe07940f681e914e6299c537888b240e28ac4e2921d14d61b349228e81140549165208a3d004a1c94391854d17ee22fc25191010dee08a429190b7026616d290ec03500661d949224e819d0220bc67b4f2d9e5a271a906c0150026004490e895f115648344f6926f802a004c00889b7108a1d549148a6aa41b294c1b58067149e0d2c018801500260044019835f07824832936c63110c149ae4428a2aa43b294c1b58067149e0d2c018803306c20fe490e4a6f80ce293c529834b00620054009801100660d841fc89b708da094c1828a6f14e639ae4458a2a80cf294c53f844324d6019c51b88b11cd5019e5298a5f14fe019c6ab8a66a4d7297c0338a6714fe294c6f292699462355a913c6e10e7939ae52980671cd6291c189839300ca00c4017836b01fe489c0a4501d881a4072933c40d06824996153846ca4c72744466522783c207e40e781cb244d49862f089eca44f294c1c9834b002a004c008846f1b1e0fe4913525f920608da92cc54b0e4149564ae8cb71b11019e00880150026019c5024ff385d21e024e8c90b04b51bbe14c87868b430bcc230406794fe497c00a8013002249644db86ef14b61614529831307260cec0338065088616844ff8433249621ec6738e9f13a23fcc1b449d1948228f45fb8987082200944a18de5196e340c4c2895f17fa21841a089d124b61fb415786430f313fce00a8013002239ac52389b714a6094c537883b0492290451e84432496339c74f808113de2fdc43d87c1082216141898393006200bc92a814903c211bc4af895d127224cc65b907b0d961f445fe873b0f223fca925c41108860c4c1c98a31146e24e46f288b106820da48f0c26f24b542463188685220e36222d0ca530886))) (q (q (ReplayFast.packedGroup 6 0x2b6c5738c8315d6373460a8e211595320e3ae8c82a20b0c5c8824325913e0c92967c599214d4b360a8814f017a048a965c83f1071392605380a30cf219fc3608ae69c6b029c0518083010e17742f08adb15ce38d45758e9b0d3a04d43604e359c6a22ba60ac0870106028c05386c10d3a39242ee85e515b62b1c2cb8c15159e4b2607985c2982b021c04180a3014e1b0434e8597141a340c68083ab182a2bec82b85bf01a21274720ce411c971bec41383449c93028c05080850106021c42283910bba17949648ada9c6b38d49658e489c6b38d472581349c6b282c64e8843259a22349678acf014e028c04180870d8219e434e88790f821c6405380a1010e38d496ac4eb237213b271ac7190dd6029c050808700c6203496984e717e212ec2cb85c301e638d2969c4d3092e4b46249877ea59b284c4ed80a701424b32967ca1313b6029c0508c1515f64b364448af3140e12f496684ea982b0cec5058c9d141a32dc05380a30106018402f808710b22ff46c484330f12189436086790d3a21e443e87c1087a380456b861702f630543bf52cd8e321bac444876ca5971d1c05180a1010a020c043884507221794964cac702a203cc963c3ab1a1d4b163d484af0efe158c24d52c386520c9c960c401169d4afe210832907dd4af651b88b108d94aee1c5803507114ae600f80f8a25310dc18d8a8b22520f4295bc29b0f094abe1af835b03564aba95ac32906b64ace20e841f00e14ac619586df06be0d6c3888713035614dc957c2c500e14ab645389f0983f1ba43b782c3183e3ac2955c29907de0bcc3c052a990ba21843c8840b11794a9e41883f107ee06bc15b8070a54b0f0402652a38de21e62950c96b14694a7e1828ab7192e1fca94ec6df0e294a6e36d86e116b237e45ad503f8a7206bc03845938b2640fa94cc32923614a5e0ce817ea52b4a3c3338e9119fe4a4e211886ea52318142fe81bf031e3efa947c87110da109467f528d980610a4438528b8b8e1c341b05289985624e48a686faa50f133439f528595a6006400b801b1401492692486a110c1492651488b1212948ae43d8ce703760b445fb5225805a00ac37f5215907e1cec39c84cd04c6011a903c6f12299480607680f502fd473e2cb91cf1b01479e56380190036005c4e351cd86260e4c1b451c5906e20bc1c3838b03b20472804c4ed201213a28d7c0c301f5455e5c9900716cd44de87f836906d6094c0848b12a23f2c745a28b37168e3f2c59c50ff972244dc5b350f786be030c74550ab86063072636c3f908e900460088c6c945b00445164efd80223bf2638c01118e1418600890609983004466050a380224712778c0111de141e600890f69ab300446ac4ccd8022333281dc01121fd3a860088ea0a05300448554fad802241e27c0c0111f013e560088fac9ef300447bc4f7780223e52045c01101153d660088f76953f004454f408980220222021c01100850236008808c808b004402240478022011a561c01115853a4e0088e928f6b00443da4e9180223a42758c0111d613bce0088ef29d1700447454cff802233fa614c011185131960088c64985f00446174071802201c2611c0111845300e0088c02984f00446134f2d835e068c1f94d77872a46ba5e9c01117a62694601801117a620dc6bb85bf0a6e40a424e8a050b86270c3c48047008203c407a81ab138e27244388f5909d62034011903b13a622c42f289ed110e278c4fd89b7060a3cb48b0503b8e86418c4db4f5980222f4c04688110b02221c7ac89eca0531e9c5e94f738d0a21e27acc011106e28146bb8bd3134a300c2e180f11aff17944e34d7780222f4c4d2903a97a728140088bd30cd60224330866903f227ec0468d7f0b02195c0218047008235dc0a4922497a721b44398bd3110e00444f18837134a170c2df81ab06a212cc03889c9084622844d64bd390e635fc0118bd313d93d5e294850e97a700444188837106a011402385c306a23d5c4e48d03075628345f78bd310893d5e1fc831101a20d444e483ab06853a060088f569aff38446bf8e8110d93cb622192149aff004470889a51afe004404686690cae143c4d28e93106a3a5615b87849aff35fc740c885241d38463308f429aef06b4708866e99430ad414e4a678022299a5e9c7430e7e271253bc2b506c129ae0d1817e949f0e641898e951089292e2a190a2845f00444d287a70f5e300c2148a6b045e26a60d68a46845f00444d28c030852293c4f68a6b0f4e1e840118a4b1386011402389e3045e28045f689a90f821f0c4e28a738dc220fc3a04a4b87220edc1ae80ef138d26a64f18a0b193a292c502422f949e27b44f187a70f42008c4e1839f045e110c6508bec845f278c22180110f4e270c52789ed0f42008c1cf8bed141632743e0836514d6269460184290f5a1ebc022804713c61f0c4e286e10e8220bc5028ff3045e26a47b08679048618745e9836094d7004452789ed0f42008c3d389c3106a20c41948327135a28044f1844d073e2fb45058c9d10f6299e3e087c315862712527c011134a300c3d087ad0f5e1e9c52780110852011c020808d04860d8407a81ad097621c44438a5f8b02139a527c0110f121e8401187a70f5e269460189e30852270c045808d106e0ca452789ad069e26dc52f88711d2230a44fd89a91aee19f47b987c1223d) (ReplayFast.packedGroup 6 0x20f402f8ae715be178c2ed8ac715b60efc6ec8aef139e37fa041c2ab056211d2031c06301062bdc3aa8aca810701840318adf00be2b9c33f8743010a020c04380a315961d4c57987291a1e21e49358a2f15f632dc5418bfc8e5320f469b40a380be2b9c0318adf15de1d140518af280c7018c6fb40a78d9a1c8a031c05f15ce018c21e8ad7086a029c6124135848e088a053c061065e20f43948839107a0cbc04185970b3616646e189a507ee08641c3838f01430efc08e406380be2b9c0318aef0d9a377457b8adf0cfe22045188a37185637844588721097a017c56f8aef0d9a2b9c05380a1026a2b6c4e78af309ce127456586fb060a08c48b08e16915f0c9c86a4063959601844578a31145e28cc4558cb71cc2252457b806315f62a0c5fe8ea9159e2bcc569c3bd22e52a0e3c58af30ebe399a51fc2110485018e4578a311156252457b8a37116228cc7308dcd010a020c043806315ae28fc1fc84211a1e393c1d3902115e528fe4388873110a1e247548af292930ed483a406380c2018c48ac83f077a3762031c05f01a901865698acb0736018c04b8aef00c22bdc83a8a0b193a2522459c78f1179025e22186cd0e92094c96c872280c301847278af300c62b4c221805f15ce22cc4ad8c9d012d22ce565830500c601844598ad30736110c23683f910e61e2471b406380c22b4c565839b0f82018c51888ab20ea2bdc48a8aef1bfa2bcc3a98a3e922b1f0c5798885122928fe030805f15ce2b4c565839b00c628c4455907515ee28dc4588a331cc21f044598443150628fc41d8dfd15e60c143e592dd22c2064c239846d1b922b1c0f39111081a4c1c567434d8ec61cea031c06315a502963d0887280c7017c98c8ae680c32b4c565844300be029c0528afb00c20d343c5806315e50d3602f8ae715a62bec565839b08860d34579875326320c145178a33146e32dc73088b110ba372435784729c6f3c54754434d80be2b4c56580610886029c05280639ec6207440f876b111d018657d86eb00c2018c3df8df715a62b2c3c492ef159e110c7b18083010a118437580a7014a0d3471b52ef873608c418984111c562ff21a6c083010a021c02f8ae70f12322c7e8834d06564bbc42f8a1d193a4c666ab8adea5df0fe42008ec515ad3d8e3e087d710f62bbc51886cd0e92251612989d8869b4bbc394834d128a4c644248838869b0d3402f850d1ec6186a98cc05f15ce269454d8c24a5df167c2ce89a4991718ac66889938cfa33aa4a4cad3088622be02f809715cd04d602f89488147273c4c94097910219fc56f405f814e028c04b8a3f0d3e4bbc57d805f15b604d445786c10cf2377457b888b1cb22bfc5798aeb15be322c5698ceb233e2b2a645c05f15b6028c09a80a70d8222bc6ee8af7010e020c9778afb1cb22bac57f888b15e637e4577869d0b2e02843b184ed095220ec3948c8b10714c5e0ca846ea62b0ca441c531388224c461898342a61f05ec6c0530d8c6e18d445f4f2b89623caa7fec7e50f01375e00e817c826b017c56d864d0269320e20a8c158c8a218202fcaff00be305457b405f95fe375c9778afb0b46029c051834d0d8219e402f83c11ffa20f46414ffd8146375c9778afb0b462bfc1a680a70d8219e402f83c1115e222c579930715de3ff45428aea80bf021404180871a1e017c1df8ad315964c2e9258cea80bf028c050805f02a2053c05e80fca6130efc42a530787823762982c39f06dd42ae17e90aa9f5f0e247d78384a60717f442e84ef0f121dfa980c75b10a14bfe230821907ed4bf663c8460a5f7167441c4c37873a036c2088313186e4bb297cc7cb08a621ea97bc0db0691310e2cf8c42a5eb08f41b041c9888e0722979c40110bd4bc6209846c8a87150c2a787f0a5df22bc4438df6a5db110c61f52eb8a1a186a974c30508e94b9e2478838a5cb1d5c6dc52e386be02f474552e1892e134a96fc2ab08d94b763c487ed10e60fe42364e4198a21bea700c17b07e91ca63948df795ee377657f8c15982a2b7a699c78b25ae1bda62cc3f906911ca63708833069a1ca456d85bf09221b6c5758c5915e6170c068849d010a020c0438aef0e8a1ba44d280e701da2b1c6878aff1bee37745188c2b12720ea47204c599a66222c5738aff110a20cc1a6872915b6170c416876b10aa0e4496e8c591cce380296ec729139e2b6a700cafb010a020c030805f010e02fc07380ed158e343c21981ed08222ff470092dba3d611ba394c0a70142018c2d186db1c921ca48568af29ffb221c57d8df915fd1ca603185a30db63924575834d15fe37dc39489db14663772724c49109751ca605380a109da139c39484bd140e2bba6eecddd10f137de7248ade9bdf05ec3104d338db62bfc41688530722213c3a1834d10660214041808715d64b6c5798ddd1bee2bec438886d07f21e243708def1a1e34cc56d85c31ffa03444e98ca91ba62b2a699caeb010e0214041882d109e214c96d8af3069a37dc57d886d0f122bfc6ee80630dc237bc6878aef0dce029c05085a30976139c56584bd1c0e34cc5034df795fe4b6c5798aeb1bf237da96dc82d19ed4b666f1887aa5af3104512885c9bdf2bac57783bd15962b4c75489d51bdd4b364c28943187d38d62c68fab1fe5031e06480c69c43165c41c4c838146028404192cc982b38d457785dd0bc2)) (q (ReplayFast.packedGroup 6 0x5fc03881d508460a3c1f753ed980621ca9f5cc9f1cad4fa63ec87db002d4f9e9f386e70dd226da9f3c77f0f0a0bb43ec90f2a7cb039c2e153e3a7c62cac3a78bb4a7c71d1c3aa8b2c983f2eec3aa8b3280bf017c60f503f80be40fa952c05f25494a9e02f92a6a55f017c95752b580be4ad294ac05f25294a3e02f928ea563017c958401180be0042516c05f14593bf602f8efc98e3017c6384cc180be3302851c05f21453bc602f8ef0a0f3017c83c4d5980be3562666c05f199940ee02f903a9d43017c750502980be40a2751c05f1d453e0602f8f809f2b017c7ca4f7980be3de27bbc05f1eed3d6602f8f588033017c00c401780be005a00dc05f00353a4e02f8e928f6b017c3da4e9780be3a5a748c05f1d213ac602f8eb09de7017c7794cff80be33fa614c05f1851319602f8c6498b7017c62d407180be01c2611c05f1845300e02f8c02984f017c6134a6b87ea0fbc0ea8a6aa7c31d1c1198c6b05620d029efc7610fba133c91353dd974a3fcc5e853db80be2bdc00b801b0032011c91353d98d9a1d1c37b53d78f421e0a9eac05f0cb2195403853d381e6069c0d491b1106e170a9e8c3ab17dd4f3e1d49080a79b017c638886f27970b0c1b050f580be006c87a53c9913222fc18b901ca78f20cc29b85390b8d4f162218bcaa7872d5c1298baaa78320b44179392991b0e7c6468844a567017c95953bf85824ef60d78430a7770b141618362a77347ac979526398021f0c8bc8f5f0a9e113418d8f9f08aa498a9dbc8d911f14ed63b184e4a767017c6018780a763017c212842307be01c461485050c3d49e63ff9278a1e7017c00d90f2a64f017c41f838b0e7e4c9c39d4ef783ba3bda9d7c39504a61d2436682310df6272c4e98c09123232a41b4827d08ca0d029d6c831106a1cfc7a682f104cd4eae02f865f0cc601c29d4c8811bc6029a4d2c7c3134a345a9d3c6550c414e962218880a7470a6c5234db38ea236ca9d0c7850efe0bb414e539f80be006400b801b13594e6e3bf939b0f054e767d38b7aa7371ba49ccc2eb05394e5e02f865b0cba31c4778528d80be4a344365395835a0d729c9c05f096e2f7c38787131e7214e41618070a7231b7c120538f8ab6124c287538d80be1414038865302da18729c5c337066a27229c4c01f02394cde0e99336a70f1b0c40886c0a70b188c9c1c3eb0f094e060d281f6a6ff0bcc1758780a6fb1d6439d537b8c6221729bcc75d0e754dde0b983f4a6eb0a4c3c05373920e23fa9b8c413060611b2646ca171162282c6048a0d129e32dc200831b19924bcc8b28f9f07a60f44291818f117a0b341038c8ca2c7180c2fe81c122c54dbe0ec80ce8147028c026c05f0099226e191889aa6db28bc600536b889a0c6c1b85369822a02229b3c0d516714d9642e936398de33aa9b0c2b306154d7e05b8164a6bb079c888535b9cae4d6663792f2a6af099439d535585820fba106c20d05114d4e347887d038617629a8c05f0a1a14140b9817b00e2307c045534fa5e64d366378f66a69732744b3887d10f217f416e85491b094d263b584e4a68f2ce418d8b36a68b474442e534396e22db45908b6f1aee2d3a9a0cb6d04622c8279ecf3d163d4cfe1c983a7163d4cf6311861b034605f299dc06b0ced4ce65b8878b16d94cde062817ca0c3017c00b9060a66b1b3499a4c618d9a318299ac7210e921d14597533393f22df43188b9a89bb136426e853a8aa7154c2938580a66310bc311861b034614d433b4e05893a3812997c1ab08654cb61fb821904d145d65498d0922e94cae02f80190036005c4ff532989d213ac29784baa64f076462d532585e22bda976c5e916152bde02f8af6a58b27e442e48a18676228227dc6e709f54ade1ce92ec8ce3017c0cf80708cdb19b40368670a067027c81951718b0e45c28f7c3a723dd00960158024999f1d3c6674e83807e3a0a0aec33b02b940b601e902c89f713ec9624e5f8726397a902c3af24093cae2488f2aa06f29b481b527d87963d8291ac3a7246940761d3901ca3131d4c8c44a198e9228627bac5651ee944563a491149497027c52550c3807e430a7bdc6e51ef5442637492b6a1630a948844fad85d242c2650c2131941396602f8019002e006c4e24d719ae234426eec0c524f9344602f8017003600645614c2580be344257bc0191f592bae1828d0312ba290a573c83d077e2a12030c225093a1c5a02fc06115d6017c5738ddd15ee39646125323864e0d741c383f9086a11b2990c411263f0e4c707531d8886094c8e6531b866a20e298cc31901c14c1e0698344a5df007407b52ad864e3a2c971801d2575457e10887129ec728ec3c0471b8e3636a278ac40724813c1e20091f69d971a046964e2b882238aa733c40710bd393e22191cc9c6f0ab4154827c995f09246574aff8eb63b2a030c06115fd385e20092f323d647da4abc2130485106e4ab841a9bff0a6c3c04dfd81e60d826fbc411234e3766511885e9ad731046b54dcd886e369a6e1cd011a06457a6bbc78b1aed2bee2378475059e0c1a579c01d04223a2a577c31306d92b7e36881ff0df12b6e95687d495af03449184acf91922b2e3e7887b05b2029a563c761122d2a0e1898f06939f007c07b49a59bc62202042ce1d10f5018e31d885c80c3018403180851bed028e85691b909d5021e6818348810b) (q (ReplayFast.packedGroup 6 0x1edc6384cc5932628c451b8de5116243fc8b0926b213d2fae2cb8101172a2fac1c88885110e2e4c7d0887d146e22c48398b2497d70c540808b95105e160c427815d0eca1d7c5c78b2517222a4c3668cc4959f08f438a4101a7e62fac50b88b1141632745068cb7173204045cb8acf16ce165c5c58add15422974200843d19924bcc237846d0c6a18dc96f88bf24552fae9f988451efe2e4c9fc8b9110662fac417874319113dfe5cc8101172e2b3c5b3859717162b745508a5d1efe4fdc27aca0d141632dc64e9179261a13d43e4868910f113d6228916509ea2324954530d941632748bc8a0d196e459443e8ce70d1623245fb930d2551498e4a78955145e28a48bc887d22ca218434586350c6e3072646c43719193dfe3ab8b249c1f0a5c00c41019efe2b3c5b38b990202351e0ae8b3c92eb0a1c1114101959e2d9c5cc843d12ea351c5c78f7f17261d442cb8b8b0b36166450281fd15ba2a8452e85831c1e21145068a0b142e327460488b11ece395c658917919ce456434587c311922fdc3308b9111ee4c8c5a9831b24c60dac4c2830515c611cc0c9810103dd4c8e2cd8599140a20dc131941506c20fe499154158b3603cc07a91c518060d544394e0f906e383aa03c5b927d94c8e236927b860a2c924bacd47171e3dfc5c98acf16ce08944ba8b3d075636346818a0d17d925d62cd8599140a2c9411c8e93042208946a38b8f1efe2e4c3a88acf16ce165c5c58add1542297441785a3076a49ec5f68305044a28345098a171a02398466388b1264621cc3c486f91d521fec37f8c6b0d9e422c2a285190faa12944ba89eea6470c141fc835306b247dc9918b52a4f70ed41828751087a211481e8a0d1426282c50b868b0d1234047308c9d116245e443d846d0326232496e83fd117a1fec28c86fe9eff1e847bf4f8992a20f427bfcd47171e2b3c5b3859b0b3228147bf8e930b723e0459e83fb127e2c927c0c8370472109c1b04f7f9a8e2e3c2cb8b8b159e2d9c4368b99111210f45c68cb1146222ac71bc9491649383e1c883b706be03cc5854d47959e2d9c2cd8599140a351c11d823d1d261e9c4368e371c1e2e4a71bcacf16ce166c2cc8a051a8e08f459e8b25075e089411d8e930f4e21cc1fc89cd1a06283455b4d478f4e20cc6a34e0f91120352697cd2f084e10a47bf4d2f906e0d84a0985b9198221ca567c83324f628345058cb71a0632745678b8f1c6e2e64a0a83f91c1e10d41ee887b280e1f045cb8d2f10bd383e93d8a0d1a06282c64e8acf171e38dca0a859b0b32281441b8e0f0342391a707d27b141a340c5058c9d159e2e3c71b941507f2165c5c58cb727e6166c2cc8a05106e20bc7c083f7280e05fc7c48b9703a6072c43086250c562e34a0c8225042208f41c78b3d1c1e2d4aa0cc83318ca205636088150d853e064198f80a82b166c2cc8a050b2e20dc419941528320fbc7c0c213051e3e02a0cc29b282f0fd40ea817ea82b2e642cd8599140a20dc0359417086a21f433c9159252a4eac5cb829b07ea07540ce9419044a08f459e94150032115c9908b52a83320dc419822305de505400c54178b36166450288371d8950562bb86c0a82720dc07a8360a8231d746b845b790661c5425c85b7281f21cca06c4252803108c038538790e221b42128cc09d5b20cc7564f7f906601c46608f7e9c6f2e642cb8b8b17262b3c5c7927b141632745098cc7141a32dc9f9859b0b32281456e8aa114ba20dc417883305364e1c21a887b19ce21f43e087c30f961a2c6318781172223243c490a30f4e1ea40c38b97271e217c42e87410c6a09245f588bd1c6e2c929c3ca0505360fbc1fb8eb107f206840bf90a30122023c0e991090fca3d5c4d387150e1e2d4c112823d0e86293c59e4acfa4f6282c64e859b0b3228142cb88370dd650045cc8acf270e50243e0887b086a0fdc0d0817f0122023c0e987e5134e502e2218b52a81320cc6318781184e0b1429687bea70f2e4c2cb8b990b3616645028837105e20cc1fa83ef03aa10d40bf887b00da1f043e18b9118c64e3c3a08f7b04c61182567cb990b2e2e2ca00927b1416327450989db141a32dc2cd88371066501c5cb8acf07f229ac1fa83ef03aa10d494b887b10fa1f0433c915910664e1c3c04acf95ba2a8452e885f10c21e243cb87950c6e1e0445e87c10fae21ec43c8b91038e1a243a38acea80f2e642cb8b8b0b361664502883710664a545c68fa1196221e421a87c11eed501606885c8a80712742e454018b36166414d8a04a7ff0d6c7058360a52b222494a527ba7e620bc41993f70e864fe45c88beb0e7649ec5c78bed0fae2e4a93dd3f70e864fe45c8883317d6166493d93f30b36281441b84b70d4e1c4c10983ef07ee2c940d08ab70f6a2e4a5f5c7430b361664502883304222c943aa8beb171d49ee21a927b16a64fdc9fc8b910e86166c2cc8a05106e20bc419873b0e7e1f0462d81d5173221ec518893927f6089410983f507f24c7c59e823d27fb2c943aa8b8ea4f74fdc9fc8b910e86166c2cc8a05105e20cc1318daf0e763a5c9fb859b0b3228149fc8b9104c6165c41b89a727fa084c1f783f7034249ea9fec83710664fee14d8222a7f31d3c59253f7a7e621129facb3d075e2c929f9c3b51649361643d8ce71b094b7e15892dea4cb0ab493253f187360c741259208a7df) (ReplayFast.packedGroup 6 0x39ee00d80171cf612eaa67c0bf294125564aa882aa99b16742cf808aa99737e45e354c9970e179c5d854c7970e53162ee8b96a98701b40378430a97f10445a1548784720b1a871d48721c65304a5f8018a98307740ea8d80a97f1ba49bf54bd86ee52ee4488852a8f7401484250e3a90e438ca3d86df0e1652e414d87810eba1d9c3f254b9866a0bbca5bc295044551eea3d90e2a95b0e94422547792922cd2871c021003a51dc4198703097610bc03690e30c3551dea4384df295a1da49bf801928ee2f52a5ac87d10f6523c3e19490a96703645a454b197ba2112a57cb35179e2d341d78b35178a2f3c6068b62a95b521c21794a900320bcc3bf54aba8ba2e22a54c1dd03aa187aa43d4870b2e1ba4285877f2862186aa52d4a5294f03545ba54a581aa528e5bb8b6d16de37e45b854a1833e05f253fc55d14fd34fe18a8d3ea90f142ca43549f965a2dbc8038b44a9370d6c1b083bb270103f60a6814f034a03f2a4ccb830b0a2e4a9e1d3c31651521ea4c870b0dbe456ca4394990dbe29fca4d549d96ce16145b2549b8122007430f817d033a137c3608bd4a933521c048842f003a008425d806d02fa01bc30f85652735525e185888f103d0e0641c822307022102a4acbbb17862ccc5b08b4b275f0c4c9d7549397a22e5c33f8bb0a90352045c75491975619fc5c84d77966a2ef45e28b4d1aee2d8aa47cbcb172619fc5d6548d8dca3172a45d005198952261368222a90f142c8845485972a19fc5d74bd997b22ee2399c6e5047220e43998222a907224c43654818cfe2ea2976d2ed28fe2c242f18b7ca8ff176c2ef8b0ea5db2e349768b78a8fb0c4c606547b885e4422a3cc42500e151de34a81cf0d81299e53387c30dc22712a3ac39107320e2c9425473865244baa38c51b0c8d51be0b981ab07e951b603581a9035a006c00b804120c205248f385eb0bda280c9d589fa97f72fec1b4546ba656019603289c2a8d301c42828f58a8cf0ca43c087a31de64dde9599376a8cb07640e983f6a8c70bbc230412383a603140915461978618c45cf545f84620e9c1404c998e8e029c64c8844a8bb17745cc52eb8b3a4baaa19c0192865516e29785350d91516621387b910dd49161949244a8af195c84754558fb21f6c830535d906a0d7a981ccb712da4c0a7ebd35d08e5056e0ad8fd6a8a70ed4810545185de099aa08c6d92821513e08b83c8a89b01744f3879ca8970ccc1988bd2a8931b643ae9392a88f2ca43ab8baca88b371c1e9544386620222a20c40f08e950fe45e88e902c91ad635a85be92eb25d41e8543d8a1a1dfaa1dc41108dd50e6992873ea86f40c4506543585ca207a3dbc86d0f6e267aa19c0170036278aa18c56503ba0bcc00c42bf9042206415f830aa85f240c460542d8f6a2072a15c50d274150a61828eb6a84f006c00b8019140950963ab8b2ca12733241e986252125508e03884b90b7d508674580f900d6090aa0fccb71d99507639d82651ae1506e9d585c2a83308f41af538d99723322649c69527190a8e0ff82d30546324a4ddc9bb0d6550563c1877f04420a729fbc0ef06b94dce2ee8b8ea647205c40682c6a4c7498c30e530d8b2e3604931c61b02e61414038511788220b34236834124ce09bc649c25b26e608da38ec4430e3a1b4c64942ab8822257c5118a3124b611bc5fe8d89055648ac0ca9116989b379449986d318994586419878714f63eb28abc59d0b3e271288dc46d1a120d02839c3bf00993e262118eee9c8721bc436866918e1324e2088393062621ec5188a2f146e24e46f28cb711620da41b58d8917fa499c1a1920d0332148c7214beb887a165c0808b950b361664502882f0b0620cc5f58b970802324c839887b10fa19e47c4915717261f0c88d8b9106360c545a989151679455e0808b95105e222c427880f0d7e198c779511b8f122e2c43e868b10f61f046738add154229748bc87c317ee2e4488d8b8f10be498c51183d31266058c571511b8f521d6c7f4873b271e08643c34f898b2e2e2c839887b1066160c5f58b970802324c0808b95105e446c43d87c119ce455c5c9888b1456213c5c88765171e1b343c08933050e3e228abc7c115ba2a8452e9263211a0f4288dc101172a0c6c18a8b53167a0ef4685888b17261f0c71f8b90a0e720cc2c1859717d62e5c2008c93171604045ca859b0b3228140fe8add154229744178a31145e378465b894f26b21e2488d886120e61a2c34486350c6e17dc413831b062a0f545a98b3d054a0ef468588bf10aa222c5fb874317260b5c169878b0e462e3c57f8b90a23720cc2c1859717d62e5c517911b0802324c0808b950b36166450281fd106e4d3c839831b062a2d4c59e83bd1a16222c5c9878b171e08f438a85bb06bd41ce5c586370c6a28bc4a78cb714622b745508a5d07a20f4c4999121050e058c460889d0f0a1e0436786d30abe2e3c5c88f570eb61c3a649cb8b171a3e8443e8a2f196e324a5f5cbeb0b2e0f2c0808b95105e214c44288871f4221f451b88b120e62cf48ab8b24a0e704045ca882f10a6166c2cc8a05106e20cc8398b0b238203cc638886b10d20d7c2e48213213f14a43c25073905e214c4438b8d110a2e4c5928cc5860a45825f5c3cb02022e542cb8b8b07222fac59e83c1077a2c2c5a98b25198a2e3444383c120753dfe438886d0f6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x396400b946aa95f5254a898e1d296934ee3c182f32a16159469d808ca8ab0cbc41e88389e2f0ca478b403586a2427c01a52cb85d60b94163509f892212342ce878526fe2fc41f5862303ba427a94dc32f259547d614987849c8b179c5944383977a2f2c7228bd0806b0e0c25b8d7f06a20e0c9ea803523ea165c3b682930dc24a0c3c084610e5a20e419b8335011147d62cb84b7065e1db461ac83f18690dde5b18b4d062652ba01ac383096e35fc29a876109be138c1c193d50cae16f432c864d0b2e0d44447929b2a6600d4420846103b205e41c0883906ee3c5e19a8244870320d4374950686ef0a4c41c878110120e0201ac459065e07e41bb83c905263c5c01a9455071620b43c287810a164fa487591f523cd515683094550a161e0aa99c64d27aa0ca4959835d22ba0ad41fa817921f61182930d42724c243aa8aec32922b90e0e6bf83510a6a35d4381870b0eba1d9c1c1865300e254c69bf829329f71e043c28ee18a161f921c1cd750a6a3b841c1859f0c1a4dfc884877f270b02343f24383a6fe54b41c194fb0a164e12a92c3eb0c4553ee9bf87e50f020f9c4208d4a88c70764830438388b20cbc6a5830f0706118c33b8f1d02e606b431183f5019e142c14d946d13d93b8629a83292a0a19dc44980109cf730a4211902888c730a49d88ee087030f9c1ed82c686a335fc1c0870326fe118c3b4835088c7008473d8f7503ba006a1a8c3810e064dfc6bf853506a2165c306877f0f0a1d743b387e529a60a44038865317a90d466bf83510c9a54921a8cd7f07021c0c9bf870b0a6a10d426f875d0ece54b45ea86530ca201c41a884631082547ca7d950d296617746a3435186a254bea8694b30bba54a66a38b9886a30d44a94552d8c121dfc2b287e4aa5736a45b355299b7a0de4a7155279082547aa92c3812a4712dc5ea4e7b8b3a39eaa90c3a31819547e41c8699065a022273dc01f0a1a39eaa8ec0d516ed546e5d990491711546632980709b5736ac5c3550d96ca2e240ae8b3aaa0b06b40d78360a97b0dac9c0cb6702122c1a1a8c88d0d8e073c9c0845f05de0bac17282c7085a0d44072930b8446022a963c5eb0bba2c2a871c3bb29c5427e2b2801a870335fc1c086092a0a3a321c0cd7f09c6137c98585970c9a19642de865727aa12a41c0838d213e438c96382f308bd4b1e841845f107a4dfca82808b297a543284fc091011e546419886e92106427c41c4f17852200643748f1687034f5432b864d0b2e1dac3b0838d258e073ca8c837705220cc43748381047203545b58b070bda2dcaa8cc1d903aa022419980ceaa2f101c71d8dc707a1543641a8611019d541e0678088a86b1b34699530b885e35d400f859d1cf5302e5ba8b6117862f346058b32a58f117c447929b85e650d27edcfdb176139ee73d8622a1c707e41bb8f269cf7068c0ea817c9aff35fc25b8e7aa13f1cb43f24f19a23a108c21283dd213e01c273dcd7f0e064dfc73d90e31e320774a8087690956540a78ccf191afd457695983609aff39eca8685971afe21cc211842507be45740384d7faa1a530473d8d7f2536540487184350e8612a44e1808d13c627fc50289c70ed61d8c0118df91cb1271e4f1808d0cf2165c87a887d146222ac42285e5138e4b24963529b9afe19e4a8685971cf6438c21a849d05e60bac22b937f2506541ca84883502f614141fa93e507f24acc2e180eb00e2108c985876b292a544c43e8a2f196e217ca8a878b25362d0c9258b2aaa2b2d74597924b168d544e6bb8bcaa6171d0ca4a9513179e2d24598930b16bd544ea568a0b193a21f4a88cb9929d7179458d4d7faa1a53042cb8e7b21c64bac621930d1b02022c4e1808d05260f7c43984df265628144f195110f021b8472c8df900461dac87a94eb264609149648d7ea9d728f4a75551181160234a8590f51e5e1afc402888caa1f0e7c422550d9cf6438c21794a91bde4e0ca8395090aca006c04695032a171dac3b187e4aa131dfc3c1883307d61882a83c2f317e2022a9c1c61b0c3e20cc9c14e7b9cf612dc73d870326fe438ca838f750ed2077400b801b2a05541e73d8f198e064dfc87192eb0ed24e6ca81859f1e32005a9cdc1d50112167c30e4e7ba736438c73d94c108bd53ae00d80171e5d53862cb94e10c394e6e8718e7b2982165c04982f305d60b949bf950517e220b441a85050116137c9f285c3299e03b40758d810d364e6c122910d110e53aa9cdc5970b864e6c1c654cb97722f3c5e694cb17814e6e05e80ed05de0f241c54e7b885e52a4a828e7b29a6186c7ba85651c9201bc9cd4e7b885e39ec00d8621097620cc03793a0aa0b0bcc7ce939aaa0727b48ffd1ff1405540600b855d1bdf167c6f754ffa41a445a706c32d1c1953f6a5894b2a9f72ddc5b1831b295d53e65ea86930036005ca7bd42729eb177450154b396e62f3ca598b30a9df53bc5ba54f396de1f0c5b854f196ea2f44a77cb3301b22d2a87fcb5321fe2c92a76cb7316920c541e954eb81da03ac21682c700e1351e6a38b66a9d32d9ca73c5e5160d539618a83fb07a50dde0a4837702a1538e193835ea6834d0459c54e1a99e170aa6fcb6d177a2cac5d48b1128f751ec7b354dd882247ba91fc83b247d536e00b8022a9b3010c95d54d787560e4c5af54d5908e20e2a69c59d0b3e0232a68c5e716d5) (ReplayFast.packedGroup 6 0x4e7c9959285004602544ac8c8caac3321452653c9a7922fdaa70cb6716a610dc87f50dd906e20bc12f838e8e5743745c640f7a9c21cac07b8597085e167c69d84df097601b4a0a8bd4aabf37944a8555ba85e08d2aabc43716a155463f9954b860a2caaa70c0f70b2e12ec037806d085e167c419872b1a761dfc3c28733274146ae18d8b5e9ef734447bd8ac281ef1cac69d80f729c2137c43688930d2a46ac30e5507821a3a0a496c92d1089538607b876d0e5634eca8388732aa253848c0954d0a0a31c434983f92a96005c00c939f1a1e43d4879893f1385541e07b95070ed955565ca8b850bbe2c5aaa8c0f72aa21db2aa9c0bd008555463958d3b1e1e541c34d94e08e571cac41985970b3e35d425d84df085e01b4037877f0f0a4e843999551282b1a54a0a55518b2e2f52aa7c63b17551cce0be8e0f0aca187a395c73318161cac34a861d09be46aa395c0f70e561db2aa4cb3d0bca2c0a6cdcb7f1b362e1a4e3c77f05da1e12395c7332a921a4c07b8c0b006a1d0ca8384b32a96005c8308019284e4e7ca1989c702ba11344e48a01064e1caaaa5c6e10fc605dc3c0828d2aa2170aaa4c7331816186ca70842eaa8f286c3e18b5d1ebe2dc250dcb6f1ebe2d6a032c01700c90e0e5de8a1b070501969958e5900320194a195545976217b458c5543811e1f9479e55278c36142c2e194e12a96510e04787e4a41f17845d84a778666510a399c0f7093a1db4a8395270b7a4f543b686e10e86550c399920f065a3cdc3968781056e29daa93c0f70eda541c259849d0e86549caa18f0f0d361b842e1951f01da03d43968e81210601c2aa1d4f101aa52cc5b68b2126822ce45b893390dfe0ebca9fcc51156d549e30e80f70eda541c2598035093a1d0c2e194e12a9602fc0e980890e5a269c34c94fd29e20354506933916da4d0468086feaa0f1b847878d75097610bc03787852272383c9d054158c3e1b040e5817ca68f2d646fc8b5c9b372e0c6fc8b808e670cac3998239056e0d8207bc0f71a76366c41985971a9a10bc7aa4d9b81ee34ec6a68873100a22246cd84b320ae31c4aa581ab0856420c74080e71e4d3ebe2218b4e9b3734ec25d842f00de186c89c941501261a6a07bc0f71066165c6ba84bb085e01bc3bf87851eaa4e843ec8e0f17aa1a54a99437d880e0f5a0bbc6e91c1e1e0207bc49d0e8603dc29a8d750b7a4f5460584df0ec23ebc0478d9b0f8205dc30887770ef64d1ca8f837d106202240678a97023604541e3437d865608e4111835f06fa09b20bbd44f011205dc311867903b6557c19680cea89f1ba414887849b373ebc4478f3d2106207c04482b305760af43c0883507020d8407f811b01aa0d446cd8b729f5f223c7d787db27d21f6400c89e313fe26dc4d689ed13f6555c20083b5087a49227d7d083103e0acc15d8309057a1e043c188350a160d84aa94f65a27214140478f3d1b02076c34a80cf2a92525a79ec16d02ee55240384e0b812e4a12135c38f070e513c02140f78ec2138c3a18f6504d63cf43e09139085e1ddc2e18e0b01ee19e434a95272abd03de30e819f017e4cdc0e5814f1082547c07b4f3d84d61d8426f8f3d096654fc2e14f3d811e12ec217806f0c361a54a4b426b9eca1d8413587c10fb64fa43ec801921e6396487a928513860ed41298c9884d71d847b2835109c600d43a18faf0966170ca70954d0cf2142caa795550dd21df4aa18f3d04d601c418482f49f5f0d4425d842f00da186c310954d0efe19e40a980cb266e1b2c37495452a720f1473e8f61029a28c45178f471266541ca4e4f658ec200d43a18f650966170c7d7953f0f822014aad86790d2a551caafc0d516e62ddcaaecfa3141d556e3a195332a8e03545b98b6716d62ddc7d1867f141d55666f18e56aa7f12743a1954b0cf21a54aa7934781aa2dcc5b68b2126822dbc7d18845264731448804faf8ec254fc01a8f650b86553428584b309be1d0ca7086790d36555caa79555085a20b4374877d268e09140389323058e1b2488683090276050c7d755578fb64fa4a1990f3273e40f487a55558f02553c7079551051a554e79e932aaaa301c414e80eb0115553e07a80ed00e2420c4f189b7135a40f44f6554d8c3654dc3104f65897610bc036806f0c3618840eb8f6501964cdc00e93e927421e0c4168fad071d3cf600b90f3273e43d468789c3080224fa6cdce7d17ba52c45068a0b1a02340c6048d9b16da2c849a0910116dd366e6cd8f3caa971874a708671017e55268418088aa8327144db89ad13da28041cf9540aa8f4b247935545897610bc03794c30c42090ca678360aa8701b425d85c301e203d40758f471cfa27144db89ad13da2804aa0c437181954fe1938331066627244ff89b7138626b4200893f13d94d1e03684bb0b8603c407a80eb079254f273ece7d268d54f61c483870086097c830553b889a2d42a9cd4ab179d2f868028be0aa6f075ca67472b907e20e4395838eaa6b2dd42268b60aa67137c35f5507929e340c79e84011d4d52be21e8b6ca8d710f45ba4d7f84622d2a69dc6571ae9302e3268d7486a32dd45e68b3316c20e8c21b8c0a806b0d4484f80351a761c0c385915a9a7735fc29a80350ed60d443128435093a12ec2cb864d0cae4f543b182932a6220d43748d3b0a1618441fa83f9256652bc22c84572866)) (q (ReplayFast.packedGroup 6 0x3de0658035065203dc39985350b7a4f549598ec922b93bbe3e08a0e8e6700d406580f70b2e170c07a832909664acc777807081ef032c01a873301ee35d2399c0cb006a1ccc88f95b70ed61d8cad252479406491c4fd55a59bde34d4ad255c7844a1bfaadec01904be52daadbc0cb006a1ccc6f791092a05569688490a0ab4705e434a861eab3f2e04ab1c5dd172152dea5b8018aa4f4424046935ca94b1a4c9aec77f138e1f9288fc0cb006a03da53bc61f125f0f943c240f78e160ca425a92b301ed1cce1948529085e4acc38580f787de388c8ae82930ce1032e24e80f72b3624bc69d886d10e6211c4268885110e0fe40658e8f0976165c82b87632a9a06aca93855d00e21ccc88f80d516da2c845b793af169d1cce7ae869b210629dc0ed92ba819724bcacd8d3b01ee21cc2148c710a52032c213886d109a1ccca6a954d2b4a4d72399c8330e6550d62ed8b90925f03dc3b1892ea82b558c08e492f81ee1dac4974f5b81263d6a850c08b011a0224032492fa142566ca5290a101ee24bcacd94150c4a16f49ea95431122342c9a195870b2e12743a19434ab0f2f0c5dd8bc916662d84a6fc7c3012d50d69a1943529bd550e418884b2b8a0b041ae54dfa6863d845178cb711223394ad186cb29be34ccac35435a922523ca1a95359bf22db2a0ac92f0966165c2e180f500e203b485095271d023d748415343ab722f42850c0f70ec64282132c265070d428607b876b2b3e03dc26f892f2302566c60580352b8e428407880eb034a1b243608847109a1a4c34a8065011644c4a0a50a1ab3603dcacf95c7125e12cc26f91811816165c01a95272a86559c33c806521423d84a9a8a311bca56f49a150a1907a56dc8509131106a5736aa992baab8f2ef45bb8bd1178a2f2cad0cb352b422d32acfc0f7125e460407680f50b2e566c60592c90966137c88688472a86559c34c808b00c924beacd80f70ed61d8cacf892f29491cce3b1876b138e56ec3bf93a10f0a167ca8580910e65505673e95352b8e4d0a497d59f01ee566c3b1876b097601bc036842f09be35d401a849d0e86573473e892f282a543436588332a52186c2c28679126628c47b05415ab761dfc9d087850b3e505439955cd907a56dc06583892ac64cdc30f86210d26167ca9e55b59eba1dfaacfc0f72b3612ec037806d085e35d4a61959f2b6a085c121559f9aea10bc25d806f00da530cacf95b4925f2ef45bb8bd1178a2f2c5b186cd0f160c6c854892eab97379c8e655c996ba401c58f55359cfa2dd45e18bc916662d2c5b0953504a61f0c60083951bd1571e0ae8b47168a2c745818b3704a61f0c1d0844d1bd23002ae2c83110960d7aae1cde706e157065a295bf963a3f2c59b55bd82ba2d1458e8e87166d428641e90a0ab77271c7f28e24ab732ddc5e28bcb166a46b45b155a39e6e1a64ad155b7909a0efc88655b5819653441b0859f2a9956ce5d895b1972e178c58c5343a6862ce2ad7cbb5165a2a4c5a255ad965a2d6cad5c78b1c2d50d6a1a8b2f16ba56a674390cb199150d6a1a8b2b235a2d62ad3c327077a538c41c95a5842e2a5aad1c9b7135a008c50089c5235a27faad0c78b2469567e12182130f0956761828e26ab371da407b5599aa9e2e02395c72b172d553eaa78bc2ab2f0efc1c454d186c20d6c1e080f8819720dc310913901950d46a8680d529a103de1a880f71b97195c6e5559596463a1c5a8538d9162401a07bc0f70eba03dc3b3938ca69b4d34664538d86a218949c68bc1179e2f1c3e18bcd2b272dccac8ccc918de395a9c6c351271a03daac2c7c31cad4e363128743096e531cac7938d2b09563eabf8b649d0f094c743558d90c210046c48b38ab1710042088b38ab130464830558799922dc2ac2c8452afb0ed423f549fa00a395a1a8c0f706a2527c439544b907e512c41c549f8e8612dc3ae84b50ece31c4a598fa32a1a211450b88b12afa55dcac187c32ae2527aac1cfa3108a56065058c9d1cae55fe2ee8b66aafb5174a86557b870e04fc1c75579832a11d2abbcb7102ba2d1a062c0c5008542968528b76aaeb20bc89c557396ea2dac31d8b64aae310f45b7556383b6558aa42d485179d558e0e9861ea15342a45c45541aa8e21e2a95ce572a562daa1a8c0f70ece03dc3ae83508d8b1a5430f81cb0d89548e07885c29fcb142c7f2551f865a54ba1a8c0f7096e0d445ea54fd9c1e4c2a1a8c0f72a460d4444687030e8654cc33c86950d262104ab188392a3e53f4a598a0b193a3d8457e9540aac7167c30989c72ac555be1d58b4caadb4e7c7b39432aa47548c07b870b09be12dc5ea888d0d921afc34a952f29370c9ca4d5569873224b2a91c0f70eba548aaa0cf6114fa2ddcab48bcaaa3f20c4195832d2a3e5502ab5c07101ea506aab4cc8d16c555060459562aa472234a9180f7096e2f5407b84df085a1c0ca9986c9034e210421882b70f0a184c41c869906220cb4aa050a1a14220e2aa1d5670d2a550c30e50a1a1420cc419989ad02ba2722ab3c50b0d26186a985c781264a4c2c3f2552381ee548c44680f7085a1c2c381803509be54cc36486950d26069c218910d056e438c1dd878102764c941c2556587a206fc0b350dd906e20bc1c78af721ba0112aaacb09201a2c8a963d5551d7f4b1c75f52e9a5d22cb2877c3d721de0f4aab1d0f50032) (ReplayFast.packedGroup 6 0x2ee27aac3e50a6a03dc7fe84bb0b3a181c9988653085e188c00f84df1c9257c40be809103961b1c7aa935cabe30f9429a80f71ffa57be25d859d0c0e4cc43298071085e57b672491f4abd710445a4559b887a42927fecffd0956566aaf4c86129f1564eac98bceab6b20dc30791b29ffb1da47fe530ba5660ca4a684ffd81ee181c1f28535006a4c2c0388173035e3cb41f88837066a0cdc311850d0a160a640448ffca6171d9c38183e5006a12ac3964ffda1ea0064a7b44919646094c5a840f78c0e0f9407b86590b2e3ff4065801f091a1244311817d01224d727fec3e51ffa03dc01a93d526160a4c60b4ffd87ca03dc7fe53e7a2ba0ca415a93e681ef1dac07b530b8cae4f5439688350dd246cc0bd90a09ffb4f5401a87030962032c396d1f505261844285872d23663ff41f940f789520f94ada8035093a1d0c06580f727aa0a4c77788350dd246cc0bd930aab6b0f9401a87430e0612c406580f7294a3bbe32693d50f0a184439691b307e60cdc7778a0513f619fc4f154a585264f52303d5e90c0e0f9429a94a52b6a3d6caf58e490ec654b2af5d5b507ca4f5425483e50c1600d4af555b5a94a0f943048c0b0922271caf254a5abd2181c1f286090e061d6ca5295b4abd7032c39691b3066e3a02a52c6070eb61c0caf483e50c125292af4c76b0c0d579e5d8934d16d535d69d78b5e8c0f181c24883e50c12271caf28d7517a9577e7aa886ea9f3531c5e64d758952181a396c335051e0fda303c3e5006a032c30495df0c0e20d419b8785138e27b4044829327aa53e2303c5350c164a9c30383f70e5a0a4c9ea8d74915f20f445755e58d261a5400d55dd96ae18ec5a855d997062e4c2ef8b1487cb0f94248848d1e2d573e21b8b6ca9fb2cec1188b22a80321cc2569400a7cf4acc1f751b788862d7a7f2cceb16b13d962ab8565103d3c5e2ce91391fca271c00d4ec9975a2e4c73ac5db17051cb638188388e175154a4443e58e163b240658e750e5a310c30d861d24c657741f1817907ca0b043b5850b01963c5c37495cf29f93c5e3b5850b0116542c3c08703236d1cb673a870b019600d4aef872d084a108c4368071110e14a46f78e808e5b1cb473a80350196577c7648f171eca37bc49791b78dc242827b2cf17006a032caef870b1d9203dc2ae86171bf610bc3b185c31ffa06ac8db88389ceb1c2c76480cb006a3b144398e751886498c045808d0526542c69e4e758e5a00d40658ec50e163b2478b8f651bde1884850883b0dc239d43c24f658c2e0fc43b1833721413c5e3b4870a8e5b1dac385c72d1d92032c07b80350e861c2caef8f171eca4f9c6fd8def0c42022c04683e50fca1e0a9f3c92f0a5220227b2c72d1e2e00d4065870b2bbe19e407b87431eca37ec6f795d89ecb3b247f2872d1e2e00d4065870b2bbe03dc3a1938a9e2f4f9c01a80cb0e16577c78b872d1d9203dc3a184df1ec9577e88486171c8d3d961fc8f65105a20d46fd8def13da27240228043136e270c1c78231149e28026fdc8350c2e37ea7b2c49d125e14a4217940d125e185c33c8eef07ee0a4c14c877b00e206ac9858f652a014f9e065803527ce3b1619a8ec4a7cf1c2c065803527ce20d41f783f11dee0a4c14c817b02e627b403884b329f14f9e3968f170e163b2406580f7006a1d0c33c849d27ce185c1f883372615202649786171c8e3f9433c8ffd07ee0a4c14c8071035657644049500abb327b44e489c50046278caef95d58f86283a7fec33707c2022c7fe538b8cf24d7430b83f110620cdc9c589ed0046278caef95d49e2f1d9c78b53e79bde44e43bf93e713da27244f187c12bad3c5e78b8ec90e063f9438586790e5a032c07b80350e864d7430b83f11c8e20c4aec4f178ece3c5aaf1c1ab019d3bbe19b832f07c227b44f18bdd1dde1e02991d06700e124be49786209e2f1c0c385872d1d9203dc06580350e86137c25a940d1fca4d7430b8f171c8f0cd47234f179fca19e4aec883107ee0a4c03881a7035622343648e810d3620260ed80ce8e171c2c07b80cb1d92498c149861d02f2186c285872d006a12743a1876d26460fbc69e8f1710120b1a991cc4307c60b0498586e91eee3df400c530b93da27244e189c5136e578411893228e17032c764926305261c0c3c0870b26160b1c40482e7061d4c2e0658ec90c36142c30e817924c60a4c381870b18861cb41f18767261557867d18844abbf010c022839107320e14500472d819600d478792830ec21cb419a829b003241960bc83f68e5b1b8476480cb01ee00d43a190652bba19e4aec86e110621cb44398f890efe10942948070abbb3b2406592632ba7108c43950658eba032c3708ec901ee00d424e874320ca19e4aee8831107e1cb4ae987810a5210bc30b829300e2170c0d583f0abbb19e4aecd5d92bb70cdc41c55d993da272401189e3136e299caebc3af141d419662189ed1392008c4db89c313fe0ebc8328ab6abab299c50755d39bde1dfc4f689e30f822f7450755d18ac215943a055cf8dca52dc1308018ab6f0a3c1114ec9819603dc01a849d106620bc41b85970b3e3b243b195b7085e44244e389c9008a010c4e1808d0112455c4db838f275e4a12adbc7691d9135fe6bf8b32a0cb1e2c8328a0cab4b4f145ae511f88862d6a764c5970b3e540c06580350e67442441b86191c8d))) (q (q (ReplayFast.packedGroup 6 0x2f245cb87c310f2524c74d85dd170d27165058c9d141a32dc53193eb208a3d9c36d8715047e1f043bf850500e208f4b00867910ee52d46e587c32a32455cb0789c4a08b1e249794dcb8db6580438a87810efe08fc11e8ca10a0a546401194cd1b950ee60348b752c161d9c53187431642411442283b9160e2d9c5f495478bba2d92822cb6f16e21f0c56a8a5514c61d0c5068a13141632dc7308c9d10f219e45b38da906962dac8228789230e1fc2822c6db2c021c5411f823d274254644d685050b3e372eb07807087b3582c034876714c61d0c6e583d9108a0e945f48e4914c61d0c5f48845074611fa2a1c7090f524aba1ecca0b193a0f645e18bc9208a2d821ecca0b193a150caa3854f10ee0f645ae96118f862d6a1ecc7c11416302464e8a0d129e32dc18d912107b21e2485187ab10ba061cafb96110f861f2c5968b810746190c22a9036ac232cbca908bbe87b30c6c5058c09141a253c45586db2c021c543c0877f12a208fc11e8287194214141fc83d9299a022c0388153065a03a4067835d01fe0e447fc45439416327450989db1cc2283465b8c0110f621e458f8a9514a22b445ae8b5b089e453c878961110be21743f885430816146c7f3561196b62d745688a51152a1b6c3c487912c021c5411f823d2742280428280a900e2061c46090c7113a37ce36987209b972dbc5b88b21169e372c3e18ccf108a209c5098a0b13b632746048df297d3165c5f4560b80d21d9cb0580d51d3654bab05c7432c2153ee529960b04be53eab08d57716de1f0c5908b39075e21145058c9d1a8e36a45b58e9b0bba54326f9ca9915aa2dbc5908b4f0f86333c12992f908aa21e4369836d0e4e175c2a58df2abef165c07a95f6ac1f05c430e533b8b2e4ceab06cc1713d909e60cc827892a3254451883d110f636ee1438dbaac1708645295605880e0c541e849b984a226e2624cc490689540e0f48c1c9d13165c32692c89b972c841d18b4e94c71c1c07b40698e8620243c487092c0a1ea485187ab02e6298c034832f1b960ddc1fc950317822f1c5e78bcd1d122cc2a81d5e1141a32dca8195ff90be2f42a81ca131cc2283465b885f17862ccc5e483050f861fca6e5c6592bfd298e0b98329256654141bbc3f50eea540a034c80921461eacb0287010f1201a45e08bc7179e2f345a487c314c501a60c387890e8652c45068a13141632dc6818e61193a372c034960b15fa29f45608bd1166a0ddc5a68b6317960c14208931f1b92110421f87f3045a151428d8c1cac1705cc44696070cf2498c30f9609106e1dbc3ba81a71d6257c421a94b49b9752c45068cb70c4a01a6034885d16c2110c6e54a63979e46dc5318bfcaa0737bc31088370b3a165c1fa829b2a055826931861f106e1dd41fa560790fa21e4ad287c3223d01a65e88069169958163cf8808a36f46dc5e75603a7aa3602a80d5011885141e1f485070c45202601a88090db61c547d28e7b2bda58043968c29223a109403885051bde549a396c6db058254c4396911cabdb1b6c4028f629cf739ec436538b884630a28ffc45908ae0062700c3371c013e9669a823f1851202601a87430ece1b6c9c591ff1f4a58044f183370b3e05ecaf68a7f26ba1414404937f03ba50cab00c59d2bf947fe8ff8a7f26ba141430b850d13da0cdca3688099012575e95983f0a8db4dfc0ee95eea7171b6c19a9109053657ec282850b0f0208ec03887e502e64dfc72351ffa3fe16742cf89eca3ff57f4af689ec9f4b1b6c3b380351f4a0ca438a823f047a47fcafe938b14fe4d74282860925664aac77b95011d023a6ca8151ff8b3a165c2cf91fea7171b6cafe95ed24c6549c0468089011654649ea850528da19da7d2c6db0ece1d0c7d28a7f26ba1824286880926fe077472c95010032008c3e195d6901329fc9ae850d0c2e184c30485051c8e20249c555ffaa322f527d2c6db0ece00d47d296010b3a167ca93850b0c3257fc14d8e470f024dfc3f255ff8b3a167ca93850b2bfd580601a87671f4a1b6cafe95ed2a4e5804282850b053608ec3c0926300e21f949bf8f2cabdb0cdc0bd95f31886188ca98937f0a0a142c03895ed002d580601a95fd011a57fe04587e51ec557f6286849b0efe158c9ae55fba2120a6c111850b0f020bc43f255f999a221eaafbd3d50b8d57d62ce861d0c3605cc2808070abe705ec62191b307e2188c9ea9519035e14ac33b55f1aa321b0a0beca3b02fa0902aebc6790032005c68795d7136d57b60ec95ecabdf005c87a55ed835a033a908c7db242154663279518a6ab4d54120547d8a161f643bf533b8c9a16fa7fed1b327a93d56037933a9ddf19fc4fd4dcb97862ccc5e68b6107ca2d2a303c2c108650f961d1947c82fb0b041f9403581ee1d8c01a40cb8b3a006c0bc8622806b0f946e580f70c0e0f947aa80350196007c2ce848d0c46068c0be81cb0ec212a426f9331111a1b1a01ac3e50a6a00d43a18ffd0b7a4f549f395ed091a18448d988351ddd57b67fe80f707ca4f5437091f4abbf492c6ab4ffd9eaa0f9429a95ee9ddf0a4c7774f558eba03da724cb530bba2d4207bc0f71ffa10bc1f28535097616743038f550c46197400f8e492bda05f4048935d01ee3ff421783e50a6a12ec7aa8c291c92305c15b95deabdb03dc7fe842f07ca14d47aa95ed185135d65e08b311aea) (ReplayFast.packedGroup 6 0x2dac1948d351f1230a2018c0312b3d430e3d18035218500c6018847e9e131e5c209885e806300c45eb8f0916f92a1e3738a86a16f2b642f38ae48baf1a043418bf7117e190420a88608063587401889488273177471b403180d258743668679141a284c50b8d01198e22c46fa80310676175c09c94c6a08309443e780a6943310d4a35832925660fbc76283f10526090c338836091cf285c4588a0d1a022862138c5230ded04e62bf90c30e8604e413845d7876a09ce04e80990e860a0c1298ad1064e027404d90b708e504e65069237141632743a18a1313b62b2c36696230d3e17ccb0b887b19ce1f042ee91fb03760ed433c81c5141a1d0c3668a1313b6588c50b88b1142a239c5058c090be6175c09c424d852601c209ccd01222a1d0c3669623192232dc641847308de22fc45e840112f20934820898511aa02bc054800b098a1c9413782730df204e43c48b67161649c4a8c807103ea2052938c2932106305c50250c38f461414327853aa16f027404d8435087a11d456a83f907de3b141f8829302f65464975895884e3283491b8a0b193a284c4ed8acb1a024454648869f0d9a17cc13883b5141632746738ad91426276cb118b790d1e2fdc45f8971942e22c45068cb7082a4c5c430427195b21b3450989db2c4628346808877038e029c390854b2186234c4b884c1094a440413890b6a46f32dc6808795246e4f6285bcad9141a340488a8c91142e22c465b90c7094a105488095e904de55e2018c7430d9a284c4ed9623141a34046488cc71a061f9cb10927116962e1c6bf83af216e481401786fb0f9a148425080310d1e2e5a938c7430d9a284c4ed962324e2587ab11c03f007a1c92938ca0b193a17cc34f961719ce177459e86cd141a34048ce91151922284c4ed8cb70462305437d88bf117a23042508979049a4104938889cac2f1b345058c9d1426276c5658877038e029c390803d2c2d588656683af2175587e5058c9d0e86284c4ed8acb141a34046488cb711561b3459d8a9d29fa2b641d792390df650a443b82aaac3b01a4b0a561b9852498ab0cc65111123532978c2ff25e1585e2a591fa982b106460a5615a6e62dfab09c5e7175137d63a1849d1bea03dab07c8bf0ae219040f586b292af0ad44ab51d39906474a50cd2df1431175e12985d6849b003412684c50e49467625187950ded175e392836f0bae07148ce47b78ca222243db560b8a96174c24184c4a7c308c41d78845141a340437d84a1240a148450989db198e00bc50b88b11416327468190b70f9a00c4223960a80630ebc46489e10f36015c9f083190061582e96f879b13c2279446488c50376103c23750b784620ebc4228a0d1a021bec2508a1313b6331c01783af108a284c4ed90f10e421c8c5058c9d141a283c43d854b038e430c81690b724e1316632b923110e6034462c55f781ba57b62078348ab07072c0ce81f6aa0f25dc25254eb8c9a28f2a14c8451416327450989db141e1c8443d90c308f225c4252519d8bce234a490c597195615fc3268a3d102a20340e5819d006a07dc27381410b8120262d9834888932f249ad8b7087730ed41db8b0080d311245e78bc500d2298c1dc8bcb0db61e9c404871516ee089474c8b4d27a224846c6516f81da48c274cd16f285111260348a630772112436d87a70e2a46745e08bc70f862cc45b98bc70f4e3a6472b843d22de28dc9c68b48a33b298c03487a70db61c541dc84490e864672a14c23f185244728cec7a70db63a641608c2910da224c74d916f147654343c087c12b0545be16087a70db608f463885052741430661488729e87395c5b24e9990e640a43288892981b2d74a298b1e889301a43d38808877301a453187b110120ee436d8715047e08f461493a1223a141463843b980d2298c3d886db0e2a57b44369029058230a217dc7b10ca23d0a034c3b905f601a43b38bcf178a1d0c2248b99181a0eeca754c0d8db62e641938a630a86372c11f823d2742141403895f7089717745c44449966a2f445bb8bcb179e2b0453e8afd169a035418a83af080e24b474d88452a1a283406e80d7196e340c42f8e3b0f2216a48ce90c0877301a417d8b7716c60c6c3a18767179e2f445e58bc5158229f457e8b35074621146068a0d0896112465b916507721f14464916f25522ecc74d8b89138b191432188bc87732f1412983a316ee0c6c3a18845141630241b68a1313b63034224844b14fa2bf476387272a0e2e6217dc06907722dcc5e68767178e2cc44e28a3711620bec1c884011d310bee4e28a3711620bec1dc876700d22dcc0ae8b49064e2cc436d8bc714c6150cb008dcb047e08f49d089ed0a0a167c03880e902e20d7406783f9022e2c5c182843d076611b24e2c3b90ece01a45b98bc12b0a2f1a1ecc40128510bee1dc8b5f17821d9c5e387c30e8601a45b98c01146237847638a331cc228bc65b8de5179a2bd455c8a751662094c8a7936b0e461c9c3698b950986043c0868e831132225c17d898b22de4aa43f987f90a4615ba1dcc3b92c160f6419380690ece298c3a189c5108a0e449f58e9b1d7e1b6c2a18dcb2c1e08fc11e937f27324e84770cee10f01583e36d96011b9653ec11e83852b9b045c02153eb97aa455e5f48f26a08b2b7455088d29b970c9c38a835f105a1b7436f95cc938b282c64e89c51786)) (q (ReplayFast.packedGroup 6 0x1aca404c57f21864acc79e88090d2a1a4caf7946d05321ba437390f59c0227b2263c4c70af6430ca4244c7979a2e142639484a07b1e548ce8c5197e6018a263c6791e822bd455c8a750e8620245b9843d0802203c3228643117e254c5188a2f1bc241042638c5092a710f457a8ab919ce21ec3e7895317ed3d0688a8bf31e113146680894f222a231445f892317ee07041ea820d07a5203e5b984010d9a2bd455c8a750e8617cc4309591144628742a787cf185646745ca868f0b0a2fdc498898106460c8427c88991d0612844794809a5663cf4194880918864bac9c189ed0a161ba414d921107ea05e487a4809aa320a4c60b8e0107ea27b43089108806301a43a18031101e2cac40487890f421e947798bbb22de2d0c1d788e7908a283446cccb717f9202640780690062272440486572c32589cb1891fa901301a44078b2b176a2ab457480310b461f9c3a18bbb1dde2ea44738b43075e21145068a0b142e32dc6818c9d11623bac4048a0f1a5a21f43e7844717ee2ff42088d8911b2261c31f8799045a0bfc80e834914864c6256bd3d5261920260348743101e2cac4738b43075e211450b88b1141632745068cb7115600c477780d516da2ea45dd8aad15d229a44e4880917fa362422286a50c7e020c2eb48e7901e01a40188eef006a2fa47a048158522521a407c0310b2e203c32b87a1006a16fa407c03113921f9c3a1881515ae1e243d2880d101e3bcc9ea903d22de239c5968bc31bee2d12473c06922de1d0c36688e72bc231446fa516fa7aa42262cb80f50b8540f636481a523012b5e40a80310e8600d4777903d165a2f0c8b780d5168a2dbc11883af108a283c5068a0b0f8232dc6818c9d10fa10d4844841115ae0d228b7cbab006a2fa42f68b12a07b00c47778035102a01a44e487e70e86239a648c04b0509239e4738a49151a2b245998b290bda2c045f495e11f46557458e8a0d11561f343e782ab196e48dc2238f091dd63072473c6cd0b46239c06a95e11f4655745068a131416285450b87cd0f9e340466389db193a27044588c912c42588c43e84351a0634043668ceb088e2fdc46488d9130e262481e8bb116ea2d2c6bf8b61240a4404b17832f0a420c64b0f879b07f2015c17f92771486038281ecd03196e340491b9115117e583c20a8b4110c208c40cc834891cf2fa44a48a0b193a21f421a8f3d207a239c5b550898c4a4f54430829307f234f279ec3292566587a777c0352675205601889c9102a19e42e0949093931e8c282857b0966195429d4815806219e42cb88150f4a4f54b0186710b85205601886790b8220548448b28902b00d401886790b821d0c40a8a31115621141d793eb1e41205640a8948924317b456248e78bda2c1a40ac035006219e42e08743102a239c43b952a91cf0ed43668a1313b6588c5068d011922285c45888ab10f6239c3e08e4512420354a5382ab1671248633c8be9139218944904e458136027423949c99b024bac8b792311e7a5282490ca1313b641043669623141a34046489545196e48dc66485d716d520561da8a171162284c66380690e86205404d809d2c4211cc9598329086a587a40ac3b50e86284c4ed90410d9a588c5068d01192232dc4558a0b006219e42e085a3101210d443b81c70e42152c466897b2c1624c4188961f2566524c88a92372852175c88082311681202601886790b8221ec3e0881510124bac987930d2106272415589fe901319e42e0862527aa0a4c3c0883510120fe44309492902b19e4959832910124bac987930d21063bbc9384809a7aa0a4cb1687828b83165c3268cab147a2054ab392eb101a20140ce81cb006a24840fb81770b82039c02340318062567a139c8090df500c6018806904e639145bf96192c2558c6a0680a4a3f703545b64e45ac3247ec72250f3802e43ca8fdd6190f4200d43a191faac5f1b3490283b5129228346808d0306824074880840f0a4240e2b14c5410e4147eeb1591fb2c5158b630883f4ac53252481e8a0b16ca327443e8ceb086a58a45a851fb8d9a25245068a13141634044ed8c9d1922588c85b91faac571e84282857b0cb614ea9f0c0d516d547ee43e86cd0f4221643f393e123f558a61979479ac3e3e24a3c562798e221ca139c0692c2a09cc23f5625a2d63f9a139c27317a958764c485709433525c40f82e10f0509ce1da80690afe430c018874304e62864b0bcad9243b177456e4a19908a282c64e8f671426276c82086cd2c4628346808c910fce28645c38b7916ca48dc88a834b141e21f467587c1086a111c5a88bf7065e22fc0c38ef300e20a4c90e91b2943321143668a1313b6588c5068d011922282c64e887d2c2e445450c427380d21d0c4228a171162284c663803104e65872b0fc3f107de05cc12642738e8609ccb10561d8e8621145058c9d1ece284c4ed90410d9a588c5068d01192215fc861961d170e2d9491b9115141e34b443e8ceb0f8210d42238b5117ee0cbc45f81871de601c484191b3052605ec60b8a02ac3b1d0c36688451426276cb118a0d1a0232442bf90c30fce587488a8a1911cd58763a188450afe430c3f396179426276c82086cd2c4628346808c9114163274696887d2c2e286650c93e11695585e65b923723a500c6b0b80309c8b391459151fb8bce47ec5a05617ac322f528fdc435087a) (q (ReplayFast.packedGroup 6 0x4f548519071056a1e02b1dc50b14f558968519624ac730fec496563798460adc218563594d22ba45db8b6d191a2d62b19c1cf03b2053ab18c85d10c2100499c51dd802e00648ee89c2ac335264b0c8b5c9877141461d4db780da14e46db562f970e177c5cb5621ac422f02938c59f24e158b636d947cac572d942488f9f16a1589636d937f0f02328438a47b998521ee494956239de651f2b10ce8716bd42362008cb7129e4bcc1e887892119586618d8984ac270ebc555560f821e3a0ab06c0190036270a7fec60b1ff933be0b38cef060d3c5e373850d1e2d39be419817b1cde3802b05c83106b92a1e2ce8a86abe733245b355f199922daaaf4c0f121a148c6aa69230ab6f300c32e9585984e21c2a76c5530b0215643bf448385263802169c7c30d9a2d2455c8a7516e610f418a8e57146228bc49c8de11266253c68b8a07090653b41e880b9040e0b4c451890d12460964874931eaabb196c43653a58cfe4e92aa2c505281954e60789180aa4b2ceca36c5dd1679254621e83fb062a2542781c1731e06131a9cbd397251903de2cb92c901e62fa407b93d4a85737e45d653bb962617945c840698bba2e02018c03100d21db26facbc92b0a2dd26d1c1a5034e0d72609cb831bf22e1a406cb931bf22e5a018c03128da195c9bb880d006a304a21cc597087100c60348031166a2f445de8bc50d9a2f3ca159477076a288c5068d011a0637d49dd8bb32956165c2f68b1b17d22d342088231069203446d18d88a7774ceca9c40f7a77603daa84c7a311e5529e121821704261a0aa50c2491931525e19a95b6a90f51745e7546d806254e2a1ec4c111e950ae0348031177a2f3ca14c8ab28ed4f2619a83f499471bec651931ea7070bac1f84db78c3636dc30f428b85160fba9bbc6571a994dbe0438a0ca1d7006c8754f9d9de61f6c7ce45ab9a02340c2d58984a63324cc2c28b94a61f108c14991f5106a0fd2986c3fb075611b28e9cb67062a2cf28b7cb6b062a2d028abcf67167143d62049624a18718fc3ca885c88131e5c204885e9ecb39e445e4ce18dd251f467080189aeb0084373942a99c31f6c0bb4c138b2e16fa5f9c6e70a1a29ea4a9ccc916dd23ce2829108901f280c31d89fa90130cdcaf9936f002d1a0e26385050f091a069ca80708b8305cc31144c786524ddc0384031898e1e84018437798e221c2018c03106ee2dcc5e68069098e1e245dc8bc10f4a3bcc9a7818716e62cc433c868122de170406a4681979a2e145b98af514ea3d04979880f143a190c64e88bf12a50dde0188bcd098e20343c48b3100d22ee45e087e70f4a3bcc3d1837722de2d244798e0686ef01a45e08bb916622f3434081870f121b3457a8ab914ea1d0c5c28377175e018c31d903d1012288c50e8a27117e378464e89c11316410469691d286ef01a45e08bb916622f3434081730e8654641bb8b490462304c5e6437786524acc1bb468182e6061c3c486cd15ea2ae453a87430cf2580c5c28bf3175e1a043418063207a202451188bf1bc241045fb4bf382e65464af881a72c111ede4c590c2898f131c01a8031166201a45dc962b17e61edc32b88732c4e48c45a481ab19c201c42118b728f6f00c45c280691782131c5f980352c562cc45dc8d7516e633847b38b4914621edc638962710de37945d78c29100a3a1c8418b5f1eca17a458b4f65864e0eec1ae835b01ca0ad4b064d7580d200c426380352c563d945a490f51aea0cbca3c81dd08ae57bc28587d927ae54241498c28a1eb00c42638069006a58ac7b28b491aea0cbca3c930f08ae1164419947d2bdd35d659883a7177208c45c28bc116be46dc6ba8253062647344a18d030b620d127b2cc712c4e21bc61488050526420c60b90f497e75864a4248f397e62ff2263c0690062131c5988bb9169208c48ab930d179a00d4af583a719c223cc5b9832f1dde4c647ad8f650d3607740bc8ef723664f5421981ab24613d96447850b0fb215d47b287830566525a98cc32f0b2e4c3c93893190fb21f6caf781792366580a98ccf7713da1b9ca1e530f88b2115caf7850b0fb254943c1530d8cf21704a424f778dd20cd47bb51d397ee15c40dd86b2a2af131c03480311782455c034803116622ee45a48231179a2f043a18c13abd60e9c7a08b85179a1b3457a8ab914ea2e542c291d30d9a304c5188d2d1ba9304e49c9289218a24cc1a484a10632304a938c3372be5455e5988bb9170a2d245e686cd15ea2ae453a87432bd60e9c5ca868d0d1e16148ab91d38c8646745f995e8a2af3d0411886cd1baa24e46f0928912660d2482084a1063203749e44dd594460aac628c44523a523ce57a8ab914ea2d7c8db931f12720aaa263c03511e6131a50cc7cd09861c82479d33b22ad131e01880691772131c5e04809a22a1e5c62844c7970a2f343668b3115ea2ae453a87430be63d04263880916e64d3c7b3934d0f2a28c451786451bc201744608983172a23cc27c85470f9a1c82479c6cd0b0a26141918321113a128426088f290132cc45e68f410d9a1f9c3a1832910122ebc31d903d24e23cf403785050af628643e087d90fb621e4af78a2f02f232dc6ea4a19911e2862938c63b15ea2ae453a843510fa28c45178a351bc232dc4e090411906017445f898f218614f43e6809716be47ee22c84572bdd430e5fb857103ce) (ReplayFast.packedGroup 6 0xef41e08b572d4a2c3aab9d57316ea2e1c5dd8bd1172e524c36685851ece28c451789331f920c6c5a583bd16c155ceb4895730c760354b51569187824bb2864c3a901b6371e86482aa92ab234c6e38b6b17662ec45d58ba90d9a10045be8b8d0b0a5a44417883d0c3a2d5c0a9831b12aa3a9ab52c31b130a250c95b5691869e2152accd5992d215a762c2966f9ece3f245175573aae62d945bf8b7916760c54200843d0d9a344c5188a2f1266253c2c1909aaae72ddc5c48bbd21522d3418a863b1b121b348e84dc79b8e2f0c5e295992ae2254c50e8c9d1a262e42aabc2c100e1371e80a88d3069e371cab9872b10aa20bc41e861d02a641628e2c07f060d371e469834f1b8e2152745c3270b3e16748e2965b1d15371eb4e882f107a18740a98dc72cde2dda6e3cfc12d2e10046648dc71d4d416631d95dd1712555c18d8d5708024162af3c34f10ad533e05f819f01f1234e312834f0be65a94a678bb115522b945d48b7d16d62eccaf395f10d9a100421e95910a9e288c50e87cf129a234c8b7831b0e522d5a469c3d3126607042c288d2ad4b1894b4856a39f825a72a67d2ed0c4a5a74a678fc0ad4320f498454cfa99e0f0406a54cf869e215406a8831105e20b47aa93bd2c160d6c0d686770a7214ac31194cf011e5a7e6508784ad272cf4b498b4aad3b5a545b2569b970e2e24aab8b23161258ac4a09084ad3303547e1566f97a22ef45b190a92cdd5a5e2ed8b52ad2b2e1c5c48b792d2719fc9a6569196de2f0c5e29491269959be66486cd06364742b30cb8717122c8c5bc966116110d3e1a7822f0b2e195c2e18d810b7e067c6018034a0872cbc5b88bbf176e2d1c821964ca3372d0c7548b1ca11f221c328908e845f00c43b4822ea05340a4aae8c709b6f069c361422f9b6e08bc018834f1f9a221c8cd4fcd9f9a0354a4cd66f16cd3f363f3950c9b6f00c46db876b177d36de11780310ed62dc45db8b47165e5264362c6cd1f9908be018834f0d8a08bcb4346c5910e19446d6886d18e214b429986c51b6d41fe44393969d93221c685422f80620d3c3829397109a221c764822f20fe2ddcb47cb6d1642537c5a7507fa0fe59fe5d48bb31652537c5ab507facfe2cd4595907f163e1f0c72b86cd1fb959feb47967f1732537c5a9568f977a52045ac968d8636094cb45c39b1bd559fe70b82531d0e251c4ed8d172025385e2ed8b50845f4e5c38283272cba20cc2cf859d21aa08bc3d68c0310d24abc1ae821101de4712382c88528b230a47bf434facfe598c3828bc516de0d3c0ae8b44869f0d3c70b5689860a446ab2bc5db1755385e3828e17168a1c145e2870516de598c0ae4e1780621da4382966316de595c5ad8bc3177e2ed43c58e171659595e38296870e0a2f0cb318bbf006259ec5da878b107a2f145b78743165a5964ab8840126b60c1497987c1144a28a4b2b8e61116237242388a578ad2295ab43cb81286a2eaa510ca21239903f6830801701f91c1601887690e095a0e2ef8b189f9b0c547e647058e0a598cad0d68529e2303cb4195a117795a16abb8bcaad0737e4b40c15d168558065e487c317a153b65db87c31779510e0489442a97758bc58c50718a721efa531cb89113726545cc47059136165c3828a630b7e1c14531889b27aa372e11f907094bf011c0468a5e8e0b226c1a7d6630b2e00c41a78035096612a43df82c505863834850832b0d32212c957434facc600c42cb933b17d216fc2e2804d0caa4f54076834f105a20c4425870506b64abc15b94ed2c021e14273850b09a51c1616182392c0242821a7c5970b8a03b499d869921423d4c1a794ba8e031c143808dcaacd359a45b254db8032536a44dc0310ed2226ab3fc769006159f609080ceacf71b6c531883d077a0c9c6de85430b3e167438a94fb047a59e60218c78acef554c54b567585760af41b0489b9136598c5e48bd10f862eec0188b331bea561c519965d1cc220cc754878921a9226e44d9663176e2ef43e18b6d00621d0c595840107b23f2c3c48b5921aa599e419965c93ab27546f6489b8062599cb3187431136303ea9a8b7691371b341c18449a68637e4b3543838d9a1a7cb2e88330b06167c2ce90a103fa43543c484491bf22cd453e8ac117120f6497987c51446289461589331cc20e0c8ce83231b921284607856e88931b345c98bcb14e22ad45788b8308924d3c97987cf0f9a1a3c5118bf7185624cc44d86f6a1ab0c9c41e94fb18f24354b39c1d92ce34dfc22f5667acce4062b06c0172c1959be2ed8b6aacdb176c5ab566b965e2d74b0c89431d0d59a65c18b23235a2d42b33d0132cc6599aa9ad53516e14ab641e965d077a33942cf859d255a471410890a0accf3f3c4068c131bf259962ed8bacacc71dac01856618cfe51eab2fcde706dd597641e9658acb70844022507fa0fe2c92b2cc3bd0d320c9cad3883925761b9caa9553baa762d92aaec7bb2ab9513e614860d0f5e513a8ddc10d01ae46eab2bc8330c1a30ec55f54458636100497984372889595617e87c71c4d594e3de823b0e2959465b88db91641593e5df964d96ba3a1c597564b998221cc38a82c108553256236846f059606d464a56498a0a1dfa138c51f04e1591e5a186cd1689591647c81eeac83428c3b786532c81590ea8c8c930c3559060b6861eac7f0ad460b563d8cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f52ad3c78f046631aaa51c44d2945432620890c8802b1d2400a470b866a1c2a954d16525513c663d38f18a8eb20f4ad34183803a060aa2cd06128e94a7e1da929ea077221c81d47018e061c02a2bc69f1141017e19a805ea0f31d7483c530f8f5e4c3a1c0c6e7070136c641f8db09f2b515c7ca4f7f911251647488f7e97f70dac087810d17f5417e2a7905e802b489400a5033a44a40ca385d48d0e15461e04f91869e073c0c038480982f6202238ec03d0e39545e3aa8df6a45702749154eaba44a3aaa510c3931441297e0208a5ea7df0c54a8b4183a7de060aa3acaf728e94a7e3a9929e9423489450856558e8a5952380c6d90e01019600d8064a8130a6ca0453518eea4d429e6c06f2799017e14d805eaca71d1c56540d9867603628eec01b23b9590634a9640ac7b1b6cb1e50418e9241029f3c06f27cd4e6e0ee939a870320cc1c055bd866256f2a5bc335296d4eb601093ac9e2b0c5478a51c9879647226b1cf951ac557a632c95e89f3b01ac7ce4265907e09921bec31506f94f962cd93e49b631b946d853798db24de29d3c597274d4d262bf9348a20b0ebc8824f798dd23de2acdc3cb2b3558b636f9652a8330caca0c529783964a5a7abc48d1ead40fe162903e8d531aa423955bf8136027423a53958f8e0b3439153858f8a2fda8f5c4450f9e22027e6c79f2c593a8605690ee88930d3c2248fcd110e1944750882f109d3f368f58449069e3f349cb959525da0f049ca8855185221ac433882d1062582c1ad80e5056a08e460b878101164e127e6d1eb1f9a5a12acac6db0f4e3a643885051887a395c82894e4a77b3794aca539590aa20bc30d85532d514ac65bc8b091b3a2d428f5c449110a1c146a686512d314756b4d8b648f6355743d88d58a22733248f591129b3f16446cf4dbd8db636f28ddc23d25610dc638f8370a1375a0c5cb4e53acae2e02709c5e916d51126224834f272a384c5ba8bc31ca62f44b4f96011cae28c46f28e5d0e522d8272ece871665394e7098bc3172e2e1c5ba834f16960c541fd96b51ca65a8458c8d87126a32746fa8bd09ca72dd45a583fb062a2e1c2c28bc3157a2d8421b839323762f446fa80d9146228dc49c89331162273493388949c270d3cadf872908924e54b588e1316de2ddc5b88b4f0f86110c43d8a311bca3784590874d04a60e6c7298dec9c270d3c22493952b7e5ac436d9343277a10f47098b5b177e2cb418d8f0712ba256c8468c9d1cb9384e21e86db23aa0e4442a882f2136209c18d8321064659ac5288ad1152a2c7c3e1874d26b6564470987910f26191445e889709822d4a8eac43d0db61004b61909b0b3e1674b5d843d0802395c9ad8a31146e1e246f288b10e225934236823d23a95b0e21e8827063659ac58f87c3060a4af472b509b887a426cb5dc7c10f8642344a1964ca137100484d51bf887a10044af8a23146211b4979887b05ee1e248df56b38782215aadfc34f2b7e5a84b5996bb160e177c5b256bb869e56fcb5096b32d6a5aecb60cb3b2d7f177c58156bbad420574b5bc995171156feb5a8e7d2b7e295456a8b6f153252745bb8b39169e110cb5b55bfab7e5aeab5ec711044a4c7ab5dcb452d7305745e255bf880256e4adf8b46a137395cac88a2f0c4a253c84d55b982ba56e2b5bc39305563794499871d23995ad69ca96b108915ace5bc8b6714ba2b745508b3d17325aac58556b1869e5a7ab55c43d2d555ab61c9839d16055a7e445857f109e1b1c35f882d014607d4a8c8c650f6a0aec4115395a0324e54b43555f938e5a7a9cac34f2d325ab4a4c834f2d325ab497683c110aa20bc418883d272a054cb588bb316ae2ca42008ea72abe3a1ab58c63b0802332450e894d0bb6404c7538b52a72b4e5430e56ad96ca2df45bc8b89087a344c5188de525da0f0442a883d2b295a9e1e08a84ab330ef454250b3844a42caaacc6dd0e1d234e5e88bc92c025564503444988922e1c5cb858517862eec3668b7511a60d3c5e88a5b1bea28c451789331f920c6c5a58b612b32568641e885494b7222c42b8a5b0145302e1e0885488935a9c2248b8f0b0a2ed45b6840118162edc5748a69069e17cc5de94ed295e21ec9ad9591146228bc3c887930c8a253c45288c511de248ca5195a116b1528e6f2831b1d4e24cc1e891032162095c9b5444998161124a5155ad907a0ef4428444998160d3cb568449177e5a84ad656af96b63c1c59656adad4e302c2248a6d15622bb45df8b9116261e2c200885f144637946ce8b5b178a55c4b558b45077a3a2cb2e56ab88020c548644d9d86360e746ce444998160d3c22495a1907a21541de95a088931b346058448ad5310bc27284930ab6134ab53cc0b2d4b2e045bf8c1317115a6e5b396918bbe2c1aad4cb8f0bbe2c42605c8d32b520d3cb488a5b911615fc52d86bf028e42b4275848b18155a461a780a3911615fc36386bf035207dc04880a2abcf1e9441155a991a6222caf344f1a24213c41e953bdacd22e029cac6231eaa14ac9de93950ced56661de958692ab0e441de83c112aa5a6aa15cbb117522eaca158bb2aae7304c5bf49558c7625545b195a91669255631d8cc9144628a46f288b122262c147438b0091a725541c888d32b3255cc5d88a6515522b945d48b7d16d62ecc5c686cd087a1614b488b4122de5a8e49982aaad23) (ReplayFast.packedGroup 6 0x10f434a86931a1e2d1433c8b431e9e2d2c328888710da36b43c48e8f058a01c40d38f51110628cc7308f451f9f466c5a34f51969a353485c4f4fa69e37e43c48d67168d01860308bd49b07402441c4aa3864e0e248989677299a3d424d2c6db228525565b78b5b1fba286a169c5db2855038eb588b8680c35a1c7e189550d9a01844d280d501c646fc7e740e388923d7436686791122038c1698aa31b0659ecad64d83904e1b2cacd85db17662ec47b3908d145d27567e28b7e934b1b3422486791eb63a344ea870501c62a8c3b282d3134a360a169c2d3172d360e2ed8bb316ae5a345944aa397762ef45d4863b2699275659d89d50f62591a4aad6871f8601844aa91ad08923d6c7468aa31eba03544578ccb04d2007410e82191b063d3c0778d0b276622428d6c06112aa2a8c2248679235a2e645a99607146237947438b24a35b112433c91ad17662d5c59493c306365a2a8dfc7692b2946b62ed8954a2072f2cb039619145d42f62ed8b40a0b346b45924aa388922a8c38280d4954727545518dbb907a0ef48a84aa38cf22a8c5e88b61166649f46f38e869547566c55182d30b0a24cc518887d20252a8e18d8b632bba4d324eacb4d16822d2c31d969292ab112433c806116763d6c5c48f671462038c3828e8d12aa2dfc3b493bd134b0ef445791bb04d125567ad8e8d17062e2421e8679134a255412488ae92ab2e2421e8b830cf2081e24889a481c72e2422486791ece28c407188912ae61da4ad693bc81c72df4224820716fe1d9436d879f1f9a1c3c388869b096a12ac11e823f2cc2076c0e8808900e20f04071814a840f2e1c2008b89089219e45bc8f67145e253c65b8a3114b22df456c85f31e12255442f969522d6148c46288bd1246449447484011bca2e2421e8a9d14b22df45a890590636528c88183d11b3e081c9b544f18e8a2754754406180ce01842788bcf16e62e145ca8585178219e455186cd0da61b545dc8dbb05f605726ddcbcf087a0fec18a8ab915ea29d45e6934f269a3d9c2918645146228bc49c8cb7129e4484b544aa3acde2f3a278cbd500cf018433c8dbb0d2a1a4c033882709e22dbc9cf86cd0da61b545b6908f16ea2ddc5b28ad514aa2a642c48b710f8621e45188a2f127232dc2088bfd1906362420b85232d5113c619d84f10ca2221c6d6886d058a10ac0d38d4d2d721b3483588871e8a0572278c8270d261a5434f86790be613c45518a6d15da39645e28bc3059255c49a6934f10fa190c3228a2f196e253c89096052153231449190b095471b342f986790d3e13c43498695154605745cc8bd1177a5adc57395b895471b34365833b11161dac42b90a915460aee3cf888b0ed615fc6b388230e22006415d824095470e44366882717762ba45568a692d5646fc5518de50e3b1c7490450a9a8662ef42c4c79f1acd019e030867900ce2e045c88b6f2d3a2f12033c0611b761a4c34a867900ce2d9ca4e939f05922ddc5b2833b0b121944443886d10e20b142158187034e1e244438b7715aa295454c8f450d922dc42b487c30f4e2db43a287f113ee27cc6158de1193a1bdcad38a190e7a42f22c4cb75067616245b895350f861da443c8a31126639f42c5d6a12d2116265ba833b1116359c3b5878910ae2ff451189331cfa0efcb48406780c236ec33c8589110e194443883f900ce221c2c5815d21514fbe91a8b3490575af4427458b8b160c54498882b130a24d44a58a2f2cd64fbc7ec959b2ada59329f7c31506765b143b493ef2d855b164278857107a0f0ab35c3152cd62cd47ec8e8716c555b63e188828b172e245c1843d0f86220c51b88b1228e2c8a033c88700cd16260308dbb0d261a5433c83150d3e17cc278956d15ba2e6452e8aa1172e4d3421e83fb0c8619147b38a31145e24e44998cb7129e162c2c485a922420f441a388c104022272b5ec22710ad59ae6c38b1aaadb161418a966b080e24c44c28a1d126a28bc979956d0f12359cb378bcb0f16361c5de8b1b15ce1da436d96bd16c5359e445876b0afe359ab61cd87162113c618a8ad914b22e245c383fb269a10f49a78f670a4628bc65b894f09e15aee87596b58bb6509ab42c01700365a126ddcdbb1f855ac62ed8bb0ad0b00645014fe387264c7c1a1822b1fc559ae5cb969d17a14fbe1fd83151b0e2a4c58047b1910a1d9492187b09b770cec06a44058a661602169c8590e564d345cc4061acd611245e0833b00c20b4c3668bb905f652ca169d66b00c211245b98b95170a16145e082d317720bec5e38bcf1f921f0c5178e5685a759ac0308449178210141698bce947b07cc36142d3978e2dcc1fd833b01b20b4a202c651045f222451e406188922f04b4286cd17721b543698b73179a2e545c28585045e36ec5e396b127de061c06e86451906428c5118e77127216d40308404ad630c548b28a2312725ac29f7cbc7179a0fec18a8ab915ea29d45e787c326b6395c3c88a3112725aa26ddc44917825a143668bb90daa1b4c3658bcd16e60fec18a8b8515722bd453a879f2d6a2f3c4a889391b76190c32296a89b7710f4ac88dbb27dd5ad63cf844916e62f3c4a88939062a5ac680e8b30ad5322f446088971206035c1a18347074e08dab4cc57f10315a162248b73179a0fec18a8b95170a16144988a1d126a33242d783432d070e9c598566b8892)) (q (ReplayFast.packedGroup 6 0x366c42180611be2257c4fb8a31164a0e9c182809722861fe45a98789107a0cbc7ee91bf086a1aa444051bf9f1251e461491ad8a0a23cc6f78a049be32e4c5c88b990f861d145508add14ba30ac69589391bc2569c59283a704620c148c490f122020a1425095f7117e22f445b889700960c646f84c05a34a595c8d691a50b0a02d43a291bf14ca2aa45728bb30f862ca418291430f1a1e3c8e889f714621fe439e94b5069615bc2228c04a3a308c41d386cd185634ac49c8933218a440414283190942225c45e923d2bd946fe2ed91a4a35b02d4b3291a5816a2de45c08a5915b22a745be8b7f17122e0c3a2867f0f862c8ca7e83a7060a450c3c7915312be27dc51887f90e7a47ac88881eb2881454e3e191430f1e1e3418283a70e8a1b346158d2b1bc21bec0178a07143243c423c84a512de25dc464889700ba111c18c840f2235450e8d28e06a0ff0c4c221839317f54056adb8fe390da4e2c4374d9b816a366c7e2cb4516862d2c5a38df91699366e05a942b1b364052065c50d0195386628687869b3750ac8098d9b0c763f145da948129da38646c44fc5a86a176c4064d5b9eaa41c205ac84300c202d43dcc8850f724a3a05acfbd2032404c6ad8a5d15ba2a8439580b516f1356e809907f1ab53d4628587d91fba318c0464d5ba0263d44421806117022df45bf86cd1fc6142c3ec883d065e318c7ee808d1bde05ec3128f1d1b120fc450e84351ab53d467de884300c23d447ad869b03ae076c0ee86791f8a4062883c3371dee46cc99780cea20720f4197932d071d3f168098fc50e562de45c68d89143a32742f48ceb16162d4c41e832f2b2d3f168838fc52cae16143668e470bb629945548ae52052440c5ab510797022dfc3668e471fc6440e41e832f24dd3f8e2088b7d153a2b6452c8b5111a60c4c6ab84432052319c3208a310b1e164449c8fe29ea33ef480c90131ea2440c52e8add15421cac05acb91171a2e3c6c486cd144628746f28c9d0bd22c2c05a915516a502d61898443072640a4772836b10f6339c05a88e2a2073d44809907f9f8a595c2c286cd0bb629945548ae5205241fc5ab50d590fa21e421a90a98f823dda83fc83d0bbe454c58750298626110c1c996a29ea3404c421806116f22e045be8b7f0d9a3d4441e832f1fba40a45178cb717fa36243c486251886203c670829b08b24192814cd131b5210d43e092711eee280a7eec6e725f53d465bc8b7d0cfe2d4446983131aae110c3128a311e9e310c97589330f12203c2c18ce1066a26527a7d10717f9170628585c12c453976b5d9684932b023c0bc861d0c4614ac78e867707ea06b440489558a1a0a6c04448d396f22df45c38b511712355c6378d888e3f1da442b4589901a2e3a224d34716c10e0e224838316de2ce45bb85890e3e440c33c8b710f8621e45188de5169e234c4138b2104a60e6c90448d39bc22c843a68dec8e3f11247a7858988921a4c83f8b6f16ea303c3b58d6e8707112433c85890706234c38f8bc5178610f49a7887d0f1228dc4588f51177e1b6c59690d51e0e2d6a469c88720511c7e7a8899511a63d44224867912aa3d9c517894f196e209c34986952b363f7438f8add14ba2e5ca138cc925e6100464191210592190c85483d08e3f19e47b38a311bca1a4c3b4871f11e339745b0471fab3619e47b38a2f1462334c6f2894f196e209c89088250d9619e42f98cc925e61004641908d0c4a190c3c483d107a61f9478b935d0e22054c16486130a0a08fc11e90b100e2022c491891b01d202a419680cf11e203fc0b385d900e61c7c45e936b14a1234e4699103907a5662469cf51089219e44aa8f67146237943498fdd11a61b6c2c28f67145e32dc7f09619130a29445688a9516c20c8c1908cc925e6320c8b287690c861e24460870f26ba227424e84ef28793f76b348b869ea311247a7c6930eca35be445857f10ae4a9496a495597122e644aa9343132b20f41de967b1b7a5a84745495591161d94b598994870716241c1895520fe2f0a4aacb81176a11245e28b910b0a1a543498e5915da29b45588679269a4d3c31286430c8a1e243c58797117a2efc4458ce11e2e022c68580a923be25521c1c58920fe0e0a551c88725190e0e224867907062e645c78f67101a28c44458de51a16234e5928e8716a50e0e2248f4f0cf217cc2c283830d96209c3668bbb177a2ba45348401269a4d3c21e8f670c8619143c48a31145e32dc4a7912107a222f414388e912361e14a5186132cba2d621c1cf4f0b0a112434986950cf21a7c6b78f5107063d9c5188a33126639841918321154629e455e8bbb1792580446987450986130444c8b3313160c1475487f90f1a15ba551c327077a20f4032934d269e18943c48aa31e2e0bbc1798c7902ee59da1c1cbd1177a2f2c3a283829ea3440c7a88fe116c237e45ac4f5197a22ef45b184010f160c6c8e8885e9adf3d3c22486930d2a19e44458d0b0b0a3d442c28fe1250a35bc5b04f5196c60c6c4c289431d0e2cd27a7d07f08921a543499685171219e45c395731adf4d3c3c48d668b13112434986950cf229345668b451676343c5a682c9087a3d3c41386d52c8e423c2c48b4b168e42e4200934d269e21fc3c986430c8a28bc45e894f123635ba7a7c449169a2cf433c8f4f167616147f08b3715ce5afa7a7c449169a) (q (ReplayFast.packedGroup 6 0x210c03087050e562e5c08a8b8f101a1b346fc868116a62c943a48f41012e0e6c81e87cd0f9e1ec45178a35196e270464185d7117e1eda3d8c4431dca33ac5fb85d7117e28a40f5841512c91a064218061132a0ca4b338cd4822b155c5cc884300c202d438283290db61ec45a98b250736110c61d87651f9a37c43cf899522fa2904388942702f236f4502859f0d0204541ab8f6c9b7b12bc84f8f3c98772e441298b93296a1f0c3a68a311bca378471783688e0b1c143968c3b1b7a1b9c72e4c3b8e5a1c143748c3a9cbb28142cf8f0294ff0c7c44e45579086018405a8a7f0aae265619486e9053645f4a3387d9003205e41fa95092565155e05a8a7f108601841948f51105a39747378f5b14fe210c03080b5065226547a8882d1066596472e8f5527d239bc0bd8461002e54048d983f10aae40fc185876b10393d560bd8833065246b2737c17b106639bc86086229ea302d453f884300c20ca466a8f51065245f48d24f519086018405a8a7f22fa0ca466a8705132a3974923882f0a1a3d4489c8f5504865414a3487c124762e045bf8b8916a2025c591523b8bb6404c5d58ba916ae025c59451a58b3e05ec8d291ad822a4bb28d2c17b08c2005ca8083f1207e51f2340c17b0b3e0ca404881151eda0d647008ef70d013db60bd859f019e3db4404411581ca0454067517d8fb60a64a334f5180361184b11806d1e7939767ee8f510116022472e4a7f932a210c03080b514fe20cc37386e91e0650ac2ed96a49ebb255c12182c11c013c0e19484211e06120c7c480450116022402192fc9e0730a469a87ad1e0529fe4ca884300c202d41948a7f053630ec4488f5d04464ab413682ef05e23ac27aec84300c202d44ca8a7f18762244a15829b044a08e495694a7098e1e24838852d18c61f047ae92630c3e20bc0bc85a11d8a0fe41a988510e863dbc42f8a23143a30ac64e8da9178a31ac5de4f6fab0e2f4261dc29b003a0ca421092bf07ea05cc60194d12a62529a53fc84300c202d41948cd51b7a45f453f835b06c20f04a6783f51c460a4c14c84611ede0244044939b0fca03a461d807094ff4acc20e85051ede42842cf817b18ae188c53f935ca2fb210c03083290486255c16182c12a620fba860c5052565315e3df907118ad1a060bd859f0652498c938862307ba14143404f6f8a1a167486087bf20e214dc97591391ede1a6a860c59d0a1a56ecafe89c72a5a4cc26dec32919aa10849cb8dbd248a0d6c1e08849299e20e47ee8cd70b3e533404484609b7b0ca412182c32a623e2266ac83d1f263f7402296788f671ecc7594c658db60ca411e93fa948301ac11f8c64932b210c03080b50e5a0ca436d87b1132a1d947e68df10f3e4844388823d047e12d479e92b300e2427c2308ef70112167c0748808932b02d4421806106521cb43d8899519aa20bc6de8fa51e7a10d482790c1072229042ed8b8317122c8c584867f22fa3312520cbb327862c3c52094b4a1834acc79e8329256a0d7411f94cf098e01c414c81ad01d211844aa8620a09f0f0473d4fa58db61ea428289c726ba56eca9684fb0c4605eca934e7b86524acc95a835d047e03bc0384dbdacda2d4266acd4b1fba167c50185db13f5265636d8329047a0a6cafd87ab0f52131a3d8c6db077a20f46de8f931fba3a2c3d88765237653623d8c83d112259ec66a472d8db61e9c7d286a98e2a00d438840b58d522de459e8b8d172202d45cc872d0e562e5c6c48411144624e42f48b0b0f621f0c36d8b930eca1e7c388822515ce4c7c5a947b1972e1cac6c48a1d193a21ec221888116a51cb635480b5108601843d886db0f4e1cb473d886b18520a4c8fa95310e6718441f9472d8f4e447478b91ad28191aa63549657016a210c03087330e5a46945d987c10f86413c36d8bad0f3e3f3438892110efe1e0487582b502f22554a34859f066e265477b81db2bc5366e20691108e5b1ec43d386db0ed2400438784ab096a1cb4a0690c08e67366c5188a2313ee1aa405a91a516822ecc5728aa914ca210c030873d10f221ec1a58679086a110c2228b5717ee20f4197923b176249c46c48bfd190618942918789117e0a7cafa89fb0e66352a91dc73d06962aa4572887b088a23244c487b1175a2ca43a68db9060a1fe428e923aa4df10fc17e8472a17b20f419783869b371aa46cd90bca3a32b9c5b14d9b9bca02d48d28bb311022ca41d38b572786366a6f9c4c11be546fe45a88bd009608b414251a58bb61aa27dbc17307ed37c63b289a48e3b0c4c1c9871d2051301618989328d5302d4421806117021aa46f8895f13ee28c460287c3171130165be86a916461d346028ae716a24e945c44c0596fa2c8c18287f90ada36e459d86eb2aaa10342078411180937c605a8b811712379459d888116460e9c5a884911b370c4c9044c0595b22964a26480faaba5032354cb3b16fa2e0c3d88b87171219fc3548a23146236245fe8d570c4a1e245a88f17107a1b6c86a8f93101d1aa65c187b1170e10443b289390d521f0436d879f1f9a4844388877f0f025a141128955263e167ca2a8b508d532df45c18b890f622e1c2088da9145e28dc65b88b11b122ff4775863f1646492c3548b5091032b9c97646a995b22964375827505fe2b9c5218b08816b3ef48d28fb7016a30145c98b9117321f0c3a28b8d234a) (ReplayFast.packedGroup 6 0x4ec360869321ba0192385d37f2a621184a8c869524c51a0622194d8814302d4050870b0d0210d4a1a932d2d4a3b84a8985890b0a440c4078a211dae42e45fe83130822288c49c8de512664c7c7db86cd04622cb2510c78926fe1b2ca4e878b15e22ad45389029168d203e33c9513086a1184048817903b21f9499886252a320a4c4078ed72172173c739480f8f121e043658835070252741fa80d10f160fe498e8b468d031c2c0508435016a203c7708681178a2f2c5b18b4d166a1044182825314411a0636d84350d020bcc175937f0f0e1e243d590a30a1a54640b98de907f2536442f867914462874514926312723274458882f299a21ec54294b921720e441128f0a8d031b6c21a846104da024434a817901961f946de87890f565464b2186812c124e6c41788370eea0fe4542822310be0e441128a23143a28a449c8c9d116221ec85c8f0ba63e496c5ae8305163d3b865e18bd116c22d2c59996011dca0c4c700c2530e0937a68d28e01066a022a6dec6952a625464a40470b814202d422c84571e161c2c77080650d26116422b8065065e20f421a8fdd272e142c6f488330b3e534c1ba9527053636f41114ee1816a3c2c385804d0142115c22c883d0ed22a141ba832f0db6352c7ee8f9320123eac77087890f5654649f4939f28654fa6349850b0d014e7e6878e59003243cc0118a671f9f1d349144ee18db61c44a938a3b1dc13eae36d932b13fe142c14d82230e1a4422785c0b50142115c22c843515ce3f641df888700ca1a4c6f4c83d272e142c41994d318c637a43e0878919a23b5c5e28bcb177a2d348a18b349daf21ec5178a33196e398442f84111f9d33465e18bbb17922d2c8a18b32986f0c4c7d540a199a2028461b80b51e165a949968f6f2a26110c2c48585220619e476b5103a65a3dbc2219607146254546f28fb70f1637e4a6c841116893ede5da8a69155a2ba438e8b429daf0a649388ed71d8a0fbc85088350a1a4bac72687870c4a1e243e095f89daf49c414c8fb70c9e546481f93e92b6a305c76b4fb7a4e24bac1f1808b1f6e1ba47be8f769e1750d405a4cd1814230dc05a9435265a09b47b7951308860c3ca9a80650d2649c466883351d8a0a6c3748fb7044533462b986932142091426586e725d63c2c9cf86252a321f0414982c710f61e2466840a1986e02d405090dd811e024c197883d05323f741fb817b21ba3b5e864808a8e17221c3288871084a50342bc910c81430cbc41e80a1286a3f8c03286930ae649c408e9103071e05ccac182691dae084410c84330d820874ada870a81430cbc41e8fd9077e221c1c383891fc609a476b8117014208740b98c3b29f530de05a8769101e30dc04794b6a70715cc3604fe38d2a3f8a61bd55d016a203c36d81152a6a30dca2a832f0b3e4e0cb0f80a11f6e05cc85195faaadb5afc59e4c37aa6a55b461b555d816a203c3b495352aba52de04986db053255cc17894b72b2e34c619b8d30a96f52dc7625597a04e12ac045557385321b6c75883372ae552de19a8fb7296d55ce14c86db1eee1e1c813848d01155576573880f2a6a55cc84c882d105e20c4aae480f8ca2203aaaed08f022a5574b0f86930a16559c9cf903f24e2549aab9cae7110e54d4aae956d8d26142c3408653288254627dbca3b1f6e181aaaec01b0032343ca198e59002e4a14879933f0046110c189955584a654f63e18704aa6b1a5497e552da5660f7c81f852d0c3d54261948e2307de05cc0bd895729a154061fc94d990fa31bc42f54a7906220b414c8eb0a94737741fb530b85864c2aa4ecb8f14d22ab45748b430b0a40a2a40c1791886568c30e895510661e02a33c30b05660af41f74227844e2d32410c2e5104130de99594272d0a50cc94291e7186e343aa20c6db0526428c3c25435910e4052407c887101e21c22c4c589172150565898b151bf22c42340d2eb18861b6ca9386810c3d4fa6418882d2c3e4a9c81f86110f094ef6a8c9262a73f14349759519207e47d2050c32f07ee0a5410c9103014242f29cbc32f1fba4324850817b24e2188c2858e5ca1bb20dca9e90dd077e37729c1c59d29a64e0a9c5c1bb08dd4e0e02190dca68f1c4c161870ea663032c0bc8c43295218749cd8955106e50241fa532d96c611245ad531d86260e4c2ab531b96a2177c58252fd819605e49388e470111032e047809101953f8e0bc808f065e116488183f7236649c408c951912aa50526d6c8870ca236b47f1940d0a661afa454cbcb177a22a46cb52fb97961e2c5de52ad80da01ac3df528f94d22ab45748c1ca4fb2f4447892479bce3d8291dcb6b16ae3a1c59448f191e22dd28d6c6df263546969c183f4a2fb2f0c5a58b33263a2d82899c82310320b9c18550c1a1821e0a864c3352265427e18990c88a5f13ac274852f0b0141deb278b70840f54ec1038b7ea07b2d647438b2a9f4b2c845b68097169d3db60d5911c9eab110c1b54f5198f230946654ee587260e6c58e4d958726365272ec45708b20192717c2c1048d37a614d94fb22121e0485e850b05e61f926dec2c3048d335670e960698770b142194a05858a315a3dbc043008a0e2a3d8c73323e91c166f4887a8aaf41dc4304115822a155a340c1732145155e36d87a90a0a3e94a69935c822b1ea447940b58aae2e645c68b9116f22a8456e8a5d016a)))) (q (q (ReplayFast.packedGroup 6 0x185414a461780ce20ec30b870b008a1a0c2ce94351d011a0e033883b0c2e1c2c05080450e5e05e40ee80890d06337a397c045286a1a6a30bc0a1008a019c30b88370c2a281414ac72f1076006414a83f70ec61972502c61700ce20ec3b186768c2f019c09d8616901305e4397c1dd1c8d185e03383e30142011441d88090e861d6c502861714b605e472e80890a1a44e46ad877f006a1cbc5434a5b802e006c52d4a0580ce20243ad874307c60284022883b1a22185e94187e305321e1c30b850d140a37a2688c6952bca005c52dcd0f1a224cac87980230f824774914480994b62022737c891109d39760ed81dd220d36b6430878b297d296e03380a1008a20ec34a84c70cba296c698c7e305321e1c698850d008d296e34a95e5002e37ba171c2e705c61cea305c2e905da1cea050c04500ce20ecae880a10126024441b94d30c2a098c97f40a180ce296c03380450ac215940499455247d011603386e100ce011430580a098b72e3c5ac8a83162125565cc8b4d16c62a0c58d48f3847219c2469c147009920865e58b351d522ef2305ca5b0a161f84b1d94d32a32186a050c04500ce39ac050450785261e943c040a180ce1d8c050413b866a5232050c067008a36b4050860b05360cd441d85070cba11640bc83f507f220843e088d3027654b447992b28277019c41d843510aa0e444aa813b169a39745a1413b98b639745e5813b1669397643d8a2f2a2a36f665b8eba98b72ef45ac85c1165525565e48b6116662d2c5dd8d7f06265a22469c067107636b4305865d039e590488487110e1e183410886c109aa1cfa410c29b066a20ec6d6860b0cba05e41fa81cf18c61ce439d94090c1a08446b9872b89aa1b02305d2fd12a9141e0508335291a019a050c0670ec601146d68067107619dc05093bd0a0e197493888211bde1eac286801b0fc62afa283c067107619dc06595db011104ee3c591ee808b019c370804481c701b478d40458a0e0cd402287b900ce1d7c09d8435107626543eb829b1ef2296c39d878102e647fc124878907ea0fe480980e311a645cc1c8901710ba53645118a291bca22c484a860b16ad038e39580e310be5364aee8a231bca19fc305d1cd16811706925887a8a0f011409d87b900ce1d7c28394d30b81141e033883b0c161972022c0670dc20114033850714b7142c3f08c629443157c2ad8db0851f0a3c1fa450782760114033883b29a61c2c41c8507011901160338763008a202247ed0211669202644888fd00cd19de2ce859f1bdd182e0bc80cb0112167c305465d898e309462d873a8c17019c1f1883b0c3a188c78e852b0a1a19dc6f781ad066e13468d28808808b019c370813b00ce011419a948d066a4ec4a27829b10e60fd40b98c02808b20ec38584d10c1620dc2ce94cd00860114044901508c221341c5460b90761c2c41c945507d2187432e83e70c164ecc04485a08e17167caed44d1907637bc2ce88391b7a1974305413b82761ee493880670ebe20ec370870b0fba1ce42688a208e17019c3af883b14b60cd43eb870a94b71ee4033875f1076296a6f7c045008e1cfa6dec61b0c3a05e42638c818926011a52dd27125fa20843eb8ef31a222b0c0b994cd19590f8e1948c5c8277019c1f1813b106a1b8c372808d02f649c462191b3185104ee1f1813b00ce296c78786831ab5296e1f18a5b00cd29de5a1831316b1296e62187e125d628867bb808c87c7019c37083e30276019c41d8a211ab61d8c410d27125fa4a0c00d8019008e2082469c8d3167528861f1927100ce20ec97e92eb0ec6208402389559eee1f8c00c4821a8723dea3d8c4cd27591cce22187048e171cec130821920ca4f6a1f1c0670dc20f8c341c65b281a30a432e8c0305261ec21f1c06710760f8c41b94790f5a141453b887287c720e4b0d83e30c1f1ebc439460b98063932263c73f264a1ce21c1c7e11ae104ee09d88910705120e26684ab150d0e0e64080668577157c2ad87388277019c3ad86d90e5a40543d39001027621ac51d87330f0904ee3d3911d0e1e045625a940c814301bc327926280cf02d442180a100ce0e0a051d4151631028605a80a111161dac08a8d6f2d661a4c0514115816a02843b5888b109e20f4416857f0276045452d86950b42208423041158ed65a7c34a8114827702d4050876b1116213c4168857252a15fca9a811514b61a4c96a96c5028e3d14327860b254d04567e682ba8143028409d860f016a50d408a84c70d064acc3df806b09064c2a341c64f0a0a568c6f785a108c2318c17590a10dce1e1a263c11506521a0c37486e7214205ec73786930d2a01942d082eb2182469208ac6db022a1a0c3d59519098e0a643ba95a308c11a0e9bf95310e161a0c23095190b3e2554ad1460f8276028419480b50c1e54241fc8421256610743278f6f265a14146f78a210f1236f45e28bcb177a2cd436684f10f823ddc4f192eb1fba529caf24dbda65a110c340885f0cf22874afa8c9d214242a443d4a218a0a37bc4798f172141183e30780a0901f1d346dc460f822a3cf209dc0a1016a3b2441e83bd1fc62a144078e5d0ae602d434983bd107a0ca4b2e8fdd0a1620cc2cf8e8b29a6549c14d952d06b60fd41ae82110c1e31e409d86c0901f20f405a83bd150a3b24194838707125424959841d0c9e15e451f92e306be) (ReplayFast.packedGroup 6 0x202c194801d01da166c7ae85c50b86291c29a8c8180d619ca405c3290dc21cec40584cd2cb60d8407a8c80958721f443c8f61086a1f0419486e11eee3d4c79b8ac29ebb3d7470654098cfa4d321ffc3ff28115ae65e8867d1749320648b87d71ef232047ac56b78dc20f8ab4fcb57161e36745b54da19f5e2ecc5b18bd117322c6c5bb8f471b413e1e7c38bd0a3d32e345cb862b1715337e56991e8817b2a5c05e8cdea3d349ac8b983c1101256c43128def101218ac8f4480b8e72202c27551e9901245cc1e0875f10765ac42cb85bf2d6e5a7c37191e8ad6f165c195948cad632e2c2f18b0c90131d7c40456a38c562e9c4fd94d88d032d5c5d98681176147a624591e8ad3f1d7c41d89170dc21a6469880469bdf39ac6f7569d8fae37946a855db8f12217a960d2c116c151161fa83ef03aa1682852c43507de3eba75cceb92bb62de27d7d0a52b363eba9c0cf9f27020dba4fdc44316a91d663ac823d20dd1d663af883b1a6e27eca22875f10761d6275cd5db1d7151162458df0a55351145cb51e3ab363e7a4fdc75f107627ec42747598db2478c3ac4def94b64bb24fdc88b0ebe1b6441d8def1e6e4aa2404c7d71076202441d884f1116215469b83c107224bb43eb86e116ae2c3c5c681091766110c41d873b04920dbc6f28a3119d645646988c5d065627eab4acbd12c0221e2920c41124814cbe8d9932f07e1437633090dc8e1733ac221870b14615a4e5ab867d16a95a468d28460ad1b395c7d7887aad0b2d04b428b56ad1756945a38d9516b95a162218d94acf700d421c428f866a0a3ab3cc49729a939ce2cd8e72a32346445d3567790de21c43d78e9291671e34459566d90e21ebc748566b847e01c2b34c5c509da20cc2cd880b242a4022b33c4b717be172441980d10e2608941a4566584621d4c3c59176acc30494531565798564f6424e85e1020216fa153cc6b0fe62b7c153826f2ab5593e5d68bab1c662ecab21cb7f173a189c5d4563fa6662e945d88627170d586e437886d08463a42b04cd03130a38c41a48319112e103c45e4dc78822371aafed1b12592390e81f8e429ceb39d434f88911fb139d6193883d19ca39d4afdd1c101e621ac63895f789661722a81cdb91c52395aa22cb53288a2d9a17cc46d08de0be4a8155f583b61a6a759c07119823acaaf6c835106e126aaf1c5390cdd57762ee95d2abb7161c2c28b8aaba716245cc530787620c6498355d18db21d7438755cf90da14cc36455b98ab2159436355b781ea12dc3588f39047a278e2cc859b13c54f4e3b493c082a303d41e093d302a10b9618582e105ca0fbaadac587174d56be443886f10da568e3328c70ab33178c58d559786520d7495a80f5058601c2ac1c83b26f155ce7b08c6f2b194956208830524aa11b28f0c411088636241558a2912723794458834123c24822aaec3a908864adca9acde5055554c610d8831106e20d422d873b0fc61dbc89c8018aa5b1b6c8518715047e08f49d0852b00e135d6b1f8d74836f06e40db836a9e671e94799881aaa4f08fc38854db8036536a769c1b503123b4aa89c5691b9154262ee8bef172148b63c8922ca9a3461c6e44d51930a35441b4533d88022ce2954d6a725d948eea8294d09ff73fec06f47598db21d6439c5165a4762eaa14ec50b105a20bcb1d8787267a007414e49c5a2ca2714954544f8f8e513aa7dc21904cd535e1298282a96f0a4c3c1549d82ce0f5aa40c6e5152d3f5e0c98fd6a89f095c0535175864e04648ba54398bba2a829cfc22501a249127a5cc7b178e4e7c5db4c7b9e9631ec59850938802424a9bec6d926f950d65b5843716ad508672290ab117e0ff4236540987fa22fa648c30519214fa63ad86d9098d343601d8d0ca11b47dc846895ca7b72c8c9e5c3fb127d405e80b8b6a9027204c1708780a77b4f8c42253b18f6a396a85dcacd21762b229d6d03d16d94e7e3aa8b2e98b7316c5a15397a07e4f2a9a3cbbb1a362f0a99ec0910a164cf25eed4d717ba2d220a0c5730ab61b040a084e6a6631d7436c9346a53b08f494e4ca5994a2112110c22110714c76266849a98b72d64ae78c5aa6172d1c3a88b42a5ff141c56b52e38db64d1a938cd9f1309498e32b87af2ba545d61dd8388a20f1b7c11d8710a2073304038887305821c4286ecefd10e143065dd8b4b240a2cca84acbc91b722cca383c7070069405e7428b56a02b1b6425891ad10720cdc6f74fe3882224b27e6c1eb08dd3ede194915d083a0ad41fa4fab866252327bdcb3317762dd48ba8b4a9edf08c41fd8f3d862a446a78ed1b90a5d3c6e1d38b009e17104498e4ed783f206940d485c29d771d4c6994e8b8db64e4a740c01f00420ce47a94e7381ce171272ec5e316a538765b385e3160d351681f82c31a8925061b589412875368661f89411b4135e6ad78b6e945b28b421c4d5b88220d02698c32d18b93446443884e99bf508454b4a878fc61e1a52dc3c11c7d28163708dee901313347a647b9aa9611b2397c5310b01028603386e101411c2e6f28d948cef387443c461792ae0fd2050c04500ce20ec050875f052a185c6bc88090031185e033883b008a02843af82950f7219dc1f187d7122e141ca3481730c2e39742668dee8d07110c5b046178cba34c49ed46159c9e2d2a14ac5610aca1ce2050c04500ce028430b8335291a)) (q (ReplayFast.packedGroup 6 0x40ea500c0fd0bce006400d8017008e010441793d31076212c424852f00ca28b43308c5f20761a740a186c29017006c00c80170bce03f44db89c31c7e39648308af721e6280c52f8a0118f21edc1c28d0f17a610d4405932a940720f4501928494bf006c00c80170bce03f44db89c31c7e39648798a03a9be50ca4dbd3d3150903f62f380190036005c023804120c2280ca1385db0bbe43ac8f3876d004626dc0a780fd03c23d4452d928500ce43cc1828fd128660e6c342844319d6401423949b78032005c00d8041008e179c50194270bb643ac3b680230bbe479c4db8391077e0f049428d0f21e60c4c1828a5f0ed21d8c4e18e590462094c366827d0b56244a52fc5e70032006c00b8a03284e177c8f383bf250a0f04687831321e60e440208047265247c40338e591fa2094c92e94328edb1dac8de45e78eda20dc4178019002e006c2f380232bde26dc0209061284e17742f28a0323ce165c7e894330d0a299c43c8a31115621141c89459029a03cc68749ed81e207d40a4476dabde27b400c80170036179c01194271e5e17742f28a0323ce297c3b68d0e94bf006c00c8017259203cc31286610b8a4cac25b8bf513851db63b692852bde509c2f291e70032006c00b85dd14063cbc4f689b7008241841898845142e22c452f814903c2317c995943b088650ca62fc6610b85297e06880f1125a3f8c62f476dabde509c2f291e70032006c00b85dd140627b42f38023136e011c0209261077643cc6878305108a28345098d01196e398452f89c304621db427484eb093a15a437d91010ff21b2c72c87c124291db68798019002e006c01189c32bde1db493786e10f82512c94f91dd2655297e00d8019002e297c5ef932b0c4a3622937c019002e006c0238af714e61db2930d5ef284e17948f380190036005c2ee8a031e5e27b44db804120c22bdc0a7814d070a07840fa80f3086a343c4228a17116211bca1d8c5f87f227fc33093ec93db006400d8017008241841c883ab076e343c8f3814d284e03cca7a45e7abde006400d801729ee57bc93089ed2bde006c00c801700623cbc00c801b002e011c02085e7135b15fc27345e78bce479c2f294268bcf12747e88e590036006400b804120c2317c93785bb029205343b384b303ea4a5c1c889c321e601c42f3801b0032005c5068a0b1a02302488082311a1e0eec7db92851d0e26b262fc49d136e006400d80170082418431286610b7a4cac0a690f30722509c2c687671386211465d86cd141a0fe42088d01130a343c880831118bd49be24e801b0032005c9648d0f0ece270c87983af046244046208a130bcd27b6af780190036005c023804109d615fc79749b793da396400c801b002e49bc011874d136d49be00c801b002e49bc4f68e5913861d244db526f8032006c00b80470e860104275857f21d613a425b96b5140527b600c801b002e49bc4f6883b0e86006c00b8019140949be00b80190036011c3a19427008249842ee84e90046280c3a884b72c19179e42287430032006c00b804700822fbc3a394db2c1a13a427584b70afe280c2f390eaa4c3006400d8017008e0104797857f0ec213aa52fc4b7008e0224046808b0082297c74d8fd109d2139ca1387430eba1d9c2b48e59004643cca1983050d0a1f0c732887894bf12dc023804114be1d9c2744a5f8db60234044808b14be01b40378eb30ed2498252fc4b714bd45f63308bdea24f12dc3b389a49d9f01ac14993b29ce71eac9ba4d9b9b2649bc6cd84748c2b2ec41b295b1172e2f4433f869f16c240647ed8bcd1ce64f940688ecf16c22d2c189839317a2110c5998615126a3b848be876b1bca28c49ee8597068a3a2c8934ecf8d3e2f443b18e091076224493e8b4a8c2b2f445b08c9d18124e9430a917d0f8209243b1883b1d9d4f965b08b970d3e2f4433f95b120323f6c5e68e731696110caab85c5105e165c9ee8a311bca45f43b193e51c11555e5b0869f17a219fc7398b4b093a12dca4a87631c1220ec9f2c89124fb0c4c1c9867f0886355c3858a31145e172cb4e4e7397a203cc1e08a5b1ce617144178a8522a2561a739ce7314b62f0c25484b313fe0cac8e092b324f939ce1e080f3065a4f9473991c106be14d40d79556ad9f06bc33a53b9971218ec5e84c1b874e0c14118844319d60c4c6f58a312236092c6158939126610342079189068a1b3c60d4f97a7723e5a8f8c83b0db247c47f456cd8e1a5b2e02684eca51720c441780f525155b265188882a0ab0c6cb6496cb0bbe2c8c82a8b80ad972c4c82a8b00ad932c9482a8b90abaf20c4aeb56c7a5aa02447cc96c38d7e1b1c0d481f69adf20ec3b4857f111635bc38f8093254a0afc2b184eaad7f22f484b843f06260c741b7824f2ab55af608085c2997732ec4224e95a07e06bc37387150a6a123474a8070ad77166425885c72d6f40fc38a54dd8cfe2d8a9b1cb5b16c61f0c33e88789ebb01c429585be9bb345dc6ec480b8f165372404ce6b1012202c5d94da196c62ddc18d8da0901720245cc880922e60f04acc4809a2e6337c7358def1012202c1e0839122b219fc58591132d6e2d9a405c80922e60ef41e0880b1cba2c12405d173077a21646f783c10722337c3af883b26c621841fc8ac31462379437087d70e7609244058faf2701202e5159173254a39ac3ac875f1076) (q (ReplayFast.packedGroup 6 0x4bca935c16d0c413bb67768016a4c31e8c2be8818a47703d42e35231970a18c45d147df8fbe1f7400b5215899e3dc28f3ccb70eaa2fdc45388bf13e21e5491b87d110ba477628d8dc899131b8464451bd96de2d6c6ce8b12a31f58fc33b94c8a2cf2c443a98b00a2832ea43a98b28a1e72e743a98b26a1d72eec850c753166541865c98b150bc62eb2816cb7f0ea22e0a7e9d54d28e618827e8cde71fe53e0664e8c091ebe17547fc4f518ece4e4a798c0f318bd3cbe9ea92c89e3b4b242e28535035e19ca781c22b0012004c1a081971fa53bc64b38a1c9cb34f549184aef807600f45778a949c1b21e416e887c9c173f2459b4d4996c63dcc5a94d0f96c64b047d792bd2d1930c641796b3259203ccaa193aa97a71a145614af78ed226dc25b93d321324a9427686bb17be17244198c3095371b6c3d3886d0e1e14d46ac4a6b96ba2d643a28b5a94bf1fb423a484790e2199e3338ef08443459c59341859bca24cc36693ac8303470438c81810b32166c0448221030a125e74985b91f01061602685970b3602344388873109a300c80480f51e3a02440c281fb036108861ae80f5280d06061108719030203d4535806f01da47042c088470112125c1ad82c3009a21bc96a96791e61125e38c818101da03d4535806f0b02211c04492a514be4b5424b884b1071211e8e080210472134c026835b09ce13ac2de884d10e1088638c818101ea29ac0768093108e022411c835b061e1ebc43782c710920882535ce9300e221cc29b85be908f1c640c080f5238212a426585bf1d26297c1ad82c3009a21bc27488471ea5297e25492a509d221347784181a38202341ae836120ae170c2e292a51d2619ac25493cd047221340448f1d01220604b3e4a018126118207cc3bd06b90236500808d01f210842cd80ed1c1a08fc501ce930b850236045808d110e4bb2500c08d110e297c07c808b084228045014a67ab322eca52fc0f9003e007405085971e05280e07c801d0652108466b80bf27ce291a500d2ed003e007419480ed1c1a0d7452383bd00de0b0c15a8fb7288a05d4230809313ff143c3c140f9811a03e4443808b25d92206049850e81f303e469a8881198203d492289c38e1a1722440c88101f234d41948421138627fc03880f5274527fe046808b0a6e14cc21c804d1402213427649c3811a220407c8d35110a221c21092bf13860ca41fa81d5077a4a944268849288a1184a318093080a26a4419873b25a926a62df85c30a6e19c2440c0f90f5e34d207cc08d01160ca421088670f6e29ac07c861785263a4a07cd23b04260ad404480f9035a12bc1ae86dd109a2124973870e81f3022407c807106ba291c29a884d2ab1023621088710c2e02343dbc6570141185e210887112b20ca400e8ef1095f01ac4d4408d884221bc438853912b20ca453582b91d2601c491d81ad0426291a045c32908420f0494c835b06ba028407780e50c2e0ad4038808b10de14e4438408b865210841e0835d01de4a6405080e50c2e0d6c10982b5095e022c0478c0301121b9c0388091110a140c3bf87e515fe255a045c32902fe46942308e22811302340458089002d185e194842113fd12be443842107824a64809832908420f041ae80ef06b64a6405080e50f6e221c7d08617095e255a3dbc32908424afc1fa845902fd12be41e832908420f041ae80e501de4a64050835b1cf608f466087b71a6a1b74257852b0e1e1d6c95d811902fe388c21a92190efd185e1e084212532221c44088870782108494c80a106520d6c1ae8fa101de280c52f80a1173628bc4b68eb90c2d280e1e08421253202844438eb91f42299c501939c94cf0ca421083c106ba03bc52fc625180634d2501ca2f12da0ca421083c106b6185e2ff81530c2d2806194842106b60d7454d895701ea27fea0b92be93871eb4acb49b9a0ae03d46014959884231fa4a2c78b1d99202e91688be8bcf34b43e6854b0e4d14be41383170632227481688cd0f9e1c8a1d1c7a70db645020e1ca0b1812094c1d18a1313b61d3c391882706da0da40e186d30e4e43c46638109021a3a0c44b918f137103f607e961a83f3180c28b885c829f0eac155414d8f5a592207ecc272cd902561498e90808f094c43d8705008328c44138944806f0c4caae401b8eca352200bd0610036006457b80170bce28048f38037107a0efc3db8385065e117a01bd433002e006400d85e701fa509c9428a0123ce14bca6d8047008205341e08d0f21e600dc875876b09d2127425b89c32bbe14bca6d85e70036006400b89ff275e49ac72c4037a50a179c0a68a0123ce0f04687831321e60e4422180170032006c07e852f29b6256404a8037111628ac72c825306d237941558a0313fd05369428a0123ce14bca6d80fd0036006400b804120c2053c0a6880b034a27fc0fc8a059112280e3308d4c940314bca6d80170032006c2f39427008e01042f1876d21d5202e07e801b0032005c4ac8041012a00dc830814d01e6034468786c388860e4c1898dc68a5f1f9c07e85e70032006c00b80470082202c50086c3109a13a42978d11096e281403246c38fce202c50085e70036006400b90991c12428407e85e7145a382472c87e710162804879801b0032005c84c89c3109e509ca19869d0f861b0c87585e323ce3f6470546c38cc21b0ca9985c90286) (ReplayFast.packedGroup 6 0x490e5a68bbd16ee2cd43628bc48a631e842984f11887a2da2442cff31679220e067808882372ddc18a8b4c8087046c021466fab6a2e22298c88510da21bc0d792432d2a20ec298853500e20adc15e88231e2219bc9bb8f570f0919be29a80670afe19ba298c88510da220c0378531110a44ca441d695110a21b443781af07f201c4638940d057a208c2bf8882acfb2e443428b9e9f1f3e3c5ce41859cfa24e40c28d789107221440d87c1107a3ebc41d882f2cfa5a743378fa110ae17141c8822701a2220c51889391bca39f46bc8a8f187a0d0c58e4a8f966e2d645478b1ead3b20ec442937701695a56442884ea4872214921567d8eca221454d47b38ece1ecab3cc6851ecd462e29f918aacdb47d4767855f1ead596e3e08c22abc721c4af1886ea79b221c9e6565787f2211a9e6d5af279a0b1442354a9967a19fc5a650cda9524332affd2a10bf937a63b496a7105a20c4aff8de90852456ab24d55f05763d5a82acf4720a9348e4368d2310dd58a6185881c865b0cac1968088ac1b18942ff552d81de0eec1ae495992b21e9c9468c7f002206bca96560981d20222affc7bd2a4d57be72a91acab5b0f0457f53f7acd60d6a8adc3c127ed006e36d801aa19b1b6c3d38c7f10da06bc03882c122b53d8e86686db0142143c2af8f62a19b1b6c86654a98f5a21b462a853507453ace0108499274137a63b48eb2843f37a48d2821f066f0cdc04454298ac2076c00b506b9d162ddc2cb882f062a1b6c19d906b17a2101c9f78789096e1c4c11295ff144624e465a8340a7df1b6c38787112abe28ec9accf570abe1e02835c6db0f4e4004387955f14763d5c2af8eac93c70cec1138bbd24f2165c4f19359273a41ac5e8539d8676089c93c859713c64d641c888fca6b30a6c36d870f2bbe3d5c88448fd88221e243cf90a317962ff451488b111fa10d476281a11c8d49e636d90c91a96409c19b84b10111405680a9026900f2154429876b1121074640388050d92074435f473180420074b2d87310e2146463ec87db002d463e6499138802749dc1a2801306920c6420791d69f370e9c11887490d9a34046818e070df649dc1a28521094220a4b044c4b910e3f620e6c1cf039a0e3a504cedd10b928063a287c52c521fc2432c6cd0da2096a410c6eb0fce208459a85450ea63722405c95f14464dc4641880a8ffb02445004681967e2d3459b8b3d16761856342863126c9127e44c849f117d0f163cf8ef30f4210d43e087db0ee21f643eb87fd0ffe1dbc00b81d50c2a21941e28bbb071a0fd4418884f0d01214619483f4878b1f5c3d08ef30f3e1dbc3ed87d9002e185443281d50ffe1ff43b887c1086a0f145de8bc516c61b34428839114122ddc18d8b350e92312a504c7a10f3e1f6c3b887d70ffa1ffc3ec801703aa3bcc3b7861510ca21441c88bc5177a1e241fa831106522d342088a09166921465e28bbd0d9a1e241c683f510620ca44288b4d179e481459a43c58fae1e84779879f0ede1f6c3ec80170c2a21940e781dd03aa1ffc3fe87710f821e2421a918f071a0fd441b88310652188c1e2885110f657e45188a2f0c4a22ac65b81b124f2217cb1f8f9b297e03c43a394ac878b20c442783c49f3f0c6c8078f9ea31f07543e08789086a0e341fa832910f64e745a24865886a1e243e087fd0ffe1164432918f23222f149ac8bbca31f11643e08789086a2ddc8c7887b16724e7646c8a2ea6b3116421a87890f821ff43ff886523224d64ad68bcf25e650a45115359a7de2d328c8c7c10f1210d49ac887aa31f073c0ee81d50f821e2421a95f90c4a06c4a54927901ea4cca432cbbb17862dd434095ad169648d4599468197a22f3443d8a31115625245994615839e07743ff87fd0f821e2421a83f9207e52a493c861508b210b4ad6868110be2f445e68bb117762f0c43d96b91462595c8c74681943a327443d8fea8c2b0fe430a841f0719185621a8fa10d021854b51808510ca4e745de8b4d178a2d8c51186cd0626464230ac61516c1577e41995a38f02157c3c2452d8f021e1c296850e986f30dc6754d1599c63454aac52f788224bdaac9c83325660d542e1955d8a6a1712927c457249d5566182875304f9555e048809308bd442e58d910b17650a9e3a295a70f1e0a9aaa6d28d2b46211aaa1c33f0b6954ce1fa83ef03aa1182a7bc7c31ee553d6295938ea91b3954a4654df8cb2019a853d4070b86429ca6dc0eb0111310e9758c4301115326197883d10fa21e486a84350f820e1c1c4811701121b9c75882e904d151ceb4a8bc2a8c72f145b18b351d0e2ddaa2cc32721c60d7454b8239086150ce41e8327077a4aec04781d904d222ba656c59d19594f2614d93c8a05f1b4c8175427899a12a42725423ab262f32811d02316290bd600b82611c1e1f8c17a54178dca09847be873aa80f4eaca1153e581ea198c2e150ed8b361664044823d21d94f36748928ca75f2c6ca6c8b1884870b0c12150f7906e43da94cd299173949f6370852d271e49f29d6c85d17a14e9633e8b7ca7472ef45d4867d17394e765cc8677172d48969128a68a6eb20c41ad532b8fc21f8c00b53298c622e2a973c59f0b3a022295ecb550c4e2d5a94cc75117414a5e41b85bea50b28345058cb7193a21749ee8b96a4fb1dbc39c526f8fae1b843d1881d0a4e1dfa8f1d1e32196))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x47645e78b990bba46045c451d9808a32b434a8693214605cc3d59519002e13ec2868337053251bc3d3867909a22f348e5cb970bba46045c344fb89f653343104db7a9b252aa656c1ad17a913ee723943118c513463c4850d0eea0cdc1fb83f5086a54020d6d0a302e61eac2cb93d50c4214343ba833707ea51bc6664045a14605cc3d59603008a2f548518173035a4f240d787a70f3e1eacb018045111a36da0d6d0a302e632b419b87ab0f4e310c27d8089207e06b42cf84d089f7310ca69850b0c46068c0bd807109f6022219bc335066d0e0e1c18016a393181428a84f6a32b20b441a838b043a4aea3ddc7bb097219a429d513d97962bc455a8a71230203443618bc9110e28b2898c0f10cb2170a854c15100e140d62cc80889fdf03cc8714f35a27a28c273ac3130d9a0e543a490349c5b094c1ca8749232918562c38b8281ef0e6c7164023965e3fbc5df802316ba094c1cd91c923962bc455a8a711796569407b876918322d1c1e096a7209e26dc41684b517262e0c033870f17421e2430a4c19aa6a473207bc0232b4a472c42c8bcb165e3fbc5df8b5d04a60e6c5788ab514e22edc3a480970f9e045c5a383c1183203dc5d08c130b1130665388ab515e2472c597802316ba2f2cad28bb710b2045c5a38fef177e025c3e7874904a60e6c42b88911726304c5d08e8900cd304e3668ff31c6a28c418e831f1bca37841b7960f1a31045e1cd83132dd9008e8e48b2f23963fbc41e83bf15ce0cbc08b8023168e3064b508bb704620e9c7f78bbf0e9239d45d08bb704620e9c2088fef177e1d2442c8af1156a29c45e58f411bb21e2479a8c130b0e49b43188a231a5224e48629289063247641a44f35865e0efc41e8fef1fb23d4c8984e758822019c99d80350f12376260cd1cb10b20efc41e880680cb17fc2fe818b08f63042011cb93004639d45d640239fde472c42c91c917260efc41e8d3701ee2e842c68ce529aa046407f8b2f177e2b9c5db8749065e045c5e58685299228c466985d9097a597460c8a97004603bc09e848f02fe139c927857300c930665188de1177e3064124837f2152029a60cc021065e2efc5188c2b1e6a0a6c8988c190445535619783bf107a0e2c95d8211043a438c07980671caa53528e4cbcb23962dc42008fef024a2e4cb7890772dd2379c8e456f196e205745a383c11fde20f469b96f1174203de07b8066ade3472c42c8ae7107a2dc40ae8b471a6e2e4c1e08685269a18943188b8301e651642e484e302a15ba65b8843d165e2efc5788ab516ba41dc18d839b04a61c144a18de50f9a1f3c4a7895f07a63b4c23751cba3962e4ab0ccde71879572e03384392de612cca0651cb9f022f22045cfef01162efa7c0cfef177e3e045a3808b81162dc48e5888717962eb4a4785db1ece2e0c51895fb1bca0c9cb2651cb9fde2efc6f48bb70d9a022c5b883c119ca342c8e59077105e250cafe96189f033fbc19d8f811706176c5d688871896433407e90429f030cec7f795cb176e3e0441e83bf1fb2312c42a8b2f1796523c1189577065e045c1978bcb0e8620f45df8f53011244c414d878910d231ac1f789cb2d1710d466c4117803a045c95d5131865e20f479a808929aa0a6caef87810fca47fc8984f81ab960cec7f78f81208659beb3b8423184e3a4c4364f8196ba0e4c1898fef177e572c5db86cd110e2f2cad2948f1c6a2e8482b84392de6034425983f9281a0d0c5b889351f0259baae5cfef177e4f4c3b48ae71a222cbc5ae95a51796523c12995cb10f93fbe5c98e0912a22f244438bad0bb62e0c71f96e9077e2d747f78bb72a2b1a9c25b88671fe233029c3c5cf29b125465e5938717265ba419d89511bca1d8cb5095a52a2a5a2c2e7887ca70f382442c889117962e4c3b18a5b2d422d1cabb95a5270d25465c18a2317962d1c5fe84110f1249b45d080a116e21b844a84f4988523d22b77c07b00fa1f429c3d515270e3fcc5d04fef9c122e0cb778bc9110e523c5d68b2f074e08c45e58b93024a2ad45388313278a5bc41fc840f2de62e844c98e350e1628c436786d1021a24e444b8fef06895bce32b905701e24fb2b78c231263e24d464e8ceaaddf2cbc1d382311c122f2c19d9577172621642088891270e2e8434296ef16ba545467556ef90760efcb50832f0e8637643c486e11ea651542cd808904c60a6c1c395df23fd4e1e5e58af1156a29c42cb918101a2039c361938728aa2d72b76c2311e015bae3b18856a60320ec9804e2d88220c4c71656e994b62d1a694cd2906813c0615584111e0138ae7158d88adcf178c5c951e581e647927a7c4431e9d439687286fead5b5ab458283a9166d5b962218b4ca9bb2d5ca6e8b52a70f1b8c3728088a52706ac160835908551ef69c38e930f7a4a4ab71c2530e655b86177826c8e671f0c39940478e322c745a690b90886011ab6fc31323c30e9c8f056dd8626110c88d56db874e2ffc208966514453bc677885fe9beb37d45e156d992ba451a99ecb47267a2c74ace8b428147028c58d56d78f26104c68e4f1badaa3c6c58156d587520ecc58e493d927a0fdab69cb0316365b460ae8b06ad6b05ac1fb4f9f81aa2c8221bc4371f3d5a8e2d192eca74b4e945bd569d973e161c5c05695973a161c5bf45318ed614c2adacb530b1a2d52a9dcb990b1a2e9a9bbd53b1711) (ReplayFast.packedGroup 6 0x16d275ac7c315ce2ff420892291446287475b8eb5159229245468b27160239dc64e863101b616d482e887b0a32111c855506b8b06161ca2a8b689f9f414c3cf878917062e0459187c31f9d41660118b14a0a71a040318b4d1adb1e9c5e8876914c626dc9ce906a94c72b9c53148f1964e55545cf46818f3e1e9c031801921461e246b690590d0223c4341c68317a123c684488f120a6447a844d6e5166d414e3e184431f9e2c7a478cac114fa2bf45e28b4d174e2cd45b1866f171218c43a683131e161104914843f268a035c3e290528d031e7c3d38063214635b482c80190f123b844788681174e2cd45b18b890c623b9492a505994e22ad45788bc91796008c5a38b1516ba4f1484f8b829adb12dc9e989b721320f0c6b68890a06b073c0d84f9382d6391a79bcae71cb31da425b804d1beb402474540c7818e047a656c0f102911c2688c8b028ce318942e4454396a62e5c5c8905916cd11a611e822281d33cdc7a9808880c7018c19480e9077a150c39440e980c60ca43d4904f009a4acc00c87ab21461e9c3cf878901d211a46568435214a388c14c867102d6005c8ae870d0e1234c26dbc685281534c62b984ec995b57644788bd1178a2d8c5c48ba7166a2c6c5cc810904a63d1c318836f21962172478c8f10f8621ec5178a33196e398440789c396662c8c9bd8b2691e32f0c5ad8b8128c259f49b247f18e9a37222f6c19d03e25a42234c0f50cc6270c8ae40e98db6018c3d492b3019e413c074882f25da3cdc81a40e98f52018c82792b30652428c6a580e91c46068c94592ec81d3018c1948d4b0f52413c3cf804d0ffa101407492b510964b52074c7091d164bb2067c3290db60a6c11e8ec5297254ca031c0cf00c61e9c3cf8af711224262067c0630f4e00643cf87890ed221541c883bd1f5e4d0c19c80e906a2033c3188ba1164e1d3423440cf8922033a234cba1164e2da43e1950286a351845c040e990ba57e45118a291bca22c483b87c32d5e2dba031c7a70032428c3cf8789105e20c441e80630c4a54143868faf26863ce4241833906a257e43e1967c80c720c4417801921461ea43d3879f0f12018c957870d247620c46d1883d1f5e4d0c19c83510cf259f47d086c10ad2120c07487c32d1a28bc5198cb71cc2217c23487f68907008caec4351907a20c4aa094d9145e0fe465b915b25e64752031c83d105e1e9c00c90a30f3e1e241c883c1254a212c4248faf2686018c9f295d9067203a42b496c686732f0c4788de71be903a60748b6f2cfa4d3a074c7c32d1a28c45178a331bca32dc730962b0fe24dec3a68b2680c71e9c3cf93431f5e1e24ad994b5146228bc6f28cb721fe45948de80631d1658aa00cd0a3003201840748339016a537c844433981d220ec3ad87a70f3e006473740eba7722eca074c06100322f5425b93ea80c3120c36d806106a2165c3d5804501d21ae49ea90a310761d6c41c953101d60ce2241c04500324f841a88597214644c4022879f0032547424185ed2965324e04480eb81d6170a35cc83f1f2644d4044459f81aa2d3a1a8c35100c21e9c3cf8019008a1676a5984fb912238221a8c84300322f52030c79f003201143d5806109f60d42030c7ab00c213ee2cb93d517bd018600c804500c1006674d8018853b54648c7401982da1e7c27d816d00321e9c02287890b3a00643d380452b3e52aca63958f0f120a722cecbcd179e2dcc14e8bc089f72e0c8c18bc682e305c4044429d8f864d6a14bd1bb2c120d72090c5410e4d033e5b28b8317124ddc5a88b81063654f200cc79f02da011436d80cf02420a5c28587750ede0a7400c4483ada22c0a00cc01904c24de44188223047a54ba14ec2970ede033c3d5951921461b6c0f88695192620bc9bc82110eba35cc3958738852f033c3d59519008a1b6c14b84830f0e3eb427d80910d260a74a0844fb803255d49bc4483819e1f84b208018852f0a5c5434121819e1eaca8c90a30db6165cab3812124d64762090c7ab2a32165cab380cf19261dd400c82610b7e1b6c383870d2a62088a067c7ab008a428c06780e9011203ac8c040e98b2e14342588e58819f033c2418088819f1eac851816d0f4e1e7c02287890db605c4a8c859f0c3a1a5433c84fb106220fc2ce80e9019e04840fa81b11f5e0fe435c8bcd29b22f3a35cc6791b6e472a2ced4f9195a16742ee8b49179e2dcc35c8b5e8b3b2d9459d8b8926ee1672656cb3d17322d4c5b386b9889a167620394d889f7167ca8f883882db1eaca8c804521461e9c36d816d003a167c0b8861d214e019c41d8d311072382406086b9085a06c20b6c7ab2a321b6c0b680890b3a4bac28695e5214e019c41d875b0c162a1a0b6c04521461ea40b684fb065608f495783c1077a0e34656806701ea4602656c23d06561b6c41d8c5d0eb6505ca64811f070607c40ef416d8f56546402290a30f521b6c338816d2302019c41d875b2a6220e430c91d90fc2458422d44fb8f56546485186db09f620bc2cb80670eb6532430f850b0ede377c7f48cad042200646b981f10e55532634a86930c26476600b8e0f150d13ee3d5951921461884ab38c930ede005c65680672a7213ec8c04cad84c2560a27dc7ab2a322f7c07d41ada0d62d32022c045035a0282022c045214605cc3d58cad2a321a543498017053213ec286833728de)) (q (ReplayFast.packedGroup 6 0x162c5b2863f16ea3a8c7e088692de638727e0c58b16ca010441d8b6b16ee18b4324863f16ea18a45b485970dc220e429185110c4a3c5c439962701da0fe459c8faf164247bc5ef8b6c8c5b162c5b28625008220ec0c386410c5a06540cd819916ea2da42cb86e1180620e478b831101da0cb45a78faf16720e4c843846e8d4b1ae4975850d052a44e434d46498fce2dac020883b0ec6213c4488e1d0082162c5b28e3f0722296c1df8b21167239f45a78faf060a3f04324856b0f9234945198e610ff21fdc3a987890d4e2db2324c58b16420c1442c8a5515aa2a64324847308da1a9420688bf17ee093c6f5464992be256c6f28c9d2412264c12786489f83364c4af8de524ae2d9a721c2110481162e7e080410b16296cb4d458b80821d8c5b58041107634445ba8b670b16390a66dc68d19b5390e5bb8b39008220ec52a8ad515322d3c7d78e7d07261b0c60c82ab0b52092449986cb0e761f0443d808ba4962c82020d2691c86019c5b494c901162b9c5a7928d16420e6c5b782530e9a2ddc3e18ceb00821cca946c08b1c86019c5b48b6516e214c4a648b750c6249a45738b772ae65a9c6b79498a4d32c1c72194d2a3ab089400d4e43811638061a88c778db61c5e3b48d208b031d9463b4405896e10142c08d210e2e01bc9c84c398f863802610c4b71be1303e9e9909894871b7404446ab87522ff4a1d8083088a30722e8d6771c864a32045cb6d1642303c5b385d114621aac5218b6b1116022c6078b6716ee3ebc7b08ff328e517465b78b4f04a61d246f08d190b9a1742521cc0f169e2d9c5b68b6f16ee19fc590874904a630846f08d190ba317445214c2196ee303c5b39269169d303e5908b6716ee1aac5b78c3911162dac33f8531107a2dd45b687491e8230845b48c0f1f4b0ef44034c218d562dbc0458b7716ce30e44458b6b0a622dd42cb8c212cc61ca2610cb6d1e821d2452a8ad515322ce49a0958b1bee0e9c3ca8fa512724a2461083489f4b19fc5118a311dd60d2c74e8e0d1839303e5ba8b6b0c562db456a8a9916724d04ac5958d1bee0e9c6948a23143a1e544148319062e24e4944896700ca0d22521cb6f169e094c5bb8faf1ec20e6cb2f46ab96ee2dbc5b88c0f16ea1aac5b48b6716de1f0c7d2883d0116165c89a8ea3110e2dac32b85a316da295456a8a990872415c590965d0952536c1828b392682039c9f69153160e0fe44af8a429f4b3e945b746ab96ee2dbc6078b7523aa2dac33e8b710f862db43a28a5515aa2a64a6a8a31145e28cc6f0896d1cc241a45909651060a41043c787f916ce15ac355858d1be617f42ff84f7130601740ab88a6a9e738745b551d596de2dc43e1808b20762dbc6258fa4811747545b78b6516ce022c5a783bf107a45446078b7518965262045cb6f16da2d940338b6916ee1a142c386cd06ca30dc59c83c129e62dd4298968f011553ce60785db0ed62daca75c88b10ad38061d3831308863802a6ac67d1d6916ae11585ab1c61534e5b285df16cd26be0d58c028c9323244d786488a9f153c16888c8a99b0cb41b054c996ce1a145bb4d2f9a5e08f407d54c781a2220aa39cb690cf253aaa08c7cf2821513e91b96531839301e3c7840d046645346034e9d888e3a72a0bc7cb2823111443d540b87562fb465c8bfea20b0ebc88283450692475c41382b124094fae1d7875520c61bec81c82b1240d4f1618c80d7068916ae41288290b554e76486825a893f2b8c37c86f70456127a97bc753060a364c0c98fd7119222cc6e452af96b21d445ae528b808605a444152558b864b3c073524f84c641f607d883880cb00a403242f987660be282fd07d20bd0a9e02d82a698330e4c60c494186262502135c0ed04d548ee1c996dc94031b3450044f18d9a13c2853c0fb214d47661d39254a2470c6c8914fd3906e3f4a409c3a925ed0b9e1738812a39738245ea51bb8e8a569a6e2cdc5066d11a61958468a31f0c9ca964f2f8b2e3cba117c661045d39363a2944e8b37393419b4333865e493a07dc599066503b619880fa811303b4044416f82de02220b4c169011105d60ba808881cf039c04440e581ca02220bdc17b011103060608088819b033404440c381860222199c59b011102fe05f808881f70ccc04440c981920222054c0a90111007e00f80fa82ff007c0bf401d803a05fa08ec01d0239047e00e811ea2632c24586926d163144665938631164543fe84f95dea1bf2fbc7918844a1672f44b00868310f5427e3d38b9706a22f3484f85e51631427e3d38351179a3f6c3d38351179a428ca638d5f81e2198c6af4e2b974e2d8c5c4863106260e4c715506b8d0a2d52830c02320c13cdeb5c94728d030cdc6a541ad93c606b21a8c6811e6e0d427e7cb3f02ba2da275ac8791ece53ca0cec1a7033a4f221a8d0530f4e00643cf878906a22f245e18ba5166658043a6909513e632747b98b9686a3414c00c80630f3e1e241a88b47167e2d1485c8b1d16764dec5128e61101d0d46829868100321e9c3cf87890db62b9c3b48fcf06a23ad40ae8b2f162a2e8483580db075a18c484f937a86a35a745cf8b2d06a22c4c9bd80db075a427e5118e77127216d424e8713044a4bda75ac76915ce006485181870f4e1e7c3c486db02ba41ac86f83911d6a1d3459389c3160218c451180db082239dc49c83492166) (ReplayFast.packedGroup 6 0x2ad45d681ed0c821aac7658c35177d55a60208ccd82ba2f2a1b1c363047e33342e2835d09620cb21b1c35f2ad20d8a750c0e100123a82ae0d4f71bc6345a2aac4b70ed213b4274855508093886050883b1c4156ae7f9868521aa3ebaad3c7c90d12283aac1c7290ed25972abac225220155ce3059361103903e619380f8aad320d4b5d832c94873a4c213866b1d26330411f8a4306c220d4196955589621c52521ce93047e19ac66085bd0e2a58b452155498dca20e2a9ed5352a922d22a9cc0d501420102a9ac3c31c7e2cf4b608b1d166e2d14129804d07862c0c77289b716861d245a69089167a04242f1836f1682251c4ed8d19014e12f43b690b8808f2d1458e8b470e9a011aa98c74904a64104609552f9bf25b6c596552d97a22ef45e596db1669547e5e88bbd16c656ac59a5515910e03f2a82c2b907e5011e5a28b371dca011a770c6831dc1540e5a28b1d166e3b94b71550180824d0ca78815d08025702a79d607146237947aa53858f8e4e12a6ac2f308c5534e3c592f2987f10045118a291bca22c483b846d060a2c7c61f8b00a9932cbc3628bbea97b050cae754998b1a2e3a61fc31b187d51ce195948ca19b18c4664495992b2433299ec253086d0836abb804129e25a043c580d525e61a7c02095772d02057459e8b1d0ea62b345488a1d145232744a688b122f2562c99e843d060a3a743e4846d08e223245fb96d51da623dc48e83d307aa07bc02b820ca7231b841979455250603ec884829b144247fc00b9465134d4e2e6dc8e299c523dca9a0c47505ee207a771c4471dc54ce639282db0e414c9e223938aa5b70eec8d85269a5b62182774c6371dd1259620a887b010a28dc0ca8964a4b3222c1df96eaa3fb379c6ae41d3a3fa074c00e51fd818a074c0bf46a597863fd45a287890d4a59f47a75003905e16fa352cbc31fea2bb45368ab101421a948c04fc39a5a1f3492c4e13a64e0e1a6bacb3900822dcc5a78e7d2ad12a8e221814e9023327c7f946b18d16111c43e462d882249b22b5c6f323f9022e33c86c6808315ac4088b7501162a8c316933910ba288c49c80410d622d3c7328b070ec62d943948b392682204a408c0411022302e4438e0895471ac45a7856b16ca2b9c5838aa31816221c7094c0b954601043b18a9a95472dd43588b4f15ce2c1c02087630ad62d94045883b150a1ca41c88b392b16563406d8a230aae39dc49c88290b6a400c4094a2b80321ae46ba87108d631ac43b180408d6315ac5b2969b008220ec3588c0b16711ac6020883b0d622dd468888118ad63f0a358caa3164118b604580411076295456a8a990a622dd435887590b022ce43168b77160e2044b6f8b208d6314c45ba80410d62202459c46b18d622c1c4088b6d0a622dd404580f716412046020875f10764c245a746b1808239ac316cb6b0ad617a45b2456b8ad60104316804d0d6228ac25b86a7102242b2316c0410d621d6c2b58b070c5a2ce41d4808b107649a45b58d1116ea3624ac58a23127212dcb339331275549a62b5804d00821ac4316869f24d11ac62b5862d00821ac4946c3c31c7d1ae637086b88d632c845b686b10082098c07d883b0dc220e41b98e3e8d6318b459c804110764a343588b710ebe3222946c56b008220ec3b18d1129e549a63ad84b709d213b42678404a14f09246444fab8f820d322b5c0410ad639961df8e3e8d635b6c5ba456b964218b459c808b169e39f41ca856b16ea03dc785958b16da034469482250d6115ae0208e09164214c44438b7116d62ddc7d78305214e2db47d587530ad61f247328d24a14f54547044fab969e110c590853116e20c143168b39072a39f452a8ad515322db49a0923b07f21034b798b69132619f45198a371bd63984458824f25ed2a8e0458a5515aa2a64b6f8b768c5b010452d862d29e61984551462d8c5a3eac1c894f3008239ac5ba8af7214d47be9d585c8a14f2c845b883050d3e2c1c5a785a301162db499c87532c62288c5128a291856379473088b12ca237248d08545210e429c819808b0a323aec41394bca14f15145a780410e322b5454c8443087e2b6a843c4411f8307942394fab9c7e0102751c3bd064e3a8a324c3bd064e20ec13186489d470e1c63c81d927113876193883b1f5620e437180888c930e1c63c858b83b20472045c08b0b1618b648a80408b172c842c58e1d16cd162e59c86490b162d9481d862c9c3b162c5b2862d01162dd4ac580411cd62ce45b8862514aa2b5454c96db16da1b649678b771c3a505c74e8ea316d2165c35c4ea38db2189441d86370c6a3dcc3e087c91bbe2fdc13188bf053e429a70ec0410eb6162c5b28649160e0ea43128a311272599a324c62d011601047358b712d42312c590875b16ea5b6c5b6408b8c5a162c5b28a5515aa2a645a78649110e2dd45bb8faf1c3a2ce436180d123022da45b3808b1fe53876020858b16ca18b4590864916ee221c5ba8e6b16e21a7c312883b14aa2b545b38af716da467c7b08bd30cf22da497585972302337e34c80888c933824020462d8c922d3c5b5862d16e214c45ba862b16d22ddc2c58b650b2e010466f8b390c4a295456a8a990b861a9606886c28c9301043168b710b162d94352862516d614c45ba862b0c922da2352c6e1008119262cb875f10761a92316cb6b16ee18b4324862916d2))) (q (q (ReplayFast.packedGroup 6 0x420c333cf7d0fc9150e41e8831105e20b49a1822725663114955801688c7213c41e8831105a382403181470ae615e442b876d08c64d0c11392b3254a4aac3f292d30efe3d5c27444638eda213c41e8e0910ae0e4423190592b4a2d745978bbf17422e4c0848ff304a6597a231c76d109e20f44168e0900c6051c2b9885708c61f04b0087c325a61dfc5cf8b5b223e2e445968f571fe61c3c274924b254a3f12231c84f107a38240a3856908c62c9c5cf89fb060a1d347c644639c12051c2b4846316662f0c5cb83050e9a12ea231c76d109e20f4418882f105a382403181470ae615e442b83910cce011c1e092a50d8e118c2c485430e1e4acc7ab92ab1c49118e1e0876d107a1a1498d83c1107a20c4417882d20aa010495988030e221c3c11e823f06ae12ac038816f2bae46942318882900750542ef96a48d8f1db457b93e52ba64cb4a0a80710d0a3dcc2c68109146253cc669831b0bb2010425e84e90d7f3d5c8fa46678eda213c41e8e090cce303cae9932d1ee6492ca978b2a8ccf1afc7b98a2f196e1044333926d24962d4235fcb5306264042352c6310ba9199e59291190bab1a1433b44bb9c521fe2177c3ef288a54cc177873a80c71db4031802310ae0efcb5987890722210c704884f044e0d442578ee11f8a4cb4ae98bfd2a020c4c7a784431cbe54bc51186a50d1a00ec09785d515d23132257d5151ed10dde516806680c7051c2bc885707221db40318e09109e5b144168831107a0ddc1a882438f121efcae9806b05860ae41628361214a090c1f794452a660fd4a5c8a7b011e02fc9a8817e848701049a18339187e4bca0d4c3ef08b2115c00b4063809a051c2b9857910ae0e443b68e09109e5b144168831107a018c27484d309260d44010903f0c4a1e24257824300e20d8415c92b9214a1984ae98a7b288a01049a18339187e2172031c8311c1240fc2bc81a900c6211c25d8d4520e106a681f8021095612a4257824325720d820a3c147009a208cb6180911005051e704876d0046215c1df96b3028e199c31281a91dc20d449968fc51aee54bc22191d91655199e33388568353215c0d486678d7e1b2446988228353051c81f8666828f215c6b381470d7e1b1c0d4807111a613ac4278803105a156c2b18a7a828f215c411804d254a051c36490731c121db442b8c331a22586c1138f6980823c4e0ae804698671db4789855d2b7230cc4274f139dc2189433c8857109e20b441882272c0e28bc65b958d10c20fe49558ef7002d359e42b876d1ace13b402692a520e6051c01186c90d8e189433286791c123b847898227213235da789ccd50822011a6b3c06d10ae14d4a2d86bf221a051c411cf991007382496a476d8ed619d6445857f104619d40378537226519d6411880327721dac44588570afe19d47a286bf028e07cc0fa8f990eda005c2458d670f6a12ea33ac82310061dac445885727720efcb59857f0a6239ac67b8067105a20c4b67867500d607d489986c70f3e12ec7b480211eea024c78987fd28cd3da633c8eb90d3a023c77b82bf24861f048dc4823a692222c2bf876b10ae4ee485681470d8e158433c86c910060efcb598e6b19ee019c7b492e11062089c75c869d0042023c0ee81d7204e0afc3e091b910461e8c95351b99f5e0614b644803a7721dac44588570afe33dc41788030b8a05148564803911633dc417882d0ed639ac9dc88570afe12a425991b90eda05140a3918128361b1c40195e78126023c34e4803857e56e428795e710060acc3c251b9a372024c2b182bea77315fc445876b009a39acb6348238afe222c6b39467104540465bc8a5d17162b745508b250c6247826b7c365168a2cf459f9089163a58647f9471fa022222c2c08d6f044e1c7a808cbb327722d34b5393d320214ee65d98531072610446f8801b096e08949dc8d288b3b210c03380a114b61672b3bcdb91795598e4488c0e8aab01342aa4103820e040c5fc55e590764de4a2484b701f608446b94397971a2d5c5cd8b41072e2c3aa5ec08906b950ee41a86e50dc60224a405087996e49b2405c3b3060a257c405908717ed4b365148d2b1bca22c46e7836f025611ca8f2c6e30dca02228c9c44703ca50ea86ec88710a6198486e919320761724a5e940c9daf3b5c0738148872f16341cb831325990586083816082a30f040a891e4aad3064481b5475aad20ef45a347038e061712777ceef10a9387670e94749fa7165c41e91351fa60cbc6fd8c351fba195c9ea817b17920a4c1fa86ab083a3f127e9d0591fa61934af24fd38b2e20f489a80232cc63d4c37392eb0a1a3dd489c8fd323021a6ab31c5970d722f2c41e96592aed37ee41e832f1fba37eab00d60117854e6e5588aed14da2d6c88f81169bf7165c41e9455226a310c0bd83330c42473c00b939b1bf53cf65df883d165a0c146258d11110e3b243b48b451e362ed4118884701fa0fe402095711e793f563ad8fd4acbb1f5c3c0565189421beab07d609110544f662291a50c3a18842ae8016988b05e462246ab88221aac49c9061227a2cbaaf2d6e7175944f6050859720b20ea48c0913d01a22d741a4945504621b6c5db46ab81422f2c2cb905907520cec5788a71156a008c42c895f144628c41558435088e569419786ab2302573e897932e8d570cbc208886117fa148c5e58af114e2) (ReplayFast.packedGroup 6 0x20f49848b4d0a622f44208882b074e1d24118843b093a4a2451188610c4a37ec7c3443b865e59a4276912f0aea4cbc1998459002d0dce2088bbd178a1b3459a874904622d8c9908ca31276127466389db236a38b2062c4f1177a03dc5e286cd166a1d2421b8b4d04622f2ca96830506e603144e989df1c0e44043c4849d109601043e38b631bda10ec3e088331bfe03ea3e3c83d065e1f1c43985bf1c5e109441980fb0536308caef86668f8f19ac74984230f8d212e21b801501a91f1e19782931ea606a46e083f52bbe1ba405f85c4818b2cd45de8437169a03dc5e284f12a5a2f2c1828373074e1d2411880151766246465488b12ab20a14549824904a601240208b632cde0cbc41e8f530f8e19ac749886b10ce0a4c7c481a91b820fd421a84592bbe1ba40628cc51dae2c6a3e3c83d0f8e0fe4a068349096650123e3c32f1ea621cc9f687af048e1f1c41993fb01f51f1e89a8c9286e71d2411886570b2e10e421d849d16c644046fd89d3008232a454940f7802a404c00a83730a622f443b1883b086e2d345de8b3519121f1c2cb80fb1f0e098c07b8b628f8f1d8c41d8373122e13343708015086e54742a9c33710710dce3b1883b086e005437087c709e238fc2a9883906e6035402090c9066e13348f94373a8960dcc943455389e21f1c370801517961d8c41d8437169a2ef45d98b35106e03ec2a98e6504c62c6c22d884b00820fec5758a9290970a6c9c88c270351154e27880fb106e1b8400a84370f8e38243b1883b01aa010414d82ef10d2503471791090f0212cc11185530e6f1cdc9da47c7802a13ea21bc437002a296c88547b1864e1ec41964437977a00545d98b3515fa29f45608bc50e921b3421b8831064e0ca45b194631f5e094c1cd89471bca398466389db12be49d43928ded0a9a2e644258b1b0f8e3682425c39b0782201c8a88f811c9a4bda3e3c531198a2f2a21bcb350f8e2d8c1cd8bc504a62ef436680150f8a2084a9d884b011a10dc020484baa760f041cd8bbd0d9a201c417933d0082404c424c0f32362171425992b290430f040338f2f01e6354c8d847c7802a20f41de8807002a2e641de883d1766214c27895fb2b311f165cc801514cd19beab987808c2b12c434045198b32170c2df80f118065002278c015202513a606a804086c703cc1b1443b84a60e541188e75215d0f663c48862835b2d345de875b035a2bfa1afc7c11e9908a607385c282ab20f430a4147910e256200ac01511162f2c44d8bbd110e2f443c58857178a2cd43a4869f14fa051c6208d01144a27d441094d0828f215c5e2889b002a222c443952d169a2b0453e8afd166a1a7c5de8bd11796051c194878b0e921b3467191150dee089424e815510be0fe41ad8849109a4a9469884e925c2360a0aac329166a2f2c1828bd10f162f143a48afd14fa2b045128a291cc222c4b3b87fb10421f043e385190ade26244c588c9117e06cc0c381e3082a11d4238839107660e6c21a835f16362d8c4578f7701e60394134806702fe0cca0a3c3050f161d24366804108024bcc1ec96551446289450e87c5185639844a68ce3222a1bdc3fd82290a3215bc4c4898b1236232445f8289087605541ea401580c61dac5e5889b177a051c5a6954d17a21e2c59a8857178a342c5b1825326860e6c2788d150f820894337882d105e212cae292b526ea06ac2bc8c2305360054618865f221900565e88b6317962f1459a8bbd0e921b340338b89174e00543188b1b1a6622a4072849d097a140c24d466f97a22cd45e28d0b16c6094c5de8bcb07363454112878b09e21f049a18ce510a62c6c47e8067002b2e241cd830517a21e2c3a486cd15fa2b045d3866f0c624eb46999345144628a425184a1063e30ac45891a1002923f61948f53100603a414d8f772dc2088a469c1d50039200e19486e92b2602241b04227865203a414d8c232791051e031876b1136215c19d952d06ee545402081471006089a0a3c8571136018c3b5952d2a2a0ddc19d8c4b2076051a44dc76900c61da442b888711162f4436d90530e1e1c5c38884b500ce2e241128a63268638ac5a6904f1135215e42b88d31cd61d8c41d8d112a59234e7358bcb166a2ef43a98763107634445e886e1169a296c3948b1b2a3e0c1402083292cc203a414d82ef07f2107cb2d8e2690af215c5a68af7171220ecb53889a90af1b8442b8ae71ada2c6c38b966090af1d8c41d8d1117a2104457f8391166a39ac5e583050dc22d8c42b831300823ebc7cb8c872235215e73586e10ec620ec6888bd1166a2d8c1ca833b2a5a1bac57f89e307862e240508ba71c5618c41128f0b0e221c4c06888fd214612ac8f881f50d021364064814890471e043c2855f0a1d200e3b68b4d1c022ef45e28b352a5a221cb3780412a761b1230ac32f28aa3d4c07d91090536577c28780e30351150e3b680630ed21d8c02086150722089c2a18f3c8c2b2e845db8b470c2a53222a1c7c32cae118e21e8e5702ba28dc58e88b12041089e78981478cde490a031c76d10ae051c2bc80631c12213c416883d08c6586cad78d59008239f4821822702ba540a231c84f107a20c4417882d1c12018c0a385730af2215c3b6846300ce303c99d91810c9a4cb425480d10a86561c40196c5008e008ca978ae9155a29a43614803a7ca0d5c04480710d8f)) (q (ReplayFast.packedGroup 6 0x10bc30c861309da1af40ef4541802a0b4c3e487cb0f82055c0308a5b0ec61ca441d869f0a82426c2a08eb90dc21cec1248f470e3e1bbc5178a33196e3984ad4878b26f6270c53090f329a11c7e5c78a5d15ba2a845928b0b17162d4c3c583050ea6110c9bd92cd10151bbe370873b0e3e1a14377878b1fc91c7e2ef8b0c8ddf1b8434286312b563d84504826709de0a645434541970e2b6452c8b2316f22dec5bf8b51233e47b2169c15700c2296c3b187290d3e0054a5d82d30b3a150456c8a5916462de48cf8b7e8b3b21e4066887a8a8328bc5198cb71cc256a43c58ea913850b4e00a94bb1e8e02840208faf2d1a28bc51b8cb71162534c20087b882af1a7c030801500ce5a942ce848305a621e45188a2f1466378465b896d1cc21bbc53c8abd15f22ccc5dd8ba5178643ac9a383051b7218343fc878d0f1e15042b789891316232445f863302ae3c32377cc83245a0eb45748b9d176a2cac534954b2d2a18c43a696d70ff2462c2fe42d3ad4a58043e1969d28c22cb45cf8a6d15da2ac45da878b05a60eb22cec061002a019c2ce8bb717422efc342880c8c1b41043e7844525b117b63ca92d723391676030801500ce0f8eae98f8f2cfa1a146fc8ba4875b37e43c5946110b90d5e2ef905886732174169ca09143a259c2ff878b10ba287464e8a231cee21e443e8e0d0f9206fc5fb898105a6144c25084f685a73aec2da80ad15c505a6a1593a302d219f4b5c8df9173d086e2ed95d282db5a9416995d282d32e8433e8bac82930d440b440db98de4dea030c16d107a018c0a480f70ed21b6c06d806701420184515842d0d5257448d792e7147608ecaaf84b50f0201c430c860d0fc606c427d81f10705036e03180f7002a036c02094f12a1a351c0ae8b3f025b18c4342934c81b703dc36d816d107a0d940a480630ed20054a2a832f1caa05a4813878906a2428c24e84ab02de02a40648333070606cc22c83f707e21dc41fc81a71fd2077c25e86791d723c6c096956d1d72086c43c8e0d01b504b65c18b8716462de4584830510be288c5148cd311621764096847481b7426c42f8a2319a6036c5628b0b162a17643e48d0c81b739dc06d85df265216d210dca2f196e217cb17913082db018c0a48769002a54d41e1815d008202840b48aff06a105a636d83ac819f2c545ae8d9d172503366db89fa80c71da407b8729043620ec73787690e52086c03187690db608f4388816d28e5018e3b480f70e5203347d78041029201342ce821b10762a1403187b10db63d1c00a84f123e21334267938f06720d5c1b080cf047e054c0388169002e1f8c3058ddf0f0209243c492a907c62e945b0831b24b90f8e7a391e320d64d3a1abc6db06ae58248518710819f01342ce87b1019d0ce636d801507f20d4cb6787130e2213543c490a3034e1b0433c94d92c5e4eba067c6db06c208fcaaf80712d9a1aec35e81b0819b1da40a4804d0b3a03dc394821b10761b6c00a80a107c6160c95980cf23e212f426684cf0152030c06683388b3b15e425a84ec86730f2c3d886db1e8e0cec9598fb705de46941f8807104ce005c21a85ed030e4de40d995d903621f043b886252ba21274a5d887b146e22c47228a2f12da28c46698e772bf24dc43c88339086e16d401488a511ba037c2ef813308c739b459244379dfe2de219cc33916f22c245a881090bb10ce62da8029114a23bc46e816501be3c3414ac5df1715086e36d83510ed21c44387823f047a0a5425a807109561ff410d92b302de388a10dc14901ee1b6c1a887690e221c3c11f823d052a013410d87810ac61564275429580ce3d5c9ae421b8082019c00a82871f5a4e644578f470672100410d907717062e8484389428437100410d8b2d22321f0cac8421b860a44a4b088d0e82931da436d814914b60d4403387110e1e12d4255904f1046557c65080931ead052607b86db0ed210dc41d84fb029215cc14a82bb099e1f842b34149886e2b9c07b883b0db6008c3b481491bbe409436d801504360104a788e7d1f5e05742008b1d211a2cda10dc6db014257bc7ab86ef04cd052621b876915ce03dc27d821b099a38fc1c8883b0db6008c3e087e3002e07cc23180a102921a02231c015008253c4200846282933954061902726d213640a4421b90761b6c8f8873f1fd24fa410d87312c82523221bc6db0ed20d4403383ad886e1c4207bc76901ee0eb42bdc6db20021e9c21bca3b0e1e4d643c243ad81ee423ca9c40f78ed20234aca808d01d71da4062c6db20021e9caaf870f1eae12d425580931942208a00ac0151766031407b8373171203ac1d68de920910eb659a80f7179603143b483050db610dc38882250e1e12ac25a801506e62d347b183a70082046c9f783fb2236019c7d78e652a3503ae062876901ee1b6c21b8711044a1c3c25584b5002a0dcc59a8bd101d615ec5a68a3b0b3a2c6c1d68c7500820284411459d86e61da436d870f095612d42ce88228af7031407b86db0ed210dc38784b50f8a2b9c52d904f268513c603392e718b910de00a80c501ee414c3d384fa86e71b6c3b48fed2cc503de062876901ee2d3427884b7136e56dc95287b509da39fc2bd966a81ef14c45e880c51842598458d91d106261c7a062c015166a2ef421b8b4d01ee2f1427880c50a621dac5e88373107a4c24026951d0ed6) (q (ReplayFast.packedGroup 6 0x2b742ee8ad911bb12a42e2484b8e861d7485d8add0bba179456c80f315891bc65528f7315410a76841829d1c1d1aa636d95268bf301ec1d78aae8bef02242e142b980320ae2227c29307e90ae61fa82b918ad0f5e373850d1e2e47d4a8c437d8db600643e28d20868f0d1c31b863511890d1e430885d082a1e5446242d5905e33d2152c071275633ca13cc173227908065c48015290d034e9d580710966400a05cc50d066d01ee3dc807b179e340c203831510960d0c0698b35208e584c01582d50de232dc733827910c101ee65b8e67080e218429180d3055e00ac16a86f1129e0c5421e96051a7e08040c788c513ca02e44c285f900f502e615792a280f7034c65b8e67055e101c43085230de200ac4628923114a23bc4a7831521de02e40b3807b037e2baa09bc0fb2835034e6818315080e0d1c65b88610b5e340c20389cd06763e8c3dc8b8506fa32dc733878901a61b6c72d40d39a060c542038347196e21840cc8029139a034c2d480b1054a04dc07042a5996e101c4308e670a461bc44a7831511ae237447488a51cf20a948908bbd07ae11442fc816681a7340c18a8407068e32dc43081991cce148c01489cd0f721bc44c2844f0762034c55c8bb923be3d92227c3151a06101c1a389cd0f720cec2278fa31771113e65b840710c20664733852300521bc44a783151cf238c445288c511de23744918ea121de18c42fb437d999a0b56378894f1a0632dc20383151cce218420b8523089e168c1be863705aa27341a38029114a231446e8923026e3a8216ac37d129e32dc20387e7082e218473385230de218dc01588c512460b542fc8905044a113c3c58d03062a261410280d910962ef41a180d107b10df622785a3196e101c4308e670a46105c3788d0306761aa453d802b06fa0ebc06a8edf0d3e191a1bec6a914f632dc733878b080e218420b894f06f91aa665b87b91cce1e243c5840710c2189422785a31a060c545d18bb90d52434a227ccb70de21ee448f8a750fce2e144e2891b11d230545e78947080e2184733894f1a060c5406c8aed068e16a406b85f7130a113c1e9491f928e32dc3f38e670f16105c2038861129e29ec58a8b8901b20df6576818f06fa0b54100925f123d2bb60158cb71cce1e2c20388610a46105c378894f062a229446288a911de24144918985046e0b5405c8aec962b29ec0158cb71cce1e2c20388610a46105c378894f1a060c5460a89c5118a23a448d890505aa17dc1a183af046e0024576c2012ac917de65b8c15080e2184733894f062a16a406b898502ce06fc2fb4a7b880e340c19d8fa31399113e2278451216252722fbd6051a7e17dc8584947996e101c3dc87e710c2399c29184170de2253c68183150be649b431b92311712296454e88a5118a230446e892301b2251c4e6834707623a824a3ccb7080e218431b8e670a461bc44a78315128e29ea575d0e92c090b56203831507a60df416a90e894f722a44c24a678bba2e2a531cb830f162dfa515c6cd171d278e55c8a7517f1274e06885830b85270e19d8fa2928f17e42c9820106f922a6157942f040921fe2ae87828f73088400a470390661c0a2fbc07b02cd088618a8cb71b122ff43c4894f087a581414385f70f721bac43f8d03152634fc0c7852322421bc419d83cb044217cc52486470d3e3e7a110ccb71b122ff43c4894f087a581414385f70f7224bc69f86eb1a060c5419d83cb044222a46bc487f996e101c2d1926d10fe019c497c6e12cb921fe68182208f7317dc3f38cb71b12253c21e8d3f031e2ff4291831522421bc468187b9190a09d23dcc5f707220e9c99f8b2b107a39a22fbccb71b12253c21e8d3f031e2ff42919605062a44843788d03080e1ee401480ad118a230445e89051246236c474892f10fe2ffc2fb89cd0752038486685a902ce01ec85889848bef08042fb823690ff2e0c6c390588bef36240c7843d06760f2cabb900721d2256c03d87cb193a059c2fb887e925f32dc5fe8d890a46253c21e8d3f031e0c5489086f1080e340cb0287b90052230446d88c5120a22f405685a301c20ea4639820101b208dc102878b156a49c45c947b986860d1c1d383a90056080482c88c517fe1ee2378cd03080e0c5404d809d0de22b6457e843d08e2256c64e892f01a20d0c1d38ac8925f2b746898ff315ca460457048fd905e170a454c6cd0bf22612354c0d1068e089436d86a88de332dc71d85a30c7618c45728ae115fa487457a806710761bc4574858102b91bc66818a9315910816378820487b312dc2e285c9106618941ec87148ce319c46c4447d88fa362a44dc6371975215e94180169097005459a83af179d20ae00a8fea901b00545e7480ba2721a6c30d47db992e1fea3e2c75d0061152e26285470a9617f2190c6d1064224c23dcc905046d1cc6ac2886c8e3f1e2ca8b46ef918222e4648465b8a0a1eb432d892e8d7b4b9c0d781ab24d614344414265907e0994ac483888c3319340bc86951b01150607385c489e300843748822885f0b040d5807085a7165c41c82150182415c2e28891006a213a146d2e702f61884aa2913c84c31f6c3c0828d28d105b62f480a282af055c030816d02ae22448e5415782ae296caec815700c2296c02687630e5238243d8883b05a61f04370873b0a820284278838d18ba031c13091610706) (ReplayFast.packedGroup 6 0x1cc03a805100ee013c0298063206e027404c809f15ea1d3c141825315a20c9c84e822504f50bee039807500a201dc027805300c640dc04f8af50e9e0cec38b8a13198e42ec17d888914f50bee57e809f15ea0bec572945715aa1ef485b42fba52a2b5417d8ae115fa01cc03a805100ee013c0298063206e027c57a874f25022b7238bc09f15ea01cc03a805100ee013c0298063203e40da33dcaf50bca2b72242ccc71426437a13dc35b0776248204fcafd013e09ec57c8531090a2ba41b98060890b01cc03a805100ee013c0298063206e09ec57c853115e21f0c3a6917b13e632744fb8de11a561bac3668d171bda09245688485159a0e9c85d4485915e10d443d409f95ba2bf413d8af9110e018c1bb8ae100e601d40288077009e014c81b853115e21f0c3a6809d013e12ea13dc07300ea014403b804f00a6018c81b885904f62bc43a68485159a2b7433d8afd02ae37e457b8ae88cf72bc442c807300ea014403b804f00a640dc572867b15c22bf40338df92cc62ba233dc09d0136027c315867b137e1e243c58ae90db61c5c557448584f62bc43ed8ae90ed201cc03a805100ee013c0298063206e1d343fa82250fee27dc4fe8d2b11621214568883d150a0e443ffc4112b7d1fde578809d013e3b543fd47f584f62bc43ed8ae90ed201cc03a805100ee013c0298063206e1d3404e809f0fea34ac4fb87f90f862bf23fac485213a2b441c895a08fb701cc03a805100ee013c0298063206e1d3404e809f04621e2c67191a30ff51216039807500a201dc027805300c640dc04e8099072a535a13dc27b07220e6c8928ad084f71214566806304f656fc72283f9080210d456a87db15a2110c57e47db86523694457821104d2024c17481a884f71214566807300ea014403b804f00a6018c81b809d0132257c69587db0e861d24574801b0e520894568825304f51f6e6958acd00e601d40288077009e014c0319037013a026414182531b762b42242c07300ea014403b804f00a6018c81b833b074e1044adf895f1a56121494787492175121620883a72b7e257465b895f127221640318d890c4a1d943b6966700ce58fa10ac2150489116e25485be85a71d7470495e50ffe1a9a14ec3f92b7d018e42586e100c62bd41da829d15d20b4c578879f1cb6585a169c09d013e1d5c1698ab7044a284c3888e611d5d0a760318af5053a2be404e809f12921d545098e6108b61214578445b95b2018e031845b15ca296c56285e315b9018e22d883b109639ac5788cb50fb61d4c5748af700c51f6e22d8e6b15e22bf441d884b053a2be43708aed2b7e39141fc8401086a110c56a8ec515a24b0c07480f92d42533c711445b853a2be404e807700ea01cc029804f013e01443fa8af108b64a3c3c587530ff60a7457c8acd0fea2bc4028805300e601d403b804f08b64a3c3a9878b1279116e3fb87f515e2116c566884b0dc2027404f883b0e222bd43c483af0eae1f6c55b47f7962a1fd4578845b053a2be4566884b0dc2027404f8bcf0e221f043c487f711b227d25e7c45b10961b84388801924fa1e1a58ac7f515e22b3414e8af91096027404d8b1508220e9c23a8aed0eae2bd4af28060962b116c42586e11e091fd622d87f520de2ba23facacd0dd61fd441d8af50eaa0ebc48f8c8f21751fd614e8af91096322412487f50822331c4b083a72b7d247e1d790748feb08c404e8099074e09ea22dcacd0dc201dc03a807300a6013c02882251476116c9478245048e084416187f52cba2bc23fac29d15f2212c370809d013e1e2c3a9891f15ea20ec39d87c10fea24f68d389f688b728ec112829d15f22b3442586e1013a026404d8411074e2bac578891f08ea2bd44af895d107634ac49c87b904f64c841a08ad504922b44188873b08b61cfc0d48e9712792bae3cf892e923f0ebc169c75705a62ada396c84505a7323c84e429d853a2ba442587a7028e2bd416980c51a6a290cb0b40c5a00203143968e9885a7212c14e8ae9028e2a6c37087a70e1e4004566857b14763c3c3c0878515fa1f5c3f1852901b2224c00b8ad50ca21a546e28f1928f1051e3d390010dc220ec2988147123e15ec51d8c1705a6018248fc83b0dc21e9c3879001011a5654b24429d90960a7457a883b196a0a7457a883b15d62bc43a9809d0136247c0468ad515da11cc21e8afc95db212c370809d0132257c4b08d2b1cc20a0c657917a923f212c14e8af510762bac57887530dd61b8404e809f159a42ec4898cc71a56340c4b089f7152656fc3fd917b15aa0fe43c487c11d9e21cc39c877f185253d22adc52b0f090a764218aeb15e21d4c375884b0dc2027404c809f076a2fb448f8a1307f2398466387fb22f642ec84e82830f121f04437822504921dfc3c088730e76489c295882f106220fc9ba8493271e156c1b08893078e0a740724aeb8a622b6657a875515fa0ed4425809d0132026c4228a13142e331c458828308e609242218c89107e2b42170c78110363ccc170830a93cb284c83a484b93ca0ed44254aaf8bb62b6253dd0db15c9212e42589e58ec62bd24a3c2b71d2124164438846909724145098cc710952416028805300e601d403b804f0eba41d4947484b80a2014c039807500ee013c3ae928f0e8642ec84e8225109624141b083f90ec22bc448fcbed19da56fa482c837065a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c19c403b865a20dc07988dc80730cb414b4003951a01d401f8ab900062ac401c894b142e252455684b7025100e601f8ab900722a5401e803b260a110c560403995822a8401f8ab9127a00fc55c8a8d076a000c558883f00ea179454480790f8200e436c875d289212dc9bc915f01f500e603a803f157200f401c8aad20ea1d545098cc7232e0a0454882251fdd01e601f8ab90bca2a241da807500f22ab483a87551426282c6638c9d232e1bc47448a9080f300fc55c85e5151201d40018ab10d4e3a6c6af87890f6a2a9455a8757271501d654e803f28722ae201fcac100062ac471f839100f22aa403a899718121d8c550803d007600fc33f85d90bc620a4544836d2d422a5203cc0751812000c5588763107600f401d8d1115822af471f8e6b07222ad403c8aad151a5b6c54887291ba22a5203cc003156201e45608075193a1d8c74d95e50f821bc203ccaa11582000c5588075132e302401e803b007e2a742c285d90bbe1a145448aa514b602845488a991c9e2a5492c815c80eb2a840018ab1007a00ec03c8a9500ea2aa42f18a8914b62a44189839306da37945188d57158101d603c8a951222000c5588763107600f401c869f1a222b0455e80751522296c7358f47156a2a340ab8dcf15ee1d4c5564075809e110c550893512b6287401d8a390e1636245fe83130726104403a8685032a4b7c29183430b5e191a03cca1d00062ac43b1883b00f212146888729157a2a443b6806117fa2ad43c58aac890b01e454e8aa10bb62aa203cc00315621d8c550883b26121ca45448a9100f2178c554407980062ac471f8391151a24d450e87630eda302c55a8abd2db610446c48aad0c4a599a001c0031541001e3ec8f76800b308c14d963680072b04425800315721d2c3a38ab5155a1b6c3cf8e5b2055000e01f88ad154a163401d86850bb2334c518899912da32dc03c8007000a000c51c8485155238cc55a8531157a18ac2fe85ff0aee3b3443087970f2a06345404577915a2a942c6803b007e1a142ec8cd3146212145548e33156a14c455e899912da32dc51c8968890b00fc4568aa50b1a00ec34285d919a628c437888ad1096121438c87c10f862ad42bb8aad0e922a322bbc88b0db60d446f888190aee3d5c3bf484b915a2a942c684850e3200f401d8a39007e212c55c8919157a25042ec8999133a32dc4b689db1a321c9c55687c106a22b043e18ab512d22aa4445969892d3013c3158ecd10c217f42ff82b10a2e063413a49418d0a005248cc84b157224642988ab5115a2a942c6803b007e221c5608fa11e6a53da48cc8ad154a1634242803d007600fc54d8aad12323462425c8ad154a163401d803f28722a74425891993ba25a42ec86851581212e242803d007e34643928aad0d9612dc4259392915b22b455c8919127b17845544919915a2ae4815864d0b2e22b455c803d007e3a6c55687471a32276c50985e515124b24548891f151922b656084850e32019c2cb88ad0c9a246455a8377157a37e48954377910e0dda48cc0672302034432685970a6253ac4458abd0722213c41e8a9512324b245488aef19664c4a48cc88b00ce19348c0857f1e8a069488648ad9582121455488ad19a628c448c85e315112466b508d57152922b65608aa90cfe121401d803f0bb220a42f18a892d422a54560803d007633ac22195c2890b121455c88ad0ed62ad2456c919155a22b45488485157224f45548ac11bf24f3455e493d807e00f43a18919155a34644ed8a33216a2b0248cc4850ed22ae2456c743007a00fc5568d1913be24645568743007a00e4a2f8a8c890b1d0c01e803f115a12145568d1913b6284caf044858bca2a242ee8a9d0ece12dc242893c915b1d0c01e803f115a2ab468c89db1426252454648ad8bba2a742f28a890bc22aa43b384b7090a22b249ec4b70bc217945548a891abe428c38a89219066236636f86dd0a8122b607985c50e06172441b8715272e4eaa242c743044a1214548823d01e603ec2e24485951a00f401c83af090a0a02425c8330e322ab4804870f0e322ab4026884b06a22ae2425c5dd0bc22a7455487ff9abe428a094c75d154217742f085e5153a2aa454486a72892357c6b980fb0f6a2a3411e8ab502522a423fbc31d14fd1fd62ed8b7a8fb72de43138b8c8f7b4b9c0b888828e5b52a45a047178e861c3c5ed467b85360a4c0ba816b0a0601c217dc08f012206a4a99429d9262349a141cba10a622e8a13dd38f157d027e6d6885c813b2e6c2f18b8a813739745ab40998f162ea203bc04f004e00e460e404f809e2b2203ac393128101ce52185c7097212c463894cc80c70fc4029c16f00e1014607684a9252d013e04f8af5076a013c17d8ac4809f027c57a807300ea014403b804f00a6018c81b874f108a026404d809d142e22c4239409980e601d40288077009e014c0319037013a026404f8af50e9e2bf414e827b15f221145098cc70506094c5688249142e22c43968225086a10f4adf87ff15aa0fe4566832907764dd41c342fb813e19ea14ecafd00e601d40288077009e014c0319037013e2bd43a78af10f8645ec4fb88ab21bd09ee17d8acd04f63dfc572427b80e601d40288077009e014c0319037013e2bd43a788ad013e2bd417d8acd00e601d40288077009e014c03190370e9e09ec67c829c84f7) (ReplayFast.packedGroup 6 0x199c05f426190764f4c03340639076019c41e8831105e20b49e9855904da20841e6827900c618942df85c3095203d404480711de60a4411c82612911018e41d826d002a001c03393d3106220842ac83cd04f220f47a395b309a22e345c88b8f16162c948898063012d134641d826d002a001c03393d3106220842ac83cd04f256cc2688b0f16222c4c580867f012e4d34031c7c100c60102268c007021220ec00a806727a620c413688210ab20f3413c883d1e8e56cc22185e317562ea459493c3012e0dbc3e0894300c632dcaf84279a85609e4ae943cd8cae26e4b1342798bc6028a136c83b00ce4f4c00a883d04f2189432b872901aa010413695871f8a54bc355426d9076019c13c93d50cae0354020829329be189400a883d106220bc4168ef30a0e13449088c170f824644a2286090c2209b4a3283f90c0e4bf4a4b84351106039c04295b284f320ec033855927a6001c00a883d108620bc2e180d10cb619d413c8faf296a011c0208007107a20ec4178a31145e24e46f28d79207a39d47cf42799076019c13c83cc8ceb013c00195d328563f14ac3867f0e1604bc361465b905e20ec03385c3106214c406a804100c646440bc94c1265d1566417865519e515465dd90a1179103ae5968b2b1bf22cba031c83b00ce20c4417882d25fe141c54f946902e644f40d588fc800f005441e883b1fea001c5b0853116ba1f0c031804101d6019c1bb8e57146e22c432d83cf8082566c29895c9166d03ae41e8063000e2d84075883d000e2d842988b53002a2d54342883b00c60104aa08a2f2b6a3fd45ac86cd1c1620f40038b61079e4f345ab43cf907a001c5b0853116a600545aa86851076018c0209541145e25b4ada8ff50d3e15442ac83cf166e385c32dc83d000e2d842988ff5030320c44178181084e31c47498cf28ab320f42ac8b5280c700547fa883d16a6001c5b0853100c609e45aa883b011a2cdc0c3951516ae56d41e78559a7a6385a1e7cb5d14a22d6453583ce84f31094418882f0f6e09e21e7c04f00061b343e194f7146228cc6158de11266431473091bb1be60c648348c1080c720f40038b61105e20b403186252a2a4fb4a06865b257a33cc5a84063907a001c5b08063079e56d45a9801516aa1a147fa853116ba53dc517896d0bfe054c41d882d2a2a300c9878b570efe4d7403885590bb62d4433484b30a750f3e298883b105e20b43db8c032b75018e41e800716c214c45ae8ff5002a20ec277806300ce14141e6d26300e1018e5a98b552b6a1a14aff94f6800f20f45a98ff5002a20bc416867511ba2d744888b5729ba24645ac86cd000e018c5aa95b50c560f3c2778f570bfa26ac4b6896b126628bc5138d131b5221841e687c10082141c79c8f5c879f013c41e891116ae018c5aa862b2b6a001c7fa891916b21b3446e8b5d002a53745a98a51105a0f3c02084d105260a6400b81b30f7a3d6403887c10a2236a433b8a31145e24cc65b896d1d9a17fc3cb80b7031a50fa3dec83d0cea23745ae8919079e0104268829b052624445ab806316aa18ac41887bd10c20fe42088b3701ea291a3dec83d12222d5c0318b550c5656d400a8675106220bc50e8c9d12ce48bc0d7906689a320c441687850f0e3bcc1e296b523210f3e41e891116ae018c5aa862b002a53749a64063800e20f433a801512222d5c42c8b53105e20b403183cf0f8236a45178cb709a2202c3c2862527aa218414992c089a319d441e83cf11ba2d748c888310ef61344a6087bd20ca01023dec83d079e2d4c3e0891116ae00546d48a2f107620c403d8b371042178c58244d1907a0f3c3bd8b530f8224445ab80151b5228bc65b885910621894308886107f20fd496043cf80c619d44888831105a1e043bf85050a1a0f3c0389083056a0adc149804109a20d8406a44d18082022406a43cf907a19d446e8b5d105a018c3bf850d0f02001c4888659079e010447e80f501a90f3e418882d25fe0a6cafa94db0f79018e003883d0cea23745ae80151222537441787891de619644058063008205cc2684063907a005448894dd269d001e41e867511ba2d74417882d0fb2001ca3e96232c76142c32c89a90c41001e0278003107a23745ae89190fb214f47fa8b590d9a00544888b5729ba2d4c4168b552b6a18ac0038f590efe061c3c4885d268a287464e89671a2638342ff83cf016e06fc7df40078006013c41e891116ae2d5431595b511ba2d7448c87d90a7a2d6400a94dd16a62944418882d09de142427f85fd141225b44b58795145e289c6898861086a43d41fc80410a0e001c0314919a7a619d2488c83d11ba1db45ae48dd8cea216441e8ff5002a1f9c9e984488ceb005442c883d1fea19d403084488ceb20f45a98b510ed6176c33a8b568acb159434e48ad8c9a019a425c04f0006297459e8b25172e5b7c5a94729809e000c5a18b5914ee29a459591e117751bc65a28b2d27362f0a10bc62517ca08f410b821104261bc43948e148de3008437893e28e531e242ad432580060c922adc2170426156c27846f1a7be1f5c296458ba21214ac27845778716162c1c34485a3562dca19cca1b17890a5e3a78bbe8503093c12b8b2c8253210c83a8bd8807f01e42ee803e80f32c943ab8b9280eb01d45928ab7172501d62ee8845007f2c8c3ab8b82807b013c00186310b0e)) (q (ReplayFast.packedGroup 6 0x43446b926704c24c7c1a2840f01c1095649980d300c63e8400380151086165412a812f0e1509564998de51272034c0318fa1000e20ec12a85cb1b2a043447e93d31769172e6698de50daa1b4c3de810d06e30dc42ec459590764f4cb23425587262a0c2d1896d06d20dac105810f021a235c9338adb04da03841a1834507f609545cf86290a2a17f40b28487112e23ba12acc3d04c1044eb038a37116228d44e08a311bca24e45178ad9022616344fd85cb1b29044e52e8b8d17162e445c9902f0b2a110c7278d9507261f0c12a92670f7a225c4728adb04da15b431489bb1ed6079c0894adb881e3f3256ccb3d0b1a2cfa56aced917012b363b48d62945728ac5c843ad886a4ea20c2c03d1769034e03180d31d72001c00a83ad030a29642218ad5170e120c5668b3a95ab00540698185000e0eb429893cd17062cec61c8b22830b0eb40318007002a210c0c28ad505062b6459f8c39164d2b669e68ad5802a018c41e89fb14c20eb40698eb9000e2e942418acd167d120e1c982ab1bca1c720c2c007002a110c069818509062b363b68156890706141d68063000e20f441d8acd09062e5c121876d146242ca241cacd030a0eb40698015107618c456a87c30eda120a56ac015010a1044568c76d1f892b3606989598eda01821abc7bd04d90616298888706ae25640c2435786ae2e4a0c2d3cd110e00541d6806301a63ae441e883b0f8621ec51880fd03090eb603180d3000e005441e883b1702447c5668b130eda008c1d6888700c22ed453f954d16890eb600a883b1722018c5cf8b81159a2c4c0118ff3145e32dc5e183ad00c22ed2566c83b0bbe2e42564cbb70a622eea562c6ab04d929fe75c8a6d2cfa2e0453d8b2c935f2ed45958c3916851bc63788bb481a71db406946bf94ba2e5c3618b3c84872f0c5dd8ba516961b342c68c0481a7018c0038015107a20ec421882f27a626bcae983472c0e110c5178cb701a63f1456483130e160e4c312812f0b86034453f8ac481a72b344d7883b002a20f403193d3068e581c5188de5000e110cae9882f105a4f9412185c32592028c0848d9d073a0dbc020824901a612a40448239292d090e5668243135e20ec00a883d00c64f4c1a39607145e32dc31293ab0b7a561c031883d105a58c49f387fd0d7d2b3612189af1076005441e806327a60d1cb038a2f196e28c46f295d3000e20c4417882d2006171431293ab159203cc0518d9d0082107414992ab2a652b262218fc506263624562cbc317762e943668e34848726bc41d8015107a018c9e98347000e1e241218625002a4d94ac34243a7a626bc95687891076005403183472ba6001c41e882f0b7e127456292c904852b1600a96071462379461584431f8a2a0c7a79059178631845dd49af905e317c443866110da26bc43849d99462209c4ec4ac1a23e2cb45cf924b1fe51fde5968df916550d1eae9868507c62e82001c0030fed013e027834693c7013c4f148a9809e22a213ac04f04e91bbe02786ee9547000c0278aa2957f013ca3841038006013c0814abd8006013c9294ab9809e54c255ac003009e4e12558c04f27d52abe02780032209127e0278003093d153e02780030a9d2ab60278003289d0196001804f00c9045e0278003022d2aa6001804f18312a9602780031e012a86001804f2dbd2a7e0278c12854f013c15343ff809e0ffa459c04f11652a760278f029537000c0278f9a8027013c00180129533000c02791e68387000c02781c28a5f013c001852e952b013c0018ada829f013c001814e9523000c6cd4a8d8006013cb5f4a898006013c8eb46c38006013c3614a7f8006013c6e342f98006013c17c4037809e000c01b4a7b809e000c60d4a778006013c7694a6b809e556a525c003284128e60018fd6938b013c4e24a1b809e2fea504c04f1a1927f60018d9e93bf000c02796a893bb013c81c49bf809e51324dcc04f237d26a6027907e933b013c001915292d7013c00190288e3b000c027871c92d3000c02790aa9283000c02796aa927b000c0278dd49233000c0278c508baf013c00185d69223013c0018d8482b7000c027815a8557013c00182aa91fb000c8ef48e3809e323227ac04f000613d246ec003009e4d2a20dc04f08352336001804f2521164e00185929193000c91540258006013c01248c58006292a461c04f0006425a460c003009e45c245fc04f1d0522f602790c6915b013c8cf48a780062b8a452c04f0006417a451c04f00063f9a323c04f0c8d227e0019110913b000c02788e29133000c451400f8006003a44bc003113d225600188989043000c44e47bd8006225a3dbc003009e2fda363c003009e2332355c04f0006232233ac003009e229a32dc003009e230a040c003009e0202304c04f1149156602788c480bb013c02e44d1809e230215cc04f117d09b602788bc84c3000c44a406384c2018c3b6883b115a20bcab38067267646041bb8831105a09b49f28e8904863c5cadd80890a0a01c411c86c6848720f441d8831105a14dc03882c505864dd41c8824284db0984031876d107622b4417956700ce4cec8c08377002a20c44168fc502ba010430c8017053251bc136853700e20b1415c961f26a20bcc55f426d907622b4417956700ce186400b82990eda46041bb8831105a3c5cadd937f25561e04282932f085e) (ReplayFast.packedGroup 6 0x1cd21b1c0f306c6506407d47779c3a192407d47358fc21e1a38ec8672a46300a38dc873058e3a4a383c7892b8d1af6370929a87fb448c9c08a45161a2c04124824f23ee0c1439d83fd0f8228e425d466d85360bba145d2cb051518a62e485c51d2658b407d46198dc64c7230ac6150ea62a9a30acb2f0e922efa2b8c0070b01006e11e801a89bb264c6f39208898703ec6a5437b81da0dec44141ad8b9251242cb8ba52bca1f0441b86d9172e34845e48b4b0dd6428c0d681ab033e3dcc1fa8a3728d64e345ba4373a7560dca258c83f0e75129e53b846e893703d485143ad90662b3c07d43718d56466213cc661223907768ab8b4c83b707540d083df1bad05f682d8b1081974acc8d240638336191a018c0310b2e032c28686e722724f5414991f5058a480a022d3e31c2900c60bc817d1b02580c19b91b305260bec160903f08b2018c018882d0f0201141118735108101160bc817d2c060a4c6c0833723660bec81f8031105a1e043e080630cae0fe430c81d9086a18942cb888301ce56cc0428fea806305e40be8d810cae186419b96032366018c447829305f60af481f81d90b2e188c02290c91072220c370877701ce00c440d827880c705e40be8d810cae580c19b91b305260bec20e83f90c3211640ec84350c4a165c03180152192220c06880e72b66218450e8c9d10fa537435f8f0b1aae2d020bec3370b2e07740ed8ffd075a44e2022c1790b2e05f41b88045066e46cc9ea96032272076c1d6c17907e246cc2828e470d7a01c2022c045182e529478b417d8b2e018c0be93d522721434340439d8b2e18520bec0630b2e18542cb8063235a05e41ce91b3106a0ca40be8715058a54121cec17903ba3604971875b0eca510cb1e43718b2e0dc42e2817903ba580c0ec85970e0e12c40228337220e220a1b8c17903ba3604b0185bd0f8a4b8a121c38b071209241d64113a5ce05ec31040df932a4acc149817b10a1034e2cb913c806f3c24641826c800f034c08980372032044c01b883b01a62ec42b88063002a001c6ab8a3106e24f4c12140378ae2034c0318007002a20ec06f8a6517362eac2c68443006e0dc42418b40806f018c0698fa10226005400380df19d628bc4b68cb7146237942b88b9b0b1a20ec5d58a65006e20f4418882f105a58fc33693650e3a57c443085ff0bfa1e245a083f902a613bc1e0915b07e246941fa960b06b6118415a821301ca58cc03884a709ba126a06fc571000e005441d84431aae28c45178de1196e037c1b8839d0c5636245268b4527a62d0c58e8ee515710e761b88063000e00544178a61167e362478f86c286e300dc08980d300c620c4417889681bf001c00a85711aae28bc65b80d30226018c7d0963f269a4d944308d89082610543fa80d30226018c5178cb72c7e21841fc80411d7225b45188e77006e04947d0883d106217fc2fe81530a2e0fc48d2846103660dc40b288ed11de236c30480df005a341a1b8c0d300c6044cb1f8eb9145e15c4003883b063e04344c285db06e22e0201bc0d325da034c08995b30ae2001c00a84c3073a178c53280371681130e06981132b6615c40318fa1000e005441d882d161a2c4c5878a450b1a110c6ab862b145e32dc4b693d30bfe17f4a0a8b1109de1b347848c8b1c6a4d3443087890f2a0c7c20a877f04da464447481b302c90e762b8800700c6034c314858d02123e8400a883b105e20b49e9871b0986189431585c30b7e2eac07a84a909661b342218ceb073a02240388fe1146208e40208de514de525a38dc5e3175118a62f18b9a898704242c685e314ca2eac5d4844319d64d9436687950f2e28c45178e3519a632dc4b6831d063e176443085fd0986130420a8a808ae3034c08980631f42001c00a883b14ba2e345c58b9123d22e5c2218ceb145e28d451b8cb7138222c438d8b0b0c520e740f68f6b25da1f9c239846f0ad20bdc154841527a61dac5c7885d009e1e543c4892b057220744c587c10ae2025c8e2471b82262e5c03180d323d23e8400a800719d628bc65b8d89167a20c4417871b112f47040798f1c8e37044c5cb806301a647a47d08015000e33ac5178cb71b122cf41e0896d146239dc5c5883d107620c44168eb916f2332442e88610bfe17f4020878907f2054c27783f107ea582c1ad87fd01a216d424e935d1be2255a314c11301a620ecae9966300c10dc62c6806301a63e8400a8371133228bc38d85d886e3163403180d31f42001c00a8831196e25b443085ff07f2054c91783f1146210d46f28cd306e1172e73a8942830320843634113800e044c18d8041011a0c4c41d8531107a011a089c53100c6034c7d08007002a20f441d96071462044c75c8933030216569768255802a3e84b038a311d7224cc011801500c2011c4d786cd14fd060641d808d030209546f48a2a84ab034c41d8e53011a060406986cd1bd227520c0c04100c620f40698fa1002a20ec82a8006822720f4298806301a63e8400a883b2c0e28c46f28113011a09540c091bd17210956418882f04a9060629880d3107a060212ad5fb078257f2089c83d0a62018c0698fa1002a20ecb038a31000e044c499825527a628aa12ac015000e110c41e806301a63e8400a883b2c0e28c400381131266168c51b88b11bca24e4517906104aa29945d58b412d0a172c54183931872))) (q (q (ReplayFast.packedGroup 6 0x40435d8f21156e2834681801100f229743e385c51e7216fc068842d171e428c12088cb1d2658b4073817f0dba1c541128a3b058236341a28b6706220fd23e3cb93164a0ed44218bd51e4e040435d8f21156e28346818d0100f2297424e84b709522e3c216871f04622a4c83196bd172e1bec5b387891a763a4c365966c8d774b2487d8363007603cc8d890e3152e17140d78239096601c2120c4b706fa1b6c41e87150ab60902008cb9310862f540808f27002212dca248bdf1722171479c862501e63c849e88a0d196e340c35d8d89172d1aee07980d1164a0ed47498cc12c5a039c36e8715044a36341a28b6706221164577401190863c9c08c8b9300f22c945ea810114ba2e3c21686bb1e424b2487d803b1092350c8d885c51b46516481f886b00211aee4a48a0d1a06040438f8a93172e2d9c19784590b863e24749442d9292284c6638a0d1a0634041da88431e4e04945ea80d101e63c841188c07068a0d24413840f0dde1e34902429594ce2dea002c6e900090a0e003884e842b1aec3e38b0d05060a54020821517360054593809d173a3c441d9890508591f1e3f38283052a08545cd8015013a2e744828ba51bf23f3c52d8b9e885b2e9420089ae85070fe414a8041042a2e6c593809d173a210c2168b550f8e0a0c8fb895f12724f345498b3e8f8f2c9c2168b5507360a5400a8f1107f202745ce8ba5135e1aee4de8ba0885b0fe414a809d10de10b43e386bb115e0b0451f486f852a00547888041042a2e6c593809d173a210c141888718960c1458683b308da257c49c8a932a9a2cfa3e3c2952aae0fe410a8b9b013a10b4a618327077a1aec4ab929305822a5c51f802118f2143ca6a8577013a1efc3c146bb877a00545d282951e2208545cd8b27013a2e74a718577174226bc1d98b0d01e61f1a14ac6bb174a2c9c04e8b9d042a2e6c14a8b3f2db61db45d0429590de0f0458688f1052a2dea4d7c78b060a488a478c86f013a2e7435d8ba5164e26f45d088f121e61e2c182959314fe26ba4dec2150eda2e6a478c86f077a0e4400a8329000e2e8447886e114fe1d8c177486f813a08545cd8329173a1aec5d28015164e001c437885310aa222c3a18ba10f1637e41828b9f0dc229fc4d7835d10a20bec90049af87f2107cb2d8eb690df027410a8b9b06521aec5d28b27173a001c38d83f9083e21bc54b86e90536308c3e0885310aa222c3a1959d174121be04e821517361c6c20f86bb174a00545ce800706b21f1c95c90f70aa61b845cf8df91742222c42947c7842a2e6c0038ce50eb3222c0ab471b86520d741ad895710a20beca67819f003a05fc07246bb842a54545cd4215802a210c10a8283174a1aec59f871b013a2e745938a6116aa27ec08b471b90860854141869f000e201c1df96b08d77210c10a82830d3e001c40383c12d61085634f8015013a2e743f38215174a37e427d8b9e8b831f243db4215813a3e9c5bd8b9d042a2d5435d85c10e361f1c5cf86cd0eb11f1e197808d000e1b849c8907d0f5e098c14d81348eb32c9c04e8b9d011a2cfc11890f30fce00545cf87c3228621e43c48a310f8e30ac761471b8d3e3e8235dcb2707660e9c5868b3f135e3f622e0c0151e22010410a8b55164e0c1404e90f3173a29842e08b9f0f86183472b8a33146e3984458880f0ff21e3c51c45c1802a3c440208b27060a02745ce89151ede2cfa10ac01506ca2c9c1cd88f1013a110c37083050fce3e9c5bd85c11d261ebc35d8cc508da2c341fc8a5b1f9e3b3c1499283288a0c3c10a871a8b8300541b28b27073623c422185c10d77256c64e8d571715170659380150dc20c143f38fa716f6001c662846d161a0fe49f680f10b8620dc07d8a5b0ec619b47e745559b92468c831409d802a001c5308555174a2c9c04e85c117421d9435d886f0eb22cfc4de96a116a926f69258aa910f609243e0937c90df2e7c43785c117421d9404e8b270aaa2e940038a6f26122ba459f486f90de17045d0888b1f511aeeb5089fa8b83001c35d89bd0b811aee2aa809d174a001c53087c10f861b6c5cf875b2b5a1cecb508b3f04922d544fd8aa88b8302742e08ae711e1170604e8b270aaa2e943ad95ad2d422cfc5aa89fb0b810276437804d013a1aec57ac88b00c22bc63b48a8291e32e7c3e18b270e9a2d544fd825311e227664ec887a8d7721bc04e888b00c21a9c04e8aff0f121aec57b83c28d77027457f875b164e21bc58683b3009a15545d283bd167e10445fe8a23127212dcb3386bb09d9027604e8b0c95df28ec9aa4aed8db60d440aa4ae994c22d544fd8253155115564378555011a3c444438b9b1716344c51b88b110860a0c5938cc51bd22c322aac555173e1d6c0a3455590de221c59f853110860a0c5938c3916aa0184573855495cb0324340486f800e4262215c00710da21bc0d78e8f0856348c15b8e8110452b8eaf683368d33395434c4ae18d8e242c12c4add8a9e09b256dcde5224515de4458d0a86630cc42bb4acfa946332a553c08928664e22541c4b71be929fe0038329053641f2537c3c106c5291600383c110aa12cc27190a893ab510c22f49bb800e33944d7c03b2bf52666abd85c8932b03ec2e348e58f864e2a24bc49701f5225e12984dc907b01bc640483ba1461c52418c32b2a911fd61938c348f8b0c9c96d47358dc2) (ReplayFast.packedGroup 6 0x21145068d03068a08942a08bdf106620ea2a0c6250b72385446c8eda853b17242e286251066165c07d8e150f12156c38a4129802217841478bad1f22511c421813d1e420ebc5ea8231053a15040948fdb0f162fd421686ff0c4a166606894028253150400885e11f2204f437588431e420ebc1188129141a340c1a0859907f62daa2ccc0110bc2210c09e8f211f220ebc3758129141a15045ea842d01a2415c5cd906d0d96282c64e80110bc2210c5ea905717363fac7d08f7321aa1f0407d8ecf1405150600885e1051e2eb47c8813d0dd6210c5ea8f21075e0a74118944714ca2f5c41388290df21bec3c4878b0f1a12747ed8671087211ec5cd8129141a25b47d08c4f29050a76a9f8bac851f210c09e8f211f2200442f08a651e4e2f5c5ea828f08ee12a42cc829d0c222ea42e280d10a8119c6413831706321bec00795068a8308c43aa83af025210b45068827062e0c6468092050df61ef4290896f09490a764218bd5051e16642548f391de50a3e7c88843027a3c8400885e11e4e2f54338829d0a823f6c1478ef3207e1e2431283af01e219640d18b9b0b1a1c4c5b5840710c6288c49c893306822aac3658225175212dc8fc4713866e1c4c3e38ba88e2712dc3b385c510661c4c51d83f4851f210c5ea8671053a15047ed903f0f12189409e8f211f220ebc00885e106220c4c8b78b57051e385425b87670f6a1d3c9e081a31e722eac07d826308ba47fc1f845418cd633fa14ec6710c4a210c09e8f211f220ebc00885e11e4e2f5414e8311104e45bc3088ba90eaa08c4147866b030603ec2a08129093a3902147cf91108604f479080110bc22ea43aa83af1fb6104465d41838cd23a4c32b940d03060a3a308c4b71242396a14ec6711f22210c09e8f21002217847938bd50c223a4c32b86bb173603ec2c68541093a12dc5d48755046221bc365829c90df2e6cb368b6b25022eca308c6711f22210c09e8f21002217847938bd51fb6184407d87c7175212dc46c8f508f8f0ebc3e3886e91e31bec24e854090df08c41d78d5a8c230ebc3748e5b175208c43e3834115560fe45b593c91d8a44240d1861111a51f1e6818a0d20e91aee3348e930cae0a44278467190863c9c5ea867101ce210c7938bd501e203447c8813d1e4200442f086bb16ae0c4c3e3842d27622ea2216c3af08591f1e1d786cb10661b7c3728ba927c608c443746bb908604f47908f91075e00442f08f2717aa014435d8bab0e9e21145068d010f8e20cc36f85bf1c0a2ea23e3c84317aa0144421813d1e423e441d780110bc23c9c35d8bab0e9e21145058c9d1426276c5ea80f11fd603545b58ef31ef2435472d87c10b9a346c5d446bb907e098cabd93df23fe4f82338c843027a3c847c883af002217845ea85c9092e127425b84b317521d541188671104e1b345d587d70ec204a45068a0b1a02340c64e8c090dfe45343c483f9125e1aec41f891709aa55ca35dc8431f2200442f08bab0ec21f5c3f3813d1e420ebc5ab8feb01aa3a7c9098b6b12220cdc941829b086a099c3bf961f271e489a338cf91108604f479080110bc22f542e484b7175208c43aa849d075e1bec62089e4892f20cc2e143999f42593a10bc0fb0b8504f600885e11652210c5ea8f2701e600ec09e90fb25b6438c35d8363152e165c10b85c9207e156a10bc0110bc2210c5ea8f27027a1aec2cb90fb06c62ea43aa8599106603cc8718957044a00ec96d83f9093a12cc6388fdb0732439209ec84317aa3c9c079803b0022178409e92c921a2172441980fb0b32127425b84b317521d545f28129141a340410b822512ae1bfc1ccc7891045085e5058c09141a253c5ab836122ba0fe480b943516d6092418d8974827b210c7938bd501e600ec00885e1027a2fa42e28833092e03ec7ed8217175208f4b5b8360842f18945f2875517ea32ec5d683f9042e0d8209ec625002217844218f2717ca2f54079803b093a12dc25984a917521d5409e8fdb18e2415c7498361272e0ad411283991ad61bea09ecba90eaa04a45fa8cbb1c2a28345d683f90f1234041b0822512ae1bec88086cb2cba2eaa008c8431e4e2f540808011027a3c84964803b01e61714312849d096e12cc2548b8f0ce22e5c5928e370f8e28341128cb722ba57ca3e3cb8f16a60e7c3aa8129141a340465b86fb0dfe3324365878916ce4acc955915d12ae54ca338cb8f020203cc2e2849d259231c482b8e9306c24e5c11282b5164a38dc3aa8a0d1a021bec1ccc6cb104504f65a9810106260e6409e8b8f164a19c43aa823101a2293c4788b9720ae1f1cb5e886f1d2619ac3658c032cda0fec5b348f196a60c4c1cc813d164a2e3c3aa82310822293a437d43710892126267857509d51f1e5a98313073204f45c781010b8a0344338cb25085b1d541188ca4827b040425b85c51e72034446c93930ece2c945c98ab7141a340c8518c488023210c5ea81011e4e1aec7908011085a12dca2487670b8a4f049c98a83106a1b7c0a2813d257510b65928b8f085a38dc5068d0315262d9c1978a0b193a28344b68d031a022e3c1188755075e04045c68b990f4259bc61a8b9114564404818849d105216fc62c862510d648bc5c5442d971e08c43aa83af172e21145068d01196e340c120c4110692453406886fb093a19c2008cb93164a0ed44218bd51e4e)) (q (ReplayFast.packedGroup 6 0x34dc13d8bad0f162d042578a2317fd12be5a08c2b1c0e2ca21bbc27b04ff216427d427b9766168c13d806726661dac53280072d465a848a88b5707822ca45508b4084f72e3413d821528fe296c5a080152122110c7328b5684f7168c06980a1002a37bc0208b410f723f7a09dc0b5110e001c605813b19ca312c29884af002904ee05a813b1d92001c443885318160ddc00a95152076150a09dc887000e214caa683c2816b02d400385bb04f502d609d80b50142055ca78427b8276406205acbd11d4a2e5c09d8b87016a2eec53c827b146228bc615827f17862ccc0ab8d7f169644042d88a9a84ff2f447528b9704f628c409d8b870bbe2c646958a5b16961d8c5e8813b1b562f245c380b5177629e40038b3329e235fc53d83a70dc22d84aac83bf065e0924709427b842a2f4409d80b5000e33ac7b38f7310fa2d845ba87c12c0210d419790d50ec61b840ab827f26ae133413d8d7101c605d60ba83f084ff001c13f45cb8d6238343db420d841a07ba127c7cb049e1c1209dc103000e04ec5d885bb911633da09dc13b2b610f8e779829302f61e0c199850b002d099e682826685a723f437d42678d565872125c7892721083632d88fa8207040c12589150419092e5998bc9060a099c08187630dc21a0c09d8b1916660ecc5cb8bd1000e21541e1824b06520b4c53f8ea505de33641fc895b08d9092e3418b6117a204ec58c8007008236746f28a311fe62b0c9ee820f0cf2165c8c092eb106202220e4d1fd1ff1040e59980b517762f445e1824b0c1a2f2418282150e8a1b34b00813b163229e42dd90f1172e0f8ca7b84bb11ca28646f98a370a3a040c2f1856f13121aac3de815f03ca07222ddcbd1178618345e483050e8a58044ed8de1146627dc79b905d0d623aa43fc86ab0f1a46622cdc56f00ba263a125c24b04cf04ecad9424b816a4cec254849d0c9a46042cb800719be53c46fd9494827702d4003813b077e3f6412582670b3616ec448960119a21e2477745bba2aa04ea2cdc0b51776099c6bf8b4b049604ec00393090b4608545e18b33172e02d45dd8bd114f21dac5e494f7133a28c2133c13b077e02d4003832701e63fbc54b8239100e29148f7424b9cca04ea106c0b517a2001c106832f27221b849568c3b20fa388414d8dc08277092c09d80b517a21dacac3424b8ec604ee5cb8b61000e21541e08b4b062602d442783910d062ccc5dd8bd104962f244458bb10b362e942cb813b1786172c61e413b800e21541e08bd116c2213c1c8824b1792222c06a8b7516662d2c1898bb10b362e94af4859702763224779928304cd166e44b84dd214e2f0a125cb6116960c4c05a8bbb1afe1a0c5e88b3314f2001c3f383051ef62244770923b081e0b4c10a8ea527ba163492e8e350e1628c45178a3304961b3c0868de51aa239843de87c111663aa2169c6e1000e4cec32685970062559c2a9848b098d06b664e8f72816b001c0d68581016a40620d6c061016b02d43b482d3096e598c9988d7316662bdc9d58a3b035902d605a8769000e166c542907315ea213a2cdc0b515ce56ca05acbc317a2001c5b0859b2d4e2a145998ee116960e44129876d06262ec426e8ba5016a57a42dcc7b50c21166e5b08b97163204245e895b329762bdc74d8b4b1d4a1c2a2adc52d05d30ba4a7d454197ca01d2271c6dd091a1c3a195c32b25e90ebe09d80070db21d6c80a40d381a63e821bec3b303dd0a7627185c8833f06840e940df81ae03741ab40d381be010414e94dd0636005406988591122067c06a880900ce52447438943196e253c2cb843d0cf2424a14ec01501be0104069885911220a7456988a10e590a7606a828380ce165cac140df81a6216444880070142165c018867915ae4644864806f0f4a0a4c5f98c430b361e0c06f817b0c4a142c39691b31b12005c21a8a2306663794a6e8d951e1603fca63419f9652067c592427991324e7200cc01918ed034e0698282833f19fc00a40d381a61dac7d08679033e1d8c1a7419f802a19fc7d0885901421d8cae988592cc5034e069876b000e216433c87631f4250ac05085971a960d442cd40d38cf201042008fa1002a0d3c21e875f0eb6523c5948ba901aa26bc1cd8d0b29b902e62cb865727da05cc8e180b901a5047e08f80110cc221ca08fc1290022198413c8889023e4cec2df8101033e03ea147c685141d067e2f28c0301e2067c0be9023161a2c6c9e48bed0d0a3f1c583411f802209e444487890252198424e85bb0952300c9f280f129b6067c0d2817d20461ba49e48bed141a282c6808c9d181231849dd944b1f5e0e3408f89551ec25a3433c87c10d8232ac0ef85731c1e14b213cc847002104a60088129035645f466088330b2e040407d8d2f0b763844977870f0e8621141cc8a0b167e2d3464e9079027b42e47b9412984f200464218bd51e4e00442f0813d1e423e441d7828f288e2eb40948ba9096e0a743148845141632741be43998c52034441985b90e2a21cc11283f926de21121bec8cb173603c466086a7175653dc5d9429d90862f5400885e102522ea425b828f1f22511c09e8f21075e3c9c7ed85f9108a2dac5068a0b196e340c64e829d0a820c4c5ab855b0b7251241be83988ab703c406884b717be20cc417859717fa1e2438a822514760d241fc8dc08a8312dc14e80f101a2) (q (ReplayFast.packedGroup 6 0x55a203bcbbf060a2ed430a8231074e18944af896112b634ac49c88ab1cc23274aac828517da1fe46e482db17821e243c585230f1e1bbc5e18bab10e60fe45e283490f9206647718076820b2ed430a8bbf0462189440981050502257c4b089391cc24c7c990881f1b910a065df8813176a1854377810517560c141d386251b260a0449d8e610ff237243c58bc310964b72140cbbf10262ed430a86ef020a2eac18983050462189480e931f26420fe40cd8bc310e61e243fd8555178a27cc28f844305023274692903690270c4c1b283a7067618945df830514da2f043ab94b1141a284c50b8d011a063984458901d10762ed4118871f085a4c7c5e183f9102636646e448138332146c409805d04da26cc32593c50b660b4a41dc33b177e2f043ab83652962285c45886251076514c425c443178920ee1fc8411223a2f0a082ca6d060a0e9c3778bab10262584730895f127218941188105263e4c84754881f87f236645e146ef813a04ea082c7eb0a8a08c428d8313074e0c145368c2b1a5624e46f291770df2418c142908b068a40740cd86cf0ad648f4819889f0dde041446148138d5e11d40cd8a9085030e9c1188281087e556467e91cc8fe3330407886288f8f03c485147b98ece12dc2bf96ca8ecb00c40788ef3139233848c8807117e6039a3a2c57f11121b240f081f519fe207c43a82f718d91c6e6c48a1d12ce21f42238e0d0822172c36388eb0b2617fc13d871a8e27573c2e187130b891c6e2ab831902c91c4e29a86730346311a1f1c32f0062165c00390c9232237ec7a994df07c64f522b8c0070eca49e22b2c007150a303c8398af483ef0a6c76280e309e1027604e81f7176a0054a97876d177d07de3b68015013a1c4c42c81f7265a4cfc38d864d0ae107de00a815d00820274389833b000e21640fb88330b2e03ec0aa829b255a30ec6e041f78e2600540ae804110b202742c485650e26027400a815d0082001c1978f53219251540fb801510b216240bd83470e8907de197833b10b232ac19983470f72170c07394db265e116400b81f727051596a2a800721920cbc7a9801508220cec42c86790e8a0ccc3dc85c30b7e37eca6d932f096610d422c807129b2005c2b282930f1221fa3dcc625275636248d9968b14391d160a9817b017e085424b858d0c4a3bc46c44571802a110c42c8589108608541a3858d0e1604bc241409d8e2615c400a833b10b202740ae8041073a2bb2396c7b92db102763898571002a0574020839d013a2d6c5608b90873b001c1ce933a813b0054389857108220cec42c809d0e5a189466a868510951cb600a815d00824cfc19d800710b24b3c19b871b16ba2c7c3e1874d24521e2436d907d053613c43c080e328891c6e208831308861c6c0158a712d12292238dc4430d86274c24147138e361c4a394c44315511c6e00180070e3616045c1471b8fce0182389c00310b21db4b5247058d62417435546e38dca1b8c072948086070c0cb6b46b381b63fca353cb8f16a62c94200839b135d19fe3c09361103d18ee003888b2499000e2d18003000e18ec2c080608c77000c00385bb10b2168c0ab863b00820054003958b0cfe3f145a18b470ec610f442a8391135e2c7233fc63b0ce301040ae80148c77000c00a88590b461db40ab80a1042a18c434f867f1f8a18ec01186708cff000c00a88590b461db40ab80a1042a18c435986710cfe0cbc35346719e3619c45a346a7802a168c05082150c62161c42c809f143a32744b386a70d0a3fcc7b985fd0bfe10d43e086e109de054c3bf83f1255a30ea353c6a716791ace001801510b2168c3b68157014208540118e650cfd1a9e5c796db164919fe3188587013e288c73b8611143a327442c884b0e521a1401e8ceb163d19c66c48411144624e433885df10262e3c1188b248ce341645809665162118ee6c48a1d193a289473087f7060a54bc8ec8bb529da111c222874d101e417435587f90f224662308c02d005216d22a1c4ef221112be762829b072b234c1fa437783c2052a10dc5db145505267ec92ec8007052442c80071f4a000c10d814906ee17a48aa8b0286ef000c31d8015072a085433e934d06ed0e5610d85a300ce02846f784e886ef19f42c3863b1b1210445118a1d0cee39dc64e89671c1a1ac42fe85ff0a921edc475898104f616d423d8e50843709fc001885906ee086a13dc0ad031605920b6c16711d61eda0a4c003002a18ec2d1827b00ce085433e934d0292000c13d816d0fce00542d18067042a19f42c3863b00820e545118a1d144e32744b389c110f221f47068fe50bfa17fc88f8549037e1b343db893311d602dc0b280590312099e13386b2872b0524001827b002a168c033821510b218ec93683f92d46176c42583c10e350526001827b0b464bb40b6876b0b46019c00396a7029106166c48b3682db00542d18067042a19f442c806102ae4cb47e2831302da008c3fb8395112e29b40c2416d90b205b213dc003002a21642d1863b095e055c13d44af802a21642d1863b1bde09ee2ed884a8007000c13d83778b460182001c27b10b2000c3b1942a80072ea42d1837700ce2eac10a93330b0e12bc5ab827b175a1d14366878b14ca217469993451446289425084a3063a0c7c0018c2b1bc239843de898d140223fc2b787f10ff60c0c50844af800e) (ReplayFast.packedGroup 6 0xbd49d987870f0213347ad806b24fa30a497381710c390e7600c80070a621d7c5b088091ce102e632b80b910d23c5a00cc019073a2cda00cc01906e629bc52d876b13764cb21cec39d003221340038a85163e00645ac842b16c25b6c873401986e6001c00c885488570e744268b1f16b208c42988b5d060a2d8c4438b57267e0dcc71f8b5b0f86450c3c483cf26c659ec10a43cf8d9a1f0c3a98a31146630ac6958de11cc21bec1428a070ff212740248ebc873b0dcc0038ce5109e2c7c59b876b21322d745ac96db16c259bc1b98a2d1c122d6c003909916b21b346728b37163e08c4427839d0e862d3c91a8a931d021e2449d886d0856310435d883311e10e760038ce5166e2c7c427813b0dde1d7c4a8875b2db62d6206fc4a30942340454d91bb01bd0dce5a8800302765a5c5ab4019963e0f0459b8007109e00645b08373073a22441e786250ab60f042cb80d50ae201021cecb6311162d74b6d8b590e5a0e74020437380322d8458f83c1166e16cc5ae96db16b20dcc3ff863c86e72c7c1e08b3700322d842d98b5d2db62d645aa841107222d5c3158861144624e4b33883d06e50066003884f00321ab42cc40198cae00622ccc007109e14c45b18b5d1a225a4c2cf85990f821f0c5ad86e10e760ba43c04599800e3444427853107822cdc58f8b6316b25a4c2cf8b5516ba1d4c11883910bb60fe44358d49146224e494485990691176e43986bb01f6001c5b18d112d262d541e08b1f0a622d645ae8753060a2d4c2ed84bb0dc203542b488390082509c19b459f90d20f04003871d106620dc07d85db0cda167a356c3c10af50f3e003884f0b2e170c00c889107821d942cf40198b2e170c1e08391000e5bcc38e83f91e2e039c8648e7d079e00646848a8e8bb714c45ae885902762d5c003885507822d8c59b8b1f22fe01042ed95cb0429176e5a98b5b16ba2c7c3a68b630f8629449b1938b14621e2431e8b590462176c4ce463d80c2348425b89208ad7362468f856a8b6714c45b08b1f16aa001c5288855109e0e441e0888b16c62cdc5ab96930c5606145118a1d127232744b3856b23aa08c45ac456b882234a463a834910520c5c2ff85fd0cee062c2a4871a8ab721640018b51000e2c7c0928b5916c6201c1c883c11566061420888a104625b6c5118a1d008234a45ae8c2b1272334c6f08c9d06221dac1a480d11ea615ac37887d70dc2322471092150ab515ae5b18b571dc60c644148231024a2944306874922023b2c504849d0a5e171423c91590bb22d4a21fc50d0dc2165c9758f75101507e64d58a2303f1095e12b843f06d106de50b88b11416302422081b708dd155610a8a6717450a063f68ab5037311b40dc847482cf0ed44fc8757156e0c145098a171cc2331c458802705b60b740b3846d26e2216c15c8db91b92262c93f4167876a0c1455b8a171162284c730875705ba059c6dc885b08ea06e416d8cc7004e453c15c88f913f20a040f742dd882a55e20b3c757076a2adc5098e61060a331c0138a171162283465b89f902ce01f40dc847510b6534216dc79123b9009e013802b0509059e16e8295076a2adc50b88b1142639845068cb70eae18c40b38281824a3afa0b3c9f914b22dec31a863702ce09cc6e4885b0f26297c15c964484e71fac2a2885f0d56104c1364167860a453c6dc82b910b623e40f78474820b0e7c22180770d4233aa03bca3711621ab2009c013020a2f02009c33b27c6004c6818a0d2bc1004e9f180770a461e2400987e7176a08c41d3862514da41d40b38a0d178634041408b81278a0b6c5d5888910ea0fe48a6827285b708c431e8ab10b662aba140c87307f245341a485990df5059e1d39075141a340c68082310c4a29b42088797068245341a4831706321bec0688199151212742e48b80820b004c1d38bb50c4a29b400386ef0a622eac5e1954f0c5618fc3208b81042a165c5e2939b014a24d46818939129a25745118bfd1cf21e243048f171bf644d44778b6f2ae202a4a72892902cd02965da80130a622f0c3778bab0c5608545e2939b2a9e2e0419d83e31af101de0098625176a08c41d3833b00ee45dc51181051a06283442f95e10149041611883a7229a48146fb80a5978214c45e1407787f210440528bc280272ed411883a714da2efc30a810500ee146c0098bc1108a28345098a171a02340c66388b1180e556416d819b00ba25dc140920520c6209c367856b09490a061d382310a3621145068d03142e22c46808c071426331caac82db0e3e1e246da8bc280272efc30a83a70c4a1bbc5d586a30d5e2f1400987890f161fac5e1887307f24ba465e895a80271abc28d830504620e9c53682810336103402e89770026257c4fb84731d520b74223889e802708c41d38c2b12723aac83185b300250a06974917712bd01de5df8305176a185411883a70c4a01dc140893b1cc2331c3fc8dc921161e243c585230f1e2f0c43992dd07f22f1497487c9088e065481b428180ee04145df8305176a185411883a70c4a0a043fd855513ee127461586f9104e15ac1a2940517010a0611883a70c4a1e243c585230f1e2f0c14089f71a56556443983f905b70b3416d4281860a08c41d386250ff23724291878f05010b6e53692e9069248340c8825d12161342140c78910e64b741fc82dd178a4ba41a487c9088e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4ca7f444985c62e72202cba70f8219e410a8ba310f228c4455844905ea21141718b9d0e8e1012224cba10f8208545d18ba70cf221e451888ab05ea10ba220c591130910e6126882280a70a64149867b002e13fc2848052885f2adc593442b842a2e8c3a78755173e040c5ce44058fae2e7a1e1c79505710e760ca864686e703ccafb431d81f6330c0c242f5842a2e8c1da8b2685e345e435589c485db1b347e18aac85c708545d18b8b164e0ed42ee884516f61d3c0818b9e85af08545d18a13052b2524593425b82ce080e6fc8ba682cf08545d187510f16543c5098e610406096c279839f17ea146c0b3425b842a2e8ca878a0b18122834680839f15be0c749048ba684070a543e48ba682cf298410a8ba30ea2238c5b4950f141a32dc3c58bfd167e0ca442f841307f20e7c5fa819b142639845058c0904063b9c6808365057224240b38c6b05ae096c1b4846508821fcc13987fa85af08545d187512a1e284c730878b1d5237242a28294840708545d187512a1e283465b8d01073e0d943c58311104e0c4c5fa885f0df22cfc0cd83f9044a080c9ff92c4852b08545d187512a1e282c6048c9d142639845068cb71a0229844718b69073e0d943c58295082210542098b3f06520b5ca0b89fb19d6217417182ed104e1be413885d704050bb61cf836908aa2a644e886c685c72b7c18e836885af0e7c5fa8751073e543c14a8413082a10441fc8a0b1812284c7308a0d1a020d943c582d7104e0c7437c827102cf29ac11293ff02cd0b5e3c58ee70faa2a544f589f108820ae4487836905b62b7c12d4203842a2e8c5f68a0d1a020ab43c5875114c2209c101831f17ea1bdc54482cb84e2018a14acdbd141907fe9f28dcb280d074e6f982610e461c840ff88bf112a495c92841b587de0fdc21281d2833f0cbc17682f106660fbc0cf838e82670f2c0998f11174d04ce0da8a17116204cc8038b26836b04cc10a8ba307562fb49e88b9d173e05b6081829482670fec18a83cb042a2e8c1d58ba71e2206d472b8f6719ce05b4237846d0376153c16888d70cb626d40998a0d05ea340c4a7869106862294a7281eb03da43e2099c21517462e9c1e58f11036a395c1fd83ab1ece339c0b6846d05a211bc0dd884505c604cc55e893f0e9e17745ce8b9f02062dea0b6c3fb062a257c4ae8939129e0d0c1e894e505ae0704056818b02d904ce10a8ba3174e0f2c78881b519ce3d9c72b83fb075606ec171813312ba11b42a782d111ee249c55e83070bca015c0f7413387f60c54681894f06860f44a72813305ae29da0dac3fb062a0eac5188a2f146e24e4455894f116236341a1884507a25394237926708da09dc0c882cb036a02b4677430d842a00445d142f5861a0bd219ac927060d0c3610a8ba307562da418a83fb141a340c1a18a171162282c64e894f174e3c44347846d08de53940c888c9015a43f217acb69141632747b38ba685c70854887427f8daa20820a2c7471739050e2ee8b7a827f0cd49fd4129944628746f28c9d10fa2552081c75d0db24e4c25b93310eba35cc36c8d21105e43b42cb8e4314764de43e081030c5217249d585390ce620dc3c48625275640fc0d1915901aa0fd45bb8e1b16e9040e3ae86d91a421f1c41b875d0db2348441784b7266235cc8768e4326f204fc09482e301a2117451d859701f60134977912f09da06ac1fa8569080a040c81d83c882070e443e08789028600540818215008251d478a827f167a3dcc18291491465050ea5995290bca5b4a09fc4b70f6a200407896ca825320bc25b875d1ae643b451d88370db2348409f87f1251a44bc5ee837307ee04a4a59413f8eba43b436c8d2105ea26dc1e18145028604fc65690a285eb12dc998882f0eba35cc8768e4326f20c34068845d01f620dc36c8d210f122f741b990a305ea03c47c98e7d29e24904a9e4373896e4cc43ae8d7321da390c22e86d91a4219741b984ed0f8e01321b9c1d5147635ec21783f507190b8e3ae86d9107e384c3ae86d904c603ec9c9428d8f0a1e04a21855f26490306370888d000e03ec2e180c120f909fe0ae8b1c83f303ec2df85c30966536c038418581f617da05cd66f0cae02e419b828c81371b3468c933915c100d631a81f880332d8c0c28b5b163e0b8c5ac809b16c214c45ae813b16ae00d45aa9363146237848208a37116228d44e0969306e600645828a51073a1894749829f04fe33148068f6b011a111c44f840f166d0e760c2809b16c214c45ae813b16ae00d45aa9363146e22c45198e6116b61f0c58f82e316b21d2400c8b051b7244fc8064035830a2d6c04d8b610a622d743e182e316b20dcc58f8019000e10e425983cd166e0f0c8a188550f1200d204dc18516b60b8c04d88590eda112204dc01901362c12171c373030a006472c4185830a39ac215427f96c62c7c00c839d1609061613f8b6116c60614a6e8b57163e006458282e3011a0e767d7948b1ec10b8e00c928c84ff06143f3827e830b2d5ca6e82e316ba14c45b0880900062d4406a804100622d54ada8b5d0a622d84315880916c60b8c0d9871911ba28740c242e3873a0b8c215c13b00062d445b1869f16ba006458f800714a21d8c71f8b5307862bdc3d88b59115a2f4c10a85972302479441c42e3873a09fc5b080070ec61b841c180930fc60b8c305865d098e) (ReplayFast.packedGroup 6 0x96e45f83190881090621e88c908d623ac15c82a11f7508ee1dd832718e2463c9fb4077887a01dc3508f66845f1b7c36c882d2b9a0eec95d42158eae0a12107c6dd2aa9080eb3788670c2e34f20fcc3191041075e295877e833b1c8c39386d30989060e2b68fb082db19ac0c14145980621a4a0941438f4e1aec11e96270972412a09bcec51c8e075c0d0801c806f00dc186412b8f82528201bc555006d049e95984b90e2a08f41ac899481570eec1b140a7941630246ca8313142e22c45068d031a0211bc1a181b7024e02ac0f7849f11f1021e1958136806f2dec01b8215174629840958b9f010e2d541cf80a7174208bc5d28ba713f605145068a0b142e22ac65b8c9d1162053c43d8b3f0f82050c312865f2756218466487a507f22da419482930a0e54cc3c186e71101050e01b822f174a15fc0c286c103c211bc2008b69033a3de2053c0a7174d04d69d58166814f08545d18b55073e27ec67d408782562dec053808702672e745cf8ba103f22e7c5d08b9d02da04cc9d5805102ce2e9c374814316d234d414d828d0269050e10a8ba3087a050a099c06f00d6080c5d2820f27da589c211813282db2e740b68ba083f3080c5d2416d8f1208545d18ba70f864a7c593416781f6116c0fc414385ea33ea043c12b014e2e845bd80870f562dec09580a71742021c3c484b7173e4eac2e48b270286126c59f4143842a2e8c3a593d1142639846dc87c3174d021e25b8b9f042a2e8c3a5814327562f7c2e48b27106603ec06883b50e2a089411e8b3f27a20e6450680871749050e25b8b9f042a2e8c59383b50286059c38a882d106a1b7c36e87032aa6112495d4167842a2e8c112823b047e03ec59f917d21b24f445d280d1141a021e2088086828712dc97140a796f6029c8938b9c814f00dc5bd822f174a0bd410a8ba30fce0d940958b9f0d3e29843a386cd108a28345098a0b142e32dc4ed8c9d1162050c42f8cbb0f2e1e54312864712e2065416e82cf174e3f0c2238f11087a1b1c040897312562bec0b3823104de2cfc053818510ee43520b3cd03196e340412086fb094a002c00688cf08f9050e34f8215006e2dec1178ba5174604ac5cf87470d9a0bd44228a0d1a020d9453083f908021054209841116d22cfc1658e150f121e54136805d12ee050c37d84a50016003446a847c82870cbc96d8b0d042a2e8c01b822f174a0bd43a38845142e22c45058c9d1426276c7308a0d0d9a2984112835b06c22c9c02680f5028626b425e8ba71a361c9499c8fc304de2a642238fc0828712a42598803087104ae0a1803716f608bc5d287610afe509c095883f02062e7459387d70dc2322413180fb02ce1e243374167842a2e8c17a9075141a32dc979855316d1050e095883f16f6040c5ce8037042a2e8c5d09299174e050c3308051164e0ed483a83051426282c50b8e61193a22c40b6816704b60614372829516d23c4472b84730f8207843a084db0d810a560c286e50042014410a8ba302064a645d0883f1a6a1e243f987c1085e1d0426791fe84b720fc7e786e1186a03ec09f829b1c5e091c0358dc082db08545d183b502062e7483a8a13198e09241319559030a08c459f4167842a2e8c5d083b520ea282c64e8a131cc220fc01b8ed11b7246a472b87890ad22da436086e1250607341c14143842a2e8c5d0810325322e745c5869f14c22e9417a878b05ae21147308a0d141632dc64e8cdb29a22c9a095cb7b02062e7438c8b5502561d845d08b2702ce050c5d2412b842a2e8c5aa839f16f6040c5ce8b8b0e321a7c5308b270856050c5d2825b20ea2e845068a131416285c455857f196e331c64e8c091162509c5d389fb15463a7c43d8f0912e2339c59f87c1065a05b43c48795103a182448882f711f6422c867847303de04ac546416d842a2e8c5938b55073e2e9483a88ab14c22e9c5518b3f141a32dc78489fb1a022dec215869f250a217c03183f90a3e571c9ff4143842a2e8c5aa839f02062e7401b822f17422fb45098a171cc222c45d38305042a2e8c330842b16aa0e7c01b89fb28a611cc1fc81e110e61b043c49512806f08545d18037173e05b45ce82950cf2050c5d38037173e1d842bf82152bce131c5058c9d1ece33ac5b48b55065e20fc2aa8b7b284e10142b09429002e269c1c7838903ae112407d837a8893039c04483c8880b20fc563416d842a05b45d1403782862e9caf384c7080a19e42248145141632747b38b69065e519c01b8b9d0ece1e7c27f4037842a2e8c33c851b174e05145058c9d1a5a2e2c74e8e0d164e1d3c7b38b69080a131c7bb86ab10f2284c7308a0d1a0632dc68082f514c248dc784803715322dec20a88610c4a061459f82e3846209020c2c0fb08b606120a2c2f5042a2e8c42282e30289112617a821517462d544fd8ceb09da28c43a384488ab719d47dc451b974a08545d18ba702862e2c20286790bba17945bd8b0d252a083c5b48f67146e22c417a87448287050c5d3450985321b6c758442f9eee3e240fc4143842a2e8c5d082f5085e08545d18ba11716131c2028679141632747b3887d10f22da44fd87c3065e3ddc5cf883f0dc220e407d814289ff206c35b881c89db08544cd8ba2898f10d433c821517462e9c2638b9d164e0ed466e9074898f33741714133967e04cc5b444499156112222ec4111552)) (q (ReplayFast.packedGroup 6 0xe5c094862b1b121c220aac33701f6003c07380a5110620f40ec81552d21067e05a809d15a102e600380fb0aa61b8436583370122006c21a800f0f821de42d083f503b20e04a2183f9002a039c29880b50c7600dc1cb862b0109024600d8037011a02d400383291ea610d400780b91066160c07d8a7f27920fe4959841f044e1f04a1882f30b4202440e7801510f628bc65b896d02da162c884812709de14a429386c101a617f43158f3f10be1e2c5d6880909a6542c272416dabb602d205cc00706523d4c00790c9262a38e466f888303b202e42d0816d05260f74523416d90a21e0c9e392b281731df442892b30a5614a42e3401b801e00c4230801b05d621449598505274d006e0038597219202e405a8031086a003c3fe84610b42006c6c086210a1a1a042a980a50dc205b404e863b1f8905b6018869a803700540038597219202e405a86250c9a4f545f9821f07f2218450e8c9d01a621f2007c007065e003c00d8597002a3d4c6fd86b9226a352c32b864d0caa4f541f1817b05262244a1591b307ea3f6421a83f92566028c7e2900b2ba505560d78432827f30ec0fb40a581f608a200dc01b016a029409f800f065e0234298824505ea108c3d78293058e0a2c187413f800e0cbc00784c3014b006c05a8531001e0cbc00380a518a6040c14d90ff033e3ab2052c0a5001e0cbc00d80b502da0234060c0bd1c5e183c12340bd8dd204fa052c01b016a0234298813b006e0054007832f000e098c10e82191072160c8ac80bd018243541468a31145e28cc3c48c27127225b47308ec527920dfc1ba81530bfe181427787870f8202941219551159102965a280a51659030605a85310c2a2b245da874d165502f600d80b504c614c4007832f000e0d4436d907d05360a3200dc0bd0182216400a801b02aa50ac4488fd9282a178c2c44155801e055425982df10b203040078007100e1dac1df90730876213a0aac00f05be216412881551066001c19780c10ed6201c98490730e26116422b9191002e15d4275881d271e52dc185425185be030401b87891de6094450e8c9d001e001c1978f53002a034c86a887d20fa05bc21a877307ed0b7e0608859000e3e9214ad2b32b2d006e05e8859001e0cbc00383510db6055483e801b05bd02f60078103001e0cbc00380bd0ebe3224370924e84a33b3442f84111681092e5a08ba91bee2ca205ec0bd018221640078ad311223f643bb40c190b2005401b800f065e0d9400380c1052a39ac1b1824b16562edc12883bd2876452c5c7938b0f824e4453f907d255a308c1bd425184a22eda1b1c103001d0a560078859052a2bb40038581077a34dc38082df801e0cbc003835114fe41f41468468852b02740608859002a00dc0038b43176a15dc69b8bb70e862cac14a88e52ba50a5600780070f12596441980fb14fe09bcaef819f833e1f92060c6eb001e216401b8015065e001c14a82df1cd625445388b93165e1ddc78d8685168e08c4208824b1bee2ff4a6c8363143a10d464e89671ee615ac3e086251eee3d4c060424b8496003a16fc8590dd61bbc5688859052a0054375857700462efc1a38615077a1bac00a800f065e001cb2c883301f629fc1988acf04920a34108843527524ab4b2d835a852b00546fc87e70dd6003c34f88590b46001c14a8b910fee1bbcb3e8a6d1f8a596407d88ad21a90a563c586eb001e0cbc00382511a6e1ddc3a192db1fde03cc1fc841d044a43949d5940284a31f9c05ec859001e0cbc9c88c35255a03ec61d84ae80c33dcc5178a33196e39845fe919a801f003c05a800305be018405e83a3167502f603082df000e0284128832f077a50cc14a938915ca02f21d1c0b5013a4bb2030c015001e02d400380a1000610dc75c80370e321b8403087e710121f5c283875f16764d5c39c8411061649bc9c7877f0f122ff4a6c8a1d088e2374735963e80c302d40018b23170638fc1de8b3b2db601845bf42df877e38fc1df800f000e4544134c0b500060184b5241b58006222c7358d0b013a2cea0cfc457033d003e00796a10369094672a9134801f1d8c00741499df2578a007c8590276003c37486e7029221348ca95cd25d906d642c813b25d9052642c813b0291003e050885902760cbc00388391caa003c95d83bf25d9003e0508e550a62216409d80c9092a123c00781b5077e41cc426938909ce1cc4048872e836b028419781b5217a0a64134400f814200dc00a885902763e8472a80c908ee14c41d187431d720234197843508b2115ca5a9389002e28c45178a33146e008c29e8c2b12da398449b96870f8610ac7d9800f0bfe181428a86330fb6590c27b938b12fe22ca007c42b1f661f0c29e843502a6094414383dd001e17f431287db10e61e249c54251abbe309c1fa400f9bc210ac7d9830521e236e428b84f713062604007815f0f6e094416f442b96462cec5bf8b79046226721d1c85902760234050832f000e57bc566857b1a961b6c3d3884d0eb6294c1c580c90932123c1d144058dce1dcc0b783f4872b41742e5438f83ce111c2374389805200ac1a4437b872a0fba1b1c00718590c360208b7285eb3a4c0b342d7a5561e143c095330abe06a2167c3ab242d0b2e2078342854308c4902842d0682065c4594295864e0e2c57992ba80e7171c03984b90e1a589a137c6e91bfd) (ReplayFast.packedGroup 6 0x300c05c808d0a62006c050800f003e024c3fe809102de0fc205cc8350809007e4338c03184e00c400d8007003e0a6400b816b01720cdc2a983f1018640d205cc08d0a620284007809180320244052c06106263ef2048c4cd247d01862ca8018803f006c0508037002a003c00c88671806309c018808d0a62001c296878709de12642498839003e0fcc0a98eb91f4218144b68a2f19d5007e18880a1001e00641f48061011e073c0d8801f247e0952030c3110032309485f825503f6007c0d84031803602840038e552191006e007801b01221f0401885830b2e00dc07d8ec51c8e06840a98061014a300c00a915922121674277913b145d029603080b501a600c42cb8037003603ec7238ec502a60fe42c180910f82005443c8a2f196e25b40b685430c09018600d803101f6391c2cb8ec5034200740e58129026e001c86e86c100c24acc2998527221101867238ec5034204fa018c0910f82006c00390c9017200c419b86810aa605bc05f817b0dc21de41f78061014a43749d593e7033d029631283f9002a3e8405286690cee02d2052d40d0ce5018600390c9017200c40528552806302e400d80071ea61b9c1f680610f0a12340188f2d225900c605c80071ea60fb437380610f0a123427790c90062054c06685bf006e02443e08625002a3e8430092a110f1033605c80071ea60fb437380610f0a123419485c501a205a44e740618172001c7a983ed01221f0400d800f0f12116c7968c0300c202d431280e32302005470d80cd2bf1018600d80b9000e3d4c1f6845b1e5a0ca4601878901221f04007801901a2273c2de80e326760182071c0b50c4a034c70d80148173001c048801b022602e43b883f3058a40fc2df84ad264502e6003801b0122044c7a981670172171425680e300e102e600390c9003602440898031006e059c7a9832906221b9c23b800f01a2273c0b481a5016a034c0eb80b905261dec0388511095a2b8c2df8c2f0c4a12f43e080150032163405a884310f228c45178e1b0cee334c499896d056252fc2ec85ff0da204bc086818d06ad02e637383f30f0a31a405c40318062305a0ebc0071ea60ca459e801b034a02d4007801923d23c2a0d2d66f0a3221ac749829307e505a60038f53065202443e0800f003243741eb8061802a1afc01b80150d0a32fc194800f00323b9401b801502760ca4188800f00324c4c6b78015027639ac4a883af1e5201820b3c0070036024408984a91e71044e19b8e030aa5038e41a8337091a47d2048c09101c60cdc41a801b1eee0a4c07d81130efe2fc42818f3900e1044e04880e307da0f8419b8835000e006c7bb8031053203ec0078169002e059c245811321ba080c60186970b8e14640d280c703bd044e071833702ce122c00d8f7701f616fc071833702ce122c0488835000e006c7bb8031052603ec9d5811282d3038c19b84cb02cf02443ba80e3066e12a4af641138b7e3cec29c81d681c7006c7bb80910526059c00d80e307e23ddc07d8091052606bc03885350b8a0244003801b1eee0a4c74980e301f63d4c66f932e81c70244003801b1eee03ec7a9829302de02fc038955d000e006c7bb907d1ea6029605f849680630a64149803115ae4f5400b855d239e044c1f68fdc8123006c7bb80070122029441a8e19066d02967a9817b07ed024600d8f77000e02440528f53017e0fda052c0a500363ddc07d8835066e1e1c05cc48d0b7d029604880d10036003c00c86251e5a038c03880a5058a300c1f780b5106a0ca43c380151e165b9405c40a59eee34f43c092b3281a20d437380bf265d0246052809101c714e429587828123006c0528f2d0121029600d8f77042d024600d8f7701f6001c03880910aa64ecc2838f2b0b89024600d807127ce20d437086db1f12125c0cf86728037003c003801b07d20fac0ea8f53012205ec05f907d02de168424b80a5180619a43fe89fe814b003c3fe800f00360fac00383e91ea6024407d817b017e05bc0ea85a101c602d483e86e11a960f7c00c8015014a1e0c3c493c700e20b0c1b0819f1f8a05a47a740e39de61e0c3fe80a58a1e3d5c29585c68123006c1f580072192165c1f48f530dd2075400785a10ffa14b200dc0070036024405290c90dd20a6c9e4812903ee13c4884826f26fe577c294852701c614c43f28fd50e6e03020fbc0a52792309c0488c3b00360a6c3748021001e1ff429685a1078a510c08192ac82530a6c81f858a814b001c0528f5307ce0f6c18886e70122006c01b8435001e0064094853121ba59bc7d080150ffa21f4517896d03ee1894433937f0f021e143f284ef092617f42c68ad9171a0e4c26e82490ec61cfa0fbd3ed02ab01ac17a4129800e02947a983e70dce03ec21a80b502521e1c3c287c10f120054afc862508b504a605a8007014a3d4c07d8091003610d40078019091a005494b85c50c4a034405cc4ef006e3c2c59e8ad90d0a57fc7f940a581f6024400d8435000e0cdc2a980b90efa0fd409483f9000e03ec2a986e10d96003c00c853121ba59bca06886b002a14a405294b50b8e5ab41cb8a3101a21c2449c9310817302e400380fb0aa60cdc00787fd02524c3c7498155002e07641c094db18064fb41ee878282ab0bac8d28c270f0504a6007800701f6154c37086cb0d02024400d8435016a067c0aa803701a6))) (q (q (ReplayFast.packedGroup 6 0x3e8400c89bb014a596434c8c031066294ca199671115d006600d800f008202d4030963f2699000e1e080070006454400d800711223392001c00f0032023402080150036000c29889bb0046019c75c8fa11fc2086c1038b80814b01ac0778f48811b210c406808d0006001c052832714b62c2c32486e120fa17a45bc40a5811a029459280b914b62c2a05cc0030a622e4c007804100320e6c21e8007198a257c4ad8de5193a3a1460086e104923eaa052c01b1c12029444840a1906a1b8a046ca5b011a027600d92ec811b0294046801b0b2e003c00386e1106220e4196843f0cae13ea046c0a50206023400c800f14b6000c02080151f5e35745188de5019e023400c8003001e01046ae8a310bc628dc4588de50dc2296c00387631e8e459c1fe408d8dc2296c00383270c9203a2001c09d011a0ef400c801b01422eb400780411652000c0928b8d2d3e37944af8f07016a28c4a1a80151ebe3004a5a8fa10f821b840a683cd25d9029629888090169028600d8531016a034c0508a31001e01047b380148143006c5c68531016a003c020809d00062ca41d9812512723794b4f83bd16822a4c63991d51751027600d8007013a2eb42988806813b006c00a800f008210f43f3809d1c7e52d204ec09d00364504594800f008200541828ba9171a10f400183b3024a001c5188a371a5624e46f288b115265a7c2368b4107f203e46d2822504fa092463c8ea30662554a04ec0150036003c020843d00062ca41d98a650dd602745d580a1175a4134a5a83050e9a28cc51b8e611162203c3fc846d03264b7c28e8401137d02860038e68813b006c04e917317590276980875b00361f9c0a3889080630c9c0038a97154e4aea001c01b000600c204cc95f1462064c2398ce70d620832001c01b161e296c04c800301ee006c04c8b7d00ce00dc2c3800f0082000c298905916522eac3a68b0f07820c14532800717521b3400a967f087a1f0c72b860d064e28c45178a35171a3e846f0893312da12ec4728d69048637cc8788a19064614743c780ff02b6230445f8a8103c6231a04cc00300362c3c4dd808d803600c2001c01b161e000c5d58a5b0063003c274400380362c3c05a800316fa1c6400780070062250c8b283bf261201843a1801b000e1dac54290590132092a030c0072612006c007815101e63fbc07c93bf053900c600d8b0f00062df40078041000e32dc03d8b41078229bc42a8ba90ed6534c82c401b8276000c00d800f00822c8c0188b3b002a08844ae9147170639ac3774031803604ec0018b2310b200c41cd83b300322c243ac8fd8806304ec00d8859006220240ab4031803604ec0018b230062006442c81b504d100c600d813b0006003c0208401002a10f4003803119ca222c5c189af1f962dfcad68b8080630c6c1b28b79080210f452c92b11612250c6f28cb7129e257c51892f3199244846738e9d0119006e00385bb0035007e007804100320c6c89b8ff90a4a538200dc13b10b20054007801b003e00c41c88e3f00c21fdc1cd83b30032028c1938fef25b603cc9df82c1148a1722030d05907662cba018c01b001e010409d8859002a001c0188e3f10aa10f4030887d0cf20d3c1a340618276005400d80311c7e003c0208061165e2edc5df8f410c1a1b345389059080210f400388550e86007c5188a2f146e37946f08cb7129e22c4b2692f32c6211bc7e981330a4618940f2804f030a0be449181fd0f9a0a2439083d5097e056a030c401087a1fdc4d78305176a11b4a76949e8063003c020813b00c210040184061803e0ef41e0801b00c22cba046c52305f10186007804102761004538801500323ebc5c980cf1286379465b894f12be28c49799631151611bc74e8ff30a4606541204031801e007c1de8faf00320f0400d804102760054353803116022cac89190cb29a500c64d78f0716222b6c4af401f803604ec00a800f0082562cabb801f1c7e0e443388b1d168610f44d7401f8276216404e8fc4803704ec57b8103013a1594023400f8036007c4ac801f0276000c00d8b7f014254540078b2300c22e040188b832db6055c59d40318dc2001c3eb888b0ebe498439c80310e75018600f813b0006006c5918b7f14b2003c00c8015014200dc2488749088618341cd8a9f16f100c6174938f0f0d007e00f80b50006006c5be8a59014200dcb1f800f00320f2c0038015274a322c6758a31145e334c65b896d10c236241fc8413082a2cec1948eb90d322de42ff85fd0bc6054c28b8b0907e2469413683c108c223a44bf835d036603940b28477021a13dc2a385d8803f007c04685310036028401b800f003200c4030862510e60fe400a844319d6418451b88b11dca11b41828b290c4e2c8a030c0610062006c0508eb9006e003c00c83cb10860054048c313072633ac3858c371bd628c4517812f041624e44b685ff0bfa02cc0de8487104223b413d82cb02c9018600d808d1f7900c600d80a11f41007e00d801f0e6214c40468031184e300c05c800f0346030c0508061029246941fa87710142003c00c87fd0122033491f80a4819b001c1a684d280c3006c00f8311239602840468531001e0182061c2e928a20fca00fc00f00360284298808d003e0cdc1888031184e300c05c8061099a001c3b191f2803f309c007801f0ee2511200fc031184e) (ReplayFast.packedGroup 6 0x4e2c1f987c101a61e1c51083e68a67014c3e2816680a714a429980cd00a604bc29a8661101a068c29b80f31e62172441b82a7028e080c089849d1fe60c145188a37185622c423683f910e61c1c6fe45378a6a068c4068661026603a40c285370842109c21481f7061a0a945f582a71fa24ada29bc021065a4fb407a846a8a6b014c09b85d0856b3d4c66f836080a717440998a050f4204fc406853501e614dc31283d51d2619ac43589930cfa051c5188a2f1bca25b4029830d036a1b843eb93b3056a003c3b087b080a70ca414982f9288a054c02993d68a6f03ccafb96268a6b281409f80e90bc6044a299ca43223a050e0a1831d18e114c667f81368a5314c400885330736198429a84210a723fbc07984970b9214a429b955e8a730ee429845358cc214cc03693ec8a6714c41cd8c710f8a0ee2298c39b028e0ecc0748fef01e61f141608c711d2657da295c661101a14ac5de8bed141a340429688730f12418c59a452d9a060fe429680d10b9212cca068b7715262cd2296cdd3166914ae19d8245101a1e9c25b83988663098c1984527854e1494897803707c214a435a4525854e170a28dc67d141d143e25486188a1b18244d8450b80423de4631806d07cd141641a86e90dce52f2280c3a30f0913fe0b984fd1ef205ea27ec3a90dce1dfa27dc07b26d90026004816489e31a1408944ed938e442400b839707920f8a035c3af00d6442425f44eb8f961702274ceeb0c82258a262c6e10fc21312272c4e50efd139e3bf850709cb0e8c038429d802e383c14e44dd821e04340f144d38d9a1f0c7fb40bb82a602ea265c39707c1131e7f98112898b0ebc3bf44c38f220ae225fc3c5072e10aa257c74d0e96051a256c3bd093f0a9c5ef43b182260ec4585449b823a2f0c5e4821719e11256410898c88d30f04234449382f60f82248c57f0ece2904899448d877639ea1e2c3bf078a01c2245c4eb0ac64b52242c17907920fc441b83e086130f0469a42b385660c24a994483815a16d223ec3fb061911ae0a8835c88d30e5c1f1420f841e05ea22dc421257e335ca67895706c105360a6838688a70f8ca9b8036889303dc09980032621079e0f581e71589110602080f681930cc4064838a81430eec050443f8206549221dc7b91abe16e221cc6310b0e4c0a1cdcbe502660e6c0a340a18db2028221bc83f0dca098c70944338fe614743fc442f83ea0f14360442b878e10161d783e287fb0a9c1de83e281bf00b406f405580ae0152000c31700010276414809c87e71d3447243ed8dce200a0a0c55d028105860f28160803f09bc00f40739a5e01ca117c6dd045d01ae035944087d717cc34e401d8be600720bfc5f302fd0fa62f98e5487cf17cc28740378c4200da1f1c61b006d0f8630e803682f705ec01b417182e200da1eec655006d0f6e32c803682e705cc01b417982f200da1ebc613006d0f5632b8036879b140401b43c98d2a00da1e3c693006d0f1632980368783194401b43bf8c9e00da1dec64d006d0ebe2858036875713f401b43a98a1a00da1d1c505006d0e5e9738036854f165c01b405580aa0a9a013c02713710e4e22184828003000454e424f88a6093a1c1c62b28110586343816085e70bcc4ea43818752464a1bfc3ab180d0dee860811c86eb58d40664363981a04ca1a8c2411b2d0d3e6b0813a80e7290c039434d81da4a2a1a3c6e107050c464198eb2861f00b454442f980de3eda175c3ab1fc50ba671b811285bf51dc406422f865a08ba165c76110910b1e1c99312858b00ac45441a9865e06a2161c83f26ad0abe3ee9214853b1b84543428b82fa0332144d3bb01a501e603c8112850739240994205855e081213ec7ab0d5109ae7c1880c84d31b7c234425fa55e04ca12ad02d01f1094698580f68497359409d4245aade2032121cc1f023909067c2880c84532f8c07c422797ce03da110cfa3028d087e2ee813a843b187c01b421b8c4600da10bcb4b07560472103c74b0e45000e0018bdc8407000c7a541fb800652120fbc0030909078e00189e283af000c38b41cf8006508a0e5c00318f5070600191fa836b000cb1041a580064c620d1c003236d067e00195ea831b000ca65417580064b1a0b6c00304d505ae00194b282d3000c870416780063c9a0abc0031af9054600183c6829b000c1e44149800622320a3c003166104fe0018bae8277000c53a41378006224a099c00316bd04be0018bc68253000c447411d80062f32089c003172903e60018b8481ef000c5a440e980062c5a071c0031081034e0018bc0819b000c5dc40c380062f6a05cc00317a902d67718e0d0d5502762fe860303824d7a046cb4b0c562d02033d3e32bc101860018bcd16ea2eec9e58b3280a713bc300404180065a0a018c6c90021008e19b8174803f1e04029877e8037252c50b950e8033548459a4015800653e2007c00327fd001e18d900f1b99000e00780410036035400380030139001e001808d001e001c0268af1002a0ef469b802300621dac41983310422086412f94e31b4a03d461189d51996510c08e4015811a000c00c80031e8e023400d800f0a6200547d7801f2969006605a801b01a60062011c023000e0234b2c40238ed23a2a00cc015001e3ebc7a38018803f379c00f4019a48e007a001c0072d4e00541e0808d0036003c00380030506)) (q (ReplayFast.packedGroup 6 0x22ca00dc01b02aa03c4186803b01a9046e1d4850e81e300ec41580f10076456407d82a70b0620cc00d801101ee0334b3790d5053604dc51787a102ae25b488495a3026613bc8ff860502a6391a078c03b105600ec0aa80cd003603dc08981fb2cde046c09b858d035628bc4b6815702660cbc0eb80f102cd075eb3786251d2621ac2ff829302a60fd20abc7a1186e1b2c0ab8ecf04de0bd20d5c87d21aa10d40d1832f1f120bd20aac03b00210506718825a81e333cc2e1940d01e214c208dc3d52cde04dc3d08873281a039e1d18037018313fc0bc91908077281401d40a7967a1a140ee403b8076198400d805101ce20cc41780fb014e12dc2e4962d0182357c3f8964b00e216dc2bc82110f7655ec0a091fe8183198405384b70b92039c07d801b1eda4bba053c0e701f60a9c00d80a7101a044c0b580cd003604bc330803b02aa034cae08249018104061128ec2814f006c07380fb054e20bc2c188330076198408080a70356075c5a6824517962ef408d8b7717da1d441fd8a0d130a340c29586f32299075e34283b10d0a014413182031f4657845078a0b0f82327453984b11fe6135c1aa41ab814e039c080801b054e3e8c0eb8a0b193a17940a240a781ce198400d80a703562d341228bcb177a2fb43a88251141906ae080801b01f60a9c01d86610d0a435451888ab00ce055600d82630181029e073810101f60a9c330801b1f4606ac5a68bcb177a1d440aa80a683573e8c0eb8a0b193a06aa0ebd02317da0a2a073c01b06c205ac00d803b06c219842df84a918be03448be80510432075c07880e7054a30d49f68c030dd20a44949828d044508665a68245177a046c10c41d798be034400d803b084630d406181d70d0a0e62211cc5f003644bc01d866107c230d433c83b181860e6675a8a31115657821b0c66118be0d840aa4355886a2662135c6d92535097e21e8b6683af474c59e83b12c722d9a09ec021023f3fcc67d8b90808f2d3409e8b3c8077198401d8047111215fc36481f519fe21b2023c01b008e04cc406812f01ee047c08180d31872051a08fc01b008e03dc0998313022620340d1813b0076049434f85a3019a047c15380fb0d0a38d40fe870b0d9e043444a89a30be1047e00d80f7101a00ec3308c5f0b7e0d8406880f109520c349f682a501ce0fec15b86e908924ecc1aa8934808f00ec00d80030cc2011c5a68bcb16c60c4c08f8bbd04d62fb450681d704a314b429593ed093a3fc20ebc25f023f45f408184b71abe330441981d70731011e01d801b000619840238251023e39f47d7825f054e04047f98a311156080c422425f8cc2317c06880f127da0fe4101892c823f006c0018519066e0d84419882f054e03ec0808685053643545188939115621143a1825f01860bbc189940d023e57da1b0d66f19e61c74a0742518076011c092801b0006198434f8b43168e09448448b3d17da28345058a17129e3274458831d243e0a9c62f8cf301a203c49f683f9281a11bc6ba8e7d282e29dc1e940478036000c8be8103096e357c660883303ae0e64023411f81a2451408f4355993a1f04b46431da112221201dc661007622242bf910d0d92069c4cf403b8036000c01d81330346203408980f7062603a433092b7128637946818a311fe60a9c62f80d102aa11f41a1421996ee09acb1c403b8036000c01d917d020612dc36d87a703ae0e64a9e403b8036000c33080c91416302401d8b4d177a2f2c07a826b02aa170c053c5c9093a14aa01dc01b0192282c01d8a171162302464e8a0d1a06340400186610d3e086473e8faf00a6316cb46956100e63fcc3a88b3d16a62d9c1bf92dd07f63644053421982aa07c62e196bd01f606ae34290d482ab44bc0aa81ab08464bbc17a4155a7da4f240aa403b98123274330801b054e16fc62f84a9225e00dc1f083af0cf20f2400b803b1ec203d201dc03b066e4692064d4ad05161d44811403b854e1984a06852718aa3bf46a08036803700ec638866906e6059c00d8327007631c43348429084e12cc15282d5063a17244198f531efe1eb41aa80c904c60864146414596162c1cb3c8b1a82872f2c21e8b7080e72c2c7f98b1a80432f2c7f98b928037059c01d84211f5e31c433481430852109c0108529140a01cc1528101028a2ef45b180f504d6006a0a2cff314620a2c6f288ab17da014a07acb1b01ea2d8a039cc710cd2108415383a308a601ca07acb771b3a2e62039c6690a4900ee010803b0cc2004201dc0f5007603cc1b0822500e61f142e880210a524b2443993ed0b92125c0c296bd105e0a9c3c487a1093a084409b82030a6a07d45de8bb7165606c41f9938b02462ed43e089ed09b21d0207ac0f50cc2059a07ad3ed01ea21cc3d087ad0f1244742e880210a5204dc62f85c9030a5af4153814508d612742478213044a080c0f88535177a2edc59583f3176914d66b586fe83e314cc1f3829d03e206c46ee81d5134d14ce510873488d720dc235453190e214c443940cf9052180a029c0cf16e100862948053004231c42e8886b06e603a408984b308420c344348429084e0fe4193880d0a6604fc50282a505aa06142e4883306220d540648fad04c60a32299c43d17c2344a010c5d100a614cc3308a0510e64fb488e812f101a06149f287890f5a008437482a7028a051c10189570226) (q (ReplayFast.packedGroup 6 0x1fe03f85dd1e85015600d9615004e006c02a8b9316f24fcc5f68c9f16ce10f43e5869f17da285c45588b1010209442f5927b013102065b3843d0376118a02ac01b00aa01fe51888ab1292329a02ac01b00aa177412a4055803601543428f672a8d015600d918d0bba0152039cc03043201bcb13405580362d947b3867901fa10f41e08bed1426285c73088b125ba2c8c1828dc914ae11ca013c69f003601cc09d812f01f203340898585004e015407b8081146228bc5198a371bca378473088b100fe030c06986cd1a2e37cc50c89a9088207e471881a5063222544848259060a08c41e7407f80e6044c0138055010203dc00d80cd0d3e09e410180f9022616145178e31008205d409286850e3228c46f28d2b025e04e403f80f106ca051c18282312ab20a1412e804b11762432078c5850276068c0998d95239a29ec61b810d01e104e651b88b114663984089812f027604e42238147060a4e2c0c9814c827304ec0978a331cc228dc45881f9022628bc07c8585027107e622282fd03261fcc0a6c78f028104e609c87b6810303dc00d80f9019a04bc7b9827901863dcc13c80d3027602020a0c4330521020639e8f7310f2505c66d808113ae173468d40818f6e260436386cd0b0a3404718898504b6055c250927311e90156013801b00e603e40898585019a04bc09d83cb06760ca421081f906121a145188a2f146628dc6158de112da398445880810186034c3668d171be6134c02a820902820e441b3835b064a089405b86fb0b5a17fa0a0cd1702261a142c284d304121b3450c8df31a360cec09d88590282043c22385df01d205340998325231e02dcb0693ec829b044c09d8ab9028d050622282fd272a064c219841a821f22fc3db80b713024722040c12f0dc202543c48ea9028d009e00d80730226033409787c10f861f243e580d30dc209e47678e910102043c07b8041040603e40898585146203dc8628a37116237946958c2b025e1f0c3e58141088e495c2ef8147060a08c48c481932ab2009c483825c828303dc5178113025e1f2c3e480f90b0a13ac09cc1550271043e03981130f8204bc3e187c90f96034c13c86e11d9e3a440408a331cc228bc4b68a311bca39dc615801b01f2033434f8421012a4fb43c48203021e177c1c880a501d1043e0c384210d0a161409d83cb0282111c2ef80e9231e03bc0999245021e08941b588270df105063e587c909d61aac4758223094618bc28a827b0b69020634280d3003603e42c280cd025e1ac47f98ceb0b96020435584350346243445a832f06e220fc07b8203028e0c1411883a70272244c80d955900960924092814c827304ec6808d031c624f14453965103c5037e1d38231141a284c7188cc704ba5562039c14126e604e40a08073053a0e645068a131416276c64e85dd167a3e8c52e8d010ea221e443d94170b56111c221837f172228ac64c8fc315c208c406f910086ff3404681837f13221d4438c82790b0e569c3db86750d8e25f426483b7104e229c83d93c501ae0ae4379862f0b690ede2c389911a0226140ab84a111ea1bec2fa954287630e8c29d4139828201cc00d8309146222ac09c9372861307e4194887b086a110c7c48d491d220dc20a0c073053a006c52c825516fe2de41848b3b1f462fb45068a131416276c64e8f730e7a09e456a8b8102821c8206acbed141a340c68086ab05422b8456f80d52419050643c94170ba60502184c01b16f2095403981f90d0a283c07ec3b5164501ce14e87c30f921f2c03980fd26e60e645058c9d06110e662ee93f517d90c263e195630ea209e42c386b109d6177452e8b3d1f462fb45068d011a0638c45928231278a229cb28889481fb006c5bf8b7916762e047d1827917da1a142c68a0d1426282c7188cc7193a1ac46758081121a097459194fd2ab101ce14e87c301fa4dcc14e87c301fa07e434f8073012a1b84ab1407380361e246018073146222ac09c4073830e108419487cb0f921ac4355830907220edc1ae80ef00e610d422d43098ea2161c5f68a0d142634044c88e61244a088c251862f0a6a4e7c2da40fd81fa07e400d8b7f16f22e04370809510ce0c2451888ab12922c8a184c6851fe633ac21a837116a10a7600d918483f310841e0830903f24fb43b8817310a107e6210832907820c249f687af02e607e48d28ef7078e005a111c9890445025619484211a6a025416b41db861a0f0426281d72c4e0fe42148427074614049d0829d050e0f24894821d02664cdc0ed89a6851b1b3c368830d193a302474e94170d8e1374485886526d509e637083c1051a09e41e483c71d9e086400b842502e60a648d2878707520cda1b8c32f0842116c8c793ec84f31f8c3f0835504f10d86199801686ab0f2400b42f58db61e9c27e8219072e05c41f042918b361fe2146c3c10dc209e476781f884f31f8c3f0801702f208741d1876f281d094634f8abc844722cc2b789690ff5086660184e482b30ffc525815907a507e61e081f907460ea4a068071007605cc9e441f998c611a20eec6db0f4e01ac1e081d709da0e8ca0641d7878221ca09bca1314161a2c7308c9d086646a4a0b837080770e5c249401b803600ec3d38f950db6396c09b41ab887a0fec18a8341223624d417b8c9d243220720abc31703f10556118814681e31b3c13c40d5881e) (ReplayFast.packedGroup 6 0xac7258a4c8103087c52e40078036001c04080f9018a033406c80911efe03dc18680d30226161436281468103006ca55800701e203147bf8067000e02040788091012a3dfc3f38a0d1416285c681894f193a22c435880b1282241743db891d014e55fc21e8114823f0a4c16b4115862a0fec36b8d8c816355c45b78b45122221ec168930c810303147bf801b16763e8c5bf808117022b543a38845141a282c50b8d03129e3274458929516ca10f418a83fb1b1a3f247b394e524ca02c2040c01b018a2dfc7bf8b3b01024f6c5b240c58f42222406240b187a20d0c11580b10bf6062c64a410d876a407a063cb7f16ca2de459187552501031643683c11efe1e8444492950db631fc43680c71d1e031474840f1800e03663d087d70dc21e04063c8891a9a251c42340c58582568c3c28e9507cd025644483c11a99024694a800681031b843eb87a111124a0c2838e9110ea50342be867e80e70ba45c7405b82f20f241f04055ab4a2d7459783e5177d001e003805b00aa01cc0788081101a04bc18680d3087a1f0c43d8a33146e3984458816b0f4e0e440628743028e0ecc18280e90ff208ec2b4806d0cca12d49f6904b253a14ec1fc83590a0611c4ae683768103001c02d807300aa3e8c07886db0f4e0e441dc823b00da19942bc84b5253a14ec52985032b9a0e14179962480e7015400387a70db602541108fa3074e03da02ac05b000e006c02a880d025e03e4089858500e60c3421e80f101a61f0c72b8a31145e28cc51b89391cc222c4063808101ee0fec18a80d9139a3f24828926702c60982040c7c3061a10f409d86eb10b203143a18147060a0fcc0c9843325be26fa039c01b00aa03e40898585025e203409d805b000e1bac34f88590f4e1b6c0ee8073012a1a140698147095e03dc04087c329ee0c141f98a31145e12ec49c8de112da14746f980910ade14f429f87e50c0a054c199405580360154a5540f1822a0432048c98b131a261c0ab901d0f39015602d800700360244078918500aa0454a848a0b193a047c75a868504bd045636d87a70eba20fcae89001096a12acaaf82bb07cd01565bc8b650d0a01547b340f18122001c3d3805b00360f040eb80a507f231c48c280f1021a54245068a0b1a06253c64e8eb5022a5604a8441158f8621dc85c88a516dd04361e087a7014a075c36d875d2ba2400488184ab2abe069c0768c35072e0f5c3958dae81e3006ca864091800e1b6c3d3869f00360774039809501021f048c280f12a12282c64e8f73012103c65bc8229051d024603c8b2500ea283cad38305026d016e1cd80070dd6016c4068113034604cc048830d03ee03c47f9925d1c6a28c45178a37127237944a788b11b9a043408a80f707f6036493389cd07a209841514115861a03143ae81b5028d03c600380c78f4e0f040eb80a518e205aa052c579096a0ec2048c01b01f2161409981a3101a04ec00383cb0f4e1b6c0ee8073012a3fcc34280d301ee28c451b870b012230dc36a86d3062624e4458810d0c6618bc933835680b7006ca55801b00aa016c1c68faf000e1b6c3d3968d1ec21f0433c877f0f02029409e875d20023bec2718ca101260f9a052c6db0f4e1e043bf83c103ae0e8c1d782b718e201c417a8abb034e06840bb821307c2077c800882f018e137c217405b8036016ca5540818db61e9c76787811d222aec08a911c80b7001c039801b00b6460c03fc5dd16a62e442218cfa80e7001c36d87a7012a1d74ae89001096a12aca06833714760b5a02dc1dd16f22d44342844310fa015651888ab00e9009e34485470bf9001e00d82010d3e006c0138055027604bc07c80cd02260c342c280071cae28c45178a331bc2398402d83910736080c0b58147060a0ecc6dc87f9086603a43c4807301a61b346f990f1143226142b78323092901ce19381470dc21fd40ed83e9152e03941888499084e557c1ad405b80aa009c0038113003603e42c2812f061a395c51b88b114663984517896d087a033409d869f0406051c1828db90ff211b40c987890f1e0fe40a081d710e61a3429f8c4e800f0154089812f004e006c3e087c30f921f2c06986e1000e28c451b88b100b60e4402080f707361fd40a38305076603a40528c0327661dfc0ed895709320fa407290e280b71b84186843d0226006c07c8585019a04bc02d816b028e0c9c182846d07f205d41dd80a506b6255c9d9405b9bca07dc09989331eaa1b4402d4007825e1f0c06986e10f820c3421e8ff30782001c02080f700e610a41cd918f028e0ecc0744007825e1f2c3e48e9d0d5623dc363890b061a3d9c33c843d1fe61f0c3e0801b01f21614066869f01e201fc003895b0fde11cc0c9808081e30f0406986e1019a04bc1b2883f02d6051c3fa832700e60c141cb842903fa36c4131825d0962136c36081e1039a526c239822512be34acaac4007825e1f2c3e48e9d0d5623dc186843d1fe60f042758f670f86034c37087c1003603e42c2869f000e0c140b58073030e01fc4ad84730103177c0f7407f826607dc1868c09064224c47aa805b8d9e1372003c13303ee23dc480830d087a161409d869f00fe272c4ad85df0b9e3fe400389430da2229c4a7815900b60164251878d03de1bfc6c7823480ff04cc0fb828d1261015601380550036585400d807f16ce395c51888ab05d1))))) (q (q (q (ReplayFast.packedGroup 6 0x14400085a3005a0234473874304061d5452480110d3e15fca13841117fa288c50e8a29185624e466988ab193a259c45886b1019e23dc493811115f602bc02c81ef0bca01ca088c29f046649dc9d5914d01a2500c37e40cf8d621c6446f89e90fae2c942c686851ee63fcc2f2934f19d638343e88435164215347bb80a98bb202a408840af924e26841368afb0c6e07a40c485ef0b1a1a142ff408d800e00b402880010b4629e41218b331afe0dec4228535104a209c506842d1a02340c4b68dc3032e023416784d112e63aaa046c0070a3e144c11d402d80a21e2404686e1005a080c3aa86ed0fae2924592858d12d62c7c41f8213002100b63ca8797108a28345058a171156340465b8d0312da01ec64e88b11dd200b42ac82b904da24ac47c88e908220aac6c486b1088a18ac3db8689141e15240578afb03de42040b286050b1a2c92057c2311ba60d0413d88290c09023600380510002168c53c8bc904862ccc6bf884500c228345098a0b142a285c1e58d011a0625b46638c9d138222c4358816d019e096405781eb046a19f404640cf800e4b7c067868282db016429085230a2e1bec72588250da21b3c8b1860311da02b441040cf800e20fc59982430f120a7c96f9275048e10d412480bd0dc21f5c53992d102d902be0038845141632743588a17116228344b68d031a0229e41118259081e481c6e983410df602bc0c5819110520c5c067846f0bfe11ec2228689030109660038a7913b9088e0038a79046a088a11dce3d0bf908d60cc819b0691088e286864a83af2fd43c58bed141a32dc42f819b1416327497c8a131cc21d44ad3863504460ae435881d684472fd431a8bed1416327497c8c0914263984506896d0f161d4415682a91b661fcc41288270d9e11540eb86c71302229c48584f710ca0da41b6887718f901460038051166e2d345a18a4d169600042d18b1d0eaa41d45068a13141632dc7308c9d04461e2c5fa821910be066c7848dc919d61a8c55f4223800e2d0c58e9075141632745068cb71a021d540288b37169a29345a580010b462d1c11182a721123c24675887b19ce25c433c87c1046a385442f86252b160f840b9823b2952082211dc6cb1de6007a11ac7c100020a9c6048c9d0e321e243ca86e104da27a43e882c9242639f427383db01b1088e5a18b1d20ea282c64e8051063a2d32046ce0d04cd01465a6808d00022d0c58e80070b462d2c526821917ea0a9c3128051186908665fa878b17da283465b885f0336282c64e87512b4e251431a821904da505c35886aa84332fb45098e61141a34043a8830120661fea046cb43011a1d5458e408d969a1c64000821926ce0234110c2a70d7902360038845141632745a08ee3142a27045a5808d0cfa146c6588cbb1c1a156c23390d68433001c4228a13198e283465b8d0114162d345a18a4d169600042d1869f0432385442f958b04420a9c10486cb25350886003819b16962c747848a4d0c6a013c15c890d116e32741b28719167a3fcc22284652036179402542198f12086210fc57f0ec255ca10ccb470fae1b8441f82138afe1d84337420983361be413882ad0c8d07e62bf87611031046e0a384f100790006003811b023a033407b800103bb04bc0edd6db028d075e3db84eb1a0a13ca08dc11b16fe00045c18007170e502c59d41cd8daa46a412c4159800e577208bc0072989000605c8117000211020aac0d302ee033208bc1590002045c06680d30d9a03e407b81cd0b4a16c4498893502aa0d120e6c159022e000406680d301f203dc0a386cd046244047da89cb0b4e24c20acc001022e034c066815902ef1d240a34159800e03dc08e815902ee06866fb814682ef001c18b831901f216b42d8811d0f2e1bd41878419069224e45118d8882b3001c07b80f901a61b340ac811d033e05546aa86fa82b3001c08e85af067e0cf4944920a822b190c2f640dd8832191406e8556800304545bf811717022b5459d81591712001c3a38b8714b221145068cb71a0648dc73c8177105205341368b790bca00044fe41778e8e21145058c9d1426276c7e18a0d130a0c4c18c80070e8e2e1c4228a0d1c62296450989db14163274b298cb71cf2265c91b8d0316f2058c6c48a590d3e191c03181991ba63a7445f809a82c738c4b298cb71cf248dc03d896d0d0a3ba47f9826d155a23343de848126a505664e18b3a829b106465d8199125904de0b98ef3018104569b9946d1386045c00a81150e8e558a08ac845141a34046a78115080500560038014822f04dc07b80cd029a001c099880d023a04ec0a381a3022d0536003813701f2044c3b08585101a047438c87e7107e1b843eb80ed058618c43428d710366067c93688dd143904de08d8b3b13862e245bf8175024a001c5c38b3b14b22c8c3aa891f0bf228344558b651a0232dc6819239026e04e65518b50826f001c5c38e790fae1b8452c883f01da0abc7b88ee90a16133426884110152236c0708dd28237001c2ee946d138600545c78a5d164a04563aa8231123e28346808cb71a0616ac73c8c1524724f14136830f05a503b641f87d70dc21d847b88c89099a098c0768397186903c61f183a90075036620283e102f2005a062c2a7023502c62c38ef4812b40bc13f898481230d3434d401b886e0e5a003c007003602e2016c02d0052) (ReplayFast.packedGroup 6 0x1edc22287cf059a4ea204dc6cd0fce3b2c7718ceb1c1a096405a86c71bee2ff46ec8927144628a4119822b060e3784458809b08ea130445f81e702ae164431f934484b31e543cb87891dc63b2c8f58879016a079c3db87c104da091c2748a290ad222c49a042479cf2430c77582b882ef05dc06941bf8c5616344b388dd037e17fa003c0070935085e0038216800b001c0024243800e4efa11dc0072c01028e00380a2845b001c34141cf800e073a111c007265d088600392c0843f001cae94213800e42520fcc0071f8907ae00396a483d3001cb1b41cb800e181a0e3c00729250636003818c838b001ca3541b9800e530a0cec00714f1052600381488253001c0944197800e2d8208ec0070239060e0038b1882c7001c5c3415d800e2f22098c007178504460038bb081cf001c5e840c3800e10c2057c0070f7d027e0038bba8107001c5994067800e2dd2016c7970785004e003801317762d0c0168bb500ce2edc5f78a0d196e105c50b88b1141632740618a690002168c5de94ed0106027ca0b8bfd0f220354323954b05b9020e0038cfb17762fbc5058c9d10f2071c5068cb7082e284c4ed8e6114d23b2c2f08eeb03064a3c26882d912f60672033c02d010628340334083800e004c5c780110d3e2eec5de87e7005a2ed45a1806700af32dc6c48bfd0a46282c50b8c9d11620d2c74e94110f6e1aac4c388f70f32015c04185e503dd029e1ee87a301cd004e009801080b31e5c42f82ad0df1012e3a388451416327450989db141a012c205889a809732dc20487470d9a3f0c91b8aad114648ca009c0a7009600b49f18001277a28346808cb71a06004c1718b348027001c000802d27c6012c05393bd141a004c02c8df9165e282c4cb8c9d1426276cae986cd1f8634046a780af054e0ef41188ffe80b3502c5df4013805a4ef45068cb727c634046a78a171162282c64e8a1313b6000400986cd1f862b2c3f38059196e39e45928e9d1b122ab4355833505b9004e59680131b1102be366858d130a0c640b140a7800e012c01693e300023f14b238b45014e02bc59e40d5908a282c64e870504da030620a889a815f2ce45a688451426276c5058c9d1f862c745068d01222a293474e8aad030e10544b88ef3197610d484486250c6e0cbc15380c101ce46cc03840a78796012c0168b45163a4f8c5a68845141a340488a8a171162282c64e9237196e293434f80010b465634ac580a7087a4c5c323404b800e00b45e186cd17a235fc5998b4b14f24f8c00093bd06f628345098a0b142e34046818cc713b63274458910115963f0c0258bc92c024cd467d8d17199e283c23c81c70a5e0352025c00717862ccc6bf91010a421b347e18acb16961a7c2d187e700963a745cb404b8cea279c3cd840d05fe020c93b811102620a12016c00100a200b40258bbd000e2f445f68a0d1a021d445fa86250f162cd483180af2409012e00881970002012c153802d00a20ef40e58845141a32dc3f3815d03722db402d81890f122ff20dcc1cb0f16239a0cbc007172e001c0cb920e8357001c5cb4197800e000402583bd005a2eec5f68a0d1a021f9c2a882a700a253bc02d81890f12001c5998bbb00020dec057906281bf1e4431a8e14811b1a145068a0b196e3274774841710be336c26185ca809700b402881cb108a569c5068a0b142e32dc64e88b100963ba420b940b2a96027ca5f81b90c6a505c947404b800e00b40e58845141632745098cc7141a340cad380510e3229e45dd8b331afe505c18286b10d8e0a1435587b71172242c0259307114e0a84414831301bd00b6003802d032e2ecc53e8bbd17962f4402880010b462cd4120823120ea28346808cb71cf23bac91c84d112e602347554197800e00b45de8bcb17a2014459a816d2a2d062e02d8189898a215a030cc9d088633ac43d8ce7038a173c44e402d800e00b40288719000201845348bbb176e2cac0c48bfd144628a449c88ab116221140c5819104422d620c8c44308b9062e5b694af261a09dc6c64189800e05b4046c129030101860038051000201841018bc9011a2cba0c0c7890dc21f5c076c76105c10186016801100a201840b688e70eaa2c940768411163e110c9c38e5e82db1e24067c6e10fae1e043b0857f03f22074173936080c3001c00083bd00a2090c5998d7f00c20dec29a80af904e033a030c00700a2018400083bd0f121f5c26284fd250609bc1aa803a81530ea43c3402d800e0144000802d17762ef459580af297e00440038bbb17fa288c45588450e86287464e86b1145222c44b38cd312722edc38c85a30d3e15fca138b8f0b1a1a142f28111015218d446e411180ae08b417f901d069211d418c81ef276e0382054c007108a2eec534858d0d0a3fcc2f294af015218dc2b585ff04ee062423a40a99ee61f043428e0d19d616343588a6905724a3c470853d0a9a142c05440af800e2edc5dd8a690e321e240578743171e163434280110afe52fc0b681110a46145c76e8d8882db376c595829f045a0c2c0d5928316d90446342858d04ea1e64774863713c228742ea89e92dde2372057c007176e2eec3eb86e10f1229a44228a0d115632dc3c08d89154618ac5ac8ba9107e087a016c051000200b412080ae819f1274a02842c815f001c5e88b35011b41d45068059996e340468182e2805b)) (q (ReplayFast.packedGroup 6 0x39844ed8a5109a20ae445e8bfd1206231439091a9040a453202bc0070006077413d825f0d3e168c023805514da2d6c55188ab0415015620880030e964f441818cfb197628345098a0b142e110c65b89db193a22c452882070f222ff2023c007000609ec0008054800f001c5e294ab048a00045e58a7d169a039c208874b19764f4450b88b1141a32dc20b8bfd0f22007c5058c091426276c6818b99008e053416e823506320c1417e81d2808f2d340008bcb27a2284c4ed874b048a29f407384111976285c4588a0d196e105c5fe8791003e37cc681801309a2055c175834101a208941ec401f94be0a040ca82b8800f001c08b8fa3000e0d94000825d003e2114a848228803f011c12e825f0d3e567c5068cb7082e285c4588a0b193a284c4ed8e611a0622ac3e1874b19f621e42088d8917fa50441c48523040e320c111893d118a007a023c001149a089c5a28b4721722cec422830319f611145068a13141632dc73089db193a48b4641891909a234147e185e71216073200fcfc323520b148a6400784be000402382170262057411d801319f6001c0e28679065e06ac34282a7077a0f8c1f086db213e10ac10083a902e6007c955803b0396199a023cfa30002015c0fc8b47168a1b6c85c822704be211467d8a0f141610d421e8679193a2ce41978047054e0ef41fe842b0402352c1f083a9294e0a640b9803b0ede199c0e582d680af168c1b2825f0d3e3e8c2088057041628345098a0b142e32dc68189db193a22c420b8d8917fa0e24291820717224ba4046839c840f104499394170f861d2c06a82070c8e0c1416e40579f46004c3758001177e2e4c02b90de840f0354323814d104e0c5c1038fc315c1097e000882b0022063405c80d3000204bc3e1813f023a067c0fd825f0ced0776000822d03b909ee0008b45211233ec5a34279923643ba13bc0fb24a9002631885870e32036c43c87910f2628c451785590c1224cc4b6843911de3c342fe932b090e06cc004892484cf0efc36d87a9074601ac27640a5877e1ea40524261800205aa12fc6250c56127a12ec0012309096e20b8eeb24361edc8b682b884b3569c06f8ac4848f17940d542338f261fcc154885e80570a4c1e24029805200ac69c8a5084632e64225822b895a0042111c417245a305415c420b956e2fbc596420180b610ac00b41e78d1e114443e41dd8262076e67d815c837f18c4778885c800300042208fa30001058e3cf9191103904e665b916b24420bb2058c0b116762de452c8b5102720c4c342872912d6110c49c8ceb0416401488b41358fbe06fa05ac1c501373fcc0d54081816a2cea000c001026a020404d800102c6047407b880d033e1b6c3cf81130d0a163421d80f90c621a9431687c1143a1dfc4b384ef0bf9036e06d887882c7020404d80010876549421d94ab0876005421d959f0fce10ec34f86eb02c618b465c814e8273296409c41bf907e5072040c001026a02020d7c2bd05650376081817481231e7c06740818136000404880dd0102047409d80f7101a034c07c81130b0a0e4c099832f0db61e7c09b806b2422070400b91b31c8e0f141cb805a81030244a5580912a4a0244040959e8343391c1cb40818136000406e8091002a1bac3cf81a10db64844040814e83431a7c3f3816396f2015c0868b2281031e7c0358017079202020a7c8450bba4fe2040c137141a22ac65b8081029e362421a86251c8e0e5c06c405780ae283206ec0910402024404d869f02c603dc06980f9061a047403d8a2f12ba101c18a813b01ba250421e8e57264e11bc67387cf0419058e048809b000215fc3b381a1022f045c0b141a1aa4a562c000958f00f625745178175087a3d9c72b846d0cf21f0417b842f285905de5b7810d164105563eb82e0826b2bac51d906e816b058c03d8b64813702e4048d127000101961ed83dd00e100060aa87e700ca1d0c009880d012203dc066811d027600040cf809b061a02d441f86e10fae32242838263026902d609d811d019a20343f3809b061a02d4099415580260554032c06501c3004c08e80f7025e076c06640b58276047436180d10e52092437087d71912141c417941a80cb0194009811d019a03dc048814702da37da032c013101a03dc066811d0276034c366811300ca04cc0d1831307260aac2c78de51bc2286450d40658026203409d811d019a03dc0cf87e70136044c06986cd061a024400085a3016a1a142c68147046237dc3068f410f2a019431b802d09a20e5446d8a31146e24e46f089331162374c50c831901c20e043db406590c234a45118a1d062e0c6449c928912ce01941a440ed8dce0f9a05ac2a7077a016c09b842b06c1026e18a807b087a2574517887d24b621ec55293270a9e0b4411882330669024600980cd012204740ee80f68123026c0948013023a067c06681770342000400980cd101a04a404d81770e86047409f80f703f6044c6758f6710f204cc18687c1016a2ff450e88790f8221f421a87190fce1b8486a82c3037e03ec19780a7026e088c8d983f100e206bc06c803707520ebc048409b8252004c08e819f101a04fc07b80cd027607ec089809b01a603b40d0ca2f196e060442f40ed81a6044c094880d027e04746d487c1034202d63c486e101d9026e366809b146228bc51b8de1196e22c450c8247071e) (q (ReplayFast.packedGroup 6 0x53c5914041887a10045068a1700b632dc458926d25e6332452c80568053006452a8b6502ee2c843188587141a282c455874f197638544c88c9d0826105482e86b12822035432d80350a4223bc24181648033012c118804b003201dc5c884ad00d1006600c804b0dd600a47928845141632741a7804100c255fa020cf8b1e8500a602580191e4a21145058c9d1d6a12b4a4787c32a550066025801100522f145bb80a516c63ebc18d801880530204058809517023ebc008869f0fce012c3758b2d00821774014404196de29b450e895b12a6010497992f100a9020605880e3012a012c06b87c12d1a28c46f288ab029e020206bc0010f3e1b6c27e832d10720e5c11e87670e2102c6008804b014b00042bf87670db61e7c05289a504fa124438884ab00e208f4b048397097e0d3400b82e702c50256115804a80c310f4030407796de55c45d5840100ee49249a6408d809610ec0084085852e2cba040cb8126ee58aa03cc7c30465012e025813100ce039c04f81c50e8e33ec422815d141632747b38e57016a19e40e387c1002a000415383bd07fa0ea41d1956b0b861e9466f86390111012e0258b990896012c5de8bc50e8e21145068d0116ee398c5058c090c4a01e203dc0012592010c2bf82a50dd2205488692d5100a07a203cc001178a1d1c3668b990bca2c6c07994630b920404871404b80962ed45b68a69295e4f8c030ccfb108a398c5068a1700b632dc45892f300af4b7c02ac52304e9012e0258a6d16de55c45c893e3003f10044228e63003e2834505805b00ee32dc64e840925e63fcc3ca864680971b343a38845141a284c5058a171a0232dc4ed8c9d1162353c02c965300aa012cac740558e8e21145058c9d0d9a284c4ed9653141a340465b80591a9e285c45880550097012c09c805703ce0bb402dc43d12e1015e5c68401087a4c9c128405580021d1c4228a0b193a1b3450989db2ca628346808cb700b2353c91b8b671d3a035417682a7082a32ec31292c929cd010e0c28000808319148b4402996de2d6c226831b193a302419c921319ce1154822401f880221147318a0d1416285c4b88643196e327445884091ece395c9938add08d9004e1d7856680070cec000c01301ee0104009880d0002004c097811d033e03dc0018029003e051c0b58305020603e405c8055145e28dc65b88b117fa18b492d84750f1210d40f081890792010a02ac013023a067c000801f000600a408180b90d3e03e40978147060a05ac08980f702763a7466d94170f6e088c50e8a2912ce22c492d8475086a078402a86850c62177c53b8f0c80ab0cbc001805710f219e4021c32f0db20154995817903be391c1fb8043072e1dec255861880af000c36c87c100a9007e01486eb0026044c000812f01ee04ec08e80030e3204cc0d186c3055624e46f2845d24ae25744ad8cb7193a2ff46c4841719b6505c00f40559ce614247bb83c500a30e5c10040298002038200fc79103322b12009cfa30026000c21f80508027004c00f81168027004c00f94aa8027007c02a8fa304ba015c009895d145e0a0c221887b0fde496a009c057003e097402a8fa300261bac0018719196e340c6c48bfd082e1e443f480290c6202c2014c02908220a0c22182c7020a25942d7864680af007c12e805b00ad015600f94ab0002015400f918508223e8c02d875700ea01e4524808c80b710447d18845197628345058a170c6e32dc6818c9d1162105c1c49327282e096202ac01f00aa09743ab840300aa007c12e87571645015600f84111f46000c4228cbb141a189465b8bfd0f12015402b882b0312062c0bc84590341015e02a8fa3108a283465b825d082e104465d8bfd0a461e246818389142e22c45058c9d1426398431288ab00060aac9939417086a096c02b8223127a13ac2ee8d0523522c9202bcb7d0312062c0bc81a080ab3e8c4228a0d00f655fc040401f9f46004c0818002800f18d431b826d02b609e2001c001000e047409d80f7033e04bc069880d031a1f0c00f80030266068c18983930d861ca427d887b010a2a942d48249061a319c312822501f203a405e8276803f001c07b8041000e000409780d3003e03e4257800702262034000812f01a61f0c08e819f01ee04ec02a8a23143a24e46f08c9d1be6505c39e8cdb0d8e055c0d283430daa035c4104055800e04740698001025e203418181130f8637e40cf80f70276320c916822309a2011c51889391bc237cc0ab81a50daa277a023d4170e7a336c3db401f800e2034000812f01a61f0c0c6825f022609840238a2f095e007a023cf730959007e2d180f7023a1a7c65b8d0317fa36243c486250db6007c7748235054e01ac100822500b656f41078332803f0474000812f01ee32dc5fe87911b12340c18187c3033e04ec32382b909a21634a7b89a3146237846f98157012a4f3c2f840078002001c00180130dd6011c0738b4d178a2f2c53e8b630e964f442088313141a284c5058a17036e32ec527814d196e39844ed8c091162105c5fe82570f22007c26882b91d8e240c3db823704a604848d44047808e015c003800303ba09ec00986eb04be1a7c02a8a6d17022d6c88f831315461b0c2f589391bca035c0c88d9500c2256a02ac41100061f0c3a593d1060633ec02a8a0f197628345098443088a190c3228cb71a06) (ReplayFast.packedGroup 6 0x8bc3d9848c805f00bc00a802f013e024c041907514163274073801901d60274046822d01350276000801901d603cc017809f0126020c83a8a0b193a039c19481110cfa32c411683bb21aa2a5a027c001077a0a9c964402f802200641e5810502322f94017804f14fa2ef412082df1712283450985870c62177465b896d13b6471c70a8c8302da1e540168bc506a218244bc86cd11de152c4c284810139013e5f280d5009e05b40658e14809f2f943188b2316fe2d445bc907508862042017c00102322f9408280110fce0064079813127c64ef40908a0d142629f45de8b3516c62f146808cb7198e276c36691151bda0d44027854d13de04e432f915d0fa608940174139800203cc1b985c922ba1274aba4131800203cc08c801100320ca43b0813127564e5c0674131800203cc19483732592125c959915d105e255c177412180022f9400c8329277a282c64e81212756198c32f841d05260fbca9982fb07ea1ff47ce817f07cd04860f8801882330414008801902020234a5580d581aa4f8cabe959f069e4ef470a8cbb082a28345098a0b0562276c64e86b105da585206ad3e30c6218d452c8b2316fe03f45c08f410c1a0352046c0011fde1f14160841f011904160008011003204dc02983bf078a4acc149885080a7000419480528197032c2ee93fc81972c8c3aa8b7e80a704dc02980ca820300043b0883f014204d422c917481d7000407982a7259217141ed83dd095201c48ae823902f60be2065c397006e08041d180ca80a7000409b829b27921ba495987a30a0100c60298a7080330064018957c81870ed459740b581260ed40754031800200645f283b90f8a3fbc16080c3034e090c07980b502920e4470f85c909c200c207bc74b284903d61df83c707560872072c21f0bba07aa05ac019016a2f92070c00101ca4da40a540dfac1e000205ac0b5003103261cf8196816b0e4400883b9011e55f2058c679085d023e000832701e61f147f780ab152e06e416082430422506c038882f054e07d42bf83870d82023c7464093876a020a03bc3c706a9019e3b38ec0803f15d43ec881c8033007c00c809300ce007c03b815d013e2fb45058c9d016a039a033c01f00ee057404f8bed1416302464e80e700ce02c40cb8f5f1ff2173c0d540b1803e006406380148127040c08b4077803e01dc08b4069800203cc195827680c31ac412c405b80020eb40ff40539936489200fc019003e040c02d805300ea283465b834f00c24334ac740538002006400f875d04fa040c02d80211f5e01d43d88a0b142e3024458806900a61e2408040538002006400f875d0db2574438884b5095608f403883972c1205c4441805301fe369a034c22106c5014e00c801f0206563a010c0010eba1b6441f80b1072e098c11e93791e0a09a200fc02100b60d3c034805304060dd43c5801e80a7008402d80f7108a461412a8bed26e5008600080691f5e016c029809301e6080c1ba8845141a282c6808cb7193a58c401086250f165af4912885f1fe608844718b76812701a47d7805b0192282c64e8c09028a008407a85e514ba024a029c001003201a402d82a7018a0cb41018375108a28345058cb7193a3024b1886252592054402980f50f163d8442f867907f20f8c1f0800f06ba0e8c47980be80d3038406f805b040621145068a0b196e3274034963081c3037c070810180b601d407bca0d196e03da00fc05b003e2dc207bd2f32b1d038606f878901c205d200fc05b17962edc5c98143003d03860008019098a1b8406f8327107e016c1dd826500ea4dfc7468a0d08be32dc08c81d52c620e2c31282630995037e000805b040621145068cb701be282c64e8d0101c2489442f83f90f8a0514a7490230bca13d45cc40e18032016c1018845141a32dcb1886250086098c372883f0f120384811878b05150386000832707760e1cb39838a81bf0064063c2a701631fd4000401b803636fa030cb8900c22d9204ac2031c29024e27a94e8810320fc198406189ea2e0a02dc07702ea024c03b805b002215fc3c48faf0f3e0204030809510b90206779879f0f1210bc33c958f25e64d3c04040938032033c008408f8126023c1f540959c2a288c50e8241115632747f9807280ef004403b8018811b00049d5837300e102065118bbd11560b7a03bc077019e00043eb86e10afe1d84a1387a31de64f944178c89055e0f9c8b0407780020a9c9f28ef3019d01a63188b8916ca59e45bc405b8032004402b805b02e9018631880c71711016e0008019064e20fc008876101420eec09a843703e604640a580e5099a245a02bc0010afe1d84a138327107e1b84644813504c6010c07d8089069a4eac77996751bb5012e000883f0ec21b843eb8c89122e0b0c13184cd057e03ec04484d50b89010612381828053000425b80f321b2172407d83ad207e0caa00cc0190262039c0e281db0032023400a40198002012c00c802900822f1453e8b7717961d2c4718e6316c618c45c480ab2a2101060148019008229b45b78bbf09ea082a020c0290032012c3758041087a33ec5388f2300c1010652a8b710e9633ec06f8303088a0352014c019009600a45e28b7700822e243188e630e9e2cd2020cb350e9e398c315843b176500a6025802900ee10ecacf40298fce006402586eb011a00a4020810d00ab)))) (q (q (ReplayFast.packedGroup 6 0x6c08280f30332032c00e80e701260464422800514161f040d681aa803b013c008401b803a006c017803e803b006c01780290405006e008869f00c601b400d815900de17741258b512a1e28345098cb71cc22c8c9728dc90a8a461a00dc06d00c6006c008802f003204140798be5108a38545068a130c4a32dc663814d0b92217c07d849d07f2069c034822512ae14d40bf83ef176e552c595812303aa085400e804913d901be036806300362d4c5bc839f00e501b607b94ab003201fc41f816b014201bc0d7806d21460252039c6311c2901be00d80f702b201bc2ee824b16fe03f410c8b2280df03dc0ac806300e62de2031c07f002200643c4806300ea1b64a5580f3010e01bc04d814a810f021c9d5812680eb00bc97d806380ea018c3c9801b005e02d404c824b0d0a2f942a08a0f141a03d43e58cb71906018204cc07500c6006c008869f024a2d4c1cf950f141622ac64e8098816b01d4031878b003601fc008869f024a00640798be5108a282c4558c9d0dc202d404c86851ee643543e080fb1ce6506a04ccb2516a6505c1828443013102d65c786851fc901d600c807f107e05ac050878900ea06bc04ad28326563bb203ac0f701ca018e00d802f1726056406188451416327407b8b5d23da2f2a00dc07f002200bc00c8105009e018c3a182030db2006c2a08a0d196e01d43c4885d10be18941fc80ef214501d63878711096a026c09c83c501de01c2031c011009e1a7c01780b517ca15045068a13196e39841a7809500c6385442f813d28ba004401780b517ca018c70a804f0a82283465b885f012a1a7c5098e61069e04f4916819b142e22c45058c9d08260ae420192e5060a1f2403a84ea81df05cc07781f5036104f60cd8b2305b6104c3234063812a018c008804f005e02d42a08a0d069e285c4588cb717ca006403f869f024a1e243c8879301ea04f459a8c83060a099c0c48609027206cc0bc88fb022207bc50f413d805e004402780b517ca150404a80f50bba1e2404a802f0022013c05a85411416327403f869f00322d4c2219417031206cc55e40f58f261e441a78a0b193a2de45c48b510886505c66d8e9d12e22b12031c09500c6004402780e5805e071c53140b5803201fc0088105006a028441f816b016a045c0d783970122051413195bd021a55ec1ef80f4816b006403f883f02d60714031c06328ba018c04a85dd00e72e3c52e807327e62c945fa8305141a284c5058a170c86191465b8e61193a22c478492e51b92505c3e4827300eb24640dd847280c70254008804f0d3e00bc52c80fd16462dfc03a8e15141a284c65b8e6110be3c2416d8062812b00bc008804f230901fe09e809500fe076c03f813d016a18c42ee93f31c2901fe017809500fe00640e6802f01ca025609e80b5003203cc04a80ab17ca385431280690b9212e409c409581e604f405a802f0032041407b809517ca18949de85c9141a284c24e8cb7198e217c1fc81a7044a14d45db8bb52a962d648ed8b2a827b00bc04240b5839600bc05a807f8a822f940ac847f295600bc03f834f16a22de45c08f8b038502d60e580b5003206bc28881d302b21e4c0ed945d2afa076c0ac802f00ea569c5068a0b196e32741a789190279076e0ac80fd16f22e045c486852ba9074e00c80b5039b06bc1338010839700a405a40f78022023400c40b5839600bc3c48019020a087c97d80f70d0a02d442280f3141e282c3e08c9d04de581c01a811883970044017804f01c9071e3c5937282b300bc8c240f7805e0564531408581ee0212030c845141632740304095805e2f9404a41c58f1206220b5c45902d506e608282a71071000615a8000836f141400041af891a0002050c0a10001069e6fe8000824f049c0004087810e0002055c0ab000100e601c80008007000c19241a184fa00020cfc3ed000106663e28000832b1ec40004089811200020c8c2690001062e1968000830b4f940004183a1ee00020bfc851000105deaeb800082e30a54000416ba2ea00020b1d3970001056e17c800082af3194000414fa7ce00020a6d2c90001052e8ae8000801f003c0004145a83200020a1c003083504e69598000826346c400041218006234208cca970001045e6df80008223388c00040f381e60002077c0ef000104361ad8000820b0ca400040d5883a0002065c41f000102761a98000813708fc0004091847a000201ac3bb000100be017803500ab00a408b401b80020eec00d4035805e00a4a558019005e00442bf809d00aa026c01486eb0fce00d4048409d8fae1d9c056403597ca049404e85dd006a053c5c840ad80021e7c36d921104fa58a201ac0030c62161c00c83cb141a22ac4c88cb712da00d204ecb230e9e2e02048c055005e006404d8be500521bac3f38845141632740488b5123da2de2048c003108a28344b68cb7132222ac09280190796161c31880358c224dec93682b1190609d401a85210a2e16d48b180ad1ff501560088019005e026c04880e300aa2e645e28a7d166a2d8c08681c30f82035a02ac0cb003200bc00880910afe026c5f2876700520274acf874f00a9032e00c802f002215fc04d8be50ece00a404e884480a70f14029409d8002285c4588a0b193a00645f2802f06520a0c2218ceb10f619e43e0842f0f6a207417b81af08da0fe4172409b8002) (ReplayFast.packedGroup 6 0x2034001816903024d3a001c001101a000c006801f000a03e401281130016003c36d86850c62161c37587e70ece15fc3d981a1015a01c43e081870d4a3dcc06d8413145e09d44b685170bf9009600280b8803f0004005800d101a0c34002801981f218c4278934c801b00340028026801b0004001880d061a001405c8147001a1f0472b8a311bca02940da400d800a000c05c80d7014a038a002d12700070004005800f101a034c06686cd00320f2c08980250b1a1a1400180f90c62051c3a48f410c1a045400f8005146228bc6698cb712da4dec6418f0d0bfa00b402e87b7130606f427b84c10bb10016005800f000218c408986850b1a034c6758e9d1fe60e5436389191302288c50e81a512ce3c3400685fc80070004012801901a6003c0008113101a1a142c683cb019a1b340a387490c1a001401f8f73012e28c45178a3502663784499896d21e237cc3908a190006043c046815f0216111c07481e5118d00fe00080cd000a044c40686850b1a1f0400d803f0c4a4eac06a87a5052605fc69e8153086a17fc9508ff28037041407980412756197c06a81630a0e0a4c0a78199003501060a680fb1eee142c04687fc800b000400580cd101a051c0898105027e18ac0b38041000a04c43e083f90ba900160008147020a0334079804102620464065800480830004007880d072200d409981a31aae378c55c403f8016010c78487c10f9a1f3c020803f10b90106005800f0c6e18d401f82b90081010e00081130d0a287464e90d500850106000800b01d2044c34287b70b96111c0f28107146a536446383f902a64f24021403f8f1209bc02140258032009401340398016003c32186450571009e00e80b8804b006400e80010032044c07580e90bc604fa006c0b70242003427b401fa0ba1f345188a2f1bc225b4013872080371e0c3fe80ec80330004005800f01a60334366880d061a10f40a387491e82183400d80e9022600643428ff3269e4d345188a370f2a18dc6f08161057228643db40198002006c02681470032033400f80f9054e0ef4215857f25aa0614779910d102e01ea00dc0010016051c00c869f061a03344068125003600d4089808f01f204b400fc00b001e0004089858501a61d24366880d022a1834186801f039e4d3466487cd0d1e288c5128a1d0cea06941908983064622fc0f184f90942122200fc0010016003c06987490d9a203408a81130c1a3d0432282b9003e1a3c34687b6803f003c005800101a61d24366880d022a3d04322826d12fe044c2c28f67146228bc2d68c2b1bc206948808a190646009427c943c8037002c00080d3028e183421e840102660e6c0da8097128637943e6894f12be129c75340198002003c005830d101a10f420080d3019a1b3409f80b9028e1d247a0860d003203a4842947b03da0ecc4af895d24d230ac65b82710bad00660058001061a203409f8383054e00560fd934d0c4a0532007c0010275002e08e8001801e005406e801502ea002c101800f002a013400c801b0001005e08291a5022233a41f0400f801e0214005400f801e002c3a1801500321b6c0d0879f0f66019c9088711061604e40388091003e05bc01c8017022211640a8401183b2037a007d3e30017003c00580150771002e00a800b01ba004201bc117072e098c0ab402f82720414017403187ba0f341f14011802a544400a801102e900be08883ef02e60932008c015051200bc4228a0b193a50445098e61141a32dc00580152046004403c84ad29ee030452e8060805f00bc893800a803b014c06a8105026e113c029400b8016003e00a8040801700bc2d1800b002a003c018801d2a2100c600c81050dc2005441f907d0536098c0408533017a02740d4401d803a00541d28845141a3404018902302fa00541d2821903ae2c7a007c01900161b8400a80c7006e0e944228a0d196e217c1fc8019002a04140a8800f12ae511416b8787074605c201bc6e103720a9c06381050f1207149418179006e0f741ed8139023e01c201bc0d9006e33a41d18176803b00540ba801900160054000804d0037006c37087d70a0e4eac02182cb0a15006e09486e1003200543b0804b02aa054400d400180020062005c015003a00540ba8019002a0134008800b02a200fc312804900371e8c0b8400b8032000400a83b9277a00445068d0112da0134082800b008a32ec3c483f900924eac14982d703520fd436588330dce1ba40db819f0fb2054c05f82250f061714277849d0c061beca4c400b86ca0064000801507724ef400d8a0d1a02353c00540498afe010c137919103a2122a005c6370c6a189465b8d010b46005400c83cb0516010c36681fd00b213444b98593130a048400584a527b21bec3c4822504de04ac05e4001820a0a9c0538137027205fc1f88957001e04341bc8000807f00540a883b9003204140228cbb0f120fe40db92ab2a66255c007402f802a05d200ec0a30bca087a00dc289002b00bc00d815d002a1d5c041401580360154017801b02ba020c00a80c9108a285c4588a0b1426398400e82131b9215140928c9d060a06ac0cb80e7045a505c74e8d5703260834239401d8036020c01780150192211450b88b1013e05743c6878f045a006c017815d060a067400c83cb28a6064c0a14015803600740558014803b006c00a8019006a)) (q (ReplayFast.packedGroup 5 0xbc1df801b0f824cac71383f90909006e003802f077e04143708eb11eee0a6402840178172003600380050016000400a8105019a1e2c0a386e10372031c0758113026603a41d0800d034605442f189af053604fc1fc94450f020b540b8401580060014000800b002a0c3440680cd0f16080c0a38149087a534c2008305144a28a473088b11b9211c42b481e10172022c9a74015800a002c000830d101a033400a843d29a6287464e84c6802b001c000800b061a203406382a703ee005c074804f0029005e00180070002002c002800f02260a9c06381330b4603343c58203028e04241d08ff90392250c6f2813f1a0232dc51883bd10ba217c6008f5f1d3e170c10484eb0cf2034441288a701760f82006c007018a02240bd801702b60192003c001000a034c0038133028e094c1cd84af101a068c3e189d90e65001e000800501a620343e1801b01f2001c0a38305101e27d44f98cb7193a12bc005800f000a000406987c3245a0c0c68e84150572011c08940078002002c0078005003603e4003869f01a620343e1800d0f121e4c0a384af060a044c2c2801f004a18c43428f730d4a12ec5178a33082a25b473085fd0a7e0502012c00104ce01ac0e0802e803f0004005800f000a0c14406830d039e100421e8e570c8a00e45198a3711f23984458814108da11c403e837c80370014000800701a6203400684ad028e006c1f98112803712dc3c4805a800f02e4003800d800600040c640078052059a002c003000204ba001c001001600140018007001a006c07c880d0346044c0b686b2803b000400580f919d610e4517400d80020074002817501720034406401d800a000c0b680b8803700140ba8007000605b4000800b000615fc406801d019e0c3477980b1269d0036000800b00061d840ca883f006a02840808437026a0c340f980e126b613341af4007817200160018103000200140748003101a001c00681331e8e068c08986850b1a04248f68a311bca334c3b0836f0bb2092425e8032800f001c00e801a802f00040d182a7101a007c0bd8016803f002c15383f90272536433c80310075006e000800b001e203400280e9019a168c18680070d3e100421e800d0266044c6ce89431bca32dc4a78a3125e63c246648ea71fe61e540c78646801b001c02b8002800f059c002c007000a013c00187d70035001e000800b001e0014027880d019a0c34200843d001a04cc0fb81130d0a38d48f6934d269e1b3c3688a2f0f2e253c003400d800a00d40474005801600044068003027e04a4006862b0cfa0014099818126c9001600281010005003607580058002002c1868129027e) (q (ReplayFast.packedGroup 4 0x1c0098011001a000c13583e9000e0034941883f00061d74ae88347096a12ac22c81390045004e003810300050046003800d020a000c01b80110f52428c09c802f02e646949e4817f19d20e5c3ba821a8023001c006818902f2041400186e10eba57440d08711096a12ac0388091005e0e5c008400d800a002c0078001061a000c0a3880d001a04cc0fb844d073610041828f07049e44a44af895d12b60a1c6f28cb7129e32749f88dcd24123a9c673845501fe09240a980b305e206440f180f901f611dc0c5808911050036000830d0002002c003880d0006040c00c802080070014007800b0002003407c8003101a046c066400d801e00140058001000e000c0098015020a203406681470dc2168c0898685115a0032009c001000a002c0078015101a03343c581470cfa507c5178013007a03e2009c0070002203433e81050dc2044c006cff321aa41f441f81a280070004002800b002a04140668147001a005c00d843500260e6c4d783f9000601dca99801f12ae0a4c14d815103060f140784003800e1f8c001401f80260414a99802b003d000e0038003020a1b849418299234a02a43c3817b0746017c057401f8006052403b8a3d08c1004e000800708ae070403b84cf0fc215cc009401b8006000400380050016051c1828203019a) (ReplayFast.packedGroup 2 0x40058007001e001400683cb00061bac0a386e1101a0c1408980110d0a005409981a3073647b45178a37196e25b4458819325e2004c07c801d0c6248b43e0932b1e1a182400481b311de0c7c0b240158002002c08980110b1a2034342800d0006004c07c80150f121ea435981bf027210d40a98110802b))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471306 : (runProg 6 (evenMask 217) (s2471306,get4 s2471306 0) p2471306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h64 h84 h100 h107 h117 h122 h125 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471306 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2888,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3835,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1485 32),(R Z2300 u61 61)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z975,Z3939,Z975,Z975⟩,(R u1 Z1653 1),Z2390⟩,⟨⟨Z477,Z3489,Z477,Z477⟩,⟨Z1176,(R Z4015 u84 84),Z1176,Z1176⟩,Z1883,Z2568⟩,⟨⟨(R Z630 u69 69),Z3663,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1366,Z4117,Z1366,Z1366⟩,Z2061,(R (R u117 Z2748 117) u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2910,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z837 65),Z3875,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1514,(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3324,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),(R Z3959 u107 107),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1701,(R u44 Z2436 44)⟩,⟨⟨(R Z525 u107 107),Z3522,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1234 57),(R Z4034 u84 84),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1924 6),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3725,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1383,Z4136,Z1383,Z1383⟩,(R Z2112 u107 107),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3050 u107 107) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z892 u84 84),Z3901,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u32 Z1540 32),Z2345⟩,⟨⟨(R u65 Z402 65),Z3375,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1100 70),(R Z3977 u127 127),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1760,(R Z2483 u108 108)⟩,⟨⟨Z564,Z3572,Z564,Z564⟩,⟨(R Z1291 u58 58),Z4055,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1965 7),Z2646⟩,⟨⟨(R u7 Z701 7),Z3762,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1417,Z4155,Z1417,Z1417⟩,(R Z2165 u108 108),Z2806⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,Z3921,Z937,Z937⟩,(R (R Z1585 u96 96) u127 127),Z2367⟩,⟨⟨Z443,Z3424,Z443,Z443⟩,⟨(R u71 Z1139 71),Z3997,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1838 100),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z596,Z3617,Z596,Z596⟩,⟨(R Z1320 u122 122),Z4075,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2002 71),(R u100 Z2679 100)⟩,⟨⟨Z739,Z3810,Z739,Z739⟩,Z1459,(R u44 Z2229 44),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2892,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),Z3854,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,Z2304⟩,⟨⟨(R u71 Z308 71),Z3304,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3943,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1661,Z2396⟩,⟨⟨Z484,Z3500,Z484,Z484⟩,⟨Z1193,Z4021,Z1193,Z1193⟩,(R u117 Z1890 117),Z2580⟩,⟨⟨(R u6 Z635 6),Z3689,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1371,(R Z4122 u127 127),Z1371,Z1371⟩,(R u57 Z2072 57),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z849,Z3879,Z849,Z849⟩,Z1526,Z2331⟩,⟨⟨Z368,Z3331,Z368,Z368⟩,⟨(R u6 Z1071 6),Z3963,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1721 100),Z2444⟩,⟨⟨(R u44 Z531 44),Z3548,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u121 Z1249 121),(R Z4040 u84 84),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1938 70),Z2623⟩,⟨⟨(R u70 Z674 70),Z3735,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u32 Z1387 32),Z4140,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2124,(R u117 Z2785 117)⟩⟩,⟨⟨⟨Z141,Z3085,Z141,Z141⟩,⟨Z898,(R Z3905 u84 84),Z898,Z898⟩,Z1545,Z2354⟩,⟨⟨(R u65 Z409 65),Z3382,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1110,(R Z3981 u84 84),Z1110,Z1110⟩,(R Z1771 u36 36),(R Z2487 u108 108)⟩,⟨⟨(R Z575 u108 108),Z3578,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1295 u58 58),Z4060,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1974 7),Z2651⟩,⟨⟨Z709,Z3773,Z709,Z709⟩,⟨(R (R Z1427 u84 84) u96 96),Z4163,(R (R Z1427 u84 84) u96 96),(R (R Z1427 u84 84) u96 96)⟩,(R (R Z2169 u108 108) u122 122),Z2814⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3199,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z947 u84 84),Z3925,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u32 Z1598 32),Z2372⟩,⟨⟨Z453,Z3441,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4001,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R u100 Z1849 100) u108 108),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z607,Z3623,Z607,Z607⟩,⟨(R Z1344 u59 59),Z4081,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2011,(R u100 Z2687 100)⟩,⟨⟨(R u32 Z751 32),Z3818,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1466,(R u44 Z2236 44),Z2860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2899,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3861,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1494 32),Z2311⟩,⟨⟨(R u71 Z312 71),(R (R Z3314 u96 96) u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1037 117),Z3947,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u65 Z1676 65),Z2404⟩,⟨⟨Z495,Z3508,Z495,Z495⟩,⟨Z1216,Z4025,Z1216,Z1216⟩,Z1905,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3708,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1375,(R Z4126 u107 107),Z1375,Z1375⟩,(R u57 Z2080 57),Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2938 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z860,Z3883,Z860,Z860⟩,(R Z1531 u96 96),Z2335⟩,⟨⟨(R u1 Z377 1),Z3339,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z3967,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,(R u44 Z2453 44)⟩,⟨⟨Z538,Z3559,Z538,Z538⟩,⟨(R u121 Z1257 121),(R Z4045 u84 84),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1946 70),Z2627⟩,⟨⟨Z682,Z3746,Z682,Z682⟩,⟨Z1391,Z4145,Z1391,Z1391⟩,(R u44 Z2132 44),Z2790⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3100 u122 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z905,Z3909,Z905,Z905⟩,Z1550,Z2358⟩,⟨⟨Z421,Z3388,Z421,Z421⟩,⟨(R u7 Z1120 7),Z3985,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1784,(R u57 Z2497 57)⟩,⟨⟨(R Z579 u108 108),Z3593,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1301,Z4066,Z1301,Z1301⟩,Z1979,Z2658⟩,⟨⟨(R u71 Z721 71),Z3780,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1450 u61 61),(R Z4167 u127 127),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u44 Z2179 44),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3207 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z953,Z3931,Z953,Z953⟩,(R (R u32 Z1611 32) u64 64),Z2378⟩,⟨⟨Z460,Z3447,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4007,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1853,Z2548⟩,⟨⟨Z613,Z3633,Z613,Z613⟩,⟨(R Z1348 u59 59),Z4086,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z2034 u36 36),(R u117 Z2730 117)⟩,⟨⟨Z769,Z3825,Z769,Z769⟩,(R Z1477 u125 125),(R u44 (R Z2249 u36 36) 44),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2906,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2320⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3319,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1045 117),Z3951,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u65 Z1684 65),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z506,Z3515,Z506,Z506⟩,⟨(R u57 Z1226 57),Z4030,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1918 6),Z2594⟩,⟨⟨(R u6 Z651 6),Z3718,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1379,(R (R Z4131 u107 107) u127 127),Z1379,Z1379⟩,(R u121 Z2098 121),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z3895,Z876,Z876⟩,(R u32 Z1536 32),Z2340⟩,⟨⟨(R u1 Z386 1),Z3353,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z3973,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1736,Z2471⟩,⟨⟨Z548,Z3566,Z548,Z548⟩,⟨Z1263,Z4049,Z1263,Z1263⟩,(R u70 Z1951 70),Z2641⟩,⟨⟨(R u7 Z694 7),Z3757,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1395,Z4150,Z1395,Z1395⟩,Z2150,Z2794⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3158,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z919,Z3917,Z919,Z919⟩,Z1572,Z2362⟩,⟨⟨Z433,Z3413,Z433,Z433⟩,⟨(R u7 Z1127 7),Z3993,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1829 100),(R u121 Z2516 121)⟩,⟨⟨Z586,Z3613,Z586,Z586⟩,⟨Z1312,Z4070,Z1312,Z1312⟩,(R u71 Z1994 71),Z2674⟩,⟨⟨(R u71 Z729 71),Z3787,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1454 u61 61),(R Z2196 u59 59),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z966,Z3935,Z966,Z966⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨Z469,Z3470,Z469,Z469⟩,⟨(R u32 Z1168 32),Z4011,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R (R Z1876 u5 5) u53 53),(R Z2563 u58 58)⟩,⟨⟨Z622,Z3644,Z622,Z622⟩,⟨Z1355,(R Z4113 u107 107),Z1355,Z1355⟩,(R u100 Z2048 100),(R u117 Z2739 117)⟩,⟨⟨(R Z789 u96 96),Z3829,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1481,Z2283,(R Z2884 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2889,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z800 1),Z3837,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1486,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z301 71),(R (R Z3237 u59 59) u61 61),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z976,Z3940,Z976,Z976⟩,(R u1 Z1655 1),Z2392⟩,⟨⟨Z478,Z3491,Z478,Z478⟩,⟨(R u32 Z1178 32),Z4016,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u117 Z1884 117),Z2570⟩,⟨⟨(R Z631 u69 69),Z3670,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1367,Z4119,Z1367,Z1367⟩,Z2064,(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z840,Z3876,Z840,Z840⟩,Z1516,(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3325,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),(R Z3960 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1710,Z2437⟩,⟨⟨(R Z526 u107 107),Z3524,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u57 Z1235 57),(R Z4037 u84 84),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1925 6),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3726,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1384,Z4137,Z1384,Z1384⟩,Z2117,(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z894 u84 84),Z3902,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u32 Z1541 32),Z2346⟩,⟨⟨(R u65 Z403 65),Z3376,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1102 70),(R Z3978 u127 127),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1763,(R Z2484 u108 108)⟩,⟨⟨Z565,Z3574,Z565,Z565⟩,⟨(R Z1292 u58 58),Z4056,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1967 7),Z2647⟩,⟨⟨(R u7 Z703 7),Z3763,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1422 u84 84) u96 96),Z4156,(R (R Z1422 u84 84) u96 96),(R (R Z1422 u84 84) u96 96)⟩,(R (R Z2166 u108 108) u122 122),Z2811⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3183 u58 58) u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z939,Z3922,Z939,Z939⟩,(R Z1586 u127 127),Z2368⟩,⟨⟨Z448,Z3425,Z448,Z448⟩,⟨(R u71 Z1142 71),Z3998,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1841 100),(R u121 Z2528 121)⟩,⟨⟨Z599,Z3618,Z599,Z599⟩,⟨(R Z1321 u122 122),(R Z4076 u127 127),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2003 71),(R u100 Z2681 100)⟩,⟨⟨(R u32 Z742 32),Z3811,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1460,(R u44 Z2230 44),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2893,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z808 1),Z3858,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,Z2306⟩,⟨⟨(R u71 Z309 71),Z3307,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3944,Z1032,Z1032⟩,(R u65 Z1670 65),Z2398⟩,⟨⟨Z487,Z3501,Z487,Z487⟩,⟨(R (R Z1210 u84 84) u96 96),(R Z4022 u107 107),(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u117 Z1892 117),Z2583⟩,⟨⟨(R u6 Z638 6),Z3690,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1372,(R Z4123 u107 107),Z1372,Z1372⟩,(R u57 Z2074 57),Z2764⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z854,Z3880,Z854,Z854⟩,(R Z1528 u96 96),Z2332⟩,⟨⟨(R u1 Z370 1),Z3333,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z3964,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1722 100),(R u44 Z2446 44)⟩,⟨⟨Z532,Z3550,Z532,Z532⟩,⟨(R u121 Z1251 121),(R Z4041 u84 84),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1940 70),Z2624⟩,⟨⟨(R u70 Z676 70),Z3737,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1388 32),Z4141,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2126,(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3087,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z900,(R Z3906 u84 84),Z900,Z900⟩,Z1546,Z2355⟩,⟨⟨(R u65 Z411 65),Z3384,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),(R Z3982 u84 84),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1773 100),Z2488⟩,⟨⟨(R Z576 u108 108),Z3579,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1296,Z4061,Z1296,Z1296⟩,(R u7 Z1976 7),Z2652⟩,⟨⟨(R u71 Z714 71),Z3775,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1428,(R Z4164 u127 127),Z1428,Z1428⟩,(R u44 Z2174 44),Z2815⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3200,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z948 u84 84),Z3926,(R Z948 u84 84),(R Z948 u84 84)⟩,(R u32 Z1601 32),Z2374⟩,⟨⟨Z454,Z3443,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4002,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R u100 Z1850 100) u108 108),Z2541⟩,⟨⟨Z609,Z3625,Z609,Z609⟩,⟨(R Z1345 u59 59),Z4082,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2019,(R u100 Z2690 100)⟩,⟨⟨(R u32 Z755 32),Z3820,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1468,(R u44 Z2239 44),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2900,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3862,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1496 32),Z2313⟩,⟨⟨(R u71 Z313 71),(R (R Z3315 u96 96) u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1039 117),Z3948,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1679 65),Z2410⟩,⟨⟨Z496,Z3509,Z496,Z496⟩,⟨(R u57 Z1220 57),Z4026,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1912 6),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3710,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u32 Z1376 32),(R Z4128 u107 107),(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u57 Z2081 57),Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z2942 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z863,Z3884,Z863,Z863⟩,(R Z1533 u96 96),Z2336⟩,⟨⟨(R u1 Z379 1),Z3341,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3968,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1730 100),(R Z2459 u64 64)⟩,⟨⟨(R u44 Z540 44),Z3560,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1258 121),(R Z4046 u84 84),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1947 70),Z2629⟩,⟨⟨Z686,Z3749,Z686,Z686⟩,⟨(R u32 Z1392 32),(R Z4146 u127 127),(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2135,Z2791⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3101 u108 108) u122 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z907,Z3910,Z907,Z907⟩,Z1552,Z2359⟩,⟨⟨Z424,Z3390,Z424,Z424⟩,⟨(R u7 Z1122 7),Z3986,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1798 u107 107),(R u57 Z2502 57)⟩,⟨⟨Z580,Z3595,Z580,Z580⟩,⟨Z1306,(R Z4067 u107 107),Z1306,Z1306⟩,(R u71 Z1988 71),Z2660⟩,⟨⟨(R u71 Z723 71),Z3783,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1451 u61 61),Z2181,(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3209 u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z957,Z3932,Z957,Z957⟩,(R (R u32 Z1612 32) u64 64),Z2379⟩,⟨⟨Z463,Z3465,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4008,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1857,Z2551⟩,⟨⟨Z616,Z3635,Z616,Z616⟩,⟨Z1350,Z4087,Z1350,Z1350⟩,(R u100 Z2042 100),(R u117 Z2733 117)⟩,⟨⟨Z772,Z3826,Z772,Z772⟩,(R Z1478 u125 125),Z2276,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2907,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z832 65),Z3868,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1506,(R Z2323 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3320,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1048 117),Z3952,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1687,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z512,Z3517,Z512,Z512⟩,⟨(R u57 Z1229 57),(R Z4031 u127 127),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1920 6),Z2606⟩,⟨⟨(R u6 Z653 6),Z3719,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u32 Z1380 32),Z4132,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u121 Z2100 121),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z3027 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z3896,Z878,Z878⟩,(R u32 Z1537 32),Z2341⟩,⟨⟨Z391,Z3357,Z391,Z391⟩,⟨(R u70 Z1095 70),Z3974,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1744,Z2475⟩,⟨⟨Z554,Z3568,Z554,Z554⟩,⟨Z1269,Z4052,Z1269,Z1269⟩,Z1952,Z2642⟩,⟨⟨(R u7 Z695 7),Z3758,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1404,Z4151,Z1404,Z1404⟩,Z2152,Z2796⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3178,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z921,Z3918,Z921,Z921⟩,(R (R Z1582 u96 96) u127 127),Z2363⟩,⟨⟨Z437,Z3415,Z437,Z437⟩,⟨(R u7 Z1129 7),Z3994,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1831 100),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z590,Z3614,Z590,Z590⟩,⟨(R Z1317 u122 122),Z4071,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1997 71),Z2675⟩,⟨⟨(R u71 Z730 71),Z3789,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1455,(R u44 Z2224 44),(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z972,Z3936,Z972,Z972⟩,(R u1 Z1647 1),Z2383⟩,⟨⟨Z471,Z3472,Z471,Z471⟩,⟨Z1170,Z4012,Z1170,Z1170⟩,Z1879,(R Z2565 u58 58)⟩,⟨⟨Z625,Z3645,Z625,Z625⟩,⟨Z1356,Z4114,Z1356,Z1356⟩,(R u100 Z2049 100),(R u117 Z2742 117)⟩,⟨⟨(R Z790 u96 96),Z3830,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1482 32),Z2289,(R Z2885 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2890,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z802 1),Z3839,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z302 71),Z3301,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z977,Z3941,Z977,Z977⟩,(R u1 Z1656 1),Z2394⟩,⟨⟨Z480,Z3495,Z480,Z480⟩,⟨(R u32 Z1181 32),Z4017,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u117 Z1886 117),Z2571⟩,⟨⟨(R Z632 u69 69),Z3672,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1369,Z4120,Z1369,Z1369⟩,(R u57 Z2067 57),(R (R u117 Z2751 117) u125 125)⟩⟩,⟨⟨⟨Z35,(R u57 Z2926 57),Z35,Z35⟩,⟨Z845,Z3877,Z845,Z845⟩,Z1517,Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3327,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3961,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1715 u36 36),Z2439⟩,⟨⟨Z527,Z3543,Z527,Z527⟩,⟨Z1237,(R (R Z4038 u84 84) u107 107),Z1237,Z1237⟩,Z1926,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3727,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1385,Z4138,Z1385,Z1385⟩,(R u44 Z2119 44),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z895 u84 84),Z3903,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u32 Z1543 32),Z2348⟩,⟨⟨(R u65 Z405 65),Z3378,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z3979,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1768 u36 36),Z2485⟩,⟨⟨Z567,Z3575,Z567,Z567⟩,⟨(R Z1293 u58 58),Z4057,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1968 7),Z2648⟩,⟨⟨(R u7 Z704 7),Z3765,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1423 u84 84) u96 96),(R Z4157 u127 127),(R (R Z1423 u84 84) u96 96),(R (R Z1423 u84 84) u96 96)⟩,(R (R Z2167 u108 108) u122 122),Z2812⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3184 u58 58) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z942,Z3923,Z942,Z942⟩,(R u32 Z1589 32),Z2369⟩,⟨⟨Z450,Z3427,Z450,Z450⟩,⟨(R u71 Z1144 71),Z3999,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R u100 Z1846 100) u108 108),(R u121 Z2529 121)⟩,⟨⟨(R Z601 u5 5),Z3619,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4079,Z1322,Z1322⟩,(R u71 Z2004 71),Z2684⟩,⟨⟨(R u32 Z745 32),Z3816,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1462,(R u44 Z2233 44),(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2896,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z809 1),Z3859,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1492 32),Z2307⟩,⟨⟨(R u71 Z310 71),(R (R Z3312 u96 96) u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u117 Z1034 117),(R Z3945 u84 84),(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u65 Z1673 65),Z2399⟩,⟨⟨Z490,Z3505,Z490,Z490⟩,⟨(R Z1212 u84 84),Z4023,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u117 Z1895 117),Z2586⟩,⟨⟨(R u6 Z641 6),Z3691,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1373,(R Z4124 u107 107),Z1373,Z1373⟩,(R u57 Z2076 57),Z2765⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2936 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z856,Z3881,Z856,Z856⟩,(R Z1529 u96 96),Z2333⟩,⟨⟨(R u1 Z373 1),Z3335,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z3965,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,(R u44 Z2448 44)⟩,⟨⟨(R u44 Z534 44),Z3553,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u121 Z1252 121),(R Z4042 u84 84),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1941 70),Z2625⟩,⟨⟨(R u70 Z677 70),Z3739,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1389,Z4143,Z1389,Z1389⟩,(R u44 Z2128 44),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3096,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z902,Z3907,Z902,Z902⟩,Z1547,Z2356⟩,⟨⟨(R u65 Z412 65),Z3385,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1116 7),Z3983,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1775 100),(R u57 Z2490 57)⟩,⟨⟨(R Z577 u108 108),Z3589,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1297,(R Z4062 u127 127),Z1297,Z1297⟩,(R u7 Z1977 7),Z2654⟩,⟨⟨(R u71 Z717 71),Z3776,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1429,Z4165,Z1429,Z1429⟩,(R u44 Z2175 44),Z2823⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3205 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z949 u84 84),Z3927,(R Z949 u84 84),(R Z949 u84 84)⟩,(R (R u32 Z1609 32) u64 64),Z2376⟩,⟨⟨Z457,Z3445,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4003,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R u100 Z1851 100) u108 108),Z2542⟩,⟨⟨Z610,Z3627,Z610,Z610⟩,⟨(R Z1346 u59 59),Z4083,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2025,(R Z2695 u84 84)⟩,⟨⟨(R u32 Z758 32),Z3823,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1471,(R u44 Z2242 44),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2902,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z826 65),Z3863,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1497 32),Z2315⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3317,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3949,Z1041,Z1041⟩,(R u65 Z1681 65),Z2412⟩,⟨⟨Z501,Z3510,Z501,Z501⟩,⟨(R u57 Z1223 57),Z4028,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1914 6),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3713,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1377,(R Z4129 u107 107),Z1377,Z1377⟩,(R u57 Z2083 57),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2943 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z866,Z3885,Z866,Z866⟩,Z1534,Z2337⟩,⟨⟨(R u1 Z383 1),Z3351,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z3971,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1731 100),Z2464⟩,⟨⟨(R u44 Z542 44),Z3563,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u121 Z1260 121),(R (R Z4047 u84 84) u127 127),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1949 70),Z2638⟩,⟨⟨(R u7 Z688 7),Z3754,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u32 Z1393 32),Z4147,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R Z2142 u58 58),Z2792⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3102 u108 108) u122 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z913,Z3911,Z913,Z913⟩,Z1553,Z2360⟩,⟨⟨Z427,Z3403,Z427,Z427⟩,⟨(R u7 Z1124 7),Z3987,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1826 100),(R u57 Z2503 57)⟩,⟨⟨Z583,Z3596,Z583,Z583⟩,⟨Z1307,Z4068,Z1307,Z1307⟩,(R u71 Z1991 71),Z2662⟩,⟨⟨(R u71 Z726 71),Z3784,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1452 u61 61),Z2183,(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3210 u122 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z962,Z3933,Z962,Z962⟩,(R (R u32 Z1613 32) u64 64),Z2380⟩,⟨⟨Z466,Z3467,Z466,Z466⟩,⟨Z1158,Z4009,Z1158,Z1158⟩,Z1863,Z2560⟩,⟨⟨Z618,Z3639,Z618,Z618⟩,⟨Z1353,Z4088,Z1353,Z1353⟩,(R u100 Z2043 100),(R u117 Z2736 117)⟩,⟨⟨Z778,Z3827,Z778,Z778⟩,(R Z1479 u125 125),Z2278,Z2882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2908,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z834 65),Z3873,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1512,(R Z2325 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3321,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3957,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R Z522 u107 107),Z3519,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1231 57),(R Z4032 u84 84),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1921 6),Z2607⟩,⟨⟨(R u70 Z661 70),Z3721,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u32 Z1381 32),Z4133,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u121 Z2107 121),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z3029 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,Z3897,Z880,Z880⟩,(R u32 Z1538 32),Z2342⟩,⟨⟨(R u65 Z396 65),Z3372,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z3975,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,Z2481⟩,⟨⟨Z555,Z3569,Z555,Z555⟩,⟨Z1275,(R Z4053 u107 107),Z1275,Z1275⟩,Z1958,Z2643⟩,⟨⟨(R u7 Z697 7),Z3759,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1405,(R Z4152 u127 127),Z1405,Z1405⟩,Z2161,Z2797⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z924,(R Z3919 u107 107),Z924,Z924⟩,(R (R Z1583 u96 96) u127 127),Z2365⟩,⟨⟨Z440,Z3417,Z440,Z440⟩,⟨(R u7 Z1130 7),(R Z3995 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1832 100),(R u121 Z2522 121)⟩,⟨⟨Z592,Z3615,Z592,Z592⟩,⟨(R Z1318 u122 122),Z4073,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1999 71),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z732 71),Z3791,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1456,(R u44 Z2226 44),Z2838⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z973,(R Z3937 u127 127),Z973,Z973⟩,(R u1 Z1649 1),Z2385⟩,⟨⟨Z472,Z3473,Z472,Z472⟩,⟨(R u32 Z1172 32),(R Z4013 u127 127),(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1880,(R Z2566 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3651,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1357,Z4115,Z1357,Z1357⟩,Z2051,(R u117 Z2745 117)⟩,⟨⟨Z792,Z3832,Z792,Z792⟩,(R u32 Z1483 32),(R Z2297 u61 61),Z2886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2891,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z804 1),Z3841,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,Z2303⟩,⟨⟨(R u71 Z303 71),Z3302,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3942,Z1004,Z1004⟩,(R u1 Z1659 1),Z2395⟩,⟨⟨Z481,Z3498,Z481,Z481⟩,⟨Z1186,Z4018,Z1186,Z1186⟩,Z1889,Z2579⟩,⟨⟨Z633,Z3684,Z633,Z633⟩,⟨Z1370,Z4121,Z1370,Z1370⟩,(R u57 Z2070 57),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z847,Z3878,Z847,Z847⟩,Z1525,Z2330⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3328,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z3962,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1720 100),(R u44 Z2442 44)⟩,⟨⟨Z528,Z3545,Z528,Z528⟩,⟨(R u121 Z1246 121),(R Z4039 u84 84),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1935 70),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3733,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u32 Z1386 32),(R Z4139 u127 127),(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u44 Z2121 44),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3083,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z897 u84 84),Z3904,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u32 Z1544 32),Z2351⟩,⟨⟨(R u65 Z408 65),Z3380,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1105,Z3980,Z1105,Z1105⟩,(R Z1769 u36 36),(R Z2486 u108 108)⟩,⟨⟨Z570,Z3577,Z570,Z570⟩,⟨(R Z1294 u58 58),Z4059,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1971 7),Z2649⟩,⟨⟨(R u7 Z706 7),Z3767,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1426 u84 84) u96 96),Z4162,(R (R Z1426 u84 84) u96 96),(R (R Z1426 u84 84) u96 96)⟩,(R Z2168 u122 122),Z2813⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3198,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z945 u84 84),Z3924,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u32 Z1590 32),Z2371⟩,⟨⟨Z451,Z3437,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4000,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R u100 Z1847 100) u108 108),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R Z602 u5 5),Z3620,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1324,(R Z4080 u107 107),Z1324,Z1324⟩,Z2005,(R u100 Z2685 100)⟩,⟨⟨(R u32 Z749 32),Z3817,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1465,(R u44 Z2235 44),Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z811 1),Z3860,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1493 32),Z2309⟩,⟨⟨(R u71 Z311 71),(R (R Z3313 u96 96) u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,(R Z3946 u84 84),Z1035,Z1035⟩,(R u65 Z1675 65),Z2401⟩,⟨⟨Z493,Z3506,Z493,Z493⟩,⟨(R (R Z1214 u84 84) u96 96),Z4024,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R Z1900 u69 69),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3696,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1374,(R Z4125 u107 107),Z1374,Z1374⟩,(R u57 Z2078 57),Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2937 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z858,Z3882,Z858,Z858⟩,(R Z1530 u96 96),Z2334⟩,⟨⟨(R u1 Z376 1),Z3337,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z3966,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,Z2450⟩,⟨⟨(R u44 Z537 44),Z3557,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u121 Z1255 121),(R Z4044 u84 84),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1944 70),Z2626⟩,⟨⟨(R u70 Z679 70),Z3742,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1390,Z4144,Z1390,Z1390⟩,(R u44 Z2130 44),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3099 u108 108) u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z903,Z3908,Z903,Z903⟩,Z1549,Z2357⟩,⟨⟨Z417,Z3386,Z417,Z417⟩,⟨(R u7 Z1118 7),Z3984,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1778 100),(R u57 Z2496 57)⟩,⟨⟨(R Z578 u108 108),Z3591,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1298,Z4063,Z1298,Z1298⟩,(R u7 Z1978 7),Z2656⟩,⟨⟨(R u71 Z720 71),Z3778,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1440,(R Z4166 u127 127),Z1440,Z1440⟩,(R u44 Z2177 44),Z2824⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3206 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z952,Z3928,Z952,Z952⟩,(R (R u32 Z1610 32) u64 64),Z2377⟩,⟨⟨Z459,Z3446,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4004,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,Z2545⟩,⟨⟨Z612,Z3632,Z612,Z612⟩,⟨(R Z1347 u59 59),Z4084,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z2033 u36 36),(R u117 Z2729 117)⟩,⟨⟨Z761,Z3824,Z761,Z761⟩,(R Z1476 u125 125),(R u44 (R Z2245 u36 36) 44),Z2866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2903,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z828 65),Z3864,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,Z2317⟩,⟨⟨Z315,Z3318,Z315,Z315⟩,⟨(R u117 Z1043 117),Z3950,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u65 Z1682 65),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z503,Z3512,Z503,Z503⟩,⟨(R u57 Z1225 57),Z4029,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1915 6),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1378,(R Z4130 u107 107),Z1378,Z1378⟩,(R u121 Z2096 121),Z2771⟩⟩,⟨⟨⟨Z88,(R u121 Z2944 121),Z88,Z88⟩,⟨Z868,Z3886,Z868,Z868⟩,(R u32 Z1535 32),Z2339⟩,⟨⟨(R u1 Z385 1),Z3352,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),Z3972,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1733 100),Z2469⟩,⟨⟨(R u44 Z543 44),Z3564,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u121 Z1261 121),Z4048,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1950 70),Z2639⟩,⟨⟨(R u7 Z691 7),Z3756,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1394 32),Z4149,(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2148,Z2793⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3104 u108 108) u122 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z916,Z3912,Z916,Z916⟩,Z1571,Z2361⟩,⟨⟨Z431,Z3412,Z431,Z431⟩,⟨(R u7 Z1126 7),Z3988,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1828 100),(R Z2511 u53 53)⟩,⟨⟨Z584,Z3602,Z584,Z584⟩,⟨Z1309,Z4069,Z1309,Z1309⟩,(R u71 Z1993 71),Z2665⟩,⟨⟨(R u71 Z727 71),Z3786,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1453 u61 61),Z2188,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3231,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z964,Z3934,Z964,Z964⟩,Z1640,Z2381⟩,⟨⟨Z468,Z3469,Z468,Z468⟩,⟨Z1163,Z4010,Z1163,Z1163⟩,(R (R Z1875 u5 5) u53 53),(R Z2562 u58 58)⟩,⟨⟨Z619,Z3641,Z619,Z619⟩,⟨Z1354,(R Z4089 u127 127),Z1354,Z1354⟩,Z2045,(R u117 Z2738 117)⟩,⟨⟨(R Z786 u96 96),Z3828,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1480 u125 125),Z2280,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2909,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z835 65),Z3874,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1513,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3323,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3958,Z1057,Z1057⟩,Z1699,Z2435⟩,⟨⟨(R Z524 u107 107),Z3521,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u57 Z1232 57),(R Z4033 u84 84),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1923 6),Z2610⟩,⟨⟨(R u70 Z664 70),Z3722,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u32 Z1382 32),Z4134,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u121 Z2109 121),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z3040 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z889,Z3900,Z889,Z889⟩,(R u32 Z1539 32),Z2343⟩,⟨⟨(R u65 Z399 65),Z3373,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z3976,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1758,(R Z2482 u108 108)⟩,⟨⟨Z556,Z3570,Z556,Z556⟩,⟨Z1277,Z4054,Z1277,Z1277⟩,(R u7 Z1962 7),Z2644⟩,⟨⟨(R u7 Z700 7),Z3761,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1411,Z4154,Z1411,Z1411⟩,(R (R Z2164 u108 108) u122 122),Z2805⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z935,(R Z3920 u107 107),Z935,Z935⟩,(R (R Z1584 u96 96) u127 127),Z2366⟩,⟨⟨Z442,Z3422,Z442,Z442⟩,⟨Z1132,(R Z3996 u107 107),Z1132,Z1132⟩,(R u100 Z1837 100),(R u121 Z2523 121)⟩,⟨⟨Z593,Z3616,Z593,Z593⟩,⟨(R Z1319 u122 122),Z4074,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2000 71),Z2678⟩,⟨⟨Z735,Z3792,Z735,Z735⟩,Z1457,(R u44 Z2227 44),Z2839⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3235 u61 61) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z974,(R Z3938 u127 127),Z974,Z974⟩,(R u1 Z1650 1),Z2388⟩,⟨⟨Z474,Z3488,Z474,Z474⟩,⟨(R u32 Z1174 32),(R Z4014 u127 127),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u117 Z1881 117),(R Z2567 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3661,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1365,Z4116,Z1365,Z1365⟩,(R u100 Z2054 100),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3833,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1484 32),(R Z2299 u61 61),Z2887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471306 ok2471306)
