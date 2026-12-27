import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 141303419314353) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 1187973) (lf 29140078370853) (lf 29140078370853)) (lf 105015911276715) (lf 120410684874907)) (node (node (lf 1433745) (lf 17249050873) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 16912449543) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4228358193) (lf 6778806307)) (node (node (lf 47830836387863) (lf 3424553) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 139649252048936) (lf 16040452263) (lf 16040452263)) (lf 1486237360290627659) (lf 66527500755017)) (node (node (lf 10537361557) (lf 3277149) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947558) (lf 125358956118106) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5839167571) (lf 139104127590605))) (node (node (node (lf 172037) (lf 2039929) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 1089622) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860077) (lf 16980353243)) (node (node (lf 1450129) (lf 3514795) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 14227767313) (lf 129205167055019) (lf 129205167055019)) (lf 13624713411) (lf 57731139264549)) (node (node (lf 2214797335) (lf 3506485) (lf 2214797335) (lf 2214797335)) (node (lf 1080961229026328720) (lf 116560447045686) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5436448837) (lf 136905372803303)) (node (node (lf 4228112411) (lf 3539303) (lf 4228112411) (lf 4228112411)) (node (lf 1515577) (lf 138553901154406) (lf 1515577) (lf 1515577)) (lf 51132995624981) (lf 13503521126143398363182))) (node (node (node (lf 1122313) (lf 141304224653501) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 17046741118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 851282596235411612) (lf 52232909938767)) (node (node (lf 14161207443) (lf 3293455) (lf 14161207443) (lf 14161207443)) (node (lf 7315365933) (lf 16912449553) (lf 7315365933) (lf 7315365933)) (lf 97926090784102505085681668) (lf 1062977070778040516)) (node (node (lf 1269787) (lf 3473729) (lf 1269787) (lf 1269787)) (node (lf 12550856883) (lf 15704997946) (lf 12550856883) (lf 12550856883)) (lf 8707854109071898132676) (lf 131407411962059)) (node (node (lf 8191210140627843104918) (lf 3391859) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 3825541145) (lf 6376054807) (lf 140203773485231))) (node (node (node (lf 1417361) (lf 141304358887647) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 14227767303) (lf 1384489) (lf 1384489)) (lf 69823216705583) (lf 17248805085)) (node (node (lf 99516339626131) (lf 3408159) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 136349643374616) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 128108608413863)) (node (node (lf 120409073901723) (lf 3178833) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740197) (lf 119860995244116) (lf 101716973740197) (lf 101716973740197)) (lf 16040714443) (lf 13429734148748914294828)) (node (node (lf 3422904355) (lf 3416479) (lf 3422904355) (lf 3422904355)) (lf 1116994424628740248) (lf 1794139) (lf 111225344864161882050265136)))) (node (node (node (node (lf 1204357) (lf 8892402629997261095088) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 11275378728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855787295844221098) (lf 990912328639266970)) (node (node (lf 1695879) (lf 3162371) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 10200743953) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1441185969646010416) (lf 15504023779)) (node (node (lf 84023517438318590189256710) (lf 3162411) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288719401) (lf 116560312827956) (lf 3288719401) (lf 3288719401)) (lf 120410282221763) (lf 62129454227529)) (node (node (lf 12684894365) (lf 3514795) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579116744491030) (lf 136354072559706) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6107619411) (lf 8855504637150434525356))) (node (node (node (lf 1220741) (lf 140754200363192) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 15301910628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8389107765) (lf 121510733455517)) (node (node (lf 1812111379) (lf 3211529) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 14630469649) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14161600707) (lf 13134568226422340206660)) (node (node (lf 84626873552489231146975240) (lf 3424567) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959857203) (lf 126456051843126) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 132506789388457)) (node (node (lf 6375858207) (lf 3342701) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136309) (lf 16913350780) (lf 66524279136309) (lf 66524279136309)) (lf 12544200348022960848916) (lf 140203907735787))) (node (node (node (lf 684626317392527492) (lf 140754468831420) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 100617059377319) (lf 10200743943) (lf 100617059377319) (lf 100617059377319)) (lf 1135011022027194524) (lf 69825364451359)) (node (node (lf 1220629) (lf 3522835) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 92369177608216) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 1062977070777794724)) (node (node (lf 50029859659795) (lf 3457347) (lf 50029859659795) (lf 50029859659795)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (lf 6376005711) (lf 1071986469458690218)) (node (node (lf 10625473221738958618640) (lf 3539315) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 101717107974313) (lf 12617996332616565440534) (lf 9372026984762366017710))) (node (node (node (lf 1679493) (lf 140754603065566) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678582308) (lf 14630469639) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105015911309487) (lf 17248805025)) (node (node (lf 117108525703317) (lf 3277089) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 100066832859176) (lf 7449468971) (lf 7449468971)) (lf 126457663250566) (lf 8781695141208057757862)) (node (node (lf 981886983952621714) (lf 3391829) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101716973625493) (lf 131955623329876) (lf 101716973625493) (lf 101716973625493)) (lf 8781650092566125297862) (lf 132507057873101)) (node (node (lf 12013838499) (lf 3359103) (lf 12013838499) (lf 12013838499)) (lf 94902964506261946789871642) (lf 12765570287955625000986) (lf 132507192107241)))) (node (node (node (node (lf 1335431) (lf 811091) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 12214902838) (lf 99517145063587) (lf 99517145063587)) (lf 855786745484361882) (lf 68725718605901)) (node (node (lf 927837191354318982) (lf 3227907) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1342104577880973346) (lf 12080021521) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 1441184869865881632) (lf 15772475619)) (node (node (lf 711652314142883974) (lf 3522861) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7583703085) (lf 126455917625396) (lf 7583703085) (lf 7583703085)) (lf 129206509461699) (lf 57731139051561)) (node (node (lf 14832607389) (lf 3424613) (lf 14832607389) (lf 14832607389)) (node (lf 105015777091735) (lf 15705342052) (lf 105015777091735) (lf 105015777091735)) (lf 6107586579) (lf 1957999))) (node (node (node (lf 73735) (lf 2072701) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 1917061) (lf 56627600613411) (lf 56627600613411)) (lf 68723570810909) (lf 16980353237)) (node (node (lf 5570256915) (lf 3244301) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 15435874321) (lf 3020251173) (lf 3020251173)) (lf 8338874188302428700867) (lf 130307766132963)) (node (node (lf 101715631349911) (lf 3391803) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691405347) (lf 138550679928886) (lf 3691405347) (lf 3691405347)) (lf 14832738507) (lf 9150666052579048063144)) (node (node (lf 12819112095) (lf 3342703) (lf 12819112095) (lf 12819112095)) (node (lf 31339772715033) (lf 139654083887216) (lf 31339772715033) (lf 31339772715033)) (lf 121510330671253) (lf 132507192058063))) (node (node (node (lf 630801) (lf 2089087) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 12080021511) (lf 127005338427555) (lf 127005338427555)) (lf 4228341791) (lf 14967070927)) (node (node (lf 46732801122323) (lf 3277077) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 10201137176) (lf 15906250925) (lf 15906250925)) (lf 8412670172895966150788) (lf 56631493189671)) (node (node (lf 10404368998033204142098) (lf 3211591) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 15301640264) (lf 29140480991253) (lf 29140480991253)) (lf 7449731143) (lf 1941613)) (node (node (lf 10805813401) (lf 3424633) (lf 10805813401) (lf 10805813401)) (lf 136901614297257) (lf 8120885321) (lf 9372022478413690945710))) (node (node (node (lf 918828892453732484) (lf 140203706269886) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678565896) (lf 15435874311) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866527) (lf 122060556337312)) (node (node (lf 7822122132367603810436) (lf 3227941) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 11274993704) (lf 11879702699) (lf 11879702699)) (lf 5436416069) (lf 1908841)) (node (node (lf 6241361947) (lf 3424599) (lf 6241361947) (lf 6241361947)) (node (lf 828761849185206420) (lf 14630469718) (lf 828761849185206420) (lf 828761849185206420)) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 15235080355) (lf 3473791) (lf 15235080355) (lf 15235080355)) (lf 11584825526706189451290) (lf 122610379350219) (lf 141303419363561)))) (node (node (node (node (lf 1597603) (lf 1859795) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 1089608) (lf 125906229436579) (lf 125906229436579)) (lf 8389107771) (lf 12839352759550854397980)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 12482723857) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 15772442787)) (node (node (lf 1253401) (lf 3375413) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 138550545711156) (lf 132503030849709) (lf 132503030849709)) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 2214846487) (lf 3408231) (lf 2214846487) (lf 2214846487)) (node (lf 855785096552530070) (lf 139653278580836) (lf 855785096552530070) (lf 855785096552530070)) (lf 14698569923) (lf 69826572574799))) (node (node (node (lf 1122439) (lf 208915598639164) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 16644087928) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021037) (lf 139103053717709)) (node (node (lf 12013707411) (lf 3162383) (lf 12013707411) (lf 12013707411)) (node (lf 4094042157) (lf 16107044881) (lf 4094042157) (lf 4094042157)) (lf 55531042021443) (lf 130307766132933)) (node (node (lf 828750302635278484) (lf 3350935) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12282405043) (lf 12482953274) (lf 12282405043) (lf 12282405043)) (lf 15906513101) (lf 1117024664621449384)) (node (node (lf 14966579355) (lf 3457393) (lf 14966579355) (lf 14966579355)) (lf 8120639541) (lf 990909030104334484) (lf 140203773485287))) (node (node (node (lf 630813) (lf 210015244501054) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 12482723847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8523341879) (lf 17114587295)) (node (node (lf 83417800140907063963435012) (lf 3195163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 125354526933016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151028807) (lf 13208337187768711561254)) (node (node (lf 120407060603027) (lf 3162443) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363446580124630417428) (lf 16643981384) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966989007) (lf 68727060930637)) (node (node (lf 2885984291) (lf 3187075) (lf 2885984291) (lf 2885984291)) (lf 136901614280857) (lf 5704851481) (lf 62129856946225))) (node (node (node (lf 385055) (lf 141304358969585) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 16107044871) (lf 128105521160359) (lf 128105521160359)) (lf 1144019321196298414) (lf 140752254009504)) (node (node (lf 1237015) (lf 3227943) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 15704850472) (lf 11745452199) (lf 11745452199)) (lf 99135754491495030974873608) (lf 57731273498665)) (node (node (lf 4093878293) (lf 3359067) (lf 4093878293) (lf 4093878293)) (node (lf 31339772698647) (lf 16107044950) (lf 31339772698647) (lf 31339772698647)) (lf 16174948559) (lf 132507057823949)) (node (node (lf 1351717) (lf 1089543) (lf 1351717) (lf 1351717)) (lf 105016045559963) (lf 121510733373595) (lf 141303419347177))))) (node (node (node (node (node (lf 286739) (lf 132506789224625) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 10200743941) (lf 55528357437477) (lf 55528357437477)) (lf 105015911276699) (lf 999920078253867210)) (node (node (lf 1695889) (lf 17249050865) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 16912539772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4228325425) (lf 6913024067)) (node (node (lf 47832447000599) (lf 3457321) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 100067638165556) (lf 16040583343) (lf 16040583343)) (lf 113813212455107) (lf 66527500754985)) (node (node (lf 12684861595) (lf 3342685) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835947542) (lf 126458467762266) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6107603027) (lf 139104127590573))) (node (node (node (lf 303109) (lf 206716307046456) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 14630469637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570860061) (lf 14832853149)) (node (node (lf 1712273) (lf 3547567) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 14228267092) (lf 129205167022243) (lf 129205167022243)) (lf 14161584323) (lf 59930162520101)) (node (node (lf 18143619751945) (lf 3522869) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080961229026295952) (lf 12214517814) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6241787981) (lf 132506789404841)) (node (node (lf 6375596059) (lf 3178861) (lf 6375596059) (lf 6375596059)) (node (lf 3825655861) (lf 139653412798566) (lf 3825655861) (lf 3825655861)) (lf 6241820741) (lf 13503584177088541343790))) (node (node (node (lf 40134926082057) (lf 141304224522429) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 1187847) (lf 96218610196643) (lf 96218610196643)) (lf 1135011022429913260) (lf 69825364451415)) (node (node (lf 12013756563) (lf 3326223) (lf 12013756563) (lf 12013756563)) (node (lf 90673421238059478307651620) (lf 16912621692) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 117111747289283) (lf 1062977070778040484)) (node (node (lf 32437539397651) (lf 3522881) (lf 32437539397651) (lf 32437539397651)) (node (lf 12282388643) (lf 131953878499386) (lf 12282388643) (lf 12282388643)) (lf 1695823) (lf 131407411962027)) (node (node (lf 1318945) (lf 3424627) (lf 1318945) (lf 1318945)) (lf 8120639529) (lf 52232641470535) (lf 140203773452495))) (node (node (node (lf 1679505) (lf 141304358887615) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 14228185172) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705567) (lf 14967087265)) (node (node (lf 117108525670547) (lf 3178785) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 138548666662936) (lf 7449485359) (lf 7449485359)) (lf 127007486173379) (lf 131407143526567)) (node (node (lf 120409073868947) (lf 3211601) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995733) (lf 125358553464916) (lf 103915996995733) (lf 103915996995733)) (lf 14966972615) (lf 13429788193594314162220)) (node (node (lf 6644129827) (lf 3441021) (lf 6644129827) (lf 6644129827)) (lf 1116994424628641944) (lf 52233044189211) (lf 13577312605488510795824)))) (node (node (node (node (lf 1335429) (lf 9445818464107209818288) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 12080021509) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 855787295844221082) (lf 999919527894007962)) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 10201735192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1441185969646010400) (lf 15772459235)) (node (node (lf 100615582834835) (lf 3195179) (lf 100615582834835) (lf 100615582834835)) (node (lf 7583703087) (lf 12080300084) (lf 7583703087) (lf 7583703087)) (lf 129206375243971) (lf 62129454227497)) (node (node (lf 14832378013) (lf 3309923) (lf 14832378013) (lf 14832378013)) (node (lf 105015777091763) (lf 138553095848026) (lf 105015777091763) (lf 105015777091763)) (lf 5839151171) (lf 9298240007368015970476))) (node (node (node (lf 1351813) (lf 17181909176) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 15435874309) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8389107757) (lf 139103053766861)) (node (node (lf 3422724115) (lf 3293449) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 14630920282) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235342531) (lf 13134568226422340206628)) (node (node (lf 88520954929301) (lf 3473719) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 15704965174) (lf 3557187619) (lf 3557187619)) (lf 7315628109) (lf 136904835899561)) (node (node (lf 86441664369572614550798358) (lf 3162479) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 3825655849) (lf 17047568510) (lf 3825655849) (lf 3825655849)) (lf 121510330785989) (lf 132507192090831))) (node (node (node (lf 756683911430455428) (lf 140754468700348) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005338443943) (lf 10201653272) (lf 127005338443943) (lf 127005338443943)) (lf 1564735) (lf 69825364418639)) (node (node (lf 29138736029715) (lf 3178773) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 98966247473176) (lf 15906218155) (lf 15906218155)) (lf 954875284410613892) (lf 1892455)) (node (node (lf 50031738740763) (lf 3195205) (lf 50031738740763) (lf 50031738740763)) (node (lf 6863008549520194945170) (lf 14227767368) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 88521357631641) (lf 3252619) (lf 88521357631641) (lf 88521357631641)) (lf 101717107974297) (lf 5839167561) (lf 8855513644349823500462))) (node (node (node (lf 1417373) (lf 140754603065534) (lf 1417373) (lf 1417373)) (node (lf 89464347790445215167578120) (lf 14630838362) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 105015911309471) (lf 17248788689)) (node (node (lf 117110136316053) (lf 3293473) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 102265856147496) (lf 4228243495) (lf 4228243495)) (lf 44535120453701) (lf 1044962122311188646)) (node (node (lf 1286173) (lf 3424597) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 136353669906516) (lf 103915996881045) (lf 103915996881045)) (lf 1712209) (lf 132507057873069)) (node (node (lf 15235063971) (lf 3383707) (lf 15235063971) (lf 15235063971)) (lf 11584834534455804051498) (lf 12765561280206010400794) (lf 141303419363565)))) (node (node (node (node (lf 1597575) (lf 811059) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 12482723845) (lf 125905424130211) (lf 125905424130211)) (lf 1548349) (lf 68725718605853)) (node (node (lf 1187857) (lf 3260675) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 12080783412) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 15504007363)) (node (node (lf 819738705199775878) (lf 3178801) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7583703081) (lf 15704948788) (lf 7583703081) (lf 7583703081)) (lf 129207314800843) (lf 66528037642313)) (node (node (lf 8117414157133615939732) (lf 3457381) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015642841255) (lf 131956697071716) (lf 105015642841255) (lf 105015642841255)) (lf 14698586323) (lf 69826572574823))) (node (node (node (lf 188423) (lf 68726792364093) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 16107044869) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665325) (lf 14832803997)) (node (node (lf 82814444134824463330082835) (lf 3260685) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009387) (lf 15436226662) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 128108474425541)) (node (node (lf 101715631349909) (lf 3440955) (lf 101715631349909) (lf 101715631349909)) (node (lf 3691405331) (lf 139650191573046) (lf 3691405331) (lf 3691405331)) (lf 15906480331) (lf 1080992019110461608)) (node (node (lf 14966595743) (lf 3375473) (lf 14966595743) (lf 14966595743)) (node (lf 66524279136297) (lf 138555109113976) (lf 66524279136297) (lf 66524279136297)) (lf 120960574963908) (lf 132507192058031))) (node (node (node (lf 368645) (lf 69826438225983) (lf 368645) (lf 368645)) (node (lf 127005875298467) (lf 12080701492) (lf 127005875298467) (lf 127005875298467)) (lf 8523341883) (lf 17114587355)) (node (node (lf 29139004497941) (lf 3227927) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 116558433779736) (lf 12684992677) (lf 12684992677)) (lf 1026937276964839556) (lf 61029808136231)) (node (node (lf 102815008792731) (lf 3424585) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 15435874376) (lf 33538930286629) (lf 33538930286629)) (lf 7449862223) (lf 68727060930661)) (node (node (lf 725166411895472272) (lf 3449251) (lf 725166411895472272) (lf 725166411895472272)) (lf 136901614297241) (lf 5839069209) (lf 1974385))) (node (node (node (lf 253969) (lf 141304359002361) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 15436144742) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833775) (lf 140752388325536)) (node (node (lf 7822230218758660702340) (lf 3309861) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 119858042454056) (lf 11879702695) (lf 11879702695)) (lf 44535120437257) (lf 62129454243941)) (node (node (lf 2214830101) (lf 3473751) (lf 2214830101) (lf 2214830101)) (node (lf 846776247694688404) (lf 15301640278) (lf 846776247694688404) (lf 846776247694688404)) (lf 12396576851988690042896) (lf 139104127639757)) (node (node (lf 12013887651) (lf 3506559) (lf 12013887651) (lf 12013887651)) (lf 11584834533905444192282) (lf 122610379350171) (lf 132507192074449)))) (node (node (node (node (lf 873787397950718084) (lf 1859763) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 14227767301) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504365) (lf 12839492372788570325020)) (node (node (lf 663569) (lf 3416479) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 12483436602) (lf 129205167038635) (lf 129205167038635)) (lf 6644392003) (lf 8634112179769926238370)) (node (node (lf 18143619768341) (lf 3391797) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 139650057355316) (lf 132503030849705) (lf 132503030849705)) (lf 1679437) (lf 132506789404901)) (node (node (lf 4228128799) (lf 3424615) (lf 4228128799) (lf 4228128799)) (node (lf 828762948696850582) (lf 15705358438) (lf 828762948696850582) (lf 828762948696850582)) (lf 14698569875) (lf 69826572574767))) (node (node (node (lf 1237127) (lf 1711436585126035516) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 16912449541) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021021) (lf 139103053717661)) (node (node (lf 14161191059) (lf 3211535) (lf 14161191059) (lf 14161191059)) (node (lf 7315267629) (lf 16107315312) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 130307766132901)) (node (node (lf 828746454143238280) (lf 3375425) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (lf 14832738501) (lf 131407546245323)) (node (node (lf 12819095703) (lf 3482023) (lf 12819095703) (lf 12819095703)) (lf 31339638497305) (lf 120960574849172) (lf 131407411994831))) (node (node (node (lf 630829) (lf 1720444884026638398) (lf 630829) (lf 630829)) (node (lf 8486322021408760414342) (lf 12483354682) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8523341871) (lf 140202699612367)) (node (node (lf 83418980732527781374738436) (lf 3244315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 126454038577176) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 13208364209916567142438)) (node (node (lf 120409073885339) (lf 3195211) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464594523139899412) (lf 16912449608) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040730831) (lf 68727060930605)) (node (node (lf 6644080675) (lf 3219847) (lf 6644080675) (lf 6644080675)) (lf 136901614182553) (lf 8120868889) (lf 62129856716849))) (node (node (node (lf 647199) (lf 17249067257) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 16107233392) (lf 128104447402121) (lf 128104447402121)) (lf 1144019321196298398) (lf 1859683)) (node (node (lf 30238247673875) (lf 3309863) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 131952670539816) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 66528037642343)) (node (node (lf 6241361941) (lf 3391835) (lf 6241361941) (lf 6241361941)) (node (lf 30239992635415) (lf 16643981398) (lf 30239992635415) (lf 30239992635415)) (lf 16174948557) (lf 132507057823917)) (node (node (lf 29139809902627) (lf 1106053) (lf 29139809902627) (lf 29139809902627)) (lf 103916399648939) (lf 122610245066955) (lf 132507057856721))))) (node (node (node (node (node (lf 548899) (lf 9445818464107210014928) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 10201636888) (lf 55528894308389) (lf 55528894308389)) (lf 105015911211163) (lf 999920078253867162)) (node (node (lf 1302663) (lf 17249018097) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 17046683655) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4094042145) (lf 6913024035)) (node (node (lf 47832446984211) (lf 3506473) (lf 47832446984211) (lf 47832446984211)) (node (lf 8781505959783715651750) (lf 102266661453876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 57731273269289)) (node (node (lf 14832345243) (lf 3318163) (lf 14832345243) (lf 14832345243)) (node (lf 11437233557518980268054) (lf 15705260122) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5704933443) (lf 9298240007368016167116))) (node (node (node (lf 565253) (lf 141303956185273) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 14630821978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4094074925) (lf 121510733455565)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 704529) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235326147) (lf 55531981545509)) (node (node (lf 2214797333) (lf 3359031) (lf 2214797333) (lf 2214797333)) (node (lf 1466419) (lf 119858981978166) (lf 1466419) (lf 1466419)) (lf 7315529805) (lf 136904835915945)) (node (node (lf 4228112407) (lf 3195245) (lf 4228112407) (lf 4228112407)) (node (lf 31339772813353) (lf 16108044400) (lf 31339772813353) (lf 31339772813353)) (lf 6241820693) (lf 13503584176538181550126))) (node (node (node (lf 79790579942186610048679940) (lf 139104127525053) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100616656707747) (lf 1105937) (lf 100616656707747) (lf 100616656707747)) (lf 1135011022429913244) (lf 52232909938719)) (node (node (lf 14161240211) (lf 3424531) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 17046683665) (lf 11879686315) (lf 11879686315)) (lf 125907840311491) (lf 1044961022799544484)) (node (node (lf 50029725442067) (lf 3547567) (lf 50029725442067) (lf 50029725442067)) (node (lf 12282388627) (lf 136351925076026) (lf 12282388627) (lf 12282388627)) (lf 5436465227) (lf 129207851638955)) (node (node (lf 2214846489) (lf 3473779) (lf 2214846489) (lf 2214846489)) (lf 8120639513) (lf 52232641470487) (lf 140203773452463))) (node (node (node (lf 1286277) (lf 141304358756543) (lf 1286277) (lf 1286277)) (node (lf 57727649128485) (lf 704519) (lf 57727649128485) (lf 57727649128485)) (lf 69823216672815) (lf 17248805073)) (node (node (lf 117110136283283) (lf 3211553) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 139648178307096) (lf 3154468903) (lf 3154468903)) (lf 113263053914246) (lf 1071984270166999238)) (node (node (lf 837756402579759250) (lf 3342673) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 126458065109076) (lf 103916265447589) (lf 103916265447589)) (lf 16040714439) (lf 132507057873125)) (node (node (lf 11208532131) (lf 3473789) (lf 11208532131) (lf 11208532131)) (lf 1116994424494424216) (lf 51133398278171) (lf 13577312605488242360368)))) (node (node (node (node (lf 1597573) (lf 9445818464106941382832) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 12080685108) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 855787295844155546) (lf 1810525)) (node (node (lf 1695903) (lf 3195139) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 11274616849) (lf 1400875) (lf 1400875)) (lf 1441185969645944864) (lf 15369789635)) (node (node (lf 100615985504407) (lf 3244331) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288703017) (lf 119858847760436) (lf 3288703017) (lf 3288703017)) (lf 129207314784459) (lf 66527500738633)) (node (node (lf 12684861589) (lf 3375461) (lf 12684861589) (lf 12684861589)) (node (lf 101717107957927) (lf 139652607492186) (lf 101717107957927) (lf 101717107957927)) (lf 5839151123) (lf 9298226494919463764140))) (node (node (node (lf 1613957) (lf 16712007864) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 15436128358) (lf 1368103) (lf 1368103)) (lf 8389107741) (lf 139103053766813)) (node (node (lf 5570207763) (lf 3178765) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 15301640209) (lf 1417261) (lf 1417261)) (lf 14161633475) (lf 13134550210374361710628)) (node (node (lf 101715094462613) (lf 3522871) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 131953610063926) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 136905372803241)) (node (node (lf 10805829787) (lf 3285391) (lf 10805829787) (lf 10805829787)) (node (lf 3825655833) (lf 136355548954736) (lf 3825655833) (lf 3825655833)) (lf 121510330785941) (lf 132507192090799))) (node (node (node (lf 237585) (lf 139104060407996) (lf 237585) (lf 237585)) (node (lf 127005875314855) (lf 11274616839) (lf 127005875314855) (lf 127005875314855)) (lf 4228341815) (lf 69825364418591)) (node (node (lf 29139004465171) (lf 3195157) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686309) (lf 100065759117336) (lf 11879686309) (lf 11879686309)) (lf 1026932878448541828) (lf 61029942616103)) (node (node (lf 50031738707987) (lf 3227973) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 704584) (lf 1482805) (lf 1482805)) (lf 7449731147) (lf 1062978719843958954)) (node (node (lf 10805829789) (lf 3375481) (lf 10805829789) (lf 10805829789)) (lf 136901614297269) (lf 8120885333) (lf 9372026984762365821102))) (node (node (node (lf 1679517) (lf 140754602934462) (lf 1679517) (lf 1679517)) (node (lf 89464347826474012186542088) (lf 15301640199) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866551) (lf 17248788641)) (node (node (lf 117110136348821) (lf 3178789) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 11274879016) (lf 7449468967) (lf 7449468967)) (lf 40136939708425) (lf 1071984270166769830)) (node (node (lf 2214830107) (lf 3359063) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571364) (lf 138552693194836) (lf 846777897163571364) (lf 846777897163571364)) (lf 62127843434573) (lf 139104127639781)) (node (node (lf 11476983971) (lf 3408255) (lf 11476983971) (lf 11476983971)) (lf 11584834534455804051482) (lf 12765570287405265141786) (lf 132507192107217)))) (node (node (node (node (lf 1335443) (lf 679987) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 12483338298) (lf 99517413499043) (lf 99517413499043)) (lf 4094124085) (lf 68725718556749)) (node (node (lf 139273) (lf 3293443) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 12214255633) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 15504007331)) (node (node (lf 819742003801809030) (lf 3211569) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 91882494582086001678942224) (lf 131953475846196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314768067) (lf 66528037642281)) (node (node (lf 1302559) (lf 3539301) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 136354743648356) (lf 105015642742935) (lf 105015642742935)) (lf 14295916739) (lf 62129856897103))) (node (node (node (lf 319495) (lf 208915598770268) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 16107217008) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665309) (lf 16980353229)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 1916945) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 128108474425509)) (node (node (lf 6789122479188201341064) (lf 3506491) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 12482838586) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 1117020816129425576)) (node (node (lf 10671579287) (lf 3408241) (lf 10671579287) (lf 10671579287)) (node (lf 3825639465) (lf 139654620758136) (lf 3825639465) (lf 3825639465)) (lf 120960574963860) (lf 140203907735759))) (node (node (node (lf 630789) (lf 210015244632158) (lf 630789) (lf 630789)) (node (lf 127005875364007) (lf 12214255623) (lf 127005875364007) (lf 127005875364007)) (lf 4228309039) (lf 14967070879)) (node (node (lf 46732801155093) (lf 3424537) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 10201251864) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 13208364209916567371846)) (node (node (lf 120407194837147) (lf 3457353) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782372) (lf 1917000) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027448523) (lf 62129722662989)) (node (node (lf 1335331) (lf 3473785) (lf 1335331) (lf 1335331)) (lf 101716973658265) (lf 8120885273) (lf 62129856946281))) (node (node (node (lf 385041) (lf 141304359002353) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 1916935) (lf 128104447402149) (lf 128104447402149)) (lf 140200551833759) (lf 1153043565163184288)) (node (node (lf 7822230220957683957892) (lf 3162407) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 125355600674856) (lf 12819243183) (lf 12819243183)) (lf 4899512329) (lf 66527500755045)) (node (node (lf 4093911069) (lf 3490135) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163456660) (lf 15435874390) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448525) (lf 139104127639725)) (node (node (lf 15235113123) (lf 3539327) (lf 15235113123) (lf 15235113123)) (lf 105016045559987) (lf 121510733439179) (lf 132507192074417)))) (node (node (node (node (lf 1089541) (lf 1728691) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 14228168788) (lf 125905692598437) (lf 125905692598437)) (lf 33539064504349) (lf 14832853205)) (node (node (lf 1187977) (lf 3449251) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 589841) (lf 102816082649251) (lf 102816082649251)) (lf 97322144410151951708749891) (lf 1876069)) (node (node (lf 1677910037) (lf 3424565) (lf 1677910037) (lf 1677910037)) (node (lf 132503030833321) (lf 102266795671606) (lf 132503030833321) (lf 132503030833321)) (lf 5167996997) (lf 136904835916005)) (node (node (lf 6375612447) (lf 3457383) (lf 6375612447) (lf 6375612447)) (node (lf 855785096552431766) (lf 131956831289446) (lf 855785096552431766) (lf 855785096552431766)) (lf 981901281160872082) (lf 69826438291535))) (node (node (node (lf 1368199) (lf 1711436585126035516) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 16912523388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100905971885) (lf 9298154428528259072156)) (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 16643981329) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 128108474179749)) (node (node (lf 828750302635278472) (lf 3408193) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12148170915) (lf 125356808634426) (lf 12148170915) (lf 12148170915)) (lf 15906480325) (lf 131407546245291)) (node (node (lf 14966579351) (lf 3539313) (lf 14966579351) (lf 14966579351)) (lf 66524279119913) (lf 5839151127) (lf 131407411994799))) (node (node (node (lf 9887797121271134814212) (lf 1720444884026638398) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707362447494) (lf 589831) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8523341855) (lf 140202699612319)) (node (node (lf 99516071190675) (lf 3277083) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 15704719384) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 128108608643239)) (node (node (lf 102815008776339) (lf 3293515) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608667668) (lf 17046683720) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13893198023) (lf 68726792429645)) (node (node (lf 2886000675) (lf 3375485) (lf 2886000675) (lf 2886000675)) (lf 833265998702641304) (lf 8120770585) (lf 13577312605488510992464))) (node (node (node (lf 9961593105864873607174) (lf 17249067249) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 16643981319) (lf 128105521160357) (lf 128105521160357)) (lf 1144019321196232862) (lf 6913040483)) (node (node (lf 47830433718291) (lf 3375401) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 136350717116456) (lf 16040452267) (lf 16040452267)) (lf 50033081278531) (lf 62129454243913)) (node (node (lf 6241624093) (lf 3440987) (lf 6241624093) (lf 6241624093)) (node (lf 34638307581975) (lf 16912449622) (lf 34638307581975) (lf 34638307581975)) (lf 1080978823360118928) (lf 139104396091597)) (node (node (lf 55528088969251) (lf 1187845) (lf 55528088969251) (lf 55528088969251)) (lf 103916399648923) (lf 122610245066907) (lf 141303419347153))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107210014896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 11274616837) (lf 55528894341157) (lf 55528894341157)) (lf 102816351084699) (lf 999920078253801626)) (node (node (lf 1433735) (lf 1157564759124410608) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 17046757502) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806195463340117327904) (lf 13060754226330580041762)) (node (node (lf 47832447049751) (lf 3522857) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 12080185396) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 66528037642341)) (node (node (lf 10805813397) (lf 3342687) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835849238) (lf 131956025983066) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5704933395) (lf 9298240007368016167084))) (node (node (node (lf 1122437) (lf 17181909224) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 15301640197) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4094074909) (lf 139103053766869)) (node (node (lf 1543675923) (lf 3178761) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 1187926) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624729795) (lf 59930430971941)) (node (node (lf 3825410069) (lf 3408183) (lf 3825410069) (lf 3825410069)) (node (lf 3691421747) (lf 125356540198966) (lf 3691421747) (lf 3691421747)) (lf 6241755205) (lf 136905372803301)) (node (node (lf 6375596055) (lf 3309933) (lf 6375596055) (lf 6375596055)) (node (lf 31339772813337) (lf 16644915320) (lf 31339772813337) (lf 31339772813337)) (lf 51132995510293) (lf 132507192090855))) (node (node (node (lf 79791760533807327459983364) (lf 140754468831452) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 1187975) (lf 127004935774371) (lf 127004935774371)) (lf 1135011022429847708) (lf 69825364451407)) (node (node (lf 7748434236364146507923) (lf 3490067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 17046839422) (lf 11611234469) (lf 11611234469)) (lf 125908377182403) (lf 1062975421309026468)) (node (node (lf 50031738724379) (lf 3391811) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824099) (lf 138550948364346) (lf 12550824099) (lf 12550824099)) (lf 5436465223) (lf 1071986469458690250)) (node (node (lf 2214830105) (lf 3506547) (lf 2214830105) (lf 2214830105)) (lf 66524279021593) (lf 47834326425623) (lf 9372026984762366017742))) (node (node (node (lf 1417349) (lf 140203773386943) (lf 1417349) (lf 1417349)) (node (lf 89462576903014139050622984) (lf 1106006) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216672799) (lf 14966988961)) (node (node (lf 99516339658901) (lf 3244321) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 98967321215016) (lf 4228243499) (lf 4228243499)) (lf 126457193447558) (lf 1071984270166999206)) (node (node (lf 981871590655615122) (lf 3375445) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 15705210964) (lf 103916265447573) (lf 103916265447573)) (lf 16040845519) (lf 139104396091627)) (node (node (lf 11476967587) (lf 3539325) (lf 11476967587) (lf 11476967587)) (lf 1531963) (lf 12765570287955625001034) (lf 13577312604388730732592)))) (node (node (node (node (lf 1204359) (lf 9445818463007429755056) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 12214255621) (lf 95119098552483) (lf 95119098552483)) (lf 846779546229620890) (lf 68725718605909)) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 1342097980676988962) (lf 11275477032) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1441185969377509408) (lf 15369789603)) (node (node (lf 100615985488019) (lf 3309867) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695672361) (lf 125356405981236) (lf 62125695672361) (lf 62125695672361)) (lf 120410416439491) (lf 66527500738601)) (node (node (lf 14832345237) (lf 3391845) (lf 14832345237) (lf 14832345237)) (node (lf 105015777091751) (lf 126459138850916) (lf 105015777091751) (lf 105015777091751)) (lf 6107586627) (lf 9298240007367613317292))) (node (node (node (lf 1105927) (lf 140754200363192) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 1916933) (lf 30239321546787) (lf 30239321546787)) (lf 68723570810925) (lf 14832804045)) (node (node (lf 1812127763) (lf 3195149) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 15302008932) (lf 3288703019) (lf 3288703019)) (lf 15235375299) (lf 13134568226422339960868)) (node (node (lf 88520954929289) (lf 3359035) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959873587) (lf 136351656640566) (lf 3959873587) (lf 3959873587)) (lf 13758980293) (lf 1117024664621465828)) (node (node (lf 10805829783) (lf 3309935) (lf 10805829783) (lf 10805829783)) (node (lf 8120639543) (lf 138554572243056) (lf 8120639543) (lf 8120639543)) (lf 117112149942421) (lf 140203907735783))) (node (node (node (lf 368657) (lf 1153060608667254972) (lf 368657) (lf 368657)) (node (lf 100617059360931) (lf 11275395112) (lf 100617059360931) (lf 100617059360931)) (lf 4228341807) (lf 12913148743045081579550)) (node (node (lf 46731190509587) (lf 3227925) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685025453) (lf 102264782405656) (lf 12685025453) (lf 12685025453)) (lf 1026937276495052932) (lf 61029808365607)) (node (node (lf 10404224882845128286226) (lf 3342661) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 14630469704) (lf 33538661834789) (lf 33538661834789)) (lf 6375989319) (lf 1071985919098699946)) (node (node (lf 10805829785) (lf 3408249) (lf 10805829785) (lf 10805829785)) (lf 101717107875993) (lf 5839167513) (lf 9372026984762097385646))) (node (node (node (lf 1679533) (lf 1153061708313116862) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582280) (lf 15301927012) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866543) (lf 140752388325584)) (node (node (lf 6641530511650192507012) (lf 3195173) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 116559507521576) (lf 7449600047) (lf 7449600047)) (lf 5436416071) (lf 1071983720075411622)) (node (node (lf 1946378261) (lf 3408215) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571348) (lf 139652204838996) (lf 846777897163571348) (lf 846777897163571348)) (lf 62127843434569) (lf 130307900350669)) (node (node (lf 12013854883) (lf 3441023) (lf 12013854883) (lf 12013854883)) (lf 11584834534455803985946) (lf 122610379350227) (lf 132507192107185)))) (node (node (node (node (lf 1597587) (lf 203416228479026) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 589829) (lf 125905692565667) (lf 125905692565667)) (lf 4094124077) (lf 68725718556701)) (node (node (lf 270353) (lf 3326211) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 12215001142) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 15772442819)) (node (node (lf 819742003734659206) (lf 3309873) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97318524526761) (lf 136351522422836) (lf 97318524526761) (lf 97318524526761)) (lf 981897982156300482) (lf 62129453998121)) (node (node (lf 2214846491) (lf 3359079) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552530086) (lf 138553766936676) (lf 855785096552530086) (lf 855785096552530086)) (lf 14295916691) (lf 62129856897071))) (node (node (node (lf 581639) (lf 208915598770236) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 16643981317) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021045) (lf 16980353181)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 1917073) (lf 3288703013) (lf 3288703013)) (lf 55530505150531) (lf 130307497681093)) (node (node (lf 720660063086346376) (lf 3522875) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959840787) (lf 116560715481146) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 1117024664621465768)) (node (node (lf 12819095707) (lf 3441009) (lf 12819095707) (lf 12819095707)) (node (lf 3825639449) (lf 139654889193596) (lf 3825639449) (lf 3825639449)) (lf 117112082825364) (lf 140203907735727))) (node (node (node (lf 368669) (lf 210015244632126) (lf 368669) (lf 368669)) (node (lf 6715398561535624495238) (lf 12214919222) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4228309023) (lf 17114587343)) (node (node (lf 46732801187861) (lf 3162395) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 119856968712216) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 13208364209916567371814)) (node (node (lf 102814874558611) (lf 3490121) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782356) (lf 16107044936) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448519) (lf 62129722662957)) (node (node (lf 2617548835) (lf 3539321) (lf 2617548835) (lf 2617548835)) (lf 136901614280873) (lf 8120868937) (lf 62129856946257))) (node (node (node (lf 647185) (lf 17249067261) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 1917063) (lf 128104984289447) (lf 128104984289447)) (lf 860289795624386718) (lf 140752388227232)) (node (node (lf 7822230220957885309060) (lf 3211559) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 126455112319016) (lf 16040468655) (lf 16040468655)) (lf 5436416009) (lf 57731273498697)) (node (node (lf 6241394717) (lf 3211609) (lf 6241394717) (lf 6241394717)) (node (lf 1499191) (lf 1917014) (lf 1499191) (lf 1499191)) (lf 132505178595533) (lf 139104396091621)) (node (node (lf 8338730055520019054755) (lf 1105925) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105016045559979) (lf 121510733439131) (lf 141303419363537)))) (node (node (node (node (lf 73733) (lf 15168323762) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 704517) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860085) (lf 14832853197)) (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 1187912) (lf 129204361715875) (lf 129204361715875)) (lf 13356277955) (lf 59930430972003)) (node (node (lf 18143619768329) (lf 3473717) (lf 18143619768329) (lf 18143619768329)) (node (lf 797232803100295312) (lf 12214403126) (lf 797232803100295312) (lf 797232803100295312)) (lf 7315497035) (lf 128108608659625)) (node (node (lf 2080595991) (lf 3506535) (lf 2080595991) (lf 2080595991)) (node (lf 855784546461073558) (lf 136354877866086) (lf 855784546461073558) (lf 855784546461073558)) (lf 1744981) (lf 69826438291503))) (node (node (node (lf 1630343) (lf 141304224653533) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 17046683653) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100905971869) (lf 1826911)) (node (node (lf 12013723795) (lf 3260687) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 16644186232) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 828750302635262088) (lf 3440961) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12148170899) (lf 126456320278586) (lf 12148170899) (lf 12148170899)) (lf 15906611405) (lf 130307900137643)) (node (node (lf 14966841503) (lf 3359091) (lf 14966841503) (lf 14966841503)) (lf 66524279119897) (lf 6376054855) (lf 140203773485263))) (node (node (node (lf 1286289) (lf 1720444884026638398) (lf 1286289) (lf 1286289)) (node (lf 8486322024707295297670) (lf 1105992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705591) (lf 1144036915530023070)) (node (node (lf 117108257235091) (lf 3293467) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 131951596797976) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 131407277777063)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447603) (lf 14227783764) (lf 103916265447603) (lf 103916265447603)) (lf 14966972619) (lf 68726792429613)) (node (node (lf 3422871587) (lf 3391869) (lf 3422871587) (lf 3422871587)) (lf 1116994424628740264) (lf 1549304248150851608) (lf 13577312605488510992432))) (node (node (node (lf 1302673) (lf 141304224751857) (lf 1302673) (lf 1302673)) (node (lf 128104447385737) (lf 16644104312) (lf 128104447385737) (lf 128104447385737)) (lf 1144019320927797406) (lf 6778806339)) (node (node (lf 30238650343447) (lf 3408169) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 138549740404776) (lf 12819226791) (lf 12819226791)) (lf 1486230763086635074) (lf 62129454243881)) (node (node (lf 10805813403) (lf 3490139) (lf 10805813403) (lf 10805813403)) (node (lf 93694038668630720082395158) (lf 17046683734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1728595) (lf 139104396091565)) (node (node (lf 55528894275619) (lf 1089553) (lf 55528894275619) (lf 55528894275619)) (lf 103916399583387) (lf 122610245001371) (lf 141303419314385))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32361168ca092371bc41bc83ab140e1cac3928a271456285c33e84db18ee348436c489f8f2632321beca3706fa33c4501889f141620ac011802107a60f6c5078a07064e0d6448d889b11fe330c4134cc58f523122661c023003e1bc4666437d946e227c50580f9143e0df4440888510f628ec5198a3f1986112c22c8453141e33145094c9d93c223fa1bec89f141633c4501802300420f4c1ed8825141e281c19383591232246c452889b137e27a447f893d06fa28fc69584590b8a327442b8817045a08dc3c8867b0dce28aa1bec023003e21e4519831304ce0df44398d13091134ae22c88589a53008c00f82370e0a09b24b8c9d312e125b64f5896c913f33c450183d9131e227c62d8a3e931f0f64415489f943e03e444f898f141d227e50f85c10046007c22c885913d2229447e898d1a521bc468f8a33113e281c666cccd04d934a66788a031a4f0f644164d259436348e2e58a1699330c4c138489f8de21cac392889f144e28ac1be867d0f26326463b4d2198c6263268fc6f10e421c9c4c9cd1f1455227e378872b0e4a289c5158c770f26264c42b889f13e1347e63b8a269a3b08b436d4d1b8ad619d268cc5750a81345e26d86d49a2b1a2c40f4d13885228ea67cc21f0e521a2c3b286c299c3152467049879146275a461c987113301f444c88c2987f107c1f6498f90f628fc4428a33110228ec0128023003e32e463583cd105a112c11686f11942281c1368c3f11fe28ac44d871d131e33e2688c81b0e91343e19383589a1b0f344164cf199e2287a685c437109934260b184109a0f1de403849079146241a682c79d10a924064e989009a07340441c4c77804a008c63b4cdb8efa336a680cbd9123933fe3c98cfd8cfa1b5267dc67d0db133e651387530d5d33de33e87930de61b5a67ac24d0dcd33ce1a0846d081533c62e98a1699df337447f4ced8f8621a2675c2ff012133a6393882699cf1c844134ce5879a20aa671ccdf127933862a5885499bf278448d4cd599aa215266ec9e1131d336e3bf807099b32f543c98c82924b24944f5893a99af22744e84cd599022f52669c91311af276446b4cd1837e11fa667c8590aa6215a46cc9db11b133363788023003e08dc1388a2b06261c845194ccb8ea61bcc62e4cc7998e2462664c79910a9331e45289e910b133161a083989987008c010842906ba246448d8cc31239240e4818489113e2502650c6f110f628fc126872b1456289c50b8ca109b619f44f8899d0db1330e452889b113a27a449e89e310ae12243ec883699831ed465fc579101532f64ea899d0dad32ee264807099730ce41e68398996f106441c4cb5923e09b4659c89f120532c640b891913d626fa657c4c30b6532b63c180709957246445289e910a932a641c8ca7939e32964f089de994731fc48c4c3f8046007c1e6882d10561bc4650826d187e27a2650c88510ae1e4c5194c9f90f2209a64ec02300420c9c1ac838119372fc448c4c99931e1b5c64bc89b133131d663a8902992b1e443734c918b263242649c5150c15324630e8604991f228c4914c8d914a27a442b4c8b939e278448d835899130ce41e4839a92d327844b44c8787ae20b2642cc23123d320e42b8c81939a31fe4f589e898fb1d4c5134c7b98c6273263cc9d113a626da63bc67d0d5931d64dd89d498e7222c484828e91f3272c47c4c7187d624be452892e98df27f44fb846b08d20242482c02300420d62450c8a11209255e38e8826914322844ab48bb8eda2122447c07d1176223c485828e986730cc48d4c6d8b06286a635c339079a0e6a634c72118cf22144134c658652107c1aa4c6393d6265a630c53b00e1317e25e86ac98bb19f43554c5b90f620aa62cc0e50b6930f62988c3c98af0c9c4f489ef114a227448c893b12520d5c245811b0705315636286c30a7a1dec0384c538d8a1b0c29e84ca989715946254c518f8a15940484c4f85461d3a626c2470e4a1baa625c3030121312643c8868988f14cc1658070988b0a742084c438a661822620c269132e30fe4f588fc987b14cc4234c3b903a0ff43024c398d1e207a61bc7b510ea21a261ac98f186727844e74c31820e04145f04c2f87021b5c616c92b133b26ec4ce4c2b83f21b1a05fc0bf103d30a62cb881e984f102c0df8604984b058c3024c23913e264a610c1030705307e11b8380983b14fc3a34c1b8802207a60cc89b12360d5a60bc74310d53056348881e98271ea44354c118d8e1b04395822297f3001c1038bf8981f18ac0384c0d88762fb2605c7490e9e0b5c2998070981312cc2db4c0785fe07da602c22d03f207da601c8bb115f017444788ae9803222c0688bff9112001a5fec6970a2a1d325fdc00717f3017444489d911592fde4ec888897eb0e045f9c9cd17e327ac4924bef8e0e1aaa5f6c7750ee601c25f5c5130cb6180a5f4c45f10ad2f9e3a98be5885220da5f1c50f09612f8611c823b17bf001c03e888d13b622ea5eec8bb00f92f6e41a8bd9913a278a5ebc4a509421d1a5eac6fb10452f4e12686ea97a31c1c4114bcf81ca16da5e6c4c70b6d2f2e1088370979303ac2db4bc796221bec58a4bc587862ba25e1cb650df62da25e0c0ed01d601c45458bbf875a2a5a5decb1f0ba22c8a5ddc3af07722c0a5dccbb9172a2e7c3798bac97732ee45c786fb17252ee637a87071739) (ReplayFast.packedGroup 6 0x226e04980a3013e19dc6a8889b158d354655580930146027c02f80631aa219dc31e860d1b2a104c553864310a21624561806100be20e44ee89eb12f227a42f4885910aa05042258a9f0ba22afc4428abb088e11246ef8341114a32e46c88dd09b2b2a9c555864310a2162402f80631aa218f4561860d1b2a27b44f089df12f617a40a08ddf196e2a6c1a08d57152637e41e6882d06de0db42d686b5103d3656040807f00c2017c42c8d2b0896114c54b8a9b0682102420581671b2a005468a82a69c0732044114d51953e354455f86310bae2a8a6a8cd511c062ada703c9f10fca26e64dd89b89c0b220433b4e0381020184500808300c61db434587490e8e145c00c84a1095a0a946088dff8676207a6a8c0930102020c6ff8e051c062afc7038e091aa21f3c38e8d8f9102209a6a8c06100be020c439884910da363c22083f707ea35443a64e098102020c3e687cb10e6255a703c081010620fc3b689570f95381604080830d161a243e54e038c6236645514e01867e207a6ffc0930146027c44186769bdf1a2410f871f0d8937b622988569b37005400c859c9af31c7c3604c1790260e0245ec8bd00f92fde38d86c0948724f424549fd802e058c6bc489d903a14545fe84070c15226e43d883d9be62afa049c66101262a5c41e8df319ca2afa41ec093152e37b46f7807f00c2017c5498449107a2a6c679834108da17cc0b38d95002a19840408061103e102460b82a6907b37bc561842901262a5c6f98abf107a2aec3068cb70652277c4f1889b113a24f448e866110560e841e983d106ae2a2c5478313024a1242049c6610125229604f809d07b2376a049c60d0c7e366c5538def158637cc55f883d157620ac1d08dff1516263c1ed8a93151e10a419383130c3a2aac41c89dd13be278c452889b113a25e44df893d123a1224248835506ae162452189fd012617a42f388170342126c0ed816d0152001c5fb81c8993b32744ef4dff954e174c54f4dfd8ea21b0a6fac41f107137ce6fa8aa69be3164c40f483d8cc237bc5618ded154e183405180a100c2017c6f88a971bea2afc6f986f10e421c9c3968ab3155e2a3c33e8dfd107a278c44e8991156e1ea4435880b08da1d442238dc70d562a4c0fc8d709bfb37bc561842919ca2a4a6f9c0a3014237ca6fdc46d10d537c63068aa71bda37bc6f88df99bea2afa6f8cdf11586028c050880d10161bc439087270e5a1d445598aaf151e2a7c11b867d09b61b646fbc997114a277441a483d8146028441e87511be2202a6fac5d1153d37ce4068df18f522ada6f7c6311b352fde5fb88e29bdb366c041807f0c3a197a4e8cbd10ea627426b1c67d1ac537ae63189dc9bd320e41028de793ce323c1aa4de593d2378e4f589b29bc31f3c3a34ddf952e2b1c040807f08fe34ac4f488a513ba20e4209842908322a4c54d8ddd8676102a6edc0eb027d376665088389baf20d46eacca110a9374e4e888229ba31e4c55b8c151565313e34c8c4e9b9f0c9c1aa4dcd819230226e5c44b0fbe1e4443543e387be03ac1f14dc99b52207a6e3c20518b91d0e3a184109b8b098c3ef4dc38e3a1f3a6e0c7510d5136fe06a83589b7b08dc36b4c97846e205c36b8c97138136ee22c8d2b1b730e046dbc9ef1253274c4944db593de36ce4e9899a9b6308141aa8c8518bd36be3c98ab3156e36b634887469b571a2c55b4da9802a005c34d4da786723696344881e9b47104c41c4da1840a0d726cfc2371b3b0c4c1374d9b9546365e6cb8aa69b3317345534d978b962a7a6cac07f00be364e06281669b2301fc52380c10221363e040807f086e339423b4d8d86261f7a6c5c0a1013a0f446a34d898b3605926c3c79110d136161e8839a9b07104c4264d8187ae20a26bfcc350d5535f612986ee9af718844254d798a32182a6bbc875108d35d634d881e928727d424588a39146250a6b9c32f07052f665ec89909ae30f3419c836c9adf094c0fb4d6d89761aa26b5c58b111535a60818d67889a0e0a6b2c7511099358e11b86d89ac3001c47b888d93b62232601cc0300f9357e08183849abb0c9c1c14d5b882a122a6acc3b9065210541aa4bdb83f21d4462e48ad915a01724e8cbdb13a12ffe25e86a89117222c5ff4d57885220e26aac0d506ad354e03e87a1118226144d74d51903e12b46a185f5108d353e64286aa90b7114c42d495993b22562222c4a10a5e1342221c44500d6110a6a6c5930c09352e42588490c76336a6a4c83913ba22944f48be89a8f09341444d458f6609443734d43987a145a6a0c53b099534fe38286f916a134f629d84d09a6f34dc69e8aed0e162d4269ec7170e122bd269bcd37172534ee378802b005a28643828711145a28a469cc6890d8934de5ab871115f534d669a8b530e222bda69ac6f70df22bb2607c62d181d34ce4ea8822930f285c1be85d1143d248e4918987104525564dd89549a631ebc3734d2f88b2215a696c67b045a1b9a691c3d91051246e34886e486fb28dc1be891b1a270e844154cf1845a0e6a48dc37d146e246c66186f1076a281c39587250e5a289c5158a3318ee264444e89e317ce220451d4ccd994220d2661c3a11059328663f89dc991b286c6918a1e9237282c1be8a37143e0e844168cf1140603e44fe89f7003a246c5078cb918d6112c6468a17009604ec07585cb1435)) (q (ReplayFast.packedGroup 6 0x6a4c2ca6b003525fe523801a92f7291400d4087810e006a042c085003500fe01f801a807b00f400d40398072006a017c02f003524e64fb801a8113022400d403b8076006a02ec93900b9001e49c800680fb261403e4895930a22524aec98512b923ae4c288ea9157261445548df930a237a459c9ad1165225e4d68896912726b4449489193962242478c9cb11e1234e4e588d2919f272c467497993b626924adc9db12b5242e4ed890a91df276c47748cd93b62332484c9d9121123d64ec88f49193274c46440b393a602ca4bac9e1138123064f088c0929327844bd493193c224c2463c9eb118d25164f589788587251416148bf928a22fa49bc945126d22de4c488b6928f26244bf4911931225d224ec9bb0939205e4e4881691c3271c40b48c99386205a463c9bf102d23164e288168d0f262c343449d92921272460c94709390b0e48882c2835723840d540b3918a02ca45fc8c9016522de46380b280fb230403e48b3917e01f202ec8b700b922c6458805c912f22cc02e4007912e001a44ac895000d224e4498006912322440034edf8df61c045ab4df78de637da62bc3a718ad36c63888db09a4319f46904c31806630c25f0c03517c137260618dc897ff1bf45ff49fd8b3627f25e0c0291781222601188889cab19f472a4e61807e3982738c3431ce1371e37c8dc69a8b1a546a24c51807e3142084c03302110c5604c83148393025c0e440db8042036a106c0230419082601182088417008c105423f806a08fa11ec0350479090601a824089c300dc27044c1804a13022b9c09b0ae5313634a8c4c808f007c0234045803e011206cc02101b135060168d409b171c946c54d3d805a34f2272c03f09c9139e01f84e689d300fc27444cf805a133a025c039009515f6051857c81df00a407740f3805203ca078c02901e103d601480f4863f028418f432381420c8a0e9c09f03a5012601c8048989700fc62541118076044208ac03b0229044e01d811284bb00f412e4257807a095a08bc03b022d132e01684ca81ef00a407b432181420c82115c02b0455096e01e825a84bf00f412f4259807a0962268c02d09a1133601684cc89a700b42694229805608a2112c02b0449089e0158226844700ac1114e9b80523a6a719c52f1c6511160168444911319f43418685000e082c44489d911d93b76409833104121aaa76dc3411ced3b6603784489daf144c3014ed59bca215a769c5670ab22032275c4eb0fb93b4628986910f761d1a767c72510593b36395882c9d970e9c6104ec986aa24764e9891c9d8f190c5b04ec585260c12761c6f110593b060dc840a9d7f16245af4ebd8ed21dac0384ebb97da212275cc29b081122e645c807c9d6f141c3a34eb585960a9a759c53b0d8d3ac629786c69d5f10c441c4ead85de0bb41c04eab81a610c41ab4ea982f60d5a45ac05d130a22d2753c81d08153a963a886c69d47201c29c880c9d4319f45b1488d911a001a688cd11081125364e5894c9d3f104c2044e9d81920d5a4a5c9db12953a6e05b818101e93a660f781ed0811277e4f089df106d3a5e16384089d2b1e444384e9384721a1436b4e9185461022747c33b08113a365af85d515a53a2e39688289d131cac4144de38ea63a024cbcde3132d3a1e2e98b4a9d0b2d7c2e88b4a9d0716245b04e818fbe20dc73fcca5136939f620884090306302a73dc7510fcd341e3b687488f0f1dec68347858f0a01bc3c34dc9818a372273cc6ab0d5e19fc2604e77849a0e5a4cdc9d313361b5a73ac70b1b1939ce197845f07d939c6129839e9cdf01b403587889cdb164c313884b1a9a11ee30182d7030630f4038447988f6022c23c4e6b88ce39a632688589ccf204c70a88569ccb1b6c731c99b13a627bc42b4d938682207c204840f08d6364a730c46b1895397e17e82a69cbb30cc1aa4e5b8c7618e40384e598c6a18dc0384e5780da01bc2204e558dea208c63d86d89ca70dc41b6818d01e1394620c8b4098a7314c727c02d0d8939361d58e4b865e11341c04e498e5a36024e0c9c1102d391e10986c29c8b21e46734ceb807a33aa721c7b708de21aa720c029005a16da71fc2cf088138f61948327163938d61028e351b8d38ee53f80909c73181430384ad0a3138de33e8b9a9173276445c4e35990a0d52719c4a10a31348636a8d210d5138c6014818d19b538be014802d0b7126ae4ec89aa9c5b0ca41aa4e2b88da0e7a714c87310d1389e18987e69c43183465b463d953e2a9c710863c92d7274c4b54e25880e207a711c7b910d1388630e85cb154526464e9899091ab274c46a4e159c2a27c270fc4591c3538763a2860a9c370c9c6ab83a31c2d3866393882c9bef1d4c6fb8cfe92a7274c4a94e1793c624a41c1492d928a24b270ac99d0da9384e3a284109c232acc3488ab69c1f030c0b2489d8eda22726ccc339103d2ffe33e875317fd226e1a0881e8c7b024c051809f00be018c44d8aa30c7a38146cc8abe9c1b08141ac4e0b990221526d7ce0310b12aae3798cff1b6a216244dc631113527a66da88549137226c55580930146027c30686771be62afc553858915862abc0308063110a21ec55d878f158e1d4c321883513ba27ac4bc89e90bce215427d87911b5d382612386e69bf332dc6efcca7104537463c888569b2b112c1cb4d91867634526a8c71d0dcd) (ReplayFast.packedGroup 6 0x40963b686c6a0470a343a4502180020a3a80fc421106e0ad41f549f78ebe27da7b3c32f1ecd40761f583ef066e05425fac703046e2fd4411501b9526003c0098011137d29ae535881ea0333d3456b50179942216280acb650f262da20cfc19f015e0542809c67d0df21ab2808c1a11fe9403e173828ea01b0ca420f8df5106e14ac638861902e205ec1f683572017247449946198c32225c4c050098022262a803c011138d31c61948c70a00b0764158828ea0072f6441b50018d161b1a7ffc1fb051d3ece7d98bdc9ffb2dac7fdc5930b693fe60fd8bfa9fef131c2d94ff58652106c1ab8897015223740a84fef81a20d6a7ddc329083e3fcc66789ef13da247465289311f76106c6fa83ed0c2a3fbc46b88ac9fe70ca420f88b3117223747f98df5106e185430b88ad18e3106c15a8c7112313fce19489e313ba24744978fef07d93fc606b835a9fdf0ca47dd835701a205427f6c99d11893fae33e8db09fd30a3c1f84fe7962a1e4c5884fe5909621243c18c0e9fc71a0433f888c9fc31a2c3614fdf83da0a927eec58116fd3f6e2268b329fb30d0c1a289c49faf025404c82709fab0fb47e9c1410c093f4617182ed04d1234e66b893282130e0c75688d302113f3e35784bd16a93f3634887489f9712f43574fc98eda2dda7e3c6c71f8b1a2c5184fc394521db45184fc199c60d5a7dfc69905321d227dec10315913eee194841d1f73035c1ab4fb78026003c01e4fb5808609ba7c0c6c50d8207947c04fb391b2242c14783f1015205427d8c90b17b93eae34487651f553ebe34587710d8d3eb63448fab8e361b0a491c2050e1e248c7164fa9831a16d27d3c2050d5d3e9606485b488f7212c423847b0c093e8e2af8e329f433e6c1f64e6d8c4e212c42382d70b2638bc7368f9f031a01c461e8609016e3c2a7cfc5930c4e16d27cec6830d0a2f7a7cdc93713e93e663b68baa9f2f0ef420dc32908353e561a2881e9937326c5254f938b2222426d7c453078636ba7c8c76300ba26a27c7cab114e2300a7c6c71916a1373666e8cdf0d5a37341ac4f8b8b1e25d27c4c23504622f7a705ce0b10453e1e1dc88229f0b12cc7c1c6c50d823e0616a82229eff2bf47b68bac9efb0c4c244441b88363dee10083549ef309c413781d704813dd63b68f751cb6211a7bbc5910b1e052c5ef4f758f061a2c42482d305921b1c3a4874d098e15846a14f7384ae00640f28c529ee3228c4fa4f6f8e4e1b0a7b6c313076a12227b5c71d16a53da646788da9ecf117c1c14f6587460d5a7b1c97513da21527b0c56509c93d7e3458b549ebb1a2438e86e49eb703a42dd4f598b2a131c2584f578d121b027aac46308c2300a7a9c81b07313d4606d889311a13d3e1978f3c9e9b0f4c4154f4b829a2fea7a4c0af0bd93d1e48c8a4a93f70c4c4fd4f45865225d279acf35029d3d0e2a68bdc91a7234c45e4f41845a09ba79fcf071e7b25d44f64f3b8cfa25d279cc9750cfa2dd279bcb770f722dd2663c453198e292a79ac8d917b93cce1e183b915cd3cc679883b3077a2c0a798cae707522ba2525c41514953cbe19783809e5b0a543a54f2b889a10642444f29854639f2793cb41089a0fb2792c1b902cd3c8e5cc870f16013c863c380711e3f13243634f1d85fa0c040fb4f1b84a21bba78cc2a31d7a1d2278bcebd0e8d3c56047855f1e271d3c51282a49e23158c2af84b09e133c24787c45310b13c367838b2a9e1706e40b24f099a562c72776ceed1749393e0158e4e9e0f117c42c4d6397322c045d18d6316653c16015802906e13c0e34c833d103d3c063f887f90e8d3bfe2ca8efd8d2e207a77dc1bd02213be60de81169def1a4c3724ef58e161c545ca4ef3867a207c0f5836c809702740254ef19dde2ba41d68ac89ddf0f041d58acc9ddb1d4c5c84eeb964e299c5814ee995ae040c5924ee78d2e1a6400d4ee58b6e063c2d94c29867e30a252dc0930c4a296a771c2c50e913b8625084c314fd295e00a833f14ad3b763a98b0e9c6b107c3a98a671a0220da67fc06d02c92a1e015802906e92a0e01f803d0ddd171e33e823712ea1b642e3838494ff1d1c512878e94f71b1c500c1e7140129de38a882294e72b2c537c3d3160529ae34587490d8607cc5004a67840a3192531c6f315ed297e59383d315b1296e2f88629144a01c252bc0e514a70dc41b782d30449293e2c985150a1a17c426685b294970ca41da8a47840a0d52522c44d0756122251ec515096128963a382cb0e9d2806163822293f70cbc22683ab046e0e04492c925091127de1018c5c93d70c9c76e49e18df238d24edc6f319fd006e51a801a93b328844ec49d3943a274a4e5ca111395272651e89c8938f28e44e349c5948227124e1ca311385270650c89c0937f28344df49bb940a26ea4d6ca2d1359269651489a4931728244c54989942a26224c2ca2513090246500809092ff28044bf497b93fe25ea01cc027007100be4fc802e9273007449c404b804e012a024c0270091011e04a8046808b025402240478062011a022c031008902464fd80908027004c048401180220242007c00f0121006e53d801a93b3299c00d49d394c6006a4e5ca5700352726541801a938f29fc00d49c5950e006a4e1ca770035270652f801a937f294c00d49bb9496006a4d6ca7300352696537801a9317293c00d498994b6))) (q (q (ReplayFast.packedGroup 6 0x31fc1f583ed10ae333c0d190db85d22f72853c3b5157229e420f8329214e41be4f189dd123a24bc63f8c65083641ba853cab91466436c8064fa1a1523e8282fc7530fcd3fa634188c89f43107c1948a331572114c42c89ef13da32944988df5106e407c1f683b502e214ac45a89a7123a299c3b0488f913e429c1da845321ba3fa455e8a7d146e107c1948fa10c8e19247fa89e313ba24744978c7f18ca106c1f590c503f6223a7fac6490c8e107c1948df50842178c308861307da22bc49b8bdd13ea43127d0d0dd1fd22af453e8a37083e0ca45c48fa113c6277448e8ff306ae2dac7ddc0c911853e8686e8fe9157a29f451b841f1bea20dc80687590c2e3fcc48c8fa10c9a2dea7d0c41f06523eec7fa8fa121893fce20f8329125e31fc1f690c5199e068c7f9505b92c2172c2b94fff8ea61f727f4c41f06520ef438a8a77139e27544e68ca519be24c44dc8c7f1bea20dc210905f06aa431481487510eb207ec7f483eb10ae1e4c82d4fe9a0520ca420f905f10a643244568fff1212178c7f450dda1ba2eb2870c329083e16941ab50dd877a438485583bd0652107c1ab80c911864372875c52b20b322d482c50e98c22184c7aa50e793ba25142f350e5926e279a871c14d028e036a450c8a109f123ae4758b78a1c3323c4eb88231a271c645ab48eb8ba22d5a44fc8eb113e2bfc689863f11020f9c86c8af321bf190c57850cf861612226aac3b71aa9344e4408d1315e22bec20a8453065221644f6893107da0fac4fa88a313de24744408a4d06ae38b42458489019205bc05481d90562070c0cb830b213e2bbc2c080d511922b240e488891e9a238c57488f5047e36ea84fc8810c6216ec33c86730ab214d42be4fb38b022bba44fc8eb0652433c44f8a8115822ebc2298415076a427a44fd0df110218fc1f390d9076a227c7d8ccdf127a42ba44fcfb31102227c7d88a4b16e53ec6324864708362204194895708a6105484e8e2d127a24ec0fd893118fe0fac86288570f260a3c5388ab11f61227e84d8453213a255c49d889f17053ece194864d0c96190c5348aa908a610541da909d127e24f449d891d126231fc716835708360fb486281fb02de3eca86fc8810c7e0f9c86c90dd970e436e3218b78a1b3188433988471096062486bc2d70881230e2c9861d0b69193e461864ea1ab190c5bb50cf91d6433c8548baea1a7129c868c55d09c9433e86790a9876a42a2867c88106520f9c2298415076a331c42c8b9313de27d448e8929114638b41ab848904c63cbc5968a3515763d3456f80d516d239b47ba8ba4a15b18bc2664f7f90aa1e4c5cd48eb86523dfc57f8a8d149a2bf457d8f3308a610544758859218a215c66787910f262be457b8691215a2bd43b6874915da0a3438988d387d6234c41150ad882a0ca45e889cf19be24c46ac83eb07da07fc10390ac91d7105419489ef13da27d448e8cd71262228c6ac835717a20fac1f6848b03b20ac40b78197024a082c0e488eb11e53dfe1da83291efd427e84f909ca19b308c46250cb840a09b2864c09b01321f92863cb550bae2d9a862c4610f36215a656c7811959430e7eb8205155943062eb8b50a1731a2c3b6802b005a1b1a049c093217142fe014802d143a18c42dd4093813e028c0498678a17b17445aa50bb96ae17445d650b9813e028c33b50b78c62212a453c8a7008d42d62b9805d12c93fc6194841d1fe1300660088aca16712fc3aa8fa6a1572da42e68b789eff429c85590b314fa2af42298f7ea16729dc4eb90b1914642be229909ca15b068c44750ab876a0ca45d68a7915722d5c22984150e32208c4e789cd19be24c463f841b20de3562853c3b5214e42a6229909d1ee22162853cbad16ae1c646d750a596fa17445ad50a38a1a15f2850cb7d16b617445d94f7f9efe105484fc93f127a24ec48e893118fe106c716906f87da41bc1f5509d882a3df284dca4b170142662ea8b789eff10547bf50978e4220b281ac3432069108621090958eb620da6e2ccf70ea6371462e509385c60bb41375091857e20da847c421106d42363068d82a11708dc79750898d0a08c436b50878b66421625090838a5e1332840c94b115e080c73c507f8c4e16ca759c68b1d661a2c36386c30fe22f5c265507d819216e283dc6890e6d41e6170826ea07340e40e4507791ba243c3458bfd0e9a143483581f906b603442d08151119201e483ac1e3051d41ce48e8356a0e308147f78fe29fff22d4487841f06523ffa837cccf10ae07ec0d182e9111d41b66528926a0d7132c36350699a0237d2833c3bb1aa941966808356a0231c744164fff98ca40447ff5063819215fc2db4e158f3a136470a8d04a0af1d6c3a99057115d4186187875b0fbd417e010802306b541764b885c8a0b70a343c8879b051e243c45a8ab51f9a2ac282cc9a70ec1415e513871d145541562298f6d882a3db281dd03b0c05414e3b286c0a0a31b1c827ca010e99413650086c2a09719ec36b50498b363e52823c58916f538360648e0ca08b117c61050438686410634c881ea07f0d0c61c503d89fe17b281dc1b90c1140e645988e8a06f09543775035849e0e5a48dcb8f12362e42819c181016e03ba818c1810b7140be498893ca05b1c0c11b882317e63cba814c32920513ffe7ff83f0a0571db44265029883a3aa2813c52b115d) (ReplayFast.packedGroup 6 0x45644df835f139238bc21483db13160f4c5088a87103621ec44288251482006c727845914521d4c8b74e2f801600240069159137e0d7c4e48029004e20ac62d813f027620b44428a41039e006c08b8341142a38bc44f515986be45948ac8a04a2cb452c8b28a1ca2d30c4c52251658b9e2882543c35f00ce01941d09165141a0cec543516587420024005800d06be272462d8a41105620b4442801b076a2824717c72b0e4a28a427089ac86bf2204415888122d2212c20988470ea220747178a1d14420c94006800b00120e841af89bf22ca28a42e78a0507b6209c4c586f1040a0d5448f8c23143212f47d3516f840a1c2c189910d127e12228b6c6431a5545ae2e789baa2d300340058009138218c450e91678b9628828b2c81b22c9458e8b18a28a2cb0034034802b22c71a747e1906aa2c31db4835515f89ca1bba8aec7530035456e006800b00121c8439689ad13163fac50c515980ce019419d83d9150f111c543515781ae455625f84b917f5454e189898aa2a31d443a986c71451453e46389dca29b157c304514b903a39028a4c7710ede01c28a3c2370d060e140828890a28b0f648a1c0eb06dd1e36036806b0f19450626e84df17bd44fe21e843f00e131864248847087a10fc630513d8eea2eaa89cc439087644e289dc92d102d44e672d80710a7a211a89bce6d0c4e212c4238439087614f4038512585a64492895d12b16fd44d60ad8608a267172c5b751318ba62b92897c5cf15c944b60e88678a2572b942e98b5ca253162446451278f22201a892c1830891448e1c18c199832249a890c40b0592104288fc41913f544760d68670a237377420782fb1d69446610f86c2a22f0c4c38a87e4a22b10a41da82052219444e33d881920ee1aa270bc459064e385c5f2511199ba26d2840c5732102258a887c42d038e124287ec38321fa115c45c50b5906e20d4216842b0a4642d2886c991123a442e355910990260d52866c593118618748198605149e18226fbc631108e212c16b8df700e2427e29c81b38cde19e40d981d29bef06240c6909e9b8b11b42044bf9897a160c4b0d0cd0d512546340832b1191252e0ff8bf88b7f10bc3af883689d71a04195897489c31d4c33e86f30f26371427086d51a4237dc4cc8db3004a149c66e8ca5136e317441b90c90fba05f415e805d19c22594278857289c31e4c6e288550de619f43a984eb0a9e25844db89b5132232943548835092a252c4a885bf09c1252e293894b0b461302883c3cd072d440601b910092c31e4c6e288550a9e13ac01b8857220e06a4379867d0ea643243ee88b912c244243548c2313ca20d42918572a213153c29085729b8b1e4c379867d0ea627bc4f689f1132236cc65289b918ba1aa463b8cf71b8a20d441b90c9057a075c293817d116a23cc5f2820889d71e4c379867d0ea6442442a89ef13e226444dc84eb0d51442626d8aa50f261bcc3a9910909de1f72884c0370f261bcc33e8753136e26d44d98991194a31fc62e86a918ee20d441b8857057a12ec0be9107220322bc88051078f261bcc3a982eb05c233dc4cb87dea20b1f0c43851038d261a544e151018a9e43fe0d48bdca1fb0e0c1758384a1f709341e88286a1f3032c1968356a1ef10a41db891d13220d741aa80d30196204c19586ab0d5a1d743af84b517f532ee2da85b7032232ea87ac6bb0d7a1502789c81b1e2543ce3878822a1e30044009803aa1df191c6824923877a248a876c7a70dcd438638c8822a16300a401685ba8bbb177485850df8e06208a86ecb592163174c5bd50af8baa2d32853d01320ef12cc2d9507186b232148094bf789922fda837c64316e541363bb90219106211a7fac5830bd13e865c58ed58c862df2638c9cf104529ae441884a913f227c4478afb08a62934546841f065229ac6388afd1f4221648628857199e1e443c98af915ee3fd44f189dd123a24bc1f58ed507d93fd6348841f106e1d443a98af50e921c748264fa18b3e281c546841f065227bc4f6891d194a24c46fa883708420fac1f6860f0c2a185c3a88753051a2bcc44b88b515ea41dc57c4ed583462f7446c890b200a0d6c7f880d121be0542619cc3306ad31c66388a6b949a281c546841f06522bbc7d08afd20423b544f690c510ae333c3c8879315f22bdc53589e313ba247449783eb07da068c459807d11a2243c8028c6506b602a40b783b701b529ae3488a4d140e2a3420f88371fea1d443a98af315ea164c38e8a6aa043281c546841f065221644f789ed123a32944988df5106e10841f583ed02e21d643a98619112e22d42f288d111e623240f1820b18ca0d6c09390e2a01b1c1c57a4ff383b6082a7d0caf10ba22bb26fecaef18e31734578488f913e223c7d08c7108a60ed46fe4fb1a0e22f7276ac41f065232944988df5106e10847fa83ed0eb238d60b886189bfb37f48378ed51c6a3fcc48c8fb09fe737d430b84210c2a22d4487841f0c1e0ca44978c7f1fe60fac86290209f633b548708df49dab38d46fe900c9c6b0ca47d889049bfb38d420f8aad1daa2ac438e90af127e24f4344891d194a319441b81f91bf93b5637f87931daa4322806d00d20df42c44f3500da01a190c5328ff498e33e842298ab9146629e485383b5083e0ca4837841f065237d441b86150c2e31c445a88af134e1d845338919125e)) (q (ReplayFast.packedGroup 6 0xa842084fb991e2082a7d8c54f0da93be649e8ca51aad0486004800d001604844ec4c2f85f21d22331c8f9047d1676181847e824346c45028a11064e00340058069001200ac09091dd23aa0f6c4c58fb1148221ec7dc90570b3a21a4617867b232a28a48b089c28b3b284419391b1140a4774006800923aa0f6c7d88a411f7221ec4138121143a0e8c1af8029004e194c77c859d026e479440f8663238e211c8ad86b10e65415e508835f00ca0034005800908961134436886b1312195c32c8653239d3816150846f082130be43d88270de201a4434886d0f220c0c6178a2d19ce1f0c048857d039e38127dcd1dd1f62290443d834d00ce0194006800b001227242248fb914220d7c032800d00160024225844d131221b420586531e493ee621491dd1f62290443d800d001600248d88a0523aa0f6c4c58121143a16045088327074600a40138fb90916070c09b80f91df2386c7e1c60d0ce53ee6214800d00d200ac49f893d123a232465283550cf62f94102875120d628a27d8d1df001a002c00491b1140a47748ea83db1316048450e858114220c9c1d1834d00ce019422c8fc3139211248f48857199e39ac7d88fb907013ec64ff89f917ba25e4214801d124e24a46528cdf12ea24fc5f2883906aa3ec48f087d9057e18543b04fb9801a002c00491b1140a47541ed898b142208dc516822d13fe27e422c91e9199e39ac03e89af17ba215c3c884290b020c9c1d18029004e476409b81c3091624fc49e891d119232947dc867b0f422f94373875920ad47a62148459064e0e8c4f789f5123a24a445183550702479e13191e0a2c7183c32190171aad3f0e5088459001a002c00491b1140a47748ea83db1316048450e8581064e0e8c034802b1f8616748f289ad046e0e0449389750cf619f48b151e586be00340058009182a270a7e1d1dd1102284422c800d001600248d88a0523aa0f6c4c58327074618848e388470ea23f0c1c08237145a255c6738a2922de006a7e1c8810c42211c8e3892719be0d541028fc2a3bf00340058009236228148ee91d507b6262c5088327074611541848233070224a449f91df148247844e491e5130a18848e38488a3cb0024005800d14220e8c8d88a0523aa0f6c4c583270466478e3218dbaa3c310a424451df942211541d18327001a002c00491b1140a47748ea83db131608cc1c08929127e0c2416d8029004e21ec8ef8137022e3be40dd886ca3bf21ec1af806700ca003400580090386073c2438091082610a420a8657139226244348d7b0f7e059c153840ea3bb048450e800d001600242e689c6a3b70c9c1d18457020e0e0a7fcc2011ff13ee62138fb89ab70e8c2268d5aa3b3284419383a306be0034005800901f2045c0da83830376113420589888243003400580090b3e42fc4e490b10c3a26142c481211c81475e3508822824342c4306842914220c9c1d18d0302420d528eac029004e00248e9c13b027e46860d78116824328441d18327234228e440c8429236228146ab89e313ce24a446488a3024228a4102867d141228b48e8c3db1d9d04865088327074600b4006800b001200ac36287270e3a1cac00d89ad13160c4c11b849102420e128d0c819085200b40158d5713c6247466b88c906aa208c37886a12341472e42c8ccf0c9d46c6006800b0012472c8d889c6a39f3c9404882fd0821472e51091cb0b9e42fa8e5c009001600344e4806700ca0d342248a111442040c1af8029239618342e789d31186386c225844d08b22624520840b10f63c9443651cd8e5a0f728e5ca21005a00a42dd85cf1439472641588270e560f728e3c00d00160024209842913924716440884aa38726ec8e0c5cf13b146fe4dd8a210ba628628ded065106d46ee12b86eea34b00b401586f10e0646928dcc55d0ddd119e2338383034e21628dbc527106946d6054814ea36710bc84a51b1801a002c00491af8baa27628d6c6c90f161a2c36251ab8b2616e28d4c6151069469e4968384a34b34e451651a38cba180a8d0c6c51451368e6d18372a33f208c8cec8c7139932f611b83b3197a29da617c237185e0d7c1d083a51e0a28328cdc7990c9621728ccc121091505d624781750911465e43b8868a32b003400580090cfa270c3dc8a2ca3270fec152519186163ab43ef518f8ca621b28a8c02d005645428c6c207084a0d528c5c4651d5a215a8c4c2a10e91461e4dd918582062762090c1c301f200a40138121026e28128c1c459070145e62d3835886bf00340058009103a0d7c8bc51818e1e08146bfcd7f104545fe0df81b9081930de32b8c3686bf0034005800906be45f64e3917b8b9a27628bcce4113a545de3b286c6a2eb1edc3da8090a2e719fc340888aa2e3019c013802b050e0a2c1798320a2d70f6c4155159846e09a28a5c6f1001a002c004887b110a290400d84e10ea62f9451689e30e4a44544c54e4f862638be3c98e8086bf003400580091442452c50e835f22d52a1e0e1867086bf002c004800d22b226fc8a58a1d150e0d7c4e483250052009c0348e2f07a610a4727882722b6006c8b881c3026e3be408b8677011a15f28adc72722b628a28b8ce2f001600240069159137e0d7c4e4842907b6262c8a58a87064a206c034802b0626124449f893d123a32941aa8205145241ac8b2c751106d393e0058009001a) (ReplayFast.packedGroup 6 0x34005800907a6470a4c2c02b14520074006800b0012274c858860d144227244c2883513c642e451c8a0907a2262c69d9114941345d441549858012003400589d3144227240158a290ea628d44c282051412286450a9057138d28563968c66930b0024005800d13a628844e489c3216228545208429130a271c004800d0016274c8588a21139200ac514860d1aae278c66b88230e1a2862510c63121612856306802b14521d4c51a8a21142a39068348c6494431ea400e846d10fa21aa4c2c009001a002c4e990b10c1a00ac514801d144239042bf8593130a190c85f89c90ea6355c51a89e3110a24744b88f4d235e0d744dd91f9823a17228fbc6910f7a46228fac7b910d547ce3218daea3e321d443551ef836a04428f6c1b502cd1fb63f68674a3d71c8c67a51e5884a081c1ae51df861a080c13451d9882a0ca44f051c78c9221628dfc64b1a0946b6270801a985f30bc12c435f86be2832617c301185d469625a867f0d5933c607c8cf0a2eb002c004800d06be26fc2cf802b145242fc4e4914b1059454622e8c029e0b190c42c402990ea21b2013c01d0052009c7a6813f0cda42c21afc35f1e0943ee39290fa9f8f093473b809105013f16341868511213b4e3018d3f8ace1d1a4fcc7bf0cb621c2090c19b033a2162048c2f5064101a643887f110d9019e0e98676805734fc015406585fe0962015c00b0012003485c8a3922a226fc4e4802b148227e400d91a502421bc4395871d131626b4016c79322e100ae00e90b91472019c016802b00ca28d443c8727105234e41e88fc508e611d418f809122ea3b4c624406580d2112c0324069a17228e43e9802d005601a47e35171862610a47405151803a0d7c014802b079a0dc2034d1a50e3a45c400e835f00ce01a400486b10f16207c8a88397073e0f4c4128efb10d94546006800b00d20964047830105f221c48a8874ea34b019c0168069005646b28b8d17100390196004800b001a272409087d3217228e400e835f00ce0194014802b08da111c50a8373137e2f944f388a31eda28248b8c3d10e5645c28ccc489230b20dc8bbcca5127945462fd85169f8b00741af800b10d621b48ba87b7037a28c612c839e93f33f144fc8a30a173002c004800d1432415e2e889d8a04b23dc11e4da385d6368a0efc1df03ae0d526d1c2df091134fe85c8a30945b1a2c8124a118666161c4ba49ff814e2fea4fcc02d005645da090c00d001600248a8401d8012002c0068121141a28448c2832f131247644e4835f005200ac1b883730826007400d89f922a220da4fcca111b46290422c91c7024228344f189e719ae228c8d2848914720c4c1eb8a08803b0484506835f005200ac1b9841306e228446d18a4108b20024005800d230a0cbc4c491d913920cc41998813238e27fc4fc801d20ae20e44f189dd13ce36cc66b8c7f11464694667885710b2122c2448a3905c606741eb888519ce33a45168bdd131626b44468d3f0db2135c50c5057824228341af802900560dcc209837120ae28e41ec800d0012002c8df50578012002c0068121141a28448c2832f131247644e4860d2162287430a86171b46290422c91c713fe27e400e91a5139e27344eb8ca518fe228c41b8857199e2164245848905c6067415d8c029b470024005800d024228345089185065e26248ec89c9238e01946d1860d216228743079199130a194c8f5841323da271c8d289d7114647948ef8a3510fa415a8efd1850012002c0068121141a2844197898923b227246d1860d216228748cc860f130a47ac20991c700ca194c8f689c7234a275c45191df23c947b643d898f10da19cc23881d2a3cb0024005800d02422834508832f131247644e488370ea2194c8e3802d00d200ac8f2848b1452070c363867110321a2c30185550a3147ae0908a0d06be00a40158372a3cb0024005800d02422834508832f131247644e491c7106e122c3a981c3146a21f433951d986be00a4015843706e5475608183869b470484506835f005200ac6d19199a38e04845068a1106be00a401589e313ce24a466b88a3234a28e48ea8373145a104c8cc8386a30b28448c2845914820024006800b23b221dc43e89c90036477e006800b0012477c8a8c75322a2270c3458a28a3bf0034005800923aa271c8e391a5139e32940908a0d06be00a4015837323bb104c41b51d9a30a284422c9057148147565088459148221ec82b5185a30a471e0908a0d06be0e847825185824228341af8029001a002c004802b230a24ac494892d133a24fc4eb91a514720dc41b983d70826262c2448313146a28b44428d3b19ce26b46748a290cfa1b648d7c00d0012002c67389ad1442136c4e051a586be00a40158121141a0dc4006800b0012208c8d28a0907aa461e8d789baa30b2844006800b00120e0c8e3893f19ae461c4e38121141a0d7c014800d001600240158371230a28141ea898b1046469638791a514514616508800d001600248c2518794220e0c0908a0d06be00a4006800b001200ac1b883d9230d473e3078838a38f28441c18121141a0d7c014802b06e6104c8cc4a2d82422834508835f00520034005800900560dc41b983d70826262c2448237062628b46348a349ef710947bd42b7884a0d5415b8488a363034445f46638cc622f28cac2b117f5458639186e6a2b7)))) (q (q (q (ReplayFast.packedGroup 6 0x21ec5638453013e18f40518d97154619c431f888515764974561841910b227d4451806100c62a3c1898f6d09122a4c04e88a51515018e04988851576362c1e88ab31d9a25fa030c05f1536024c43d8ac708a6027c31e80a31b2e2a8c338863f24ba2b0c42c89ef12522474041807f0cbe230c064841901022a5c19780611eca406a030ca9700c2018c4528bc124b62a2a02fc093251a024c6cb8aa324ba2b0c040807f010637cc55f88851576017c1d0809d1516229480d882d07460ed45578a96813b02745df405f9be62afc41e805f0ba62a9a557ca8f1b161cac935497fa48a2aba02fc09f0c7a028c338863f10aa49745618083010201fc6cb8aa31516229480d842900be01842248093110a2aec04f863d014619c44288dab13de27b448e8ca517ce2f945578751156e197c2c988c30b66032406f84c706ae25fc19282a324214a3e2149263864e0d5a41ecab70126498c442883ca4c7024c931928d958e21ec94552638f2218f46cb8aa324ba36ac051809f00fe020c42886710cbe164c46185b3103e02e47709262a5172afc2e88aa6a513184c30888ae9dc3131c77052878f9e1d22942c42d2507185c41c52819146124293fd1e91a5549f61e9882ca4f70ebc1c34c618616318293cc75b06221f7a932c5e7106a13ec932527788fe07b420852758b32207a050c3ad01aa10a41938c1924b50276050809d07420f041db8a8f1526362c55984e1155e087c395828aa4e71e6c2328856a4e303541ae4c258b363092937c21906e549b63cf8856a4d72abc9228ab2a4d31c5c64cc04307823262933c9ef10a949963a88746a4c70d1c4bf5261883220da92fc42b0911497604988811079496e22c8c20a4b314543015257854a1d3a5e9c71f17a5372e6e58488a4ab0c4c248525391c60722928c7151b19493e1b880b51ca5493615d8488a49721dc42552498ea21f644268413091109e61cf82790731491e0b1840ea22730d48894dab9b5620f2708c753247e1aa26d5c0931b56221455d4dab9b562abc0498e11248b220443d8ac309c22b1a921c4a509a149060b18608a47f308c4f28834a47b16cc91dc4a5099948e625286e8a46f25d44938c209e7b162479e8f04817f030405f52358b2a3fda919c13f027a02d408b523181d616d2917c6ad10260d62916c4a70e8d48ae3b784c50e8e1594258522986760ce4913c4191639353e38882051a9e292a747c4371d1d420e5eb9082a44b27d4451848880cb0e6c0328398a05f005c0784a45889a0cbc522902f07d5488e151874ca4370dc41b6818d2435488619d836d243f10cc21a8070a43b0cf4347837106da1b0c362818d0a7a486e16b8070a43322644d84c078d321cec16a8c071cf9485e1a383491395485623787c110e1484e150840906061d22908c40f0bfe1d32907c725190d483641a88390eb2108c456520b8d461d824f9c94713e531e61898a7718f21f7a904c68f0d8d481e29f819100e13e4e2c78f92a40b05fc0b35203a40218dc72c8cdb0872212279ac5ed0bce06840b88f34a403212c423843b19b547fe5f6843f109547f64c8891d22121ab28fdc24b0dcd35b63ae8d6ca3872a5c008800f0026272a8d7c857199e04841718bdc9bdf0cfc348833d15060ce419d8f130a66128425386e50dde095c6f787230f1d464e01280230d5d461e3519108a2fb03940768166a29b164c8a68d4c9df7030477d517595160044009800f1375459e19383a30701452e40e8397073606ec088514990da3bec1cf513fa1160e041c1823702062b6a845cb7521162ce289cc3710176394a630c311180500260048c60a26f002489b50ff801244e2878c009227d42fe00490f0995b002465650b98012452275dc0091d7532ee0048cba9bef00246fb447b801211ea7f2c0091fc93ede0048fb69e4300247904f7580123dd278cc0091e313ca60048f28810f00240434f1780123c5a52dc00914b5021600480848077002401d40898012022201ec009007900fe004803e950700245414e5b8012396a3c3c0090f0d39660048e589cfb002473e4ebd80123af2729c0091ca5352e0048d4a99b7002466d4c0f8012303a623c009188d31560048c54982300246084071801201c2605c00918152fb60048bec981b002460648458322061420646e98a7a13321b1c363103a21142d9853d099a1ba41b14a398c862152422c00906c625fc41f88450c7628e21b1c631108e22044268e5d00360d8c4e350b18a5e145a834c2c923252906167832086c7002440e881b007a00fc2da836320d226fc66f83b9139e2f545208822a0d3104c19280c906c626fc1dc83569d17060c0b24e5d8c62408269dc2c7054928260048a0894831bc437589ac94733aec4e14a35830a059a514c3a9064e397441145498a9243fa510c6910ddd28764e389d9141b17444e04a098f221e4c54189ac940b0dbc1b983d704492616440882a8dd31db44e141fd8c9a117442e402b90ee211a013c6910f4e1ba200ec20303fa2fea006c009007a00ec19283270652272c715898880170f447454009803a00340058009004e283401583cd07960d7e8c389c680570d7c013c00d0016002401583a1077228e41db8a05004e28748b389c0805700340058009130a45f4504802a9433172c4ec402b805628a4006800b001220b4415888122962722504c985003a) (ReplayFast.packedGroup 6 0x3aea65dc05f197537de02f8df688f7017c23d4fe580be3f92736c05f1cd93c8602f8f209eeb017c7ba4f1980be3c62794c05f1e513c5e02f8f168023017c008400f80be003a009c05f0025396e02f8e5a8f0f017c3c34e6180be398272cc05f1cb139f602f8e7c9d7b017c75e4e3180be38c26a5c05f1a95336e02f8cda981f017c6074c5180be3142623c05f188d315602f8c548093017c0244c4b80be312a038c05f00e1302e02f8c0a97db017c5f64c0d80be303251ac40f146a10229b1c01503ce103c51ac1b714694d865c58f05176d4d7e02f8fb7001e004c008803f0dd94d7633e86f50d514d6e02f86290c4a01c29acc81d0b2a165c1b8821100754d5e07581890316450c40e85b4a6ab0ee45ea519d86520ee48ce8bd4a67b0f2c075933ca6a70b4c1145351876e43e29a7c05f21e221249a6c2d506e5401e02f8013200d38ee02f865b0cba38ea9a5c88d115e0cac5fb534990d6496c1cf534780be396c3c55345903214f429f85b8a687017c10f91190d8a14f490d53418b9a2dfa99fc459176107761d781dc8a6f19cc33b85370af907760ee8822a43f017c90f533da2860dc499dc2d326730644223533785ae0b541ba5335a2ee4982331cbe90f264314783855308be0cbc79784670cc5233646688e4a55f017c5f687488fdb1fac3f6500980be004c8044ec180be0e6c37592af0dcd39fe73f87dc932b06fc7604481874a08dc37c867d040a1ab44c6899517e2241c647838104d212041aa533390361bac77b830104ad4cc602f862f0c6601c2997c345002a31ac1e680b514a54cb642e8db511494cae3128608a653116442e4d7f8e0e35fa993c74d0e8e0bf4152532580be0044007801313114c8e3a393230e954c7e02f91ff263e10f472c53238d324c8617d82a4a63f017c8ff86371d7547fe02f91ff108d4c7611b87050db14c6e2ae84a70a2d4c6600c8511054d22fe02f850d00e2188c0aa860482871c9437340cf915e22340678143117d4c5e1a48347137d4c5600b8110a6271f1443852c9836a4b223fec6730ffa19c2988c18703a54c3e3078834a61b056c207530b85361d22984c5d1160d4c1e63f8f04a60b23d44765303960e1744585530188560c4424452ff915a22c445c88f113d64642639c909115907764eb88a3139a2fc44e78931194a10641978cb724c2108479783ed07d614ac0b888ad1b46077463951b58bd6179c0d191b4a5fb1ed443452fb8376031a97cc9ed17d10e2622f832f07114bde2be866ea5eb20d46508d2aa5e7138458a52f19bda4bbe6509260a5b312f496c52ed84aa1b9a975c0a511154ba6169840883c3078414752e78c9a21640d285c8a5cb13ec3a752e3960a4b8693092df99423c3a96ec4bd25b7136c96cc6f71a414b5e582832f16054b5629885189acf0e8c6b352d3a29e20d2968cb3d040a2baa775ceeb15d14b3e1d183b515d14b363058603030a0592965cb430ea62cf2964c0bd02c94b1e37b86f316ad4b1658a8b0916222ffc58352c380be003c85f52c18cfa1b5437c86f315f54afe1248396a57b063422452bb87a210440f68258a13b292c671909ca56f11cc95b52b98f7e21a295bc7c110d54ad618187ca9833306461052b380be0044009800f13914ac63a887471dd94abe0dd8c4aa55b21ec43449e196e62de457884290ea60ed44f0525b86023ede02f8fb6a4571d4c5bb87a916f1171e37c85c6911f098444745038d2e140a8ecc3ad24b51f2602f818100e11f1e3e3808f0f91420604d9080a2df0ed48b7401d8046007265ec7031979450601b9140913f0d3444f4eb38eca3aca7c4c0351f11140e281922a9c2f0e8c70b5181877a4602770c4a51dc13e3e5158f8e9ef70ed48ec4bf7876a3dea3bcc77917ed42ce38590b29e2b159c78a49f78df227da2a4c09b0a913c6e34a8f1aa5571a6491152398f7228826e2c3411b8941d615a90749eb31a347ac4fdf85f23f7a35bc6b7247141a60f990689a77079c69d51038d22440a954c05f0022003c00989aca3df02f48f752a780be003c009801115054a9657e824d173d33ae02f8cea9f6f00447db52a386720dbc1cb841308961222950c0150432394a94fc429253b0e8c6e7529b868e207a94cc35506ba0cb406d529780860f041385295895a145a6dfc34108da0e5a65ac043196a36fa927c3391ca6493c00a8064a5271c9c64f5291883e46f2946c0d5074e0d5a945c41922d149ae075925d87aa0dc2922c41f106d486622c9166a4230af415c8268a34f0d0468a510b83de095a64ac22d19293d968d389a09d971064930917722d137ce0f382249b5703ac2dc4d9785461d226c5c105070935ce07583729ac310a488a8d3393c620da615cc231a652f061228396977f11346b94ac799ba337c88542e1891612441708314958700540f28e52957f0c9c1c24abb8d02075c3554ab7a4321e92559cd6104792abe45c82eb8f3e215c17588a4954f16ec2da859509992a8e1938eca953f005c0774a9b9bb2215a54bc8f704812a4e66f835c951f0aec160849095170ae418a497f9152011a452c67d0dad20f61e981108c7b0ce488340a383ca089204fc3c321e502763ab88ac8127116433e86f9046e398c36b40838ece2132040c237133501fe3b3884680bf017c54f40638ea230aa02fc05f251501860bb848a80bf2a9c02f8a9b0126)) (q (ReplayFast.packedGroup 6 0x30161dc822d08a6227c4118245139a2c8c5f89166887f301421e843f1e3d301640e8373272616b4656884c955f20649bc89cf139a329466f8c7f155e2dcc6a18c0516fe47b42098dcf08960fdc42b92030f222df441b87510e922dda6e7d379139e337c4e68c7f155e2dcc6a18c0523da165c2ca89d9103a373c0c1937d0821373e9bc89cf19be273463f8aaf16e6350c60291ed0826164c65293750b2e16544ec881d26c6104490181671e4a2df40da81ad107218349ca81f903ca08641cf8b0b1b9e2c8a9cac81918aa4e0633887ff0ce54d8e40c9380a3db165c2ca89d90b26207440c91ed26c610249c0c1e7052e3c829b1d37d081e06dc0b351ed96fe165c2ca89d9103a01ac9b1844b10b218fc901933116fa4df420781b702fe4e040fc8219161647b40088469253e2c8a9c4c39b08fd4e0640e881903ee0bfc8f68010a6c7165c2ca89d9103a4e528f6c5790ce130162cb859513b220746029395155e2dcc6a191ed103a164c2cb859513b230149ce807126f2273c66f89cd089611b4591938903f208649b18b0b27024a742148b7ca7132fc42cb859513b2207440c937d27114e4e40e80ed06e54e2620781f7030208b49cf4c05955e2dcc6a191ed26f227345f889cf19be165c2ca89d9103a2064209921f16164e24225846d07ee2c8c94e8c0522cd4e262098aaf16e6350c8f69379139e32942cb859513b2164c40e8819271210ec0c8818303122df4208883703ce1d44361887d10d61fcc33c538993b21e1c9cb51ed8b2e16544ec8593103a2064036806f0ef23c845ba81f903ca079c10c937b27362c2c2098a29164611b41cf91ed0821350e5578b7326f2275c45189cd17e2275465989cf19be32949ba85970b2a27642c9881d10322de46a1938916fa4e4c9cc8751106e104c9ce93a10ede2dda9d0c0710f160a8c0fb8409081e3714116844b03022c8c9cfc37322ce2c2a9cec06b052e4e6e204840f08e2059a9ccc5930b2e16544ec937526f2273c6528cdf13aa32cc4eb88a3155e2dcc5bc8d4327122df49c988190d8e13249cbcb7705461d2495587bf0a2d4e569be8408a7272dc45528a1f03f2084c10c8af116161c548d98be5062610a46ab875904e21224248835d0c26225c0cd812311d207229c4cd43155e4e245b9539190321b1c26485ab271f21349c6c43b271710e4038538990ee4e0e318884b108e10ec6564d079032341a6a1cd4316ed48463898b4c9e3f20640388e8f995a3c7a6a1cb7f0b262dc45bc8aaf16e64de44e68c7f13aa32cc4e78ca526ea165c2ca89d9154a299450f881d10320a8c6a1844b10ae333c42c87910f261e6c3248c4f0e922dd445c875121721db43b7816b16fa4c6c41b88350dde1844116824726fe22b49088af09a8727641518409082239f4209818302ce42e4046808b036a4aac3e790b11ce21b1c3608b2303f208643788a2916152abe9bc89cd18fe165c2ca89d90b26207434e93831a862dfc5578e8f16ee3a7c3c88857089610440c18167011a022c0da87cf1ce24bfe22c8b229d3f20646278749181a0b5c299878e9d1f2de42c98b7f0b2e16544ec881d1032103c20481b70896059c42b806d0f221e4c5bb8b75189e4c6c3778f1b04a611fa557cd4316fe164c5b8938326f2273463f89d5133a273c6528597103a20649018b7d155e104c51a840f081206dc225920510ae21643c8863f16ee20643fe8748955f2a945328a1f106e20e45bb87510ebe1d743098749115a1e443d3885710aa2dd40d486470dea2aba6a1ce9f16fa350c43a93811a9610e472d4d439d3e2df49c1937913aa26742cb859513b2164c40e881916f21c1c97f875116ee1d2495587910f821efc79b8d4300222294431822d0812104474781f7082606d458581f9073e28a459152ffa706207474f8b7d0b26165c97f8409082210ec792887710d94e1e06485baa5ff2de438393831d3e2df49bc89d7114627345f889d51372273c66f8cdd26ea165c2ca89d9154a299450f844b08da11c42378b230022150c9c38413087610dc21c848b091201c458583130622146c1938357070605cc0cc92fea70f165c40e8593146a492a74fd38326f2273c6528cdd0b2e16544ec8593103a3a7c5bc87070ea620dc41a84130c1a103c20481b702ce06045f38b0b06e607e4357922b896616ea74fc81d270e1ed43db922b002220dc2388e9ea70f20645bb87490ed2313c28b855f270b21f443453838b2e16549be89d8a70321d490043e386da0f8c1b952039106480a9bcd3790de24dec5ba881926fe1bac2ca8f610dcd4dfe9bd8b750b2e16544ec824715e21c645a6537d85462dda9bdc70116994de69ba8822a6ef20643e188710ac61bba882c65722094dd69ba83af16454dd69ba83b916154dd61d085970b2a276440e93750736452c075935926e54dd6122937387862bc29b8c4db0c862d3a6a9c857199e354a926c2c124994dbe1d58331045e460a9b6c9ed126239ca9b5c29708114da63d587ad001d4d9e9b386970d32262a9b3c7470e9a0bf43d59008a6cb4d9457a8703171d4d9637a870f15ed301e5cb870f15fd017e02f8c06a40f017c903521b80be486a910c05f2441480e02f9202a403017c900521d80be4872004c05f001144de02f9136a1ff017c87f50f180be43c285fc05f217d32b602f8caca173017c85c4ebb80be) (ReplayFast.packedGroup 6 0x2dc479c8857103215fc6e58b7d083203ec5bd8f6110ae1e446678f8716f22214673882716ea1c9c5b98b770cfa1d24464828d26c53e1e3c88aa514ca287c6988b7720460faa7b0c79101f62dec2cb859513b22064197832916462c2c672888516f21e4c5bb8b750e8e094c86886ee9e7320642bf85931b962df420c8b7101f62dec2cb859513b207545528a65143e27bc4f68db3194a24c497787511e7220e47b086490c8e184430985e310260cbc19483ef16462c2c15a83cd19ca22bc416888517ba1bc45bc82e905ca1d4c36b8b7320222dd279cc8190afe164c6e58b7d13da3ce420c80fb16f6165c2ca89d903aa20749708f61065e0ca45918b0b079a33944428b790ea62dcc10c86c70b5e0dc27b0cb710c2618444f68931194a27bc5528a65143e0fac1f688c9203e0a340a688b116ee22443a687490cfe1a0c2b08b7316ea42c438e86c09e73329465b4dcb9b9603ec4c28b7a9e6f08441b64dcb81f62dec6e58b0b110218c41ec8df71e4b212c423877d8efa43c26e5c0fb16f6220419480fb16f615fc4138dcb0e4e1cb43908b7315e22dd46e7ca4b0cfa32c26e5c0fb16f6227c1ed8df6955f1b9c7b086ea91a7086436340fba6ea4de44eb88a3139a31fc4e78ca511a62dfc07d8b7d155e2ce42c98b71154a299450f841908a632dc930848b09121844309924d115e46ba6b7c9cf139a329463f90c51ade372c3cc864710a9372e231842121d222e49064d6f939a31fc86289cf194a108442c8ccf0c9222e45ee9289241934c6498893713da279c8628859084220e432486110c26300a602c5af06e5234e07d8b7d0b262dc45578b390b2e16544ec81d5154a299450f881d08324dd4469887d16f248440ee8b23180a2f544e789d513ae329466f8931137226744518837107210843a987590c2622c445a88ad11e223e44878d310896113c22888b90f2a35bc88b856f169935be0ea8af104160914632839707922c2a698c48906160c4c3ec823d051e1b5c40983ea980b287c5528aaf167203ec5be88d310fa2de490881dd16464dd46ef8c0483bb11340ee4c058b2e16544ec8b7504a603ec5be8aaf1672106440c88370ea22ddc79b874721a22882469d37501f62df45578b390832165c2ca89d9103a20644698751106e278c4f3891d19ae228c6e58d3116f230145ea8b770cae2dd48fa86591add34c69ba882310321bc49bd937f1a622dd26e5c0fb16fa2abc59c84190ea220dc4f18cd70b2e16544ec881d10324cc42d682d505960b5c0fb837326fe3e1c58548d381f62df45578b390b2e16544ec88d316ed35be0088ceb08e60bec59181f722d23c945784c0590da21a41818c050022156c3374c05836219ca469caa5143e234c3e087a90f7e3cdc0088b790df61964436844b08ea077459148d3903221a43a486570cb2148614f8010882f18c401540fb882e373c5b9937d16f21c1c5578b390b2e16544ec881d103214845bf80fb16160ca41dc8415180a234c331c28d03ed03ee5578b390a422dfc22984171b9e2dcc9be8b790e0e164c5b885970b2a27640ea8aa514ca287c2bf8dcb1046273c4e689d718fe2fc44518f0f1bda431466786490f2622e45ee863116ee2dd44718d6f16460cbc331838312ea0c4c7f1848f02ea03ec0e44d6f8b2e16544ec881d04a635bc1b9837108260f24244831315e135be2cb80eb01da452c5f683671099148620b8dcf16e64df45bc8aaf1672165c2ca8521161635bc6e5c81d23ad35be2ca8597155e2ce46e78b7326fa2de420b852116161c1c4ec881d1032208c4e789d5139a275c49889b917e2228c79c8fc9082610f472d822d16f22ce443b802b23fe1d446b78dcb1e5e0c4c591824515e13f26557937d16f2105c2ca85971672373c5b98521161620749c983730b5a21345f68b769e732ce440e8f3908260dcc2d6924a9e73165c2ca89d9103220740fb828d1e720fac244832f06262c8c57883c906e203ac8a54f39889611345918397079621dc8a445218e0e276440e857f10320ca41dc84151e7207dc1468fc9104624cc4e783eb12ea112c33e8b7516ee4ddc2729238882f373c5b9937d16f22abc59c81f9082e2c2c1dc8d5919be273c5e844178b2e16544ec821115e2085472d81e503f2373c5b9937d16f22abc59c859316e22a945328a1f0786105c5e88b7f13ae228c925831308260d941b5916925462c8a20bc3c306261c1c22988231b5e273c4ea89cd13ae19243238cdd137231fc45190c510ae12240ba88b92492105c45687e70a421aba9bece5d0ece2dda9b1c93307d53ce6194892310462bc44e782471e7147b640e8215087a0dca8ebc3a1078a0dc40758ad49f93335c48e8329077235648eb88c89e4b07e41088d591615373e2cb859513b2373c10b8e5b1f92211c792888316f13c965578b390b2e16544ec8dcf04322c2c1098af1077a07e410b8e5b1f9221342098e2d19be273c53b4dcf9b9e3f2440c884d0b561b1a6e7cfc91b9d3c7e3e2886a9adf2ce42258453089a2dfc591886b10da3c742b382a91ade1f2a6e7c819155e2ce421f8b0b1e3e06448268b7924220ee420983290b2e16544ec881d0d863c940fb828d1b9e234e22988d29e3f10fc5858aaf1672165c2ca89d9103a20646568f1f0d8e1b0c16485ab03ee211c4418f258de230146e7c02b16fd350e12982450e6d))) (q (q (ReplayFast.packedGroup 6 0x2ef466b947d875e208aa2bcc39285651eca2b8010a8f706fc0db8d4ca84f50d4a13547996ba51de2e88b7ea8af515ca2dc69928c5515e045942b0b260054a2b93fea85730e400c945b28561a3c35e9475002205840df86071c6614342655475868e0bfca39c29d03ed51c62378471002151be7768ba8a8db2dec2e78ae0a8d743444115469910e19baa33c09f1601516e61c945aa8cb176c567546386060bec3a4546196022ed458d83bd16022e8c5da8bf51665509e5d58859284e27baa2fd34116dd516e00c84cf09961a3c35e806d0a5e516ca2ec1bf036e181aa2dc015002233ac0b282fb0c1220740fb545988ea11cc00854578b6a512e0c081649873512c61c808d002a45340b281811ff530fe1948c3ea8ab1bbc0f7881ea8970064a15868f0d7a512c282906aa8a72d9c5d385cd16ed51465b4858116f1513e2c08b76a89730e4328944aa89b2ce42c08b36a897023400c80152893181ca17c16500da132a889c65b0c0d30e61a391130b2630e4a1754279322509aa23cbab10b227bca22c99128872e44a1fd4350d5a2c4c1028af8a85f1944a1754319e62208aa17d42f2225509e3568b90a84721f433751138ca2444ca118019099614d4a1387f10cdd508e3288019088a508a889c3472862164c61c83472862164ca1e914d07f2213488984b3287e18fc2af92ab0de250cea198ba89e6f0f5c79b5433a86a3bb45d28bab28663dfaa20c3d706d950fea18942f8b260064a17860289032e5c5d08aff16622c641938480a87b1a5440f5431a8561944a18543b89b62d52a1ccb9d09b62d5aa1bc25d03ed50d671b8b90a86727bca12c991284950c635e868f22260d1c00c84cb284e14bc95586070f8e101436f81f6a85f1414266542d8ca2180aa0ec36d06e60f540785113868e023c00c846d0cb65074889942d0d1e1af438e872b103e09742c981f7099610142978606a85b196c1a3942b0b26180c40f8505247550ae00c84cea83b5074282938ea83b181c1fc884ca2270d1c889868f1be2444c32d942b19da00642658535283a21a2a15c65b10c6509aa14c32717e9509e35e868f068e0064265852f0a6a181c2b4840509ce1b840fb54258d522e42889c65b00321bc488994238c0650862c984cea227196c1a3808d0a26155422285931186207c338931101d61a545d38b1317523bb45cd8ba51722444c9aa541f887601c2a0ec303277619c433781b110c600443e385132555506e29a84ca941328243c99103135950661d083a90736470a82bc08920ae401aa0bc15b031a103aa0acbe1070146b68d689a4a82701c42868f16a8230cec3a487691d7a4c3690f930ca81f06ec0da8410a81b0bfc23f540b836a02f408b54099742183c5c15407827e3b340255405840a0ed41364c7b8dea229463d8822a8070d2420852598b3249629dec0112779500629a853b0cf11dfe21e877f10914ffe2c9914d1c6618227ddcbb50752104c5ae87131046273c66f8fbb06ad4ff631385931fca211c3b68cad030606348a686091c6616e29fdc80b100a0bc41628729063d4fe63949342a7ef1ee443853f590360dc29f9c21318a54fc610d8374a7df1bbc37686890e714fb6344871f0dcd3d2e0a38f4aa7d70f0c7be53e982160f921b1c34506860d8a9f3c19b20714f9623a865910e14f8e01e839ea7c3107c92293dfa1ca0fb29eec343010947c63db91f0a7b711cc23a8012a7b316dc77280eea7a70f3c9e953d78cc216ca9eac657232d4f4e23a810d073945863d79160a7a314543a353cf8026270a9e6c5db0bae2b429e5c42909154f261e7804b026d4efe9dd93bea78f496c3754bd38d122f4a9e2c57d0cf14f0e17a880aa78313ec2f353bf837e159c18193bd801e004c4e253bb8ace06fc1818010a7731ef43dd92c2a76f1ec43d992c2a76b23c445853b38a2a4c9a9d8c339079239da9d7c3131d014eb6009800f002227629d5c33907924d8a9d4ccb707da3f4e3068fd2a74f1d447f053a581f616d29d1c33907924afa9d0c071099216ca9cfc06d030e4e762be8670a7371a54349803aa733394c078939780d608929cac55709c94dfe99885b4a6fb08641b8537b994e32da9bcc04b0275409e2368870917f195445f42e583ae0b941589026a6eb039c1b75363849a0e6a982c60f0bd54bbe40087f905b14a269448604a547164c6a692898c06056c2868070a49710a46d1848906aa0adc1319027847e4c1410549ff88b21b3c34189fe857710a449f89e313de47842458be51aae0aec8d78177204d3f0e214893f13c6122c6ab81c31f85484640c91d78e9e28947ef4ce38912338c1aa4eb988723ae28a4c631249543a61e8882ca1a30f141d78acc9f930f1456e4f61a296091401e477d9a961df479cc849108e18e487849ff88520e8c193885713de27b44fa891d1252329445183810706355c5f282b706ae077c0bd852b13fd372e16482a89a63114c2c980fb16f6165c2ca89d9103a15fc40c8dcb16fa106479c885710b21e4431f8f611f922de43c98d3116ee2dd419783291f0e2c8c5858253079a452c8a280eb0dd20b5c90385ba9f9303ec5bd8885104e1fec3378b770c663af2698c75116e2216432488570f22333c5528a65143e43143c98bdd16ee2dd47c38b73106e34c44f183ed119205347f14f878ede1c747ae86e7263607b43a74f618b26) (ReplayFast.packedGroup 6 0x54fcaa287270e561984a9e8ce508f155169df951d2a87131ca2955418c4601c2a9fc6532a1d54160439504aa1f306ca8e80170b32543aa9ed51f29d6536c2e58b35113e2c1aa9dc5cb160d54e65b58b7b0b962d62a9bc37306da0f2c0785535966e54ce59a85cb167154c65b6952f96b654b62e58b7caa57063c0c88372aa3b306c30e951caa530f24a5e552799024382a92cb131bea2d02a91cb3902062b3aa8ed3bf0d7a1acca8e8c1aaa4307dc043551f966e2dbc44f8b08aa3b14ec835546da8da2daaa8dc3cb297954662b38012aa2f031c042502d968e2cc45d08bb3205a2bfa9dfcc1b0c3a4efa9e1c3032785545612686eea92b004c0089494aa1f128461c550d8a761332a3dc08d036e38cc30553bf9836405e29d84d29f2b405c5d54c399872182a6e1ce51107133fe5b68b7d0b9a2eca61cc185036e059260dcc391f2a33fc9df86b328c6370c263859328f6543ca8694ff01122704a8587270e3a1f3c60d550f8b2654344338c1b98361d22a86c5931a9a100c68a54a9a05610e421d83f700e214bc3a64dc3a95206fc67f8f95277e1acca3194ff2a1e30e4a72950d0ace004c4e08dc32a15543e9df86b319fe3e54a5488672a1a1d242fd84011a2952a667f8f95277e1acc35e9259295214348355509a43e0dca9dfd5152a1233fca8795171f2a30e4378947b29fe18fc2c9844b210a543430487910ace4efc20280130e9a270433d86912552217c4f78db31a2e4eb2a8accff2a1e3e544339514aa2f33fc7ca83032a2b4214a865513965a2bec8f48b14aa232dfc2ea8ae4aa1f54242c990850c05542667f8f9518721114a2e924129525424a8685670026133aa86c7470e9620642028608aa130c0c5eb8086a953180c3038819080a1d3267fccff295251ec7ca86b328c6542423e550b801e415aa84d4a928f6541e32990829b871c9c6e154a99f2a33fc3599463187252a40df8f1500263feaa82c00f29de401aa54cf9519fe1acc61c92591ff53b5e2cd8ed7001d521e0db80850b3618127fdd4e52952132a67fcffb18723e5467f947b0b26521c00794ad2299521e61c8f9519fe51ec2c990850c120594036806b24764c9a841c593295a18127fdcf950606420c7fd5323a0e627ba921cb95176a2ecca438b9e99ff1114a2e8ffb19fe526c3018f150ace490c037932299ff111467f80130c12134440c94a980de4c9a7fdc3031e5a4c8a7cacc391ff63e54a5484c727fe058c4e154a998723fec7ca86b329ca49044e185992951540e61294a52a033094a608602a9ff003c2af9240a9fb270c920c59b248153ee4e3917ba2f6274aa7cc1df249553dea5d8822a9eb2e6c3c98ba4a92352445d554f386524f82a78d431281953be3288013001e4eb42e689d2a9db1f349534e85a9323a12a6fd4df168d53aea698b6ea9cb14bc25084caa98b2cfc3c98b42a81b2d145da889f162d422e591908b15e13e56a628ffb0d6630e4a06847908fa023ca468e3329ca213430481831f2a0592a74cf331045539e5a28b1706520fb2a72d4c5281a11f461c948d05ea0bec7fd86bd29b2131c26480870b6a538e07280e308860b6403854e1968e2edca6fc89f163153762e58b54a9b72ce444f8b0aa9b32d9ca6bcb550b962ddaa6acb7928721722a69cb5d0b962dfaa13cba71b5f18fca2f9499166e36bc577540d9ff61acc61c94270b26194ca0654278ca6509aa68cb39299f2cd4a66c5d3159d532e2cd89c2a993175456754c79ca20fb2a62c08d1c665172a61c329082a0fb2a48cb13113e2d02a13cc39284e52442cc859b291a021423b54918c0a180c0db8e332893023c23b54279ff61acc61c8475281a16642cd94c12891503640f86050c06030ca604ffba922164c7fd8c3927fe058ca6086030c7e0fe40ad840528f6112c25994c3298a11fc2ce940d05ea021c24f84c3094a01c416c86ef03f21bc4a1354c588de52749e754c388d219449e754c19c66128404454bfa8963e7aa5ec33906e14b469688b04a967164ca5954bb96660ea458d4d2189b63482a5cc3d1105552de2c985b528964ffaa5ad44b118552cea568606a963127c27254af817a0442a56d44b0b6945be214916e9ff752449ff81b728963fea8ddc725237552ae007801aa923524422284cf0b321294a54c609294f100c40f54a58b32270aa51c3b907462cbaa50c92919ae208c6ae8b2ea93f52641d78b20a93317342eb8b4ca92330e4a48844528ba11f4222949d19fe5262a4ec65b0c06526e2cc859b01115266889949699ff004c0078cff09a1525e0099495801e270aa49ce8b10995246045844518725234a2dd45b0c11512e05b944aa91f1aa44b08c23289a2794930548d8b32166c043548b9dda20daa44cbd924c1521e2708baca9032db4a3fc5cd16f9510e7998823139e3374a21545b899e134c00b8cfea8af14d426954478a6a202aa15c06d00de111a61ccc39285651ec008945728fe516ca23547f8d1e1af4a3a5447a8ae30e4a15947b002211bc9ff83f9109a164c71986030c7e0d1c17a8303089612cca3f943d290250d437894470e5a2ea47768bab10b227bc4f68991194a1aa441b948388522c3aa40d43d00325204a418f370e65521610a82d8a907202c29a84cca9032094779547fa8ae50ac2c98c391c66180ca3d801108d211bc22586f1174e18fc5d5885913de)) (q (ReplayFast.packedGroup 6 0x53c6a8589c0a6d31e443d6936900224c949de9009200e27046f683c32a4d51b62689469099204ac7dfc6551a9a3efc0d687f10fe619d2a34c4d102561acca7284cb1ff61d1c3a68f010a6a1eacaf78520a0af415c4e0412b8de2134435986bd23465744095946d0e3e3b44af984c90afa164caef94f129c250344e68c7f28d218fcaf055dfabbe0f8aaf9d4e50996572c29a88872bdf195430381ad0ce951b68d1812b2ba2134435e86b30de21cdcadc84c928d9579e5ac8b7b0ba62b82a36d5ef28d9575e07485b4a8db164ca16881f2bbe579c2c9834b2bae07cc0f7959905ee0b64a3680712be303a49bf55ef8b265772769c5131da557b62909520abc33c2456295e0ab273b44a728ffb2b961d341a18e712b2606f43034d3f8a2634faaf5c343010d56b61dc8b1aa7bb56b4a25412ba346221c26886b3183657ac76895ed0b26132440f857d27ba04aaaf6ced109963fecae585351ce219540d78674abd7468c44384d10d66306cadc8593099250b4aee857d025716d433c93110266037c095839d1a8600f2af4c33907920db2af3c0b90b6957968148618ab7353942658ffb0e8e1d34ad3806d002a56e404687ceabc7060c70755e19e1228fc5a495e11761577e19e833f2a7a577aae8c4432856574426886b30de2132c2c98df1067a0cfca9e80892bbd57860ee8b32abbf021caeb55dbabb6207aaeed42d0caa56b430255db9fb20d0c1a28989113e26faa16c513285954863a4925b2a421f3aae8c4d12856110cae88da70b26132aae8c443067250ac8d184d10d7a1acc26587370b2654a4ac6818d01ca144c22382c92b624a1aa83c3eb03420542a36c04907c20a02a17c81d073e3edcae8803ca34750bc8d185930b36541a940c3132502275a9e6d46d1d1b4f3474655d9a4aa2bda807c3f1201e0fb2a83c4cb29ca01b429a95baa34750bc32e8605234614bca8381ad011a4e72a83c65d183601a2a17d507285d56a600781592b5201c2aebd00700224c9495991c3003624e44bd81dcabab0f7c09a55d389b64c72845cb3916461134845542f8ca6574c2cd942f29ca181aae9c65329ca180aae8c81d049e0e7aae7c81d1e3a5232ae6cb4515fa2e7c5d6911f165d572ea728ffb2b4e0042a82c65b2a0957269da8208ab8f113459655c5889a2c82ae1c31315e957061e49584ab7f0cbc59755bda54e3c6c5414c339866208aa10d0852b194db605a803a9e1b3c345a0502d96562d049b68f0c89a340b4a1088190b26166c69e84d128ae1114036806f0e8e1d3499395b92b771954ad255b982ca14842b38606854b569c28695990e920a5415255a78e8e0bf43a65421a05a5084ad3872eab6f56d43c98b2d1e0e2d0aadacb3f1e0e2ca28d6c00f25664aa400891ad277956c614a95b1010d56ce3e08f2cab63090c0fb55af801e4acc9548011134a006c3a9935c841f083c0fb55ad81161f3c7df55ab81161f3aad4c7c1052a1d229eec34527b9569e76886912b4e4214266951d0e8e4cac03687bd03724efa8fad3f70d223b448fa865d10c248e43a482f9254d569e3488ed11a7a1344222806f0e9a40ec2909326ab4b181c33881ad02c942fe85f94af84920e5c1cf83cf295d568e2e88b5cab432c9c2708b2ca96b528c5894f15a96a3c52acfc2c906e5562e22c8b1ca8435084ac5559da10a40eaacdc41f07e1566634c85210e91562ea86958aab2f1a6414c874cab17562caaf852f099e5656ac685b49f7f05540af8fbf00e1564e0da815f073e07b404255918126470a9f4c39f072e4fa401d558bab1640b263dc23718f5563e61a9012854b01c415280e3010d5636301957f0c11562e84287350f4e36b27dfcfbf01095626a258372a5af38f496b502da84240b2ac3c81d073e0e5c1e58efaab0b0e641cb803b049e4b0aac1c45f164156069ff8f9f2aff06e4a25502daa3a40b4a5a84ceaafb2b542e88ad0a96b19447198655296a1822abdc255073d42fe00790bf1f6e0e7aabcd4a710b155de1d794a31605468609f8a57234204eaabac6031e2a1112ab9c6070ce206b4a59557188a62cf2a8ed085099a14ec301551988a62d1aa53c453168151ee1028b18a77f003c0b2502d8c3a34f27cacb4717662bfc59883b3089a40b278ac603210602347194c1b983614ec78a951d0b321284252951928f64efc35e889b294e55047ca847eaad32d5c5bc85d315bd3e56306844b2ad2104c1fc84390c1618fc5d48f951071559e3288568a94f1664ab394a6aadf00444e1556d868e270aaaec33b2ab955ae39384ccaad30bec17a82d8aa33129425085990e9a518c5eb84050c1606fca8c556788de196c00954a7a94e182aab2cb2707522c3aab1c29b0e99558604f8af8aabf1ca4266547b837e51eaa30cb3316360c9ca30555d868e089aa8bc81b0d32545aaadc74d0e92144c3c8885727792fd65be8b1916622a8c571400d801a2fd2a84c33b2a11556614b89c2aaaf518c14d95558e921d34aa9c5130f9d5546202860aaa9f06ec961550f981e10e47f24f1598364efc359950f28c6547400c8c391e2a06fc00954dba9b62dfaaa6c5f10e8e159c3e7554b8c3a3502aa4cb451bea2c5aaa3c00f22ea173c4e955458d663b4438f8c150f7252c488586ee9873166461c553f87662fd2a9ec81f1e060cfc0424c39802e145461c550fa77e306ca87951d098e) (ReplayFast.packedGroup 6 0x39491894c1210a1cd4024951d2076194450e833b0422004414e8243063610241b38280a9831cbc6a0c0e501da0cec264921f00e2530420444459a82111426755fd83f21abaae7c33b0d2a004414e84110bfa207aab0c011049e51caaacd561174d508e0b086550c0d44165b285cd16e93c068608b62888b262460d844524820cec35986bd1e021c9c38e906b00da01bc29a94bf24820cec8c7960f220a226c30483ff28454416273918f0f8e559c920833b2ab219542fe95fd0822441411694732adf52341535559a31e139c3e3956724820cec303866f02c20ffc41295852847441411681f7138544163788bab29ea3bbe5aa8b9b16ee2cac26d8eee9e03262460d84451a160cec78084cb0a6a441435e8fad110e1c7c359898924821bc433795ef0c7e1944a5894232ab2207aa39d47300215566ade95cf29d9508e3a395a70f2240248039611277944169208653220a181c9fb931302c255ba780c98918361114aac84cb00da508c29a806f0e521acc7809452ac272d4c2e88b749e03490437894131e02569c95587910f5619bcaf79009200e271431f96118786382aa11c4cb0a6a194ca11560d8f52504aaacc9891a161acc60d8445099614d4aac960cac1f4aac044960aac1b221c337865128a6582e3a395a70f9d55664c484cb00da306c22292410e6e1af419d941d0d66194c30383ff0e9a514aa60c29b2ab1111619d852f088a487c35e84091bba54240b187c905360a5ca605609a6d20442afbd0852bf126264c4812b2bed581e0438089010a46b2b02c4e11679580eaff8bb6ac0309541cb5581a6da0192aa5cb012b022c6a4c4c4cf025704ac4c4954b11024ff2aa5c98902563504a48c881108d4f765a48ba317622c044fd8b329313524430e89889ddf1164732498993125244264812b0e561c7439386bd0d66552c77793dd2bb72ea4aff8b41113e106458a8b1115ce27ec58155b98b2656349ff8e33296f0234a2553dd8256552c35987270e5652442c989892bb53bbe2c995db25ae3b4c22185b527ba353431f8df101720d2c0f987490f9e0bdc16c807101d252dc5d08aff176e2cc411b8eef1b7552dea6d95ff1e1227bc49494cf113e2c445738e4d16052626a48859302561c7439386b32a9626246f094b6a96715f40468559296552de2c9903b296d3786ad38ed31bc1262609586b30e4e1c74a4895b90b261cac4c48e33011a157c2aa85b5246203b40e98670abff2d245d18bb11602447c59949898b2630a47818988ab73164c6cc549182561c7439386bd0d66552c8358d412b725242afdc82507a606caa48d4e51a821af4036872b0e4e50acafd9490abfb5614a1783d31df557ee9bd94bf06e6166cac655f98b2656523a0c741103d57de2c99085099a14ecaca55dd971e2bdc5258b109d971d4c76555cb95ea447c59355c186720f34a5e881f03d6294aaddc7c1002156962268b28ab2724645f88e4c9313262c4c4801b139626b488f89c8ab031d4c7bd557d8626378aaa5cc1b231e04aaa5fc37306da0f64078537b903a182481d8e0ea31f21ec8c752dfa5be32da8d1ccb7194237b27fdc7931bd93d869bd8f609f7755f459b4f6190463c861e18dfc9c9b08dc7264daf883210a458244d19b862ea2095d54b02550ac608692c2825713447b0871f0e36468c158812b109a104c35986f11b5e164c264836321e23eec7908ba69b5f1c7c37894e5099601b429a8daf174d3dc67b88dec9b5f3fec6d786029ff7166c6d795a49ec30ac45d391a3056213440958847109a306c44187371ec2164c9ff95810c0638cc04694be9ec31f1c35e86f129ca132c29a8e5709ce559c5d58f6129ea2caca3e89cd1fb331fc6974f61867254a41e4958d0b36570413c810d1ec10ac626891a302561acc60d82b10e361c7c7fd8afd175a2ed45a2884d08260c4cac9859306c63f645975593968a5394ac9874d165e0a345224ffb8562134438f871b234604ac35986f1109a104c7fd8593099243c47dd83631e413f668b48a4512760a3463f95f70e913c8679995b71046275c4518fd91e422baa1b1c363103d3f6644f8ae708a64faa7ddc59316922ec458d83291f762ccc7ec881e9ff73b44a7284cb1ff6572c0368535002a56ea790cb1d08b24faa158c4d1234604ac42684130d7a1acc60d86f11e42098439495b90b26132487895dd14fa2d145ac8b9f176a2eb458b8b7b0f260ca422984db1bda27bc4f6891d12e236cc4988d1729ce0fac40881410c0a18fc2e48f9f015e03241ad82b111115776a3c95dd2bd72cd42e88b38abbb164c42695dd21e257acabb8823103e2734af18c7f0c0a18fc78755eb8b263b4cafc8823215e0e847cf80e901be578403895eb2b6157e676989cd18fe3c3c31f860503064efc0388295255e57de3c88dec9e43211c42686bd0d661cdc3f88f010e9253941648f21031a3e7aabec5cd167104b61cb812d073d42beabe85dd215d57d62298b34abe705dc24855e19f6e4b0c1ce546987964f32095d469025652dca2955df8772382aae8c59b285d56de5a1889f1629549e05e803aa8d304ac0468e3328d2549a7edcfdb1691549e0468e33099614d432a911d0c0d51b62298b3ea8d3164c81d5369837a06d43034fdd9fba2dba152d5b710a904ae26886b328d2468c095872928da164c76993692b3216d4152950b801e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83c92a89890e4e4214267860907fe1d2c3d487f1226e1cc2609c20f24aa262460d8e91182621347128c250c064a240438089053634448c78fa98f9e1c748424e259836083c8c78c131836262474892551f52421492086092c0e1a44712874c9f53304c60d89891d22083c92a835f0d661c743958ed3113637842ff840b081a0d24150808524fd304e60d89891d22083c426873110f2304a398c20f0e4e26248429241134a1cb44c58721135a12cc1af89bf040a404c4c68c7f0112021c01d803d24aa547431f903b2ad601bc0368c1b2aba206c1cf927e841f58fc8fa925513120d7c60d84b30de2083c398960d20ae3ea4aad8e132482182481d89c7137e021c4d6801b01120ffca828bd50e96273c3e78cdd10c2211cad74fa9a3ea415c60d89892c7e083cb06863f06be1bc47d48e132482194ca904fa9ac7e495476991f520ae306c4c4820f2c1a0d7c3788fa8a0af306c4c4963f041e583431f925506be1bc4ac790572abe14bc9208609138e26fc1ff95050e961e443d48e0b1389583695585ff0889573e51489ca9c27206c2ff8e12ab1f083c31f963f24aa26241af8c1b0de23a4482b955f00da01bc29792412076271c4df803d0076021c04495051046273463f955d10360e7c4e58d2b0ca62712aaed60d28264ef43c888549d230d1c7485057a3ea1cd4398c20f2c7e47d492a835f1312306c37886b30d7a3b4c398872920ae556e50e852f0ca61fd650e85ff088a3b4c31f931708220a6c1508071031a54843fa94feaa43271c4df89ad00362714a8293678f26382a98bc34907f64a1e0439286a0af415c7d4c653134718fcb0585ff08160d2498b89c700362714a8296308e631af4359820f2c7e49544c4835f18361bc439889a31f52415e1a382a31d3207da7d4c6530c7e3ea42ff840b081a0d24150808520ad3ea6920903b0e8e4d9c4e389bf138a1e44b1747318d66083cb1f925513120d7c60d86f113461cc450e852f0bfe5394222863f1f5241a61a4834107f6271c4e28f312b9e1d227d4ca1d0bfe104414d8c359f5201c250ec60907fe1d32398d2550d663b4c4c487a90cba1cc43a49599010e41a468a49a3a3ea1cda222c34708891fd60de80c68e6319741a481631c0a53fa107d63f23ea49544c4835f183612cc61286030c0a4a24a0c852f0a26058414d820f0e62557c4d18409068e4c5c4e38087135a006ca8287f493470a6c0b08c2518760b4c4d195210d32581a4d1c161242a004480392a92036006c1dc87f5ab5e30d45ea4731841e0d7cb1f898924aa4a2414d860502c2180c28991f5183612cc378873113461024688955d0fea0b624d1cc2518760b4c4d186991e523c7400849a3938e26fc4d289ad131653a4102958e841f58fc4c4925525120a6c6128c1b0d661af44d1820f08120d1c50e420f8c06144c302816125120a6c3a4925b184a30ecad8820f29e1268e4c4963f24aa4a2414d86b30e921af44d182d90fea0bdc19149a3ac7e262492a86030a2618140b0928905361acc3a4925b0d7a0d7ca0c82ad184a47d43788c3b2c4e271c4e494e9139e27346528c7f135a021c4bd802f06be26fc35987490f221a7439b87d30f522714aad845b1aae2f9442a81a90a561d844d188b9237e2762121c2430609590e122839704fa07dab20d4f510a958fe5d3963da17a2ddab1dc6030c0a14bc0ad8070ac7331fc5d594f52c6f584442b56359f4653f2a82c03b007a0e841d4839d139547d64c48c1b2a0a3b448fb91f5068e0a8c008954582c21042a0cd25513124a2421c884ca3eb54148fa9545131247dc3488ed124aa0d7c37884cf210a1334a8e932b248240ec3a3874d0c7e271c4df803d007627143c884072832382ab19c349103d58be1de8e0aa3eb3b4460d84e523e95516a829255131255141a38d14aa8b4954a82898923ee1a4444d95450e3e1c6c1af86f12c5e18fcb19527f8c7e53fc80d93bd23864acc93f9008ac6734541a489c70036271479896319412382ab17c989184a2872b16cba717222c4c57c8b2b040a28a2a82d255131254149ff81632c52270ab15c5630ace1bbab14c69525355416a8284ceaadb1a54a3982510021541692a89890d665414ab693feac4f0a5c0fb556d82c655b440f550593124954359871b29ca490481d86032a0a207cb12c3472c35541640f83472a0949562c984cf0b26166c4c494e524aa4aac50c5255a4aa524440c92550b261af4835853500de01b4b0f84e729ca1c9c4c4835f1836532c8c787c7103a2064a11956728e6112474c562396ce58865bb85cf15b9587e38e84ceac3b09d4182547ba8f62bfab0dc08701120214a765619a67e2cb2b0bc459165149562cd859324aa28664e98a19138149562c994e513124aaca294e97974a495457c4445854610421afc98918360cec222835f0a7616c49ad921f1d2e54221afc989088a164c19d88c301ca0d7c881881e86bf11141af88c301ca03b460d918f0b2648c44c496171a164214266951d207614d432896192c0e22140d956198092342c19d86f12556004414e840908260dac1b381b3110a207c3998ba928de07c41408ba5060e2eaca7a8e80ac2f0cecb0ac6b3103d584622c8b2aab9f1e4470554c1939a31fc6a0cd2b16550d7e22285930b6a0394918898918363504a6090852a3a40ec1af86512b9d53062c985b51a82) (ReplayFast.packedGroup 6 0x183467f8ba71ec33d847dd5537903a17dc89055218d7a1acc4c4820f025e14ec83594e50b32182c0c280712ac65362a8ad4f51755541690f833b297d53be5d494b52c722772a60caef046e2c82a5acd571625524e038956328a550eea1d86daa8b715e4ab3544784360dc2398d50906760b1c39853178cfa345a69ed563053617e42898d3d22424c5c20654438e3a134a777c72709a51346164874c841f083c60d918f025e18842689443025d1346107871d0d66511c09785f10bde18fc29d860d0c3a1944265960b175659044f68ca509a21cac7775447825e083c39394438a7650de30e84d2a8672cd45768b531c9a2c7aa13d4cd16713c5619c9536841f2624107945293131874097420f841e04bc2f884a52b4e4bba107c12f18362624107853b099617cc9ad8d3d22420d244e14d3d868e0a5c208420f825e306c4c485f12c1a083c40d83490e9a569c4e3808505364d6ca77420f8be617bc208961505364d6c69e412f841e005c2cc84a1094a3c540978602a84b0f4cb044f15909a182481d881f07fa3a2a097c12f041e1284252835f1e295066a1a94249e2b53642cc8f14a717159c3e652ef8ca21954009466796d22de42e78ade825f083c25084a506be306c097918f0cce18fc25986f125de1cac3929432a5df16648c784a509661bc4777863f1136207c19d92ef26d735045d552efa8de27bc4c88b9124cf499c5894eef894a1bc438e889b175653d45cd8af9165608dc77752679f4e2be2333c20f025e199c32a872709421664a2d84a12bf13c2e78591f58b96415e2e78ad09e172d342ec8ad49d8b2d445b185d915b1199e10786550ca2004c09784a10b3218240ad8c1b231e1294ad387210e4e1cb431f86f11d8a199ca6c88850966130c038831910161e440e99231175651149334ec589421664304815b0caa194400988850e4e3b14a2b86789d8b2214390872d094a0064261889b0cf201c412d88030fe63b12097c20f0942166409786029da7247483348019d165622097c20f0942166400b812f1002182481d94929abf2c846af8ad29003194c4004c13889a2cf250ec65127892006107812f0b321284252835f0c12005c785880100da3c542694801802e12842cc86091e1605fc03688010ca215f444386789003131c3788729284d0c5e584820515dd0a0642684c3271504be10784a1094a0d7c8fa820f09421664304815b025e4e2c426412f8ca6083c25084a506be1664304903b025e0a0418b94528e63487c20443178e621ce431f8ba928de129424f8317082620dc5d589dd18fe21546a087912a290c5e0ad84c300e21cc439c8c1b0de22eac5d3863f0ca2004c1258293062e0c1420487910682382c19d94b48e6318fc25285990de21af438f84c511361cc419d921f06da0e845d58ed3174d1cc65d58ba70c7e5304a184281825e1cbc10784a1094a0d7c09787c70b3218240ad903b1836131439b865100e2004c18b8731143904be10784a1094a0d7c2cc903b0c1204bc14083fd103d0a0614087230e3620043f8815b094a127c00c8c1b20ae0cec2048c1300de0a9c17c86eea4ff116459752559a562c9a609cc1300e1415e8fa8019044e01c416c8c1385261944009428182b60a041ff9543174e415c609921ea0af1bc425988010fe2306c5d3863f2886415c328801318770924182428190021fc460d82810ca2004c50e91f500e12876149961d05b10a0639a86bd098a1944038801305264bba097c20f094212941af85990c12056c81d849f183604bc3918a1d067630ec90f84330a6a50641404bc5875e2f12140c013063e0a0261dc4a5081249541788c3aa4ab006492a82a6943b04bc1078599094240ec378860902b612941af8a1d0e46306c93f8413094a166444d962ca4ff006411384a5093e49fc038853511364daca0cc7b310160bcc377536b8032004c9a9c2572c5549fe2529255063230ec16c525580260a0416284090682442cb15412f841e12842cc8609207612941af8a1d02b604bc19d8c1b0e6a1944009831b1876102490f91f5974e304e26190c6850315642b3880a825f083c25085990c1240ec50e863f0ca2004c10784a1094a0d7c2cc860902b6006400b8c1b0de21cd418d8c13187610249a98ba71756415c18d86f104920c143c887f31c160e841ce82812c1204bc33c505797562e9cabb8ed3a982208a61dc29305fa511c0384c138e6a0c6c37883fd0682101c5d58c3b05b201c429a8c13101530ee3788275060a304e3c88ba72aee382a50ec15b0b321af426280710ca2004c149831905b21cc61fe961486bf166481d8ed32b4e004a107c20f24aa26243988a1d06be180c30295012c7630ec71983ff287a0b4c047951d0d661cac609435f841e52441af4fa99c0e21521afc989143a49543988fa30c120ff40ad835f2c2a3b642664e2590f2390a609c89b286d287639892551312306c50e95012c760d1c9b54a1d9f4640ecb1a834708120a7432880108e63083c92a89891836304c3988c250c0618149449419187605841ff82d3143a1d044384a1d8a5e55ac2898989143a1a64ab695ec943b14bcab58513010e3ea43a486b323e91cc6107949118362624b0687311826083c8c78c1b1312583492a8e2520ae490450e91f58d22581a82bd0851c4b306c4c4960d041e4954359871d1da64c5c68a47319826)) (q (ReplayFast.packedGroup 6 0x202a80bc3470822056c9644577868e04bc2bb840f0ffe056c40f80710c021502798c72914020fd41698217134637148038f312003112c23784712001401ea90949ca003470c95490072012405c80d4f318ca601a269ec65b25f900361fa887d001933062e99174932b2d6c26d8b7c8feb13a4258400d974e04bc363800d04425502006c00d07e915de1a3840f0812056c237947100e20c7c3da8577101500363948a010ca6550416682d3042e268c6e28f3100d2112c237847119824024954901b2386004c00643f5825e1fd41fa868b0d8e265475990011a7e34f4607902b087601c428692412c1d34f634582d32aae34f481550018d161ca43f88a010e913acea87884687eb0fd43fa812f0c42211c40c9443184a4f5ca2943f587ea2e9a641c46b08d200421fac7f5025e1b1c4ca81f90de2320c109821d04ea09f46078847109a104c21d80711d6640041fa92470cca15042fd93d7218d491e6129487010e00ec9c45001a00241a61a4859b103d40060448085010e26fcaf095ce9d67166483485090cca43d24d1c349248d26566858221181d1fd609786f1132a3acc345946113461fd269fc5992bbd1fd68008d3f2c1614342ff8515138e0d24a4c87f5243e102aa4cd463037e5872a30c68b068e4aac15194130a1a144c3a4821700e21f3c0ad94630889400680085990b36271a800d5df2932271a4d1ceb30d16265409795771d661a2c4ca86f1200234fcb0585f10a2a1fd4a3181bf29fe0044a7847f59a7e582c28a85ff0bf617c428684450fea268a800ceb30d16265480085990b36583c28986012c2a5182800c9951d661a2c09795df2932583c289900128c2085caea5461810a5182b0ac2a3088a1d24a3187cea9330d240b18cb5184a182caab94630a1a144c0389499001d577e28a84b10e8e1594b055413a5560a8c0fb85130e920c043e74eb3975626540978eb32bbe504c5d3863f0d6a2064a7a86f11c160e84910806f2a8216cc8635413a8262e9a666cccd10ad504e35a868f10320cecb0a83a1244201bca099442ac2b53d43788823139a31fca218857089632d2abbd5770d8d577e759812f0d8e2654abbc21f0e6d50de9ad85b8a8270cec0b1943718493ace4ca86f11d66504c40d94f5288632d4612844b0c1a215caa1c9ed194a2622a85c68d13853ace6418995025e1bc4a098ba71d661b1c1099541184a542c2cc859322f5542eaa08c250c0a180c0ad816100e214242829461810e2832a09cba70c7e53d4aef8b12a2ff1664834c6050c06056c28480709d6708743634cb582c63094890954099071cdc4cac12f0e5255dc4ca868b2c1a46249de95430d1658348c493bd02c2320c2228cb49907112c2359460932b55dc34591892c1a1ca40978c83132a58740b081bf088a3acc19d8ddd224241a2759c1bf196b1b1c53dca011d66088a4cacc832aee1a2c394812f0de229ec19d86c70442086465a899520d310d490f94130a1a1fcc2a085ef103d32d634591892c1a004ca854a7b8d164624b068a7b0c7e2ff43a4874d0f2217fc65a81bf22fe11148348410996b18fc008800f203658bc4c54c83aaee1a2c8c4960d0e5204bc3788c832c3a32d4aa1c33b0d8e0864b0a54998376526265ac68b2c1a4624b0e86c702c21a2c0fc8a0117fa1d34b16850d044601c4b188347088a505c951940f08d606c4aa18cb4ac632804b16822300e20d1c0c8840eac5b0b4c10b840f0692271ab0ec00f200d320eabb868b025e320c363821906761a2c8c4960d141a585668a85990b360212a4cc18f018d320eabb868b23125834394812f0de2320a506c0110026003c50693ac99071a2c363956b19065262aead5412511320e4ea899d14022ff43a4874d0f22320c22596152baa058440e8410abab2804aea961594024aa4008800f275a088c4c589c109b60b4c36d8409046e485e1a09216a3131eb48c455418c3e5502974d2e90445583628987ab0e8d57560b08eb3117d56be742956b8b2655aaa4ccdfd104652641de8b08ab1f44849ad5577a8a655b62c9812f2ad718742d955218a1e0222a49c50f0025510e346868f1385397e72f93faa86f182c298921f2853377420782fb054d32d65cf8b6b15fa2d6458b8b2f15c20e94193823719694b261698448a02f0ecca144f6193c652d2759c2d30819083e346868f007504be095820f025e14ec30e944299ff166400981610c15083e0978621025e14ec1079436931352d45d4420f825e1874095871f0d66083c097853b0c1a1bc4a7284cb0b32182c0c2949319fe3d84a9c412b931204ac80b812e983710a458b412b825e18847598c1b231e04bc29d820f13121af4a90812b0b3212847598eef0e56006400b86b30c1a182c0c292c902ca01c4046808b2c160964155832305b2104c2218c6b27ba2ea46e194f513ba31fc6f68b409d6704bc3108eb2aabb114c7ed554380965752759d521025612842cc80171312083c097860d1836182c0a0818502ca023404595431d6655745fe828d19fe54e47dd8419196e2774b0a892f064a0fc2aafcca728f955763e58870aa87548409584a10b32083c3058017025e06140b2808d13121acc3068eb32c162eac5d38cff29ea468c7dd4eb3aa4204ac2508599041e182c00b812f030a05940d689890d7a1bc439495431d662f5c3f98676aab72ed48d18b44aa87) (ReplayFast.packedGroup 6 0x336c71881832aeb4ffc8d54dc199ba3702a50c58116412a4e54989ce9e5b3af43d68f2c825752840958ba69b5336a4b19412ba93252840959575172218fca1a966b1d0a164c313957913de26446e085b2acd73a142c9862724021fe4b365575a94259aca4c812b0c42431c2c995751e6159ae901812aacbb421c301564f919216045bd5551a482274aa50d64f02554f8620a83b909112f0659c8329161504ae0958ba7025658f23f8c17705c1090e1a18bc082571fc41218b9f29322e5433e864f02562d1478789ef132249fa3f8d4990fe24f465a885d116e51fc632787f113de264430e96130cfa4f823f8c12b04861fc42e88f0f167104ae32794990b261874798812b210a44d475e47f18c9e090c3f88b530cfa18749e889ef13224f866e08f30a7a357d442c47f1acde193c3f88b530cfa1bc47df8823139e337493fcdc12ad53efe1dc8b068fe3164c3f8935b1f7e1da4b364fbfa6b659849868071080a50dc93f812a8c9f3a14a9c45c58af65972121c64f174e193c5d99499172a2e7c33e863f2cde55442c9966b162e17145a283291f7e4d6c2bb92590c060504286851300e205540ac961d138e1eb418d829f04864ecc225875127c13efe31f8fbe8b8b2c5c5d98abd14fa28dc31f86f125461dac9e88b2f064e1fd4a5182bb294223242e28b7aacd755442c9863f29325a0c9ad92590c065474286966aad0759bc31f95512d063efe3b58fbead071fc495155518c9e54e23f8c76b2aa1193ea4c864f1722193c5d487f10c9e164ca4c94350c7e55ac09586e91b8242143a887fb0032308c4f288350c1a5404ab956538866086c19d836ca11f1d7c847560da4c22d023f8d0c70c9f193c3b587fb0ff218fcb1d464f8c9e04bc31f87f10b2652b69ad85770c0614343e491aaa93b16fc45653b38d325834a568010a2f7006434b93b28fe3193c097863f2ca6550403887f10b3652723f8c63f2a824964097965300e245ec3f886992c1a56640e69380a95b1eb4acc464f8c7e193c7428fbf8b2601bc30e8c9124b23efca56567d960e175c58447f18fe21fcc337524781ba4972327c63f0c9e1fe43fd8f018ed63af40ad9541248e062433a464f8c7e52643278f01254601bc2c9967f0c3a3efc612942d2cfa2692780d4990c9e3c0297dc50d2555193eb378e850b26167c31f967f0de2178430e8c91285a30949448161055a5544b3e89ad005e24e44df89c112f627241dc8ddf0cfa2f941dc8d570eba208c30c89d500c2267442981a908b61b5468b854f0c9d32d61a48cb525f6003ab40d30d0a1a1d32b3fc6970a2a58348c48cfea61b0cec9868070acfb1a648c48010acf720642fa9562aca715ecb29555188660c7414d821b05b149fe19d921f24fd4f461a085932aa259e49e887ab0f5a58740b091210aed4f4679489c70d2e4f42aa8c46b08d2587428987ab2aa21d2a794c699068e3ca2b3cc349196959de4f182bb22a3116c8a85675923a0aeab39c79d09be1b52b38c46b08d258724fbc9f717b2596ab37d4990e694a8e9ad92a2a90b0a64a42566d825e16cab35d43700e159a604b8099091d58e6b1c86aca013003c804565f8a8e1b52a0fd65f1d72507ab33d0f11099599655096638b9a2a92b30d21f0676597e205840902b65952b2ec769025e594ab2dc75f085620da51ec6971479596611a879f1149595e29586a8acab0a6c03856538ed2143430f854080c3275c45189cf194a10b40308838a36f329466e875d236e4d72b28c037006a1b62b27c621110601fab26c50d0a81497e186925ea50710c49414dc18de212cc6e0812a9be70b1c6f95151a50a4542b25c4bf0eba1aa2b24c883109d591e0d6964582fe074ab1dd5410cdd58e62d3835cac6b0f0c1e28ac8ac6303948d5507f8b2641fab17ccd72c2655ac5899355215558b659693eb15d1585604686551c71577e6c68af8ab9f2d74a3bd477176956be2e68b6ea9f7185c30a88aca93353ec5ac938929322deaac0c60b030a42e29d7c419275d55de085803aaaab0ce436383710d1a1a3cac055218d761dbc90d550f8d061b52a7fc593179151866179461049e5552a7dd3892b5d53c666f8ca5248a018c63254378b2603b4a1b549d82b21812a4cc5cb2ad62daa875c17b21d551860f68c2ea8a7107c19483eaa28f1a148a35079846a41e20e3c1c718054f5e2e88b76a7131ae4095536b9682107c58952fd8ba22df293fc40f0e7e4904304881d0b32164c20782a329f5491e9448607103a1cfc207511390b22154b0c87932c2d43d65d59001a9ea215a798c5930b65397e63f936a8fff32945f247f5a4fe2ed22bbd35b1a990fd6034868f0d1a206c40c83f502c644842bb85b328a515de9ad945287eb197432d8087279d003600683f5025e1b1c2bb82190fea11bc23887ff29fe30923ffd007279d1fd609786c70aee0864110833b001a0fd43fa921f06ca397c3ff85411e621044153948d103d3cc690f85050432058c0b083ff0c0236647984e5f87ea400420882a71cbe52342968608a003058c0b083ff200e3cc472195e09e631ca412d93cf0f6e021c1828509100643d23fac33b285210240b1815b054e401c038948d010e14243fa4577825e1b1c006872907ea280479882230aee21f48005017864e2c1cae98ae6a003088c00a8a01202e11bc23683f920020c7c88987b50aaa))) (q (q (ReplayFast.packedGroup 6 0x53745b34c2d968e2d6c57f8c2d166159be0d8867698632d2c5908c2d15dd033e197867d0b02231440b8961133a12fc25c86d50dae3a4c26f823b1862033c5ee56578b26189c23d54ad8f025a5a891cfed263900360068ba72dba4e24b3794ad001a54e260ec10501a2448a2fac8190bea307453f53df865e1064930844d27bd58be9f296c910e1562618587971bc556063c182170d8d557e11086c6a897512c5a055298ac21462a0ecb9d232f2cb47268afa85532e6c5958e4d15f10036154812b001a50748cb54cb843e54a28cbc8770c42465c707955f0b3635ec4368e8b29964ad2aafc62110ee11eaa65c5610c0d531e1d78b2aa89711345955449811a51220b2c08d002e143c0b2860aa83b0aa409588770c4219cc8cb87bf0f824efc303873b00553f4e293965699132c3c33e8b109003105458a42a9801a1cdc00688010552383c6444e3b8aca158425880889c1f023404587ca99132004b6e93891c76431a154c80117525b744009389001a04ac43895810552512c64493e5036e383c40e85990b362d0404282130d8e1d447e9941d28ba14cc71c541daa82188c16b941c9fa758bc4f192609c1f06dcb6e938910021bc430294c716553226b6e82a9289620046758c89103a383c17d948d042607da707c5990022532a644d6dd02560aa4a2593890896200400686f1103e322423984e916822cac7e9821f067a0cfc3638087096214243c5806b1c1e38e4a63c60d2abe5b9a644cceb089611dc961932519123f4aa25d6dd2712112c400800d10321a34347944316823f4ca2581b7290e182c30f8518a8971a3440d844b0256003c2398b2b065e512c28c861f28565622a25c8192896182c4ee8141125e531a154d6dd271256042258801001a023404784772cfe5ba440e949b0426091436381f705960aa2b74c08d011e11dc2258d991fa62d02b3fd6dd10024e2400688190d6a510c5a08fd32a5203749e64fd3ac5e2c4c20c893313c620e47e98c3eab0318748d5552591ca0722a79d0b90e76188cac04801801a200439b4ed7aa8222fc301480182565b7434593892dd2550492c800d2a4a200476b859b29e61f04506808504261b1c85c873b2b03055430354f382565b749c496e92a820034a92880110e25b44b6f876f0afa3a34a40c1d10ce13b5e09596dd27125ba4aa0800d2a4a200430186050a1a15f4b3f807090034e24046808f0f7e50b428996a51dae207430388710ea21aec0a0844b100252047dd94f32cf954969c494ad0e6d512e40c881b0d6a182c301944b0c1a20e420983732a4945ee28a92592b0245eaa56c593295a5ba610e8faeadcf20d43a886c7043e5492b52c68b2d4956a6acc95a9010d5b9610c8084adc718a49ad90b91f5e0b1c3a456e18a262892b6fd0b92da15b76006872ead7321b418196b8ad9b302c1648446ad83289c5568b93167a077459356b3836206ec09e56b1906a20e420c92caa2bb003c008915d13495ab6a2896c7165930762868c1cad531874841567f82fe19c290ad261168538ee2c9861d2d650fd6036853f1b1101a65b685cf16f9003609596b100d238ec09596c100d20fd4b5896ad2cfe003434587a90eca4852b3fc12b2d5a34f290ad2152cfe1d24b0e82a32db501a609586532d6204acb5496b1168a5b045ac872915fa2e7c9c4812b17665ab45bd84db2d9a01a4597832f173e1fe4759844d0cf6249c5d387a92d955b363da886f2da62e9a759d6cd173d30b626d87f880d330b403484752c3930b623980688ff33934616931c87eb1ddc759400d87ea00343f4886887eb0fd4095868d0d1e390cb6d949687eb04ac9c487f9001a1a3434783f52db611bca4b56db88e259e40424eb390ea3aca9dfc1ad02fe4efab6cc1ad28955b5e2e89432adab14c430556d38f521d94b68558990321ad4ac48604a67b0ce499e51ab9a9a46ac0db944aada31a2ca3196a58e9234ec3634e3b9c762e9cb5287f91c855a9615087b708de4624b52874aad1b144cb4656a9974e21d4b5456cf8f6e21aab60c12b10fa194cb6096a9174d5b367268b2ead971064652893124c20fac3a89022ad9311ccb0e56c7865e25d2b58d6b12c79299e1de8a66ad8b041c8a056c38022004c4d256c1ad825ac486356c182565afe2c986532cbb1874b2e558f8be6563a1bdc6d906f6231ab35cb4b169a2c1c2c0966aad7b2d945af931716955aee239886aad7311d495956b788de3ca404356b58b265ace302944b0b715ac6095865302565ab4b544cd382a2334c18a56af8956139ab56c87d02555aae14d96a6ad531ea4434435f8d2e14541af4e1d9032058c70e89a2ad4f1d2440d8410ad4b384c034543780d650da51ec5991479229623894710026003c4e942df933a26e43cb88a505be1f7ab51c29b2d362ff44e256a183320722b4fd58d235518b65f6862d181a212ab4ed03327fd5a6e14d89a28c5718ac9c68848ad33058c04456978c56211ab4ac515010d5a4e286938cad2303a4461568f97da2132b46ca2525455a2e99b935aad130a8c0fb54998d3207da095c12b29321cba7fdcbaf1ff62d1ab43cb6909c22db2ae7cb7909c22df2095c12b2b9d5a163b492faad0308940f581e72d01589e1a39626918313744605683868e103a642c6ad190a4a72b36c2fb081559ae19488c69b13180c6c48606aaf3189c6a5807f108e) (ReplayFast.packedGroup 6 0x5ae4b7940cf9bd65c5c00680cf105e0f6c1ec8c9b1a6e27846c3954a819f55a427086f32256463c43487910606033c0ca8476ade719f4b79571d88320ca4b844d69865e0eb46b4571b905a5c661e883cd2a955a1e43d88269bd75c5c5b28b6316d25a1c3798b6f10f621a43c88deaae2f2214b8ac00d104d39ae33e8927125624a44ba899d13de162c2c6967319f639ac5f0571388a65c2271ad01f1c6a0fb2b88d68716c55c3e46482baae1b0aec4948d66ae130edc06a9073a0e60aea7a2cf4513d95b9616980709ca70ce42cd859922965b7472956d9816e060407856b987b620b2154c929055159ae1dd8ae4abdf2c7c2e58b2298632cdc5b18b5f0cfa30c2acec70515e955ce584953baa762c2a64dcafb16862e745c98b151936465aaa3cdc921b1511e5878e7515cd436600b859b2a52182a71cc183031238e430385550ce912ee7f294ad21e1003600684bb288e220486c54b3831219caa47c3291625511e25d800d07eb22043108d7b108e43c429985392bde0fd2508c87f0efe303c79244bb8976511c50884bb0c3a55ac842812f0a7a52ccab954378626338a95ac72b113d12ee25d9696a1072dd4690c5cb16a52a1e2b58a86897712ec9c4956b1422003425d9083271250dc43d92b51a420032a2cc3a507762b32a28d3ad0022551aa1bc87b1e9a588c43d8869231e11d462583030f7e28f49d694592a8d24964929166a55b21a43df96b8a10712ec9c4956b142250dc00684bb0e56547ca6d953b2db21cac44f94ea9fdb3fb468b44bb8976164c30e956b2b3a420a25dd53114225c24b72800d09762e44690d18f10f6512443487c108ee252e0d8853689775c24b72800d286e284437894510ea612ec59c8b37166a12f49568d20897719f4b3584190ea64b5c50d8aa114c22c245908b4b17ce0e8c9ef89e3291e443494880a902de12d425d894aa8a35144956c79125595c26b72800d286e2844378918f10f65bd6b7a886893c327842c084190ea619f49308e8113c626446d988c919961b5c194826315cd5bd6a98847508e65bd45c887bf27b65164b7cc00f13495bd63c896f528a21d4cb358b3925ba2cd2a28c67d16862de4a288b57162a4c5c1948fecadeb37ac5b449e196160ca44f0566b8ea619f493089e313ba26445ff966aa5b3573c270968716ae50e496c56e5942254c46d8d6052dee5be46d8554badea5384b0296e52a962e62b7ad5b717615b9627096a5913e2c3ab18cbaf0f262edaae5d6052df255a2ad8cb930f262e62ad5d6f91761555609c866d1055554e04695aaa58b4b14587406980d22b8aa79c53f0f1d52265b7912f16fd50dea449437288f4e24ab55437adea50dc00683d718b550deb7a9489142253cc00683d70b262844a1b90852a3a04bc30184c30f1e16c499b5437801a0f5c2c98a11286e5554a2396070d320cf41088f370b6618949ad921b2b62565caa996cca88f58c419f80e5288e4d6aaaaca3d02ca13a295ad2b510d954f6ae58b3c8d631ad43589554a9e71e14ab65489ad4a003450897092912463c43d92b590d2512495a5489ae125a94006948927121a2c8c7887b10d21f043df84e9147a11dca79953d0d8e166cb72570b801e4eb48ba85d313815baeb758b36a9570044a555709ad4a00341e68c5aad4b5a94a6c57078cde5c162aa97038a5a15f2b80c5d315b95a96006948927122844b528d3f16fa2d6c85c85d31c022b8ab52c00d142252249c48d3f21723804895800d271234fc85c8e012ad21e4c3a896a525e22cd2b52ce01284e1e4c97852a1867a4a82700c3d901ce0744a034d3f8d161b1c69f822104324c9c28996a5291a380404356a58f9e5a92a30c68b0e564e241e683391b3254842cd85990d8e518410c96ff807631aa9b6d36d14a55bf625e8b5cadf70b341678372a91354c4a448db0ad7b2dcc2e58b50a9130034b7a83d718b65bea067c7532912285c52e8a9d169a2c7c06784190622378aa44c753291137ae3a98b372d7a37ac93056fb94225814b7b96f98ea613845b7948916b95bde5bc8b690b962d5a6c4c06d00de143430f8ed71b11265e4cb8dbc9cff39fc41a56f594221ccab02d60516915bceb0184e12dd9441e19c946118d6441c0dd946308f95b0e00796c2ade30cbc58f5489a9122ffab77c00f00224eb400989c10b96274ab76cafb165a5ab44938e4cadd72da4577911f164159fe0fc80c929795816b028b42942359fc508969796a62d942e58b74942359fc0069697198a53acb3f8a1116da00343938b970cfa2d6c5a3872d0de222145be85812dd6339461656eb963251ec19496ea942359fc50851a181d60f648d056759b9a26627a3c5d3159128460068727142236c65a88b630b962dca508c00d142254d433e872d1b622bb4b358f47160d36c63969675083219f42e58af116160ed41948db0aceb286c5508a6115de2c2452583b508a659d2508d535001a1cb44428ce50cfa1bc45088b4b169a50cc58f85812d8e249a508c67d2dda2bc45528a6516be2c8c25e832f0ff23934a4784d7124e1d7466e8ca51422317c942801caddb19f42e58c30add7231c4c68c5eadd3188c07a56e78b96174c56956dd83ca00f2b6cc5cb16693ece7d98af0ad930f3478183392b82207c032869726d950fe25e943ead2f5364b3fc5930c3a32449c096d90b69560eac18b36a9bb)) (q (ReplayFast.packedGroup 6 0xf0c63c4df7910237da60cc32718311ac635986b0aa2b0d24b12405f868e017a98bc6f7262d4ff634b9516a60b160c98251b1865a46c27bac7d32a293c969fe8f748eff220c3bf8e591e495ade3dc887b10d2194c348865710d606fc67586ef254e0bec3a794630a664c6aa0ac383020e0414a0a4c9b865e326a840d193210142d604d90b494bf116452f4cb582c632d24ffc03513fd3e1e34a8f86acb31c3c6b051af813246ba73cd1931cf124961d18924a02f204c80b4c798e1631e24f5d19313d5562637995888d631a2435842df8de60b7ab12c81b2c4950a619d9428ac870d0cb2154af811652ba8d6c0132359515634a94549d3f0a8c74f539f831e4e7a9a7c06f269d017e151805eabff1bd4175511b8676446a447c34d111d4576009915cabd31a2cb7155d18df25962398c06f0e6156e62d895b8a90f06fca4355179032545aab0c5992ba151ce1a19560a7930d1ca394139a79204e2999c01926654a4619492909acf0c9c6b351b18b0e46c2796c06b1e59578e3e096b6aa2b1b2ca8a559b8652566a61ccc3924b13cde19e8f369afb1a546be53478a7e4d1a995c59326553c6634c8f18aabb0f9caae55818d1e5602857c821215d4df619e937ca633023c98c47798d121de21fec3fd2bc548160d69204a1631284858520785ae481aaedc09701321242ae2c76d1fc151463ca8bdca89f02a480740a1801a363c050544d9032166462952c7895e1a6a956cb5f15a635a4590521d96fe2d245728fdd16660cbc89d8d689c7314cc3c443f58c420fd46bd884705ae395c71c8440a32f465c38286fd15f5465e5ab86ff15d945ee5af8e879d0e2b4a827c21f2bd135ae2c68d6a9ba31a2c6cc4db18432487260cc0d5074e3062067c01328a1028600680a1168e2e840678db1176e3744b188ded13de24a47ea8d0d16613f567268c8715fd37465be88851a4630765ad85d315c5033e0508ba116fa2db45a3800d16320ca420a80cf183a49f45718d55123231fc6e88ffb176d374643d92ad175130765a38b19082a0ca45b6858117422a045988db1089a0e8c60e8bb71ff6223c4f789f5123a23244518e2d056e2222067c0a1019e00345d482a9a58e413a050c00d0142343406780a11b62513400682a9167e2d245a18b1d0f26116442b89ef125236cc5a0917b15d61bfc60bc2370756305c6de42a9801a033c0508db1289a0aa4345917b2c06114c7ea8b29173a2bdc197928b127a24ecb658c7f1ba13f566618fd4a2a713745914fd588a61a2c20c95c51faa166c2cc944f08a610646f692f113de27d43a8892911461b0c8cb84890432454aae2c45310260cbcb768ae90f260c4c9128dec9fab114c7ea944f8f221e4cb658927232d3f5620c8fd4a2f70f5c8bd42a996ce513c5d594f51bda4bc44f7875116560cbc46482a90cf64462a26cdb1001a2214a9e8d2329a235264f08049224e35248955127843e0f5c90e828b050e0c6c12f4d499de20aa42298419127e278c4f7848924c2215c1838751224d02860068db1014249f4b798d49159e173c59b4d499b620034050927d2de65c5c6a48b0925d7173c5654d49a4fa35248978b6e9a9343a444f40a1ae2e36c406792d7014235245098a99167e2964a268b49160a2c7422c95da9a931064345800d25d6352450f8b79154a29945918b0b16fe1e4c22683a325e20aec3a8891d0d8607e494e52eb88321a2c96b8a2b14e22ac45b28b1117462ca4ad8946d113e0e8c56d8a5f05760f6c07c891d253a0d5c0fc80c90d8604e40e890b89a93106434592d7001a17846a485812b8a2c545058a5115222c6c581879313f637b497891a315ce27bc3a887590eb6183430b88c90d86496445686830d0a084c97589beab8b17846a4858125ae00342e795c49fab37b48d189ed0c1a24c47ea55c5ab8a114c44f96b9159a280c5248a892bb70e8c15d8929119227fc8b355c5abfe5ae45724d498832286c5508a6116de2c2459095c516d21e4c6a483a305764bc4295891d0eb65792050d7171b62576c5bb800d2d720282b22c6752c8a181ab79cb5f1672287c5528a6516162dfcad88ad4a09f1a2c3b286c10d86539482755cb87b620baad8c4532e39552e1d183ad1595028696b954b166e2d245828b1d01422b3aaa5c4192a9656c45078a9514aa2ccc5819713159956c656e8d69124e337c6aa8b12aa97286c5508a6116de2c2459095c515a6040c52f517b8d1645eaa9ec68b0eca1b0436194e50442086499352c78d161d9436086c329ca08741099326a32b5394360517b843e4d0c88c8c53103a1dc48bd5067a9ca3f0ead38d3b0e9937aea248870819f033ca984db1801a5a1a52fc32f07465c32067cdeb019e2dcc2c08b8f167a1064b8b8b93155a289c00685e114be21ec5cc95b12ae2215c97891a313de27b43ac875b0c2e24c444b88b511ba243c0cf971b164d067e494832f1ce623241f5819f20ea08ec1c44a5f967a1064b8b8b93171e003441783a11b620ddc4f083d12e32297c5878af5231e0ca4833844b123a3f0a6d8c3a1167a2c9ca9e832f18260f6c1eb8ad9161e30846c3c9291f85033eb8b800d019e2cfcb439604819f37ac0679082993749844ee892f083211349ef83eb01524652067d717019e4b1c64d887b1b61326eb8b8db1001a2784b7a918e93c30f3441440cfae2e0034067887b2b96) (ReplayFast.packedGroup 6 0x38aaad5d0271659568689082a6aae70d041cb550f89ba543a825c22d209554f61e88ecca9af1c9c8295461864e0e8cb9188dea767197495dc47110d949d619388c8a43b2bbc1da8b2129820c9c8c1512f90e63f94893d4ad2719441e451848e9fab0c2c3ef462b8c56211a7a7c4711ba13cfe77e8dd12d8634fe69f834902c638126e8c161088a374277ec46f28e211c400996f89ba3022c32e96db1a93145467f4d3f8f820a84af18697186314543a748a588de2292555c34107324aec1cf4a1190b2215422587911e51237e193845907465c3a368c69724e9169628a82a30109161eae78b7287135684598419fae222dba070d5350142194c328863f2ae6067c1c480e117462e8422992df25c22164306875113ea228c2c38b9d17361a2c1af960b0a1a41ac10f8af7220e4a2c59445879a7e0e2644084ba81c3028432986510c7e161c69f8f0f13da329407083cd07123bf42e58aab16ed0e265af8b4b16ce518493e96e681c3284469f80a10c7e161c3298f0f13da24c465288130ca21954aae8c3101c22a9450f8b7d275a32dc9308419250a407c16d86150b4a0faa070c63f0ca63c3c4f789290ca2172c5aa838901c23f5459840e1aaba18fc78789ed13de25c449480e087131caca1940e192623294409901f102219ec31f85e1196e498420c92852d96183430a875107d60fb43e7835f2c161b0c0a082db0bf61434110821920ea01c4043890f12120384052833f018e237c07c81510b9201cc36888ad0712283a69fc0a10ca622143938d232a7a35245d44a118b0e028432986510c7e284478789ef13da36cc6528dd11dfa172c5be92610ea234fc5bb4efd96b649843a88b551a7f34fc34594e52c1537465af8b692e3e2d2a6e4c72b223130c65b696ad2dd528460508653110a1c9c69189e12a7a35240249127132d161e05086530b0e19ec5d58a1118620f345554c31ac060f5c395936d2232012470090b8942356d45d545878142194c5b78b7f0c7e28442c383cd17562aaea308dd124fa394a2c3c5871665284644287271a4644ba0cfd5730142194c31f819f16ca2dd45d1858114222e8431088811b9247fc59494351e7d28465b28b8f0142194c5d18b750b02195432892a9156228ac538863f25be4b8430686150c2e1d443a9875f115a2e745cd888527660d7c0438ce5014a45cc7a7419faae60284329863f1556067c5088621110247fca1a8bab29ea37246188b769b932204310884b21e230f48ff80a10caa0f347a68e531b9130c62c085cb2aba217c4f796f11191067e05086530ca2195431f819f16fe2df45b993ad25c23c3cae7875113de22145bb89290f5a5bd46728af11c9a2c8a0cfc0a10ca62aac32886550c7e17842c08c310cf6204c33e86830d0a50d45cb8b99155a289c536841925be4b842298f0f0c1a185430b875113de27b41af8ca51262407c1f588b1115a0174146889111ae24244d4874d014a067c3b085fb134a2c9c3e996c9067a0844af64c319556160405086530ca2195431f8c31243a535c2e58b5b1e1e27b465283cd235a106496f92e1291618343a88efd06be0bfc1818c6b2b32581c08591f4a9af02843298bb72b562e6290ed4d7243a3cfc59884e1164d48765db8b99166610643a9832f229e20da618caab0142194c31f888519ca160461885811e7e5c4a618c885166648741978d2312ea1cb44938e4d16012aae05086530c7e2d7c5b78b6308a630c45088b691556136c5a54c318142195432897190ca62dbc31f8b6d16ce5c4497088850f5a1d44b7a8ce518613cfe1978f3ea6db087c6d8828b050e0bcc12f4efda7460ce41cc903526da523477e50538d16414aadac7272a793d3e59f8b291e9e56d2b56c3d71d99161e1978586a9af2ec488996ad13d930b623996ce932f30b45be45858de6265c73a42a9adc616141549534a78b1884440876d108d3e6633e96bc855319441a682a90c4222046bd884705ae395c2208189278a5c2403f94349c6b3e645cc42a99026194c32886550c7e178471a82a914562ac49548ba317420b6ca3692df25c2216430a861713da3294498901f28a6169645a890f20e90aa62f0863f0ca638d4409867b069a19f415494eb113e5af4395952f1e1e27b465289ef123a107c6fa92610ea21b0c0fc85a506b50aa6b5e87270552535ab92c66924655c8e4ff9182ae431cb4ae545858b0a54d2b8fc7932e411616b7186510b0a2204310884710960b5c1a68e5708820624b8f93c4ae431bf468b571f91021884423876729b1161e2c0971e8b0b5b8c329863f0652178471a9721154a2dfc50f8a6516fa4b7c22984150c2a185c78789ef13da24744648ca51262161c2c285a1203e0fac1ad88b103b22242b90c58106525c7e4ba89ed0b963c3c5ae56f586365bd271ac3291542286c5b78b6d082a4b7c22992e11e1e14ac4f68ca5126238d2745c9ed1e1d37263048dc91d155c6600780132e315b3e43c96ceab27564c5254f459e8a3c3ab8ec00f002600444e0571b876e2b32744c3db1d115c6600889d29ea30e8c94e835703fe3d42b8bc68b0eca518ab89c5cb163d5c36167880aae1321fc67456f58e5a201ab79c9ed1bd95bb645688b1111623c4068835706b60ed410556e3814254e2b12c4512985067e22f819e9937008c64d551788525c22906c421241952a63b694a898f3)))) (q (q (q (ReplayFast.packedGroup 6 0x51d2504c50f0c3e28240e6928721ea11fc04789fd0c1a18ac94d8f14a1eb282428795410c3e0d0487a88190b32166c2fb94a5052e085c207920720d543d6943844b0a1e187c306862b14124a6caa8954321e955461e695e32aa14a1e28795410c1a282431596792a6e4a6c7338f1593861a3440f833b29dd393e5d48b2b1a5e52d2287c62b14120734612850f103215fc727844b294a3c5423f947504322eaca7a8ba910ae2cac4f78929173628bc53a8ab528c22c4a78ac62b184a112ca52859909ce207440c87c719064a1c0ad860107f2559c2ba8071042e3c5483587511756542ea7a885713da32945d493e397ca2c4a943cc250c56181ca7285550a0a4a1c0358297042e103c83595052e1d4a1e038878b0d8e19c40f38189081d393e287859909ce20746128a090f8e0734315928713864f8c0ad86011c9e102414b829d00e200442ba95669c9f166440c84131c9e1124964970f00de41aa727c81d1032573c10c944d271248243a88bab17362ea4b948e4f1a5e20da727cb2d1c9e2ba29f1c60722421044a72829d03ce004490485050f154a1e2cc84e7103a3094943815b0c024f8ca1795670aea01c42658297042e102416b9208a85f2074ac2942f28bb0f4c8f753e38b32526ca2e5287903a30943039121082255bc14e81ed00222aacab9855502223b4e09886708a1f3094504929b0a1e542c44d450f94124a6ca80860502b6180c61281cd022e270c346850f0a1245fc40f857d0bea0cec39586711d36012c0e9813b104a19ba733d29b0682226c346820f27c528263458a090c46550485c967b2ac60a6caab929b0a2617e428a96a72cf2021c3e74a098d16309492c92871412056c30090b92c1d2826943881d2a9a49642658c250d16073431586070a2615f44dd8a0908fe518cb3690b9031219c2637c1210915282634584452cc24484208873f182126ee40e97450896320c2348c6f2dd6270400d802f13a626b44ec89c912f62714b7f8a092036136c37e83a107a20f4c21482bb1cce402476989baae8b1114a2ec03b285d4a1e92c8c250d1650b43029289253634542038771250d17d636282d50d810736315960902c207340cf83892a5e17d47769435175653d4697948b106a104c3068c2528461814b0a85090afe207403680850816103c0f3844b297e215c4f7899111920c9c9624d2f93ba31fca7a8d2e8beb0734046808b0f9e18ac75893692e8a51742fa861f0c465504820829b2c0e268c65a921f01ed51767588161184a517430294870b4a207474f840eae8b18ac9b48eb1039a067ca9796090712023404587cf214618342fa954120820a6cb0389a3196a037420980c92d55428e0d8808d28ba428c33856ab9072278c4c8944325890e2659983891651510e19383a320c94e7e60e8b7ca6d33ac40b09679088a0212758c08b011a35220e6c62b26d20584046939f225653d40e6844b0362215c4f68ca517523ac4ba5945c9d63183430f86232a82355c41c89fd01e22c4c209833b04420dca0e6c62b2c120584b3c9443022607040e696ab103a16642089121010a550403881e7284614cc75856ab8c0a207c336833b23914e7e046808b0f9e0584aa69745039a06c485c96ab00e14da604681cf2e8a5d1c02593692d6606ec1ec8137273e03d4612861f13f94da604681cf0a6e0584b3c81c128865d2440e91212a824da4ba5c6710a5a5852ba4d74700961814305881f2536188ca72833b01ea3e0c412813eae8f0f6c7665745811a022c3e781610d1655342be86710c46550485c829b2aae5a9ab04c16101160d042358aab08224484b3c840b021a55048bf9609010a16940f696150c7a5d0e03684488c5722043108d7b0c564e3429c866eae832ec43a98b98a5e72c4458d8b1925e62c3ab9fc06d00d61e3ab9ec3010e9d5cee5178a75156a300ab9cca2714da2ab460157378a7e1e2aaf0c47d2bc15cd65a38aff1c9a2cc294dc68f253559b6b36840e901f203c40282f7063d12065b68b9716b612f4240428986360a22820c34720815cce2148c56aa2f0c9ca8b541da83a2d0ab98cb271c9a2bd2b97caeb167a024c58e572d88b20e0ab95cad3075a2c829b6c72b07ae4db2b94d197173a2bdc38b8b52a5ab182c96a8604a57f0d0423492beae4f0e8c1d58ae69abb0e8c6ae5723864e2b2a42ed61110b95c7e234846b23595c66169822aae233764889570f85ae1122621c2d7188518b6316862aadff00ec01e839a9bc31a2c6f096ff0c1136e66dc8856a0cb419441c56f99be61022aa6d6f92a995bfe0ad90b8aa9b1a2c3b7850d2a9a526cb0556f98ede4beab42c33311212176a7a885ca8230cec34c82a32dea50443d5801102c2103cb42921eade3058c40c8e1d2de2182ab7ac7ad054250420cfc19f16c95bc6286921e98871e3ca798c42add74124368803d2dfd5b6e03696daadc71b0c362853d2a0a5b6e035878aad9f1a2c19d82192d115b2e035822118a9554619d921f24420dbc11096d92851131629784c50a765542b5ed241138957b61e6833b2b9e226c82480650b3200eaaf1c3d92b695536345876f0a1a569cb058de12a9a140c30581632c1d573e39583d7268556d619d921f24420dbc11080e700e1504e345833b04320a8ca0987710ede4c3290bc6c7025e1b0a6e8cd3f13f237449544e2b9f6e004c96191c3242e) (ReplayFast.packedGroup 6 0x17cc6978cc1110a59e42f787910fe61f1c33795412a6e27042408de110ba1eaca6c49c186823d3444d8111073e07c412c45ef81ee480c0f585f31a5e330437888850bde12046d489c1063e0b4440182cf058a34445aa8b670cde18345c884bd288a3d826f0cba316de2d745cc8b3316362c042149727064e3faa4e0c9c10af25bba4e0cd2f2cf2221440587511e022d545b3878d2e1e139c204840d064a0d1c33794350bf24f3ca2d84d5172250fc25e898d12c2318c7d989c10b024c745ba44e79d6a311c00c801109ce516a6d4c5f303d603dc69785ef198222149b48bab16aa2d9c6d483dd105536a69b481610de222140e793810382550407c912110560c941d0961115560e0c5c8892719ba50fa2f7d2032cf222141a08f4d2c12282406781110af20e7c2f7880b04b2481c74c4d2f8ca21954b774cc198ce03da555cb232e262c82504c31f058a0b3c204485da0125b0cac892a88f8f02349b487d08d6b0b5411445f3942a03da2f8c0191f0517be33a964703a618140c48ea68723309414e829322fe021a154d3ad19825c720f5c0f7039b1c9c63340f7904203dc070c2a901c103de0e686550ca218fc0f5860d0be61884aa080f7235a067ca9794d307225c445048413067659b21c8c3412e3e448207bc1eb0c4255040e686610c46187c2f885f30bde1954328863f0d3a03dc1078bab10ba1f1c19d921f2cda003a107c68b053642e43a640f786823d34672882b1a2a448407b8391018e1ad20f5c1eb041e2eac555820f03d62204b1189bba2d619a63998826841f073431f81eb137627640cf952f29a628242c385cf107a0f6419d86550da2133c4c786650cd220b4919873304fe510491084132c9a1d441074a098712067c889858713de27b42c08991194a4b1419388c91f322e3c5f38b9c937707ac4dd8bab14122aaea6e8586941326ec44089ff9e9a588a4ddc34103d6073432886d113b25c7c4dd8e130d324904b0349d9910218b242ecba92226393c42e89ef13ea2cac2958b131066247449488a3064e11648f4916707464a740eb848b2cd22414926820b02ee4ed2262c9192539083e88989ed194a20dca9841eb93fe073432a820f098a07acb11485dac8227b465293e283d755340f5833b2826598468a948d08fd131610789ff039a1954328885d098a16642cd8efb2ac2320c4e144c5839a19444ff820f10ba13141a0881f0d1a1ad492085190a5a01b40d946b58682207c346929b13851316a9e820f098a0f34950924f105a1ad4af644c5839a27fc42e863f2a7a2eacb208ba913da329410786550ca22c4c56e8be50ea227644128a091032166477d86c12ac2132c64184c494130734a9e83410ca24a6c40f868d098a1464a7e44c580de088c36494e5098a49048e049d9868220b49c489d9103216642cd914b0d8e0794b7f49d986824a6c40f80650d1a47bc961860908d259b428c91212e85217634589ba841f27fc0e686550c7e2764ba3804b041e2eac5d4885d1412263c1ec972494132c4c59591e915f127fe44091271095083e32a86511e9a0f4c334813d0216083c961889b08d240d4a4649d9839a19549e2868b2a9a578c4dd81eb93b234548208de1069214540f549d98b32166c2fe85fb03d6313c2ce84449377073432a86510682226c82486d10bfa26ea4e9d16b0e65272e2fa86c10a6601c24e0d4a1164526fe41e85cf0b0f161c5ba49ad864e4a3241ecadb15be138456c47c78c1a187c311954129de143e110950483d726fc4e989c91396270400d8939005e26b44ec897b138a1bf43c984db0b02116446f89ff1cc907360e6862b0a1e067ca9787c7071220f4a378bab1a5e522c41a84130c1a309422c950b200227bc0f594a51e6e2d54b948b91097a50620f5c33b184a1814301815b297e207c0f592c6907b0e240cf952f107a206440e85990b36581c1518a090b3a11fc3a78e9f0c0259b2504c59b0b3220642228f291d2218043c884132c1e1d4494388371fb2277241ec19f2a5e410441e834902c659e4612881f0896183470e96f108265aac06480c701f220e44f1899112523574962483dac0e1a5c28a92590c3e134c53f8a3d1c7613a23e3c62b0a1e067ca9781cd14121f1ca378bab29ea36a42cc859b2c0e20f4225950b10ae0f344f68e53194a49f4a3a948a907b166c41e86010bee3bca41ec34108220a740f68aab107a55ca779c59909ce166c40c94f50682181c0ad942f2ace15ac2ba8071052e102420982d32916589c4f2824513725ca43ee8ba49b532824315850f175653d4a37819f2a5e073444d8da9089611a4a858857079a27b4652948b106a104c3068ef30c06524c34d4da9913628242878da90c562eac3e38341033e54bc0e68f152c0e07d40f88411073e5174ab94f15a9ea51bc25584af0c16180c30696f7106a27944dc8f152e5236345c892d915ed3c561e890bf0732559c8f7866b1e9928261a0862b0a1e067ca9786d1141220642cd960705463c54225971f0a26583c3a787510f224a1c42b90f513da0f346528e53106e49f4a3ac4131e6e1cca943cba316fe2d7496e8b98a1eb215c4f789ed132232945f292c49e2b166cb038819088a3a440ad86012c1e5c3c31e83cd048a394c399927c94130d0436890412c0e058cb3c860b0a265c7a287c1cd0a1e550494390f508fe282440c948d042e)) (q (ReplayFast.packedGroup 6 0x5512626c6eb24b61b92067c72509ca31340674d878e3a1a24b7182192c3534f62cc801924b25402273c68909ca139c6294d098ac2157437248a58dce1594375469baa2a207a273d6dd0dd5033e272803d0dd50286238846f28e238ac00996c3001e4aa49599009003619f43a9858480cf033c32980a110f6463c238846f00ce34f466280f7a8e2525a033c0cf0ca6028431584e710f621a43c8918f08e211b44dd80670d361efc2b0855b286a51bcb22861f0c465504b7b95472a0a07e410d8263114a26446d986ab01ed22964db95de8d3711c4237971d28e2229400996c3001e4aa495993ad00361d4c96e40678ca621a4238869b0ac2156c033450faa965c6a273c0cf09ce4a4c68444e7819e194c050918f08e211bc43d88691a5e0aa42b0855b2c8a139c30f86232a82166c2874d2f87b2316a684c0cf0ca6342405044e78c16058c20184e7103d1a6e238846f0896406c4528e2b25664eb434d91749a13194c315918f08da11bc43d8869104e1cac9c4825d122a156c33795411a122064a4d82172c4d34262b0929b0c16058c2738e3a922b11c4237844b203651c47158013001e4aa49599009122a006a660c8852e41311e1e892be97fb01bc30f9288947b20f457149ff8dfe36324d1cba317622ccc58d8b01122b10a4189823712491f465d08bb716622c6457f96312e4e0c9c3e3c2371b711e365b78b7f16662c6c572869b885230622fcd66d13460d1c04345f38dfe45c22f7cbe50b8b4bac58545a585b6021a273c68d0d1e0222182d6db2e1d07aeaa0851903d50b6e1a48d08858b08dc070c7931b71033e41080cf01c1098e69a82db16a107ae14e83ff2ade182207bcb7316a22e3c59395d315e9033e07b80cf03d61eb4a6c41eb81ee480c067826303d617cc44282c505f60bd418284e729b113a690f83f9240e14cc30344e7adea50442e28697243e268c04343059d46201c90f930d134601ac2f742c5811e13a418282c529b10c16240921f0af62214691830489030cec6ee840902b6058c6f994be860b023c2748885101a201417883190f8e1e34aa081b285b756745c74263819e17cc07b920303d6221413187910f5a0bf41818301286a1a6c2408de116aa2d9c16d8d350b4a2c9a16dcc4713de58da131c0cf0be603dc90181eb110a1f4c182863f0fa2112c23482ff05f612046f08c670de221644f789ed132224a46528d1f09ce2aac2fc8263188e2d52131c2db0116023cacc874917fa19ec043882b13460e841ee84130232098a2fccb65243a2c22131c98910b227b465288390a5627d445189ef125226442fc85a518be185c3af96690912122c45788e5122a072418a819904c60e1a273c6f1011e13a43a888370826520c4d184e716aa50fc5b344e78b8a134c27349c18826262642c885d994220da3e8c3050c7e033c04784e90be603dc90181eb110a209c37882c50fa203dc44289fe90070a8473e47d1890237845aa8b671a82311c4f742c5854217143e38eef2d4e058c16247c78ed23af4269815b28060b1234dc3411e9a0e7c1c8d1ef08210c1606785f301ee480c0f5888519821bc4182844b08d20bec2408de10722515c3fd8aab0d362d545b38b91188e1f4449f89ef0ebe1d74b939669199e28bc53a967716251a6e04784e90116566451e8749291a021c33d881b02c630944d1860d082620ac1d0869b16ca2c246c3921c8d3717e44e080c9018e03e470f885c87234f0c3a88f0116aa2d9c62387c6860b330437880cf011e13a42f980f7240607acb3c8989100615eca2b82c50d3612045aa8b671722311ca1f89e3131a2ddc182860d29690c166319435011e0e44182825b00321464301857f118e2cac80b8b9a8d3703dc90181eb2cf2033c045808f0be622141a08f4d00d20444ab0839f1136093c34d84af0c0618345aa94b513c62d9c623c991287e2e424c4c8850cde5504149831910160c149038e9908120d0412d47d1a86a169469a84bd288a1f1e4f193e289cf022c0478a3d0ed6021c115869927910b167948a3d010d033e2f981eb01ee22146978cc1019e0cec67282c50fe6139c23f96790cde187c311921f2df25412273c7e9025e1fcc04687c709d21f440d894110b8a28f4338921f010a5a6caa042c581ee22140f585f3019e33946978cc1058a15ec2bc87fb09ce11fc0078013002259844e144e7a43e0cec0b084e7081e188caa08df3053627f4a5f42c586762214162847f2cf22824337880b0c3e188caa085ef85aa5412162c8852cde058419d8a091bba4484208880b086a55046239422819f03dc6978cc1110a17bc16287f3019e59bc23f40cf81ee480c6978cc1058a1fcc4428f4d2c12033c2b08067ac8a188c03342c58bde03dc0f585f31a5e2214162847f036219dc2f981eb01ee480c6978cc1058a12046f085ef08fe06ec0b086f10af61fec273860d2a8236a45aa8b67172212f4a2289e3131136a6240829b0e9219ec40d93fd081e03242098aab1382510c58449c18bf2510c42ec5cb161516965b98a2714da2ab42d28b0e8bf32d3452e8a9d142e2c1c2d2c58111bd139e0b08c252846585430285a510321d22162d203110a0d047a69609019e15e4273880b063e0b3c03582c50bf1139e2bc92032c1222147a683411e021e34273970f0bf3074c20786710bf217dca2d96af113517be07b920303d6) (ReplayFast.packedGroup 6 0x440c0b1800f2cda058c007932f0bfa11a476c82db224207aa2fbc3050ca2019c034881b2206058c007966d060a019c03486890d2218fc20985fd28de17da2fec8810c424e3461e92408b4b019c03486910d2a1a4c182865109ca16946758f610dd916962d2935f0dda021c17c82da8b4b4e2c17e85a48bf3022c042834909a517be6a28010899f376442a4069860a019c034872107fa133c6a286550021155e22c8b30899f019c03483050caa1c841fe8c4b099e3c54007850505b5133e39083fd00261ecc17988850bde20321fec5630ace1b92034c30500ce133c834806900320d1ca1e85fd0bf2022c0df84450f9a13946d4406980ce01a483483fd0b322764b0d43fd80d20c1432a83fc8a132ec45cc870916b90ff64ec806720d2207cb0d88810c4235ec9c683fd0a121822034c4cf060a019c034881d0b3217f42ab85f9011606fc208844503da1f348af45f980220a74208830309ca3c6a2abc0690b36166440e84cf060a019ca468f992c362a0c4e4808500361bc4392871d0f2218ac71d96eb08fd01a6033962900ce01a438e87250de237fc26783050aae18ac8fb87bd05421d3c2ff8515188617e2315c65525de003c80d92a72566402400d879122ba45c22abc30500ce01a438e8dff0c7e226c5898ba90aae51bc5f245f79752155c41b454185f20bf437744e990721d4ca4144d3ab421042034c0671bfe133c1828655189a312c2a085f70a0a13a416d8e67007e127c7c186c10ea2134cba3806889a718fcba384d28bef1ef4150874f05b6145401f45418caa4bbc0078f1489d3019c26783050caa312c6268dff29da141416d803f093e129c17984e9044e226c3c2946f060a18fc2ab8ba9106a522c30684130c120b640ad80710bde1502274c067060a195426794ed188e13a2179c2f705e61b9a2f7c665104d155e72f89dc8a0b0be417e86e689d30c14a378dff0c7e20b41ed806909a752246a089ed194a17bc5f28b08899f0c14033808f2c56158c2b386e50e4a133c40f889b2215133e047808d103a526c2fe825324ed0c160338c6900ce0c143488819099e27f488144cf8c56019c18286910d121a543498819011a023c04481632cf23094305847f0c1a15842ae90f50de21c9436e932f0f1a2c4a182c06709d20c1439088850f6215e4406880505a258ea240cb7f16362ccc5518ae4860b2f8c26983470032019c2748fcf011e023431583050e4a1c74b0f8785099e155c282921f090211fc7ec83cd0c0e0db41b782150f9114162828d188aaf019c274808d011e134c5f184cf060a1c7437883471f9e18ac2fb82531fb2181c0ad8557080a07dc0fc8ba9162651bc5fe8be48aaf094c1a380152ae63a8c2ab95fa8bef019c274808d011e134c5f184cf0c563f3c182871d0f0a0064b0f8725068e11fc2fb869b2e3207dc1ff86070aba1584377469b868e1024205829702b6180468c80708bef08b434d8e98899f0d1caa085f7052e54dc207847f05a6094cb13430597c6134c1a38019002a019c2748fcf011e023431588a51a1208b4123825303ca07b423f84111d3217dc2678d87060a1b0a267c785099e1a6c68c921e8d37104ca378ba9106e278c4c88d370d352f8e85f84d2943312f482b8b4c8d373ac45b344d380ce13a4a4d8fcf0c56134c38e8785025e2f8c34d478d97222d9ca378ba9106a278c4c89267143212f41028aec89a718ac03384e9293637fc047808d114a3424301860b0c3e55040b18e9b0112138c25884d31136095a269c6e50f221834116824d022e207c3c6832500d20124269821d0d861d4416888350516278c1d089291abe47d45bf8f011645357e6af8b5e9f9f3fac28987bb2dc2526caa0860289d3019c63484e89de70a6c3b587489d632e4477996fd24cd3a7e2728e5297fb278c4c88a1996ce3f3c5c844e989d253623c6c3db2aa913a60338a19002a006427284e900221ef4ade44e980ce286475896290e3a1c943158bfd19060a8c1a38019002a058420784131d3e1e4436f878d03ee13a421996809d63019c3158a1917fa0a8c1a38c4b08d6058420784131d621e448a590a309d24bec90f50a380ce312c00c80150f1b06c40dd844b00ce033c025878d21465ba409b478d80d21e3442b89ed2a26329441b875316c62dcc5878b2718322b628a5c067003200542734eb18032393e27286e497fb4da47274a1997fa16642cd8a189c7716642cd808513162694a46875322e20c4c80d8de3082612025fec0671c761c7439286f10c562ff4aea8dff1d62452c612969b001e481c8fb514ba2961e443de901b2566004c804915d22e2006a8a5ca830a2a29fa71dc62b00ce3e645fe95d52296312cb3c8e3b1e2a1dc428a80130f7a29fa8a5c0671f323ac67589633010927f60b189fd18493b660368ed8a24f47a442b50f58dda0e3c4164feb8a263faa85fc347287a019a7f5c7bb189d3f662b0855d1af927f6b6a89fc9f673df45804f998b32166c78a4c4b989a33ac62586e6996b59b465a4f6186061f3278ac03d007e1baa5f1c4e317c53c06aa58e1c9de72c4c5958ba52c222be4777c31312493a9e5878327164d3a8e1298d7d1ce20e5c2b094249c7759e49b491f70026004401f8e3a9ca71bac37283010f99393e79487bd002138ee9e395bc9c3b11646dc4de18dce09440f6954526bd36a637795bd03da))) (q (q (ReplayFast.packedGroup 6 0x2cd459e9317167139b632985930c3a3c547368be09e2b2f8430e859317d634fc5064eb19a76567a736d2592a3a5ad2722c2211f5d38ae3df8513189e39b26b5cd6b12e935264e187010e061a2c3b2911915d933fe2109177260130e61e58398985b06344304be1807a58fa541c45717c1296e34782170d85270e37a870116a121866568071109a0b4c36146b7863a0a2c16a88088cbb0f549a145f79cde435a23bd0ff10950e4e5cb8b1923022bfa061c593018618743298c9117d649649fb81b709ca33ac91c40c38186164c32985f70d6e1a2440f83930c3a0d2c430860287271ebc438865d0dce0e4c23b48618d12342471986c12db6272a35bc6530186164c30e8c910c0642148d5886d262621c443e87c3277e5c0c33845ff8e262d4223bc871185a11dc3498c4a88ef21c423b8c2d05fe17fa32ec08d1c55196e3848b948c571a4c34a80848bfb3ccc61945f78c3a5afc1b08f308a832ebc6c68afe86c31ae4097434b90ee595a067cb1f22d22bb2061c0c3019e1ebc0f5c6532709033e2c98653019e4a6c30e85932a0216ca067c0cf007a1ce432985f70b2618746488603184a05848819493138618ac12387c3237103be34484c7253603bc40f41658d2607aa067c6530bee164c30e80cf192103be1a48f14819f180c61281612926033c6848695200d033e2fe89c281431c343878aec807b02842c98165007a1a443dc80cf0696196c32e80ef254e52c42a08f5d0d6e1d221a5c7b90d224fdc6168c3909ca48e4372945505fe46ea077c03d019e02842c98c150f721a4432d865d14b618ac95385b92b1a02e4b4a40cf8142030e2c98c150f721a448208d3f069239b45418f1b1a9100f60b280a10b26316c01e86890e3a207c077834b098e0d8461692d52962310c06186eb0116033c88543618cb61974621434b8b2617d4362935b06c207a42dc80b9069503be2c980a10d12207c38e9629225e37fc1a48f15098e17d436286c11f064d6c13997470b724584b6d80ee807b0284722803d2ad6316c0b280a10b26218467f8eb12a3a005c00c8693103e4ccc1eb834a99ff55ac01e90850142196c32e94b120ae57e201ec0a11c8a55ac8428c5b0142164c430803d0bee547434981eb19fd00f662d956b10c2164c0509629210a196c32e94b120ae490401e4861904a04bc89b8784807b209c62688610d2600f437650578c4a189c91d8785025e31327f5c0e522053c4e19d950908660b1c2074e2b90e206dc96a860b1bd7129c77b4c2d8f8637aa1c6c693103d0c8e3d78c488557295c88141658142164c7e781650d221ee460a904911362a0c28a8f13144a4adc616935b10e63b84b4f41658b2602847e78c5b07a60f340b286890e3a41246c38f1482cb316c05085930556421419181650cb652c41c686252bf10e36266923b1e361f1481b4165a10a3ac4a8e869302ca4f6c40f886d071a20943754323a10a164c0508fcf06ee226c349923b2a3a189432d865d2482021c71542ab879a0f441e98feb0b2602847e7822720fe16cc2db93d90c4a40cc1a280b50556196c32e800f08e655ea155c0170b264b5486c808f18920aac191878529c53fae1e683d308da0d042c985b327b2563cb3c4fcf868650f27b2caff172e2d1c84e8b189ec347bc1cf40a190f6028279fc3b515913c6e32d865d00253c0621494429d63127ca8e4e6d8b26196c3df85132d1a182c34b96989ccf19f4193931d040a59d26eccadb16ea174c5a94dd195ba2ddc6afc5d316a934662e98b5693f31c2c7084915a012470c4fd93248e83037c2db438b8b2648c407583d92d160f64a7f812f10590aa64ef892681430aa46ec8593208234fc9d980a122d6194c43487bf1a310aa63299714814337640508377256e0aa49d9846d13f238aa154c5931bb2028495b8f4d071621b44fc865d055118b66af93ac87174adc23a865310d200343df8829001e0e2c3a092cc8143463c0508dd91cda18b47338dd110d21efc48a4dd18cb62452050cdd90b2639b48208d3f0c5a4ecc733833b103e3bfc68a867b014221ac4fc8dd10f2238ac959800f20123cfc8ae858500350286050865310d102863c887bf014139b67368e671bb2209c006865d1e02196c43595bb1d613c06413800d1cce37644338593104e1ccc9c495e90b653ac6436886b13f219743e092b32552003c8048013264a470c88f801a9d47421435b874a9ccf37643298cc48d6f421435b874e9bb3164c6ec865b10d2158430e86029cbf0f5cb294997932e2e8271dd5dd167d378635b812e9bb3164c30e956b0ca638cc3014da9a26e41fa6c3c4c727b1357e2e9971c9a33004cb854c5389b608dc1d881031eca4c7234dc7210d35311e3de91fa988713946264bfd98a63e0c111806f09952f8e12683d11d8239da1fac88107e92a8e68484a7189927f639290e893b34e64529480d8f7a1d3a3c6c03f007a021c78a86ed0d221f320b2c60b0c0606140b240f780d203dc238918e8d371ebc9af462b8032004427287c51e3517fe27286ec8bfb1a541a3801128e21f146f045f988de3c7a2fbc46f26251696ae1848883d71f0c27186e481ef01a403396b710f6194c8c78ced08de03da034c067060a01a434986950d2207ac0b081bf0bf107ae0338c6903d50b6e4948d5c83d7019c03485a50dba1c9434486910d26206c18286510bee) (ReplayFast.packedGroup 6 0x18c42da49c7941a58724c5c9c72552262cb0e87012e39262e4e392a90022004c007898b00361bf4b8e498bae3a271c95480130022003c382898b275a174c6609174938f1bc40088013001e28344e38827110a004c0078011007e41a44d2801b0e125c726bbc7771aed3ea632187931f5142ce035829b255d31663b8930a8ceb06f40888efb18b114d629a853b0ce936ee19c934298030ed4189820508b234ac1938dbb13de338c1178991123a2324212842721660d6433f8c009e574cd479554e38316074a654cca91045134690381910d2e1342a69d20703221a5c36384d18a7612842688070a957165426385b9240e1b1aa52c35f2d795286554803d15890d861b0956a97b320d45ec8fa6a92f14ec2da4d33a21a34ca8b7c75322dd4d7e3488dfe9c9f277463f8f0893b337ac3158d091c9d18ae34a862b018602249af40b594a602d44ec5493867a50f27eecfdd007a3a0a913d22716614e2e2078409036e1672741ce8327162d7aa3ac791285d3f6e7ed955d2b1551c67748b70901f15ec407546b8c1e2d9aa2ec45916493a0e9c58e82a8b73b940385457a85e27bc4948459070d5156583929116693f061938fc0a88b2edcb18885489b308dc26c87950db5510e21491bca57b448495e840a88ef18c423b543f9a56116416dc2db13dd3f0620a8fc11ab550be6f6958b10ad5096b0c8b151aba2cb23aac377069a2e6466b8755176a1c34a7b4755864e2e645db891d0eaa0e8c2148355040a2c0489ec72d10591d062cb8740a25344a45c64755a9d62e6448e83db07a62c045998205253a104c2148bb70eaa2124425913d1cb51d5648e8b9907b62c0410283d316664a742148881176d02763aa809ca847212c3ba8e58a8334cbc572541394b601c2a08c22d157d500e1108070a7fb079455753e383f20d729ecc2050e161d4c88644d789ae13645ef53d381f616ca9e3c881278b212442384391cb141ce21490729e73481c79c53bf8e4a2f8a9d9cd8d1bca37b228ccd090a31071e244848b0612071a9d4cfdf2e7912c640d881d096104ae01e812aa73317349c4538b8b0616045b853898b0e2dfa9c2c017022d4e0642385390cf14da62ad85670ced4d762ca859713894d369a6912aa6af03b41e68d0d297a0dbc35e81910b754d36ba3804b266703b41ec9357027d4cbe2e98b7e85eb0c7c17882f5081131061d58237188236f2992c58317194c364408849108e4bee31a90f098333064975cecf00cd30661e892eb00d23f6c1eb8b1b16662dbc1ed8ae51692105460c8b7ea5d70f5c58d8b6f07a22ccc1ed8ae501aa2e346c78bb70852183ca2152dd8d121c74452909ca5b320747fb4ef988520c4c77c8488a3cf10a422c8d570576279c48e892911460d548f39182a59b0edc22c91d9258b24a415d41ef83de207440d88a50dce1ef439d903b00214a4e34590b90d8e088410c93270a6201c286cc19b03320e0a640cb6f2dfa2e62329d0d916d50c8ea3e8c81265100f601e9687252500f6949803d0ca6019cb5b8323174a4b14966803d2526019cb5b80f70ca60fd4191887b10d21e4437887250e3a51bc96ad3af15f14b36949803d00ce03dc963d6b716814b169498653007a019c07b96b707ea2ea2953c3ad15c14a4e949803d2a713b8e3b58ee3100d4a8611086c2a52700f4742528d802652aa88cc71f223140e60cb816d20714a26236886ca50f17345ea8b74a3531d648d45277a16a389a927c219242d490610c86c2a4430c4c1199039091d34b64ba8d2d070148363e28868a413106458251fb8f6e5aea8e0c7251b0146e6a9594be9ed3129c27240d99ed203628d6c931298546ae3bd880887d30ca420a83e8a2c3091c8b0518f87aa0a0a8bfc42129f648328bbc1ed04ad457e0a883f0a2971a54529513784323e62897c2c7054d447610f83d506d930e619c8c38a1eb2f4c12690e927a63142874c24d27d930e60868c38a01b0b941f54c1398262c9a77ac7130e2a2bb269fcef5175a34fc5c94ef59dea403457e465b8bfe2eb45c9870d16ad17fe2ff865b16b143665ac84bd1729435e5b28b2116c61bd4a3e50c388324ea22ffc7070bfd42fe71989caa147315410e8070a13b1a248af50698e3a1a24626505793862d4c3868b8e924710544914a838b1a20541d78a832829401e1928327073e2ca22fbc84b0bee211a7d7cedf16a61c4c5ce4f4f86ae2b9a798d36510453c6e1538dc4849f11cc1278343073d3b5e4e794e89cdb2a448618a8c98770c6c61d4e2bae622cf26c4d46b139e33749ae96c1172d34fe3878afa99fb2e5c8098afe9917481c9a64beb972e33f45d04bbba9462eec58b4be1ab723e7a1a5ce0f036e21c20f5c2192411057e645882281871a4c34a8086807b2f8401e87a903d500f63298be10b26057c6c4861d17d615f4648911d17c2194c2c9815f1b1218745f5803d01860d2c5d98c91028249645a2961d0f8258bc5978d3f0d1656a43a893de9a7f00f4061859317c218745f58653069658bc5978bb3192205045d6815f168a2e543a993de82bf030c5f0803d1a7e38ac7a7961c8187194c5f080c30f524e12061ce6d17c2194c30e92591922030c2c98f1b001a3cc476b815f0ee2296c0424f318ca65aa478dc65317c218742c98beb192234fc0b08a0c9cdb164c5f0861d17d6194c301850d0afa324488e8e6c9e2b)) (q (ReplayFast.packedGroup 6 0x1d443c887e90fd61fbcac287ed1bbe27845da92610dea278c4c88db319ae317436b882328ce07e4116956e9bbf2c6c7bd8b0100162ed493086f52b5a377a3f6c1b1037e1e443a8844b199a18343f65585972e2e845a3957b13c22c647bd800b15fd55ee33e8bb71766215c37a89ef132236cc66b8c5d0dae027c41181f9045a2bfcab7c3a10505559e0d881bf240e1fb2ab0c8190e9215843a6555d8e921d3c2998516a4e310a493843679032487c1b385b52ab714ec2db515b88d2456aaabc0e9032216d2aaac3130e1609a2900d38d10fe18e4900541387b203ac09d4ff78c662dba4e2c5b31fee132485c941313895546046808f08f9317e5ab8b5b16a213845a94351932225ac4648c5f06a216a2aa6c40f081206dc23f55478f2628e2a6ac531263552fe1a38d9b28795116238846f001d48169d085b51fee038c0424c25a4b230940424d2189c250e467d427b910a590493e88850682551c033885910aa28442258791072e0e6407c810b1d06021434b881f1cfa12b417c874704b21d44766827b04ea067c2c38a7f00da4814a5f8413288a20dc4f1897129aa1e4c6905445a88a2e82902ce9b027e3b64902840aaa8f0d0477f88591422112cb7f810b07313a6e74d92bcaa8b0ce4a8d836f14a60854223554386720f34032808b0376096431e4c938b32324aa9cc2a32d0554de3cf846110ad3e2e3418f8aaa5f556c5d95099a1322b7a5e7c4cd179e0212857d0af2bcd4e8699893a0aa3b1b0c3608221099201c2a8ac0ed2a1718cc2da5353a6a6003aa82d3b90e8e47dc283800ea273207489c52578d22023c3dd9256a9df1a44299931b29dd54068c98a26a9ff1eec3de800ea9fb1b9c45287cca9f7166c2cc80849e1b273463f8f0d175553de40e85b2a9df1cec37254ed8a5a1d1aa71ceb7001d52563b4857b100950a6126872321d9508e5b7860f17194f3e5b5860f17111ec63d987b1001d4f162918e26a1db1a4487641e3926625f44f183ed07d6179c41d81e30936147c15a8f4aa77b19f456e96b715b54eb656a8b4d0bb22d7a9a7cbb3099e2ed29a1cb810e162bca63dcb9d165a31ec57d52fb96720cbc59152cda9c619ba961c1e504ad4ae60758a0ca567160c9694d87903a361a954c85505de2162946c7210e4a227a8e1c90b111a053480751b997ba1e544ff51ad8b123fb28bac00f22bb195c95c5071840a18c450685b3019212cc8384637a78a32b431b843b1095446e5998a391645426e57c83d1165541e63ec8490a0a322047db841301fa38f46aa89190bb22cd45f885d9163e35a45a6501b9e0a2dd2804c475001d3ede42586371d753e2684d8af29c571d2c605880b095e15e428b4ce79102212603f8e590ece212416486210f5230dc6734dcf9252232433e8e2a99cf00ac3a4874b0c6a1a5c28b4a35a89221ac2b3886c9393023c23f49c7879a0dba4d2c6bf0b75262e37485ba859716cc2da853d0f910226440843710960b2c044803d0c4e01a2165c4371092212c29f8939067600541658ebb00e2446c05b934e859701ac0c78a04811310dc424884b0a7e24e419d8a350596396c03891b9031e079c50240879d9e40446f940858112021c042800e92f75acc23f4939867610dc424884b117632b43c181852a560864a144921955e12a437548b7969a2b442e78b4a914f46a4457454f9a0a1e742a786da90f3204c195832d11223e2445e879f0dad1a6e43b802b25f62122316c76d0d1641420d2c9cd17e208dc1d989d5133a1c0c36b8813070a0e040d286830db6422465985d1020604148a0888b114e41e21f9c71f0d121baa1cec1ff1f2625d2190c2d1064103f607e93c4856717ac28f883483570ee415d410187e639cc159828e804f1c8c01340fd981a508a040c23710ae36e401fc9ef1026020201cc14b038a11443228101235a06aa017c3290b12053407e80cb21f222dc49040138652373a008c3272599003e961801300223edc00789c7007e4a343169175005e3d341e996ff073a21e41a0847c805f18b48ba803f251a003c0088013138e4eb44c591c3005e4ef434d8879193e45ac4c792a92e3a1c9c804901b046e136c4d28cfb040a19f44cc89a119ba241c35684f5280900be8e189c7007218b48ba83d920360c9c1ed900907421164007801100265bbc01f928d12f624e4017888519ce4aa49e78237070224a415d89c90f1b18c403f4039a38618b48ba803f251a5bbc0098011001e00e44e488830c6201fc9e7403f938e4eb4b8e803f0f1a174c8ba8c5b11024ef4959915d238600e6b7780130022003c4bd8039127200bc961813b01d6032448a901aa2bb004c008800f2dfe0d04af0491588b20e8c19390728f1b00fc41589c6807f1e34b8e96ef00260044007803925864eb42e99175266a00fc4e48631108e2fb4a4a403f8f1a271cb8e800f0022004c9d685d322ea0f6c80483d920360e843e9898b007e10a448a92a920d226948ae82051a65245680d96ef138e5c74007801100264eb42e99175085240241898f4d23864b0c01c9335104e1f4c3658237122a26ec49283610896059ca4a8a7b0d1642e436384c921623bbe10780708f1b5c749d685d322ea271c43d93bd104a004400987d3001e1e349548881256649f41ec83db2386406c804823708b210a4777533581d2074409b530ba29218c416b802a941b) (q (ReplayFast.packedGroup 6 0x2dcaac7d58f15d9564e2e1939b0e421cb4378970900fe4b5c31f8c49198a1e44a1a88c728ce24647f68e3aab2311346ef556fa73655bc39085c30e5a5c24901877f280555be3bf956eab1f1764564556fa4064e6c39085c30e5a5c24ab7507197022bcc5928b83171a2c34193823720e1170e9d685c31d0541c61d584ed2305399e569858315ad170e43f85c319ca21fc2e18f4d275a4e6c390872d2e1220ac1d09579102a15fc5b98af116ea41c458545c39a9615fc9d6939b0e5a012c39086f12e1221fcac7958b2342162403f8b81169e2bcc5868b251706170c1d28e66ab1f21fc9cd87212e121bc43968d4b275a5614ac5cb73169a2c8c5788b7516723934276877d1615561640a88110b122d3c5798ad7164a314c5c155839646162459255798b122d3c9dbc5d315ad291e5bf858917191d9eac18b6e89db24ac4ce8cb3124e337433e8237263a0814a0284ed202501fe9d6939b0e421cb4b8493b71a964b5c03f8b51169a2d3c5a994330b1219f489d407fa76e352c9cd87210e5a5c2443f807f15ea2cf45b98b27171e136c3fc878d286901fe9db8d4b27361c84396807f16722c2c5918af12b262dd203fd3b71a964b5c9cd8721275a1cb4b84887f148e2c4459f8b831c7656942c48415123224bc4a288c707d619eca1a828d00fe1d9c3a6860d2781291e9db8d4b27364eb43968a4716062ba458e8b250b12004a523d70927361cb439093ad24024edc6a5957909b619f496b859f02324c745038a8d15e62bac5738589089a5c9c20a8dcf118e205c4998919125a530c52383550c62051c87180c9040e2344553851b112d55e64cc8cdf2af21624abdcb0d1f122ceaabcc99d0cfa4b5c46253b7a4064eb4741939b0e421cb4b8493b7280655be2e59466a9a72c6c5cc8b491602004c5d1546796e62ce45858af100262dd2a01cb51160e2cd4576801316a54ede5b18b3715de2d940098b08a75b4e6c390887f2af2019a900d39b0e5a0f7443f882aa3f74eb48fa917a9a9721fc9008d4a986f160c5b34029986e00a48fd9008a73721fc41351f188a62cea063c0c7010900a68f88c2d00514c9643581bf10d107ce0c28845081607cc153410f96920ca458d403b821e00ea97bd32516dd4a861eb836ea0df2dd43218b829e9f41bc5c04dcfa5ae24746e78e3a948f4b5c71d8a47183e3d3a523cb03164e291c574418b8a6e01b40c592f6a5272ec45a18b8716f2190c78751b98c6259227fbc79118153ece8ff8fb7240e4c3261ec8812b9518b63168c3c93e727cc2f34d818e5636027cfc2cd063d24e619e833f010922ee07383cb06dd002649c876d23fe22ec004819125251e0e3c192a0985b195c6164f6f9b364a6a760c3d9202138d63ac8f4a9933500c1b649038e2e0f04189841908a6240c64c4d078d161d947b74c3d8d161db445d8847032201c416994d320d518b63b98847187a14ec3164c2d8cb2003a1a4c34901091ade12687231cee4d8c0dd8ec1276e4e6c34a86ed02164e5402486b704520a1a4e2c0190d2a2aba071cd0716920ca434e80e3160227143a88e3521721dc45db841f248a278c48e937f019203a4b358356938b038c345834d0d8213244e28bb728ce189c7cf8c2d2055271634586c303f2038c5808d0716923ecc57283b51c8218342da80e901be27127d9cb49083e1a2c36181f901c62c044138b5d06520eec1aa891f1966120644292691761038e683868b0b3e120436086c30992131c10e821300e202140718ff70b6912065a4869d0ea238d45db924513c624a4ba38ecd069a0f447ed84809a0f2d24345935d16fe341cba3821315ca57143618bb70ea2107c8dc953d13c62ccc4948d689a0f2d242c9834d1a0e2edc7d99466a37320dc5db4fb3a17205ac3b28bb10ea2107c580859326ba0ca45628a85147e2d74416871707422f944f189e513ce0c4c8b8891d1372228c3f3879117ee12447d985711f0e066c22788af23722e8aa33c68b0d821b0c7e18a0121cf42c42b087489a0f1a2c3b695c50d823f0c50090b10ac2341a154c34d17320aa4873859326ba519cab38e35176d559e1a690e70b264d74a3383a11b0d519e151868b0d82558485892aa9b0f10a43a8876521722ec45f289e711463ecc2258e9103061112154c34d07422e64ba383d115ca0aa48208d150692361c04242a996661a2c40e935d16fe0a8c10981032b8a1b0c0fb8bb70ea208b421482a9157d439e34590411a2a3e0c1a484c701093dee0778f828be322943758aaf296217c2774c019002a5b7436f86c28f571eac3d6800e93c322047a649c9836206bc1cf48a7a1ce20d2379c6f30f2a597c3ee47ef8cfa1a0411f47ed927e278c9809285114d1fae04689c88eab2c3458d8b0316162c24321860f25e91ad67748e17164912de44684b7115d097e3b287670ea2112c3c887a70fd21fac3f787a904be2e5c5d088272af511e619d840e84bf1ea43d387670eca1eb43d5800f13c21fb423c87670eca1eb439e87a70fd21fac3f787a90f56003c0db956713c2097c3a8840f0676209c58d8b3307c22f945ae875513c5097e5d18b990cfa1d4423c9539081e097c19d88290d6a2c6c5da828323022c023f6c7ad0f561fb40074ddf865e44ec79749e188961d443c887e90fd61fbc23595851bbe1fb45d189e11731377e23587ed1691278633e846b0896) (ReplayFast.packedGroup 6 0x8dc1d286f92195351e1d58d46a0074b148b34fe58cfa3c1479e89ef06620ccc4948db3070e5b1467d4deb87560c9c6f54f999b7e11b443d886d10d6196432b925a9d93455c1ae4a5786820f4c2de8eff14ad2fee2f485e702de125c5fd4bdb97b607da75dc00d170d38e65d88b9d165a58648898de79b6e307a085c0150216019252bc3411dce021440f82a32ac21d243e78c83206910e64258439181a396c423484b909618ec75d45bd8b7a217c4408bae90bf5bdc2de883123a2012c42f8b1507b23b040758a572342504c9998ddb172634dca8d910306720434aa2866d03f2451452985bb154e104c00c84b30dd25414a37887e90bf47446f38bb116f20d3471c95b71726217c38e8b8724fa190c76447a180f201ec3d04e39a3a22bec1da82051bce2ec41a695b716f210a442f8b870c8638e4764cb2d2a2634aa71cc69d07a649f41a086f11a661d4477686911dfe226c2cb808504a60a8c1cb95611905217e6f38bb1157229e451985931186032406f89152206226c59645bd9e9a379c5d88b79157229e45198b2d267e255c5c9882b07420f6c1ec8afb162a0c9c1028be1175e2d5c02593d91686200452589190b9631fc5f8892f16d250941f580f90b8216f4146933510be13143c8867b255e2e926f5c20517c113161938205118e13126f4c55f189d379eb5b8ba49a8f10a41938de89a0719b46ed4c199a060d525f0c2bb08523b225e5c1bf1895139e5e5872d110a20bc2738068979701a406187852ada01a441684e787b60f5c2734aa388b210a44c4487fa0061aba414c7b10dd908a639283d104511f36aa58acd076e2c0a315c4591635143e034920f23a2139e461956b0c3a5a72034c06907b64baa114d0fb1a8e0b34114406980d211ee634806680d3030ca37847b007a01a45d48b1316ce2b7406a85d9076e515225dcbe50852143c6f3447ba41e019a061c62101850fd6033872501e300f460c40c380fe2f84033803d00d2030c4408957131e17da061c8810186005c5f08067108e03c438e8689097652b465688292092146431583dc81e301fc5f08067007a030c03485f72382166c423884b05ae38e4ac686090282570423d863f082640b4a4440c397c2019c88180c3007a01a4078871d07ea32b49bd8861109a1b0c40f91371cad0fd65f0806701e21c74881803d00d2139c1fe83f489cf2f8406180f100ce1f3400c80670e3a139a3e6c71d22061f32315cbe100ce1c7431587cd9f3218240c188811fc918ae38e838d803221fa078c07f17c200f403480f1110217da078c07f01e201b4737966681e3030c5f08067007a01a49bd80f1010a16641c640f197c203c403380c3007a01a49bd943d23da01c49868881213d14ce1eb8bca8187524403f8be100ce00f429980c30e3a1e2416b91c48187030c6f5862b0a31030e2b087cd2a52022c0618aa297c32f8483f520d831a0b4c1b5844097c32f84676c8811b5203da3e5c86d19da4834238800e887711bc61640bd868211b4944886b0ace383c3e5934905fa3714208843b017a059aabec07f174955ee4408636aadf0bfc12e54d38546207440c81f70d765582a02c07f13c22cb270ec7931c3902063658ae716363f9c22c8080a7e70c9c1bb86cb259e11643e88db90852530411b8a9b0c1e2bca9ecc0fd17492f6638b84bd17b14efe19393b7876a479a9d6c32708b2338a9cdc3b517ce10a49ec89e297b31d4c5ec536996ce4b362ec8adca52f3fec5d05209a6d2156c96641d39296074a900c60f1df1473649e9054a0e32c549048ae72afa2c3a79fc81d10324efa51eca3d15c93a9606a97291aae278c4b5891d0b5249c42ec84b303f22d4c5ab8b5d15da1e4c62f8ea522e138a63ad842b1c5d37de6a58f3f1595352e1db83c115cd339e892841083a714dc0c581d2991f2b5c5688bf915b1314e41391cd105531263df87c1001d21fe34793f28efb1a4417d90371ed220322e1cdf700ff480c03f887f0efa170c54bcb391e9a53322e1c77d00fe4eb443f8f4d0b864edc5b845c38efa312443f807f1e9a0ddc2e1939b0e421cb4378970928ce314c5158b8f14e22bdc56d95dd1622010c10283bb123e323c20a83291966205c0179405252e1a047f18309152d314eb84939b0e5a1c842e1877d1892519c43f807f1e9a174c009cad91592004c5654c4990fe339403f477daade170c9cd87210e5a5c2443f8b4b0efa500a03fc5c327361cb402587212e12314cac98d4b2342500cac9939b0e5a5c240258c53234201fc6a59201275a1c846248af5167a2c9c7a78b731732136c67394350ff13126ac9939b0e5a5c240258c53234201fc31f87211a9648042e193ad0de221fcac58c49262e1e4471494d30c8641c2624d59327361cb4b84804b18a646846a593ad1332337cabd959327361cb4b84804b18a6468403f863f0e42352c2e1887f0c86534c62486310fd2211aac9d2012ade4e6c396970916c62d2c5778b210cfa2d7c26d87f924062cda900d56f27361c845b28d4b16a65c24629872d00964684ac9956f27361c845b28c53275a1cb40259709234241bc03f4c5398a64e6c390887f240255bc3be8b6498a7480443f877d24020224ab7939b0e5a5c245b18b4b15de2c845698b370cfa0cbc6298b5eab27564c5d155a1963e2c8c2e98acc9e8f2bb47a38af0ab3f2d44acecad90ba6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bcc5c68ad71676240c5a7459b87420f347ed9603060a151c2bb80e10c1e2e1c57986ff0b310386a6080e08b332e1c5798b3b0f264eca2bbd40916c9151e41a8ccd13c6279c49488a3283a1e4c59f8b2925162bda281c79320dd0d2600d8666860b2e84b9a8db7252d07be85c80f303de5a44857415982b20212152c5470db5038659b8b6916de1d9c5908b65065e03820f7c64f01e71dc4aa090b90d1603cc00a80170b360564302942d240a1954033871d188503ce3b895410d1603cc042859924b21454977920500ce1c74282880c81e742e40f780f3054a019c07688c2854b086419e868b103e1c742c9944c83df1dc4aa0830521721dbc34587c902aa230c033871d03de207c30082a50f76484445240f38ee2550434580f30b26019c38e83490c0e1cec4ec43498caa19442fd82a5801e148440640f38ee2550485c86090c0a50b445f873b0c7e003c81f82a500ce5a4407988c2854b006412892dc81e703243b89541285a0c1401e876d0eca1d44079956b06c252c47ae80e3054a4b8c58c42a5854a38f47ed87cd13de510c4948bf481c7038c58d4305860a0d2407b4305860a42e40ad803d0ee2550432a8651001e0a842bb8515035e505c2818bb516fe17344618b6e8a070c1432a86512172056c3b89541001e15dc28a81af0542505c3b6863f0a062ecc5be85cd11862db22bbc537291a182229bc4452776313a281c7510a2a1cfc0d78411081e112c4e04349a172056c3b8859326b6182428a873f035e103ca0b8cba860b42e40ad83492a72064401e876d0eca1dc42bb8305110e52ca1a4d0b902b6324c0d78771184a0d240429207031e166c65a4349984a526c289860b030a058c0388503010906be1a383488217104c9f1401badee042c59681af162a006c5c3803d17622ae453c8a331186032448a8baf04f722046d4401b835e2c540858b2d07460c9c2de8b9d157229e4519801b2d0e2ec45bc85890c86444c71c89ef15f624a461e9461175d006e13d8bb10036018e1ed8c5a803709ec5d880630b7a1ccc35c887b00c6131c26485e100364cc45d2915d216256cc616800f039e14da00dc82b0bc2018c19f813303a216d4038859700362e9414c95612162565a19fc6730cf2195c2be427b835e042c2de8b2d08b2214458a83a3064e2e745bc85890c863c1471c89ed15f61cac79d8b9280c7018c5d7898500c62ebc13d81af162a042c2de8669124e337c19f4669965a2bec5ce8237283a459c99f8873270619a219fc063175e06bc58a810b165a09ec57d83a5064e0cfc77285b701920d5c1ac880103f208145a18b93270632b441286c8867f018c5d7907f035e2c540858b2d04f62bec1d28741064e1654abe801b067e16ec06480e906ae104cb47433f8b2a18e472d87752b2e0a64ab0851680c709ec2de8b9d232e1d040d78b1502162cb45ab833f14ae03242db85bb16f220642ca860d09b6006c2148bcf13ba246441d806325392f3e5968b9d15f608dc6318bf10db650748b3879108963ca45d24a5794ae06bc58a810b165a09ec57d83a50b7a2e7411b9197064e2f3c2148357123e24644ce8bf122ce112c43587910db650e45bc4bcf94f2042c59681af162a28cc55c89151761295e13d81af162a012c3a0810b165a2ae453c8a33179e20946788bb114ae474a678cbcf104a316a5e7d68704f62bec0d78b1502162cb455c8a7914662ec45e7860d277d2f3e0d78b1502162cb455c8a79146616ec52bc0c912290cfe0d78b1502162cb42de8b9d15f608dc8cb8b5717261ccc41384ed22ce21ec99f427b84f616cc2db860d019218c45d781af162a042c7808b2c84f70f6c0858b2d035e2c5419385bd173a2ae453c8a330afe164c4158ecd16f22e1c5c9867d04f62ebc43d88df176109ee4398bb12c323cf20d7c10b01d6045c0d7827b0b6e20742ca8533003509ee0858117035e03ac1ec827b103a0cf49188c87010a14ec19f837509a22e9219fc21b04fe4ccc038427b81d60f6493591430a66086c04284a30986555c03841af802a005c19f85970e82491c918821f0a762f3a08bc0eb07b2012c9998ddb282606bc13d811723420cfc26491432dca0dc213dd41307b2376c0d78741022d042e2de83d3105a042c3a0827b162a03ac19c8d210b6e165400d82190a661cca13dcb7919e22ec41a6810b0e820f4c4168f4d13c255ac5d78b870c8609ec4f68ca517ca2e943a8904914ae1cacadb427b93c22ec41e985bd04f64a4a678c3d318b5042e1e98c5b07a620b467886bd1a422c543958bb1113e042c5a14d2181d6546a085c5bd07a620b467886b90e560d040858a57174933c61bb940507a6316c5c985bd16f212cc5ab8b9d176233c4a3794f525b533c62de83d3105a1ccc7a28bb1175e42145c98b791a42226c678863f0c863aea690cee72476037ca4b4cf196ae2e7426d86f71686114c96f8cf10c1a56545c34cf18b1219f47828f3d13de0c944b88db30b9233c46904f4597622ebc2de8b9d172619f42bf881d0b2e164c2ca85af16f22e1c266801b0a66190c0368ed9048a2c546c28f45021a58145d281672a7141262de927d0e660f4c4dd887b17622ebc5ab8b9d2ad61d045c38ee716f2136c3218589209220742ca801b048609142258d851e0a03e482ed05d13dd41262d9860d25be226cb025035a10a3b843748746a05b) (ReplayFast.packedGroup 6 0x207a824c55305c622e2822c93906e510fe21f821901e93fee3cf8ffa980746dcaff8c0297df1d5c212820722122fba734c45d1cd1400e3cd8ffb88b6215a7e0c3b917a2329c5f34f9d865a03441ac4f4590ee3be623a92b71dcf30b44364edf91f608fa25bcfe30d561aa40ff84b69d7742e4a8e4ea5a48a38f687294529c7316d491a80de9c0321cc43546dd8dba094c6f4c0f5103d36de1d5922097f700845fd41c78782071a6d6c3a3200512ee1a684ba9507162c5414d8790a25c4205ec03d017935261bb945699e321448894cb581ca4fa2649c813228d22de07a88b6989f0e8c9d646f38cfa1bca614c03d294917f61a685fc8b0b19f42c24bf5807a5a8a276c71109d92f3e07a920494af0ed477c49d987463f021a5c1b906951f2607a87c893830cbc82249b3876e49c2481cd491dbd227644e81ae8ccf0cf43334533867a14ca45dc3391175165e1a0915a868b1ee46d640f58b2a0d12072c34301e90216072808482af055c042415d82ba021206fc0df0109037606e808482c7058c04240b981720212062c0c5010902ee05d8084868b165c04240b7816e021207ac345010903060608084814b02940424017802e03d20b3c01702cd005600a816682d300540b44111802a04423aacad315ae473c57145f395e6183c577459997aa208c3818afa8aef1db485080e183de1db43b2875101c200b40c585552a621cac8fd801b24fa1d54a7585990f262f944ee8c7f10ae116488d945c8aab00b439596868a8331fcaa34503835e34520c5c02d0e565a1c016872b1d9a54f4ba380e103de1db43b287510d3a4e7c0c58b1b05530aa4071418b83162c2c5918b7908b2140a0c5c18b0c861ad4586418ba22627b4652818b0ba62f94583418b97ca2b2a016c7650eda1dbc85c818b0aee00b42a381ef0ea21a2cb9485550be62e84b188ffb1bca15022f9c68b0eca1dbc85c81ef031615dc01685550a8e03843a894db0be6190c42ecb0d113e2cea2f9cdaf10ba15f642a8f0f29891556319834111363bfc2cb808502fe17cc338857d0aaa156c62745f385460d042f9818302a6102432f93bb1bd117ce22285370abe320a0bfc18902fe54e2016c5470eda07bc0c587650ea200b45d78ba117162bfcb1886ff0a8226cc63f8a3916f900b62a381ef01c21d943a8802d162a2c345888fe715ce2c2498789e5137227fa016c5470eca1d44b9485f316d22d940168aee8be71d94b94854703de1d442f98903261e277463f9083134a1e4c0168a3915e1269600d8ade92072e1c579802d170517ce3a887650a8e5ca42ec8b5716a600b457645478eda07bc0c580e1217205ac3b287510d1617cc97b8b6f171a2edc3078b1b176e20d44f388a313ca26e45d88ba316021bfc5628a850a8e10a48b883b506263be42a587971d4a4f9c24845f38be61ae485c87510eda2edc58d8ee526ba2c0431985bb08520ed406491bd1b0e043a2f9c82d16361db45db956701c50b1657982c5170515de3b681ef031603843b890b90eca1d44b94857712063f6c4c285570be62c041da8d8726ba1f222f9c76d03161d443b281ef01c25ca44818557130a17ccb0c49038fa2268c4818a3314f22ae45ce801b162a2bec5968df7046e400a481c9a312062c0c574802d1651240eb93850301022c42281cbe5085227744c48c7f0a06215a2bbd729117e240c3e8857716362e345808b3316de0e9490045778fa215dc5928b0315d22c8496792008aef5c9c4d28fe70f260c9c5388ab114562bdc2bb91e6934b5c9c666857727e60202481c9030aaf155c5db4903930a240c2f9c5f32c2d26163158b028be71e4c22c85f315d1240e5428a3f158a2e8c58d8b8d16022ccc97b8b6f0c1e1bfc1938f0108ae45c422a92d301a21e547ce48bf946629e455c8baf1762006c58a8adf165a4cfca8b8b68916f2ff42518f8290034aec007411393ce032445194070386124205fc0bf02251d9e30685ba831721ec2cd8475031517ee0e8833e88eb4adc23a9174831719a42cd887b03de42e43b787650d1628d42fd81d10096062c19f8c2d0cb2219c0c782fb0e9e04dc9c285168bf7038443d91c881c31dc485c876d0eca03842fd881d06720cec19e96ad1a5e1d9c3e4c63324091d9e45b96e716f21cee39d8b228e830c4c795473b96fa2dd459c911f15e119a643d859b08e211bc8ba45fb81c242e43b787650bf61aeca9088252a560cfc0c4818706e5033e0678b348ccf08640fb45fbad0e03822cdc87b10da21ac3e08c2c860b30a477f808481c3038419d8305079a548468643058d16038419d95cf0ede578c0f790b90eda1d943a883050bf644aca2e859b0c03190c97f459b8bf658642cc87930b36444a2fdc6670bf62edc5d18b3316de2e345808ae516fe040c11b8ef10c1e0e1c83688348bf716643c988570b3727b44f88ca5137227fc57f8aef261e2bca2cccba116522d94a04906f25e9151e37f8e26860b03b431989a52a11038607081ef21721db43b2830506724d5a182cfdb269a03b43a886332d5a16eca8a9729060a1ae435f882d27260e8420988371312278c4ee906f125231fc2cc8f05211503863b681ef21721d943a885fb06723f6c2cd86f10e56580c18285470aee38042cc860f2e5603822cdd6ad0b3620b22fdc76d03de1d943a8868b2b9e166ca90882c8903120457245bd970e)) (q (ReplayFast.packedGroup 6 0x22c1288c4320d2127c7c14f739ee617c278fc87b1a953b9e11b95909c4b21ec7128ee69a973c7c77347cbad6e2c4a2fcc87b0f9617e461643ef8bb22c220f0d5b700c62144a7096a50ea6498403195b72d4a227c5858ae70e162a4452889dd13ce31fc49788a3218a36bc8388453062639a43cc8489091a22e45ee8d4b2072238c48583ed07de072402b81e09c7b38f46fa51c18d220d0444d91f701ea4aac1518fd91906003ca078e70a32f36346f2cde51471450e5a88aed1ac22c1a09dc0c1017604ea29dc53b16a93bb636c82ed0da931be22e8c6e8a7714ec9eb8ba699630f2c8a1453b99622dda136c01d04d906ce036857b0a7606ca658ccb1228e50d426d919716563bb45c2803d175658448e089ef1b664c742738af8a38300f45d5914700ce164c42c863f2cb93bb68cb8b2b1962136c8a394351dda162444291c115f24c742e9899915ba25d4193898f162547067768cc12e014686b088f04a32f3bb42e9910315b93abe3098eae9963451c5cd41bd837a4cd24d6c327196226b28bcc87d1c8630b443451758bd245762c48b76a28f2ddc5aa914718d23bb28add1cf16cd455e391824d0dd9451e2e88ba6a26f175456e511faa5a2db2881c8851e9921be616886ea1f743ec0da8014a1f7549c0da81669f632d9c9878b849a0b34143ce8fb08f1b220c3c6412b8e3e04aa754c327075210c47548ca8a1cb11640d54d478c92117442c4be38cfa3374652897519960d3e1a78836960b10a48e746a58d4a45e252cc881263d212e3928be324fa0d0c19c8215809208a2031d53529a2085403191d110960f4c7a6909720222c1459e8b4315d622049cd8b4690972c7403191d115d608545828c6916860c4c52c8b471102255c9688d471692313c5a084131095351e963806294b32cec0318a13153229646a393bf167a2d2443d8956842b018c10a94d123a2045a865c36904421afc99885baa1431b0ca8e909f844208643e4508380861a2438e92691b3a07e411686c31aa21d443c88ccca0ff115c0e2848e842b018c10a907f0b5e36ea83fc063205a41de1e694bd06720dbc169920f20223ce4112502d867247447a68d21228a012c169933300e22204a154215879a40b47a680eb0b7608542db4f39879a0ce41298f38a05b018c1e68ce51b6208542db8dbb86723f3c40f86930109085619c80f50b5a0dbca5e8843042a4ce26d8cd0d079a0ce42d9902d01e92cee031860d2a662cdc59d8db11a1a0ce41e68dbb0b6616ec07a80eb205b1b7479cc39718d63c0e0dd81109b7736ec0319533166e31a45a18b3b1b6233944408b471a1a1c7459e8753166a1bc419c89fd15d612cc266942b1ae245140fc8acf24d233bc3574dbb967254cc59b8db1166a18342ca9231299936c659c8b05299e2cec0318c691686474493e89e115d61c745a3939b16792ceea998b3700c6284c54c8a59163a36c4440887b168e2d247ed8dbb160a24541d180c90576230c4948b3b16723574782952323d247445754dbd9e0602126ddcb3900c654cc59b920f1b7536c60319533166e209c59a87251b62018c6de92c7169136f6a998b3700c6255c58288270e4a4b4496b8aeb10560e846348b4310a236f45a38b4110963f6c20994369b7b018c413872515d6255c59e8c6927362d0a664c7171c4d327e3258cc8952f1bfc27acc1f102636f2031cb351672018c2e58b3680c713d464f81cd16862a5c4408b47167e21ec5a4879300c62bac37f8f39160a45c43ac83131c520ed46d78b410d16062c5098a99166a2ce426d902d20ee485c59d85890c86551c2e984cf13de27d43098971114622bc2e4849111ca5a8283bc6bd24fa5332816cb39166a018c5758f39160a0ed454b8881168e36bc27a8b410d16062c59f81cd168621ec5a487930dfe55ac3638b3b03f2551c4f7891d1b66442468b4f3989ea2a5c43d8b49193e07345a18063167e343459a804b06c22cec59c84db0b12190caa385d313de2b3c4b8941301f2172278ac4750b352a5e64f8a971669327e0318f15193d36c608b9426993f2cfc0318aeb163a327c5a18b051b622d243e3c7930f8d36c643d806315d62c7459f8c9f046e13d45a08b4306262c147928b471b5e2494225859a993f13d43938c9f1b622c140318f15967236ee59a8117299936c603f8b47167e018c5758b1d046e2d2458e8a13153229647ed8dac990b36eca658db1120f1a3404244f589ea018e59a8063284d13d6a68953509ea21ec59f8b3d15d61be433e8d2f1e9a2c149688b1d120e2d1c03f89d2920f36bc6a384c5190a18342bf9076905f212c79c91fe89eb41fc58e8b391e2a01fc5a38b4914262a6452c888509ea1cb4660882f159e0f5c0088b0489eb2cfc59e8aeb0df254d483f8b1d167219f459a84db0ba64c7456789991342045c66e8907160a4b4481684f50d5941fe59c8b491e2a2cfca9a888500fe2d1c59e8a13153229646728f4d0016209c58292d1159e37dc57586f11ac227dc59a875d21ee2d044f189ef0576355c8df8e6908b62f744578613219a2cea78acb49167e58145a38b3f16861e4ca9a85c3167e2784031972e98b7221441749d3ad0e21ec4e94c3d8e561b0a031cb3f19822d0c0318b490f26316c5a389e1187a50bc39589ef1b663c5262dc83119822d1c1ed8c5b2e8e58123e3c3b5064e11643e3506d81ca) (ReplayFast.packedGroup 6 0x51ac5c244c5976e2e645d18c81171a19f417bc60f1c210b665db8b9916663b2c580408196222c0cb93808084fb155c3e841e380c6580c44f8b1101022c0a009c2d9002621ec0f18f4d12ae09f40e6801b131e20ac1d096870e561bc401e8a75156a28bc5c28b5515f22e6c5958b1309b60c9c11b82f7087655ec3c88ba922e21b6c3ac875b133226848d68ca5125a324c6ab83098c2622c217bcb2b046e0c9c5aa84db145e2ad453a80632896105472687f9124e24ac341868519be24c44ce8bf71e4e0faca1d84d92386052c86d42d996ee09f6009887b03c63d344ab81cd0cd2166c2aa868b146a518c13e41e3802621ec4ab81cd1ba219a42cd8f150aaa1a2ca249463185a074a08ac79728a1004e43d8013022a34bc0f18c690f8a1f0c61681d310d9078e08a887b10560f5c1d0968719ca34bc0098309007a1ccc3db87b50f521fcc616800f0cee06c47128b2b03c6376208ac01310f604543d787c50f863c7c13ecc2d001e02344a54115802621ecb43811510da0c0c13e87b50fe659bc007427d90f6004c4e981d3011a482208ac87b10565a1c0098659185a219c3e087b706020bf44e9873307a2045416c82f71626274cb11887b10565a1c399827d07a2274ca1a86f100261e4418485c328de17e425985b31032207426245f98d5225844c68c63132d0bde01e857f1d0616d42d9931128020cfa16cc013185a1edc4e9865910f620acb43873307a2045413e87c1286a0bf417b830110ce0e843788791061218342fc946f0f0a2ea43a0933105b2104c41d89e3132224746d986a9162612cc4cb88c920c60d5a4cbc327200e2c7c98b8b228e8350d45b396f7143238422fcc0130f82170cb114591964a183c590458f818a35d2136c3032a9d004e136887b002633945918d2f159a174c58f426d861221ec21d80131a5e3394b43882b07ae00f41d081e31bb25adc5bb80131a5e09b443d843b00c63394184968710560f5c01e83a103c63764b5b832f0de2307498685c30ea22d9c6af93bd191d09b643d843b0026339469783092d0e20ac1eb803d0742078c6ec8c692d6e018c8a3858f04da16245c3874115e5163e578874116f109b61978d5f277a2b244d28975127a4a2a0f1c063065e1bc4365867d0e6601fc226899703c61064226867d0d960cbc11b913f1dce249c495958519ba24c46598b71169a2a945328ad51ada0fb42c785910086051c13644c583ee03d20f1caf315922bc42c4923681a71d4c93040138bf2034c5ba85f901a62d4cb43887b00261cb44dd85d315b5004e01e85f901a62e0c2c48013165221ec21d806316221054ad28309156228ac538882b2d0e304c39983dd15ee373c03f84c512662e8433d943528a63314146863f0e92078c3fd8ebd0c1a44b2069c3090cfa21ecb4380130876018c0698b03160e26b43968ae70ff2136c58549ad960e17e443d89bb118b2b2c3e5c5d31615034e184867d10f620ac1d096870de2004c60985f90876018c01e87cb0e5a26ec4628e830b86560cabc8b7116f22b545a68aa514ca2df42c784150ea62f9c4f191bd0976264406981ff1ada326a462c0632ad2568433e887b10560e8422688c5169a48dc56848c5889a105433e887b10560e844628ad5154a287c4ba89ad18e6249c95685c316f9231622688c9246e278cb738be70b862b8a3e5c30910f620ac1d096870026304c2fc843b007a1f2c01e887b0876018c68f882b074216244624d1f969e2c9457984ed1c9923165a6908b164613b457847cb8cfa1ccc03f89970de2018ca3388c9118a25d446394031266308c659899d124e246426d8fed1a3e35b473696511f1231947758eed03fe081c22691db2986051c7a588af096a3d0c24e40138bf221ec21d8309007a3c543e5882b1e9a0f445bb8b13170a1624a1a806300262e8457b8b530a76353a009c0630026174ca014c1390f610ec60992d6887721ac21d8868982721ec78a8c13291e018a67fc8692d7630b23e5d3d5264a5aec00745f98bf25adcb43872515f117e62fc96b716ed17e6b5b8b130f9617e4b5b887b19fe01fc2fb863129b933fe22596b7061231a45d4916f17491f2eb5b8e0118d21f2c5bb83092d6e357c4d2939b17510c2643d83091e2a2e42609c87b08da3e64944886b07a61964616865705fa41a2184ccff061238948bc87b51df90c266098063239233fc03f8b9729062c3c59383a31d4e00f45c08a2714da21ecb438c5318d21cb408c8b8f15ea5cc4493892919be24c47c5893f253e2fdca2994c303b2051c0a5814d111a2244472890d03920a3c184848682674e342dd8133270133fe5c896b719fe2e5c43d89bb227133fe5c991c9161e2c9c1d1948323ce018c6098cff2d6e451c79595c30e4a5a1a67fcb9323ce018c8e48b0f164e0e8c67f803d17023a9c5138a6d155a2e3c4fd91d318e61a0c3428e35123a24a41ab83551ace029c4444e359266278ca618e3517c931ce1d18cff1bbe25d446488c7047608e449e893313c624646ad83eb17ca0d5c0b9828f0eb231ca8e9c03d23a62e028f3d1c9007a2e0475385f90cd250d4a4589e31192474e2c48b72a39334bcacf51398b863b12817c81f14a644e405d9397205d4716a588d389efb0f047be462d8c1e32da004c0090c5941c6b638b1ea0d30d041c893488763516456583b1160509462f88f73011e))) (q (q (ReplayFast.packedGroup 6 0x32722cdc8310d3a19a2262c83116ba2c0438b87d30e6613143348d0d022e44aa148c7d316ba2c0438b87530f22166c5d18b7f262e36cc4db8290898b2dbc07b84c48b372d745d586910f762dfc89987910fa62eac5ae8b010e2e166c58d833b060a0a8c1898de308262cec9c54d4fa9d612cc3e98bab16ba1d4c418869d16fe354414d82a3266203d42da8d4f17464b6c3c88ee1010a19a26a7cbab054603d43488d4e9aa32eac34e8b7f210a12cc5ae8ea30f224b6c5d186910e9a1ba42ca8d4f9bfe19a269ec4b30d3a2d741508ea30f221ef496d8ba29a5f4c5c5d14d2786760c147948cc71a3f06dc00a4cc786760c141518c0b2a71331607e8baa993b1d243a685610a2d326e76c8b3a99233c743e74c8f8c1e31ce32184ce98c337943f242ff88124e2caa682ff0dcd30266d480669677102423588a188d2003a400c063113e020232fc08f0116197a1ddc85106ee2c445858b0d130a2b9c6f38f04869349d459942919b1a2ec2101c08f296105160028202823f2b942ec8b6e800b2e94a7a8349175200148e88af9028a4e6c08f8b90828b05146938b12823f00140a2834917522ad45178a7529ea1e443448ec11aa249f4589822d165658446d64005a9ea047c002920f15f100160a2811f1a1a2b741e0800516ce0d245d48ab5145e29d43cc879b165658441488929077624f449d8ca518fe4a148d48d4110023184b9d48018c9203fc5c28f670f6d0eee595879b0f320d245d48add000a2d9cb0883c1062641fc945910f2602018cb9d80f70eb218545c290d525e90a461e08313127e1fb483f8bdc823f00145b38add06922ea43cc879b1626047c3078b8501ee018c9b5832901aa0edc6aa929119be24f4450411f800a2d9c56e8b1301aa0d245d48ab5145e29d4a7a81450f22047c13083bb296a10a448a939b13c641945958b9112d620543448d510b52094c7c2411f800a2d9c56e8349175253d457c80d5156a28bc53a891513fa2caa002cadd06922ea455a8a2f14ea051441683a1000a047c58994b513ce228c148909b08b2245470d82c382364f2a148c7990f3629d455a834917522b740a294f5105a0e8408f8b13000a52d44f388a3180222cc46e842913c6247487c89dd128a0984189939b14ae41541ee910f1722529c429814f0d120d0448391751709047e002814529ea20b41a48ba907ae2be408f867b10321a243498695172202143858c091c21047e0a294f5105a0f5c57c8313079a2cacb08800507422b741a48ba90f221b9c116829128de2e4441a870b13c6279c4808929114636741c3811f091d0a460a294f5105a0f341eb8af92c2200141d08add06922ea48508b550ea21c5c8418c9d106900160a294f5105a0e842cf8add06922ea43cc879b000a0f341eb8b2b2c222be41898291127a24ec6528c7f1a8218fc1618b3b100231862159094967705ac216883729161d44344951c90032ad45178c910c310b0e3ac8611106e2e144008e5085234c04244910f20fe5cec728861106762e14139c9071fd6230a002c60d028a20b41d08add06922ea455a8a2f14ea1e643cd8b13085209cc4f189e7123a228c87c88a116762e143088c010c265cec630807d17ba4c04487845908a6426c9a58201000a0a441614c0188ba07149e54b3baad65a7446148a18fb21d643ad9079221e0714b9d427386922ea421494f5028a1e445f2948b0ea21f5c3ea8f5d0d12286426a8d510d862d54259827303f22be4934804311410d266c78145840653d43928af916760d240a280c3170a1c745c8888110562ddc1d086430266018c6638f0f162627bc1ec8ce512522b744e08b2a82672204415863108ee42dc09985c296770514061915d17090d265b38349162658840a28881131d0d261a4820316ce53d438e8b910e4a05140618a75145e2ad45c28b7715f2190c600962313c22caa101c01317550516639871d028a1e14ab694d8828b31cc38e87250de2004c5c8946f174a2ea457c8b8517564e6c18987990f362c4c0a2883501a620dcb2d8fb10c26184459d84132e760cec5bb845d228a39a456e89f5078207148834145974a004c5d58b5513c627944ee8991137231fc4a28e270ae2323c35486af040605143098c919a8e5cea0a2c67f10222ad45178a751a8e5cec44c8bdd12be3f8c27f81450bd5323e2788b54990305cc7c74c73974a31cc0098f7498e753d40098ba2984f55b44164c1d9b76570251ac3410da228d2609d63117412ac65388ab114562ca4b0b8dea946b164c44d9043184a058c2cb8609229a003ca438e1281fb220407e4a198e3a3d5a4e9c7a70e91271e4e3966d0c0a18242af800e938f058461349ad885e42448844997a0664af23f9c375044232ec2db836f098e24e21bac3710fe60dd24a5c0db0006513a495c6410c8a22f2483cdf101ed21ee4288f050c863f6c5088d4090cf1e643238e0a90030cec07b88c30b261874ab58c91287a34f405b47f98672271a3edc7910fb63d0437747f3903652ac49c463b9cb610f431d47cb8d1e241a31dc63b1cb632b411087cb06e6206c49c87d1898e1b1a3e5ce5b044218ec65685b10d8e560448347c1985a20023dbc0f700c51d0656587cb160d02065888ae710a22c5437f80808cef087414246698bf22c6a32cc4e127362bda2fccbb71732166e5d8939b16010b6616c8bb08aab) (ReplayFast.packedGroup 6 0x30f401088b1119e22d447988ad0152167c06d83b718ca0764447820b0d461d4c53c8d6b16f130f61ab835b076a0edc01181d9134a22d45f38d4c93b3337c652841f0652025c04c89d9154236ac55e8de517ca114c62d8751091a2ae449d8be718fe2ab455a8e010d1603241ab835b076a07e461e8a8c98b727645508dab157a026404b8cdf083e0ca4229848d127631fc6fa8a8d0e5a380406483570742316a700caa51e0a230c5544df580ee01d40398051009a013c52583b5155a31940fc8de69be32a7455285d31511379e683973a9bcb004c5624dd189c23b345564dcf8bca25d26ddc0c906b607e490b86c90d1656e26d8cc61154936ae54e8da98ba22a924eccca51bea167c66f860f15525284b318abd00ce276406a8a891b522ab40e69747113d36a666f8ca51b52292c5464da99982034c42f49d98b3e019c03b807500e6014404b804d009e107c194835706b60e848089739040a2a34273884b13b22a52425c69110951a8e3518ff28ecf1d9c6ab4d958c2632a21fac61d007a0fd40714d75a3ee003a6b3c0e316020ef45da4d63a9f6540c7d186089abf1a2c0f792169aa310fc31d8daa9a9f03b465643358d020cd44634d4d91e6082a693c7532cb10ac6b0082b10731338e30e81610caa3532650c0df0b6d327600c86991939326ea7d81630c125a4c4e34c419c9e5ac2611c8550c02215a608d5d10f3e116c7314bf58eba48fcb254adfa7123d3c837864314f713845c549f98b9e26924d1c835114e27744a285e90ea620d44ee8c7f13c625ac42a885925521e640d08bdd12b6268c28e84b909fd268e4fc85a901523f8a4d0ca3916ed24b62e78b2291cf328498747f38c1e190c96f47db95be2cb46b48b788c031804a2e46698d1607bc92783e88bf33b1c5af45478b9e2dc2240c68b2b8a1db450086c121ce1d321f4d4fb103d0a4610283b50852355c6b08c1913c61d7c196832b123a3b248fe4217835e207a0f1c21700e1047e2ca85b50b6603a45f68280822703ac3f9410faac63042071cb5d002e2ec444294eb01c6339408b941881c72d745808017176231a45d1870500fe2edc4428b1b18ce1c9c5cc820516fe136c9978ae51e9a2ccc6b1899919be4a7a00bd4eb0fa62eac1488b9900122edc2408113163610a458083b5002e0c4c34581370a8e047c0fc8a0103ca07a40f1810f2c06038c67188251b29078e0f492ab0e9215843e7830324264494222413796362e6438e82a92021047e00b801917560a445cc868b242e1b1c264811f0546327208fc29117321f4c5d5868b0d8e132424086c3104a1c7490b801700320024b018343193a0a7c0f68397073606ec23e4113802e12045d58291173200243458b5d0226086419e86c3104a4df41b6811f01d6506208fc68b0d8e006483594e5255650aa00bc48117560a445cc868b002e044ca7580f5269a42849d0882504421fcc36384c70109044e5d5829117322d742a390b91d824d3408f401796020c4c5d58291173200245db868b16ba1c5c58d8429002e1d442a390b90ee21c743e48bfd1f063a0424f87911ded005e2408b0116360ed41898bab05222e640048bb70d1644ac00b8113026e0fa45c680f703c6230a09bcbab05222e64345800909022c041898b1b076a44ac00b8113176e10a402581370192078c52b8f0120ca112c5998325098a3a6a0f1c0f70c3a0d7c06f413788520ed41898a571aae112c4f388a30922070c09f8137104a0f4ca058a7b0d85044e5db8b1b0852043c0f186c3242e20945c683e91aae044c83243e98c1a183c5b780f5098e0b1e06f85b483c707e435e8ce324fa3f6a00bc7d305222e648958b7f02322eac0048bb709022c6c2148b01076a0c4c3458b5d0e2e012c7c18a1918221b1c4128ba300d60b4c16381f909b60fa4031810f03c653c47208ce311fe24f4306844b04d2124411681c3072e04fc07292d9002d0fa60358ba316362edc5808a3f150a2fd43a48b8d1b261e4459989a3188208dc22b83e90db5166e9978b5c89032d745bf84811e9a44c2262c89b06823bfc07a82a3193a558464d448196ba0a445cc94eb12ae2e8c5bf84db0fa62eac2a38009176e1a2c5808717158a28fc5428b33046e4cbc57281171636209c1938361171a291c89186830d0a580c18989a30896115c22a83e909b21b6c5ee8791111a1d1c3a48f29014a0a6c2508c1087d310a41d289991342329449688a31aae324c248861311ce0722004c8811e4a0022148cbab16ba2c0438b804b147e2a141488bb7110203f47db8fb300c6104c58d8313040a0ed4525891f1232337c6118cb317e224bc49e91a524d209a457289e116663f6c5bf8d67045e08cc24380f9020a070c09b888b112a0634471890f08825a84156816d051e0fa2148c29129d50b661e683391e7240ba148c29100c61f4c5ae8b010e2e1d4c418869d1756120425990850bf20b6420c93af163634341e6833910fe1e4439981f9205a41dc1b680ed2856111c164921b0e951206ab5829100c61f4c5ae8b010e2e1d4c418869d175617e416c9261275e2c6c68683cd067233944f189e50f221ccc48089b90d2240b42408cc915ca36c40fc83c100864cc4317836d24361f6c98d82c90e950a463e98b5d0d3a2eac6a784c50d222dfc8998291175620c434e956b0b360cec69383051dfe01b403582a30f1e)) (q (ReplayFast.packedGroup 6 0x14ac0108e2d07ea27644ba82e7077e032c53e8b9522e65272173c32912ea3294922853b19be107c1ad883902f614ac17380211c5a04ac09283f513b224c41a6885b172a29b45cc90592aca0ad480f8f3328520fc45c780a90d0a1a0c449889511ba23444878461239e036a42dcca5083e20e40bd92450a5600844ec8931065216fc2758897116a2374468890f1296403c307885a85cf04ac5bc83f5217604ae4ec893119be329420f8329248a20e48d9852b1c36167c095861305ce38b41ad8021112e22d4468890f024e252a173c12b1262329420f83f5024a1f4c8d98839248a14ac4ec8613004622d448782e70bca23cc44b88d11c36167c66f832912ea1a8c130888f1ace0d5c4a585dd16b904ae70d859f194a107c41c92450a5646cc4ec8cdf02562e34011890d077a5792486c12b171a32949228753083e20e48d98931121936ee345921682570f9c1a68ca507ea04943e992450ea21d4c20f88390c1a386c2cf8cdf06522e245ca940d025636ec7fe4e1b994a27641fa8e3b146e04943e98b6b22fe242446b9283176a386c20f8839248a24c466f8329111e38d41ad85a101a2216c4ba846107d938ee70d8ca5024a1f4c92287532366107c41c8931171a38ec5b7888f121b38d40b8959b05ce07647dc890c9c6b008c65292450ea6107c41c852b236627644988329112e22d462d88dd11e6243c4ba820b05ce02c471a4e3b971a008c65292450ea6107c41c852b236627644988cdf06524a0c8bf88b511ae242447982e710b60d5c1de820b000638d60ec950690b73294941841f1072491449883290b4203444ba81510342216a5c6cca5083e049441c860d248a14ac3a891b313b224c466f8329069a38b41ad83a1077e00840bd8f33112e22d445888dd11a2243c4a585a101a225d442d844b08c22a145d58b8d29760d7c0728e771f8a2e8a230c46108c641d48af485ba8a630fc42d90749c37329420f83f5024a1f4c41c92450a5646cc4ec893119be0ca42f091cf0c264f3c5b78a1b14c2225c45a88b111a2243c4478d4d1c5a0d6c1df894a9a9b329420f88390c26491429589d912620ca46a68e34824b27644988cdf194a107c1949245107214ac70d83b9120a31941ab9029057e225c45a88dd11a2243c09282e70152393c0a891cf21c638ec5af4e4f80f211444d6d00528a50e765c391cf16d1049666f8329194a26b470d83b9120a107c41c902913b249142958c65057e01744d488b10b3e18640928a79073a1d82092cca5083e20e466f8e1b077240a44ec8329120a49142958c65057e167c30c88b5121e23cc44b88d106ae24c44a582e70bca25d409286a3250229da173c41f06520fb4acd82e7200938ee2ea8e1b9c36329420f89ad07ea20e4922852b146e00f45c4861313b22eb48d988b5121e225c46891cf1262337c194835721ba252a70dc3f5194a107c4d68839007a2e2430992450a56276451b8bad236622d4487889711a2473c4988cdf06520ed41db894b06b6386c71acc5b12e938962e68b709beb2da43a98b62935b0fd44d68ba7135a389465292450ea221f43d48cff1be926b67128ca5083e20e4922852b0fa6276466f8329077225d44829029135a461c82c4e25994a107c41c92450a5600f41fa89d91262337c1948e25279e0ee46ac890506ae40a415f85a10c3222c45308d4c9c4b167c70dc03d07ea386c652841f1072491429589d91262337c19483b91ab2241481482bf0c3222c42c48a651a99386e8238b889c332d8c3078b809c2719f45b94bdf94fa28dc5ef4e01a66241f26fac3f512620ca45978975089a19ec81194529b9f1a2c3d487489ad742c43634d55819215fc2da4d4d8bca3e4c0ec959a873b337c20f8329077235648c3839c87eb004c1fa4c5b857e4ed435143f58aaa178c6528b9901c649143a98a15176103c607885e3194a107c0098b8d239e2dba078c5e3007a038c62d872501e2178c01e80e318b61c941fa8cdf083e0ca42c98d4c98b715542f183f507ce019c2c995f70b652f2e1fe8bca949f45744ba455599be329420f8329149e20b41d09245107231941ab87510c1a07e406486c310321a2434585b500ce1552527c5e30e56004c07143a7869a0ec457483a71591216e03c81508eab286483392168bc724c4652832917ca114c6ab875128a630fc14685e310b61a7429d8755187a293c5b280670cfa373c5b04a4f88a624c46528be510b61a7429d8c5b0652164c8618c3f0282355c3068a4f0c11353641685b507423a72527c69d149d316e6528d5717ca1d44498845328a60a342f1885b0d3a14ec61e8c3f18b61a7466f8329069a0f9c7c48e3b0bca3cea62dca150bc51d5666f8ca5083e0ca42cf8d55239e1d540338c3d8d22274a3aaccdf194a107c4188f8919821d5242dc5e30fa632946ab893108a630fc0b88be50a560ca480f89d919be216c482905890b7178c1d083b510b6386457a485b8bc60e8489e45e3994a355c4988453187e05c45f2852b28a60ca480f89d919be107c61e8021015222d445888ad11e6243c46788d718b6216c5f385e31c5a0edc06d862d0b42054403c907512e9178e0ec85e30415216e5b48d551349178e6ab817108a60d341f382612b6e3db4802893b00f21e6c63f81510bc6216a62dcca517ca355c295893108a630fc0b88329203e276420f8cdf28a6) (ReplayFast.packedGroup 6 0x1c3c0438461013d089e0438c691572330c375822718d22ae40098ac5010e002456086910b36576cb3484130832112c22c8a991d222a5491483050ff249f4b6c8ddc844f089c55c8a9100122b0404c809708520ed4248859b0dd71c5c54e4227844e1bac7d58aac8dd72a440048ac1010e43b411686eb085232cc4a083b52bb51bae1028099012a09ac3888a9c844f2a44348826100ee01d40398051009a013c50086eb2e72089c11581e505aa1dec4e98ab88ef7002456080870d22026404d87530e161b9c3c887e1222a26da375c261140207e40048ac11522021c3488099012a025c21483b50f062ae43bd8491157a24fc49e8901123a0fd4133929f06aa2a641168a95064a1b9c45286eb1676398467347838eca30f23bdc3bd09031c542408a768a13208c240cc751fad00262848aad0d22021c3b6826100122af4240877b1a1618ecb32477bab8a1e0c3b686c11f8614bca728e5b2ccd120613080870a122ab4348876d0d82571454884811402178476887490e9a52843d387bd0a5e223c0078a990c42195444e94a9283d1426043877b157a330c3bd8abd14b214222cdc0870d22026404a893f128224044dc859a8a13021c2848ab90e161a7434882610132026c5488e6d11fe32cc4808cdf128226dc52595db0fce432454c84130ea21e44859884d0dca1d1c60794d48ef7142455c870b010e1a4404c809507862f444ea89b91966166e8648c9504dd142603f8abd0e1e0f0c0438099012a208c230c9d5196609bc1a4c22d21d90bc63a488071dc60bc418f408784c211840438349157a220452c8df71e9a4b3c548434987861182043cac107e2013c028807300ea01dc02683492e721184378809901361c8455c87530fce26d46528087076a2a42043c83708260e8434883c1075649845448a9524522a646b888bb120e021c6c94461809e0144039807500ee01341a497390de2026404b809b1b562af43908ab908c2296456087530026038c3f389b7136a26f44808ca511463f5c41b848f03f2104c22c8d71152911861308dab157a1c8455c804f00a201cc03a8077009a0d24b9c86f10d2239b448089b708c22b0425d8099013643243f387910ea21d24a4882c91cb112ee4408fb688c3026404d905e87e336ac55e43bf8d221bbc9dc839a86932a7438e8da915790c8640f84a909ca1574512925685cf29a451c8a64856b00041de8c70855302142da42858536103a0d0c6970a2a0d7cab1954082e32d740719476826f04dc3098611116904de41c8835085a1d7445a40e381c653aa092c6c10d861324109821d0f9201c2071c1a111022edc0b88bab1762038c1428c87105a2c6c0928be705522e62092c0e3050a20b41e88b33190e2c6c0d08881176e05c45d5813713c6247494f81f91fc206844408bb701c60a1441683db15ca321c58d83a107a22ccc19389e3123a3aac21490f9253e27944dc8929132204940b88bb104c228fc5428ac5173214243a98207096e2dfc523919111ee040c1a487ef157d0a160d08881176e04940b88bb116ba038c378872b0e4a2e645d1867d0ea62dfc523828516360ad44f1859b132244a45728ccb064a03ac0fc925c856b05c45d887531756038c41b80d308262d2479b833b1dfe021495041a196ba20ac0d08b7e82e32854071413782e2038c5ae8125176204dc34e850916fe291c15a8b1b07ae2e8c33e84db0ea20b9c5998ce5067222045db830918c633ec2e9822d15ca36140759359266e4dfa184c98d13ba1aac41b81f908265102173c1370cfa1a743a880e305ce0cbc5a48cc51cbe53cc3c7853d0b7603ac89842e7918e25844c684b30d56174c0fc8ae501d649ac40e85b6856b04dc5d18751034220ac142c67d09b6038c1308a3f150a22045db8be317ca10a44cc89e32b1233ec4c8912912a21aa4193832d096a2aca0d0c0e307b644c20b8cb7f0ea2038c8e8872513fa3b3c9078691188e363c572804916660e8458d8321176e040c1938be50976278c0fc892928220a1209bcb99175642e4070934d026d04960928b9902e203cc5d5417181c618740958dbb175504ae109821d179d0496ab585930c3a038c34e84e7210a50b4afc903b001e2dfc69e8751255630a2058c515035d02b63c3877b2be100061fa812501622ed40008cdf083e0ca46b38357015a2c047cb8a67004604ac4ec8ca5248a43ac41c4001824a0fd40588bb5069a09840b895ad000105c609280b107ea2ed466f8ca5083e0d3441c95ad205102c66529245083e20e429580ad057e008c09589d912620ca42299453187e07640b888b5134e06844ba85e50161068615f920a816302b46529245057e107c41c852b13b2008c45a890f112e23744988329201e02c40a88079034226b2000c32913b202b40118ca5083e20e4922852b18b625d415f88b5121e24c466f83570b42186415a85e50002403a15ac0ad194a491415f841f107214ac01189d91a9a0c22093c0f526fd032e00c898a815b337c194841f06b6008409589d9194a491441c852b02f602b434e905919be35641948931194a407c09283f508a62ed2056ccdf0652107c1ad8ca5107205ec0108e2d0196168405682b5024e036a15acca5083e20e4922852b024a276449883291196234446b88970b7e0ad480f8b9907e2118c2f281508197337c194841f06b6329441c817b248a)))) (q (q (q (ReplayFast.packedGroup 6 0x46ba00ec017001200722a4c0170a91269e00b800921ed268e00b8c92933f002400b90fc931700248a04973801244024b0c0171fc5255600480171ea9186600486188213005c0048108912b005c44a4007802e001a446c0171119252e00b80091eed224600b88909117005c4454921802e00245ee48bd802e002445e48b98012005c45c4899802e002444c48b3802e0024459407d802e002403e48978012225a45ac00911690176004805c9163002445848af801222ba456c0091159222600b888892232bdc57a84e115f524366da931691ab174c4d2489d8e4e1e1ca8e48938e0a345a42dc61d00cd1f860048017143e2c2c5788b7d277e2c8a3e0c009002e2c1c5ad8a1715da4efc58f47b78012005c5878b271d4e289c57a93b7172d1df65888af715622e823bdc85908b22ba2050c0a11f1a2bd2375d2ab0a62327218fc80b27860c7a2cdc39b1e060e5a0d9c1b30b6511d63d492b708ea21ba0d9c1b3099915aeadf8b448a131d3c2af955c89d331ec5c9447da6ea01c2080c009002e24c41978be91e0e117c7b3918b08ce154c084807d015e243c08042e7970e183c5b4403785ce173401b42e795e21c545bc426b84d62bc453b8b7884d71734411803795de1c545b440358012005c30785830ea6268a019c75109f61d2a018c877261618c48a492b90b66555c87f8440802f297400b8a7d0ba2299200bca5d14ca005c5388035006211f427485d314920b9c8e88a4d062600cc47e8d9d04d60ed41d581f914a2348452a403394ca174c524847d002e29c40098a85006a2fc4019864314d20e2c528921914aa0f4c4f08c2720221422019c96d18fe004c5428a65002e29c401980371e1e172453a80630afe1a44695889b14a91426536847d002e29c48e8804b149a13a43e98a810f0a4e6c3488a510716045c9999413205a043487d93b9198d0b9e23e8013150a13a400b8a710de21c2438b8d8f14da29345408689024a1d4417344e9802e29c46348a7888fb29942e58a6085cf005c538803313fa483c52a8e1714a1005e00b8a6482a7131c0724017802e2a140098a7d05ce054a181cee52741005e0a9801714fa0b9e3808a5c802f00dc23e8a690b1200cc32185c912e227bc173847d14ea054c00b86cb0f221e4c53c830314da1bdc52e4303910a1a2c07094d7100a15e4858874682a711f45348589002e1b2c01a8031006600dc0a98a7d060617244b98955133a33ec36c86db14da19ec3c88a7501c21b042598013150a1e4c53c8885100a15ac27c8a5c89034174aa3447d88fa054c53e447d807a2a1400b86cb00ce164c30e8c6714f211f400b8035246249f45288a5507460c9c70e447d9492174c52e40178d9600d401b86f1002e29b433e8cfb1332337452e85cb14c211f493f8a6888fb054c53e8037006a1bc400b8a6d19f6267c48880330b121724181c64304f7004c071401782a629f452e872714f21cac3788035006600dc00980170f261b6c4cf89110b9629841b08a690b12190c2e441538ba22972094c3312d09027eaa8847d06061df204dc2a3053605740a9850b00e10266045808d1676553204bcb8700fe2e2203bd31b14fd01d602789ed194a0fd43db807380a22f9c70c405189d220d2027cc2301ee50ba026cc5f01c5002654e812901322b040398075009e01dc0268051012e3e3c6d58abd00122a3454483db01362b146608dd11571026e6d58013157902666d58abd01322aa413d809e813337c46d58abd00fe2ae40398075009e01dc0268051012e3e3c04d8ac501321bf454e409b9b562af40048a8d10e645aa04ccaa500e601d40278077009a014404b8f8f0132026c7d4409780122a346d58abd1d9e12040048a8d1b562af404c809707420f5c1ed83d115222a2454a8459064e123c49f892923b22a92240cdab1bca2af2230c81912410fc631d85b90992131c878904486e321f48bc8e430f6a1f02137c7cb0b71099e0ab8070810f021c04ad26b042203d2043c0eb24d6086c9bf400987e2021c560888100123024554807300ea013c03b804d00a23e3c03f8ab900262b143c986ff0132026c6d84087954a021c55c807300ea013c03b804d00a200247c786ff153a01cc03a804f00ee01340288f8f09b6026404a809b00262b143c990c918c226dc554895300ce55ac25984f88253174c5524087810e0f041d58a8922062a52043c0871522002413081292bb659a4209841908962a641138a9508b23792113c33b1ae218f40f28259011e0be459d4129810e2a440398075009e01dc026805100123e3c04c8095127e240409486f10df22ab41138d0d03f22a5411b8266844f01cc03a804f00ee01340288de68253240446a8a9100e601d40278077009a01440048f8f0132025404b8fd704de07e41168237152a0ce41e68c6b06e203e40648129151203ac04fca9d1542172c552408780e601d40278077009a01440048f8f04c20d341da84292bb624fc48080872e721be47364087956a10a41da95db127e24040398075009e01dc026805100123e3c68381f91fae1c1454e400980ee01d40398051009a013cb9d80870d22089c55e83c300122ab404f8ab90eca3eb40fc85090e322a7204fc09901361c542408a7703f2275436189b91cf500261138abd00122b0404c809b013e1c3c4ea89b908c2417c55c44618132089c55e83c3012a) (ReplayFast.packedGroup 6 0xb6c579808117161c74760927d161a2c94a2e91268f8f020416d8af3062616f45c5893f136e278c4f787e51b1a41842928b850f8e2e0c38e8ec124fa2c34a2e91e08f8f16f416d80811716288c36582c51bda215c670806314a22d8473d802c8b7b0b6c5798081171600fc5118ad7078222145c383130b7a2e0c37f87930f8e400c42b88550f9232cc4808941136e443c4ff87e520c21d6445785488f932b5c16d8af3007e16f45a78043110a2e1c5c1879301021f1c42b844b1bda018c1e082c50dfe2e2c9348d9d03f208b431e9573161a20948b893a717091f1e01f808105b62bcc56b83c1110a2e1c2de8b830f261bfc1898b8b144627bc4f889f5120236cc4dc88a3211227fc3f29061221e1d6445688b511e61f1c60091e108b622e42b78b4e8f8f00fc4428b870d3a08349348b4e858b2e0c3c98af30dfe2c94a2e8237058a266c42b45bd95ae16f42a3c54716c116f638e8689007e221416d80811716214480887c70d8642840fc83dd0b7a13145c247c7a0221c7434482db15e62b5c1e087510f8e2c941ee90cb0d8a13245c28ebb0ee2545407687c908c254247c39471045a1e446a447c7a0221c7416d8af3007e22145c3808117160f345868be513ce228c82a80630e0b37ac344889a875b2804974402d8d1600b426242dbaa7a5d1c024808117160b6c586920f26d90b6e56b870516490206440803f9042004c0718ed106ee116401f895717060eb404b80810f26360442b947105b62c321d6c3ad19d22e1a382ca2300222dc21d6c01301c62e2c4ab8b831da200fc56b83ad08b21e4c42b89ef125236cc54b8af31b025ccc586403f807e255c5c1403f969e3a24579801301c63b4422c837714461c1411b808117162a745868d23022e1c9c01f8b8681031b2c57983ab06ee208404b807f1d961f1c031808901013b8e06085029da32c945a78b710ba64062765c32f08be0b12764c4b1035d3b1e45e88f904793ab634493fd0d853aae55688ac9a07340c9184ce5879a088490f836c8b37221467243438686166a1c8c39119713a8619d82a31bd13a7620c8a449d37465c58545699b5a218c43285689cf70f640894e77825a16ea736c0eb1cb6210c72c4e6b81ea16e2732c793232d398e19c8cb09cb30f549f84e4f88da3d846794e1d8d22387271dc22d1c95044e0758e3b0225390e0758da7079638ee9be80f4983b307479c80f49c6b52c42fa4e1d8f761d3a621c08f0116310a41fc83f2bae2fb270dc7512bf9384e1f5828d0e990d8e6f583629be316ec2db8e5b2b0203d204ac81d0129298e6f8870b14c537c657d86f9173937ae07a825308c10dd607583d5043e0dd26f3cdbb01e937965a6871716f137465a6870516e919de5738b070e2e2c52168c2d10ced36ee12389c49b6f01ac8d582cd18a936c67568a8c990b1ca41e48c849b5b11cc8044dab9506122a364c6c720f61b226d4c0ed0f96557c03848d39032234c07a4d71a41a1b1a6b7c70315d9064e0748192878b20741e283c315b2025457a4d678d321d326b1cb07248a2cd26a9c1631ac535363c88fcd1a7b05145d34d198d1a1a3c06e4cc38682330c0074d07a43e59b2673c17d0c313316b088ccc998711ac2694c958a7620d2649c593098e140c9ff4c878f2e3f5263dc2a3293131dea7d81630c11271e2c989c68767204c4e68bf1076606944d18ead117931d644888bc98b72c2c2c48b0c988f3a845b24c3f9c262dd261ed1f515a913d66318bf109e930a61d182bb125229824fcc9f916f1303e2e58b60981322e44564bfb80365ca4b4b8459007f1e4c5fd8af1046e0eac70e803f10ad2fee5fd8c038f2608dc1d58e6526e24ca44f789291b662a5a5fdcaed0b962bba5f0ce190f6d1df63be8b8e97bf19f411b8ef109b64c744cc8cdd18ee174c56b845918222a525c6c07f17ba2e347d08643144624545864bdd943e2df448a8b0a971b11645c68859287e27bc5868b1112e216242e484db160d2e36081882106fa116403f885913de36cc5c68915161a2c446448acb1e7a330480b4b8d97422e5c5c58b190cfa162493a4ac58cfa3cf24cdc9ef1026266a560d61715ee2e0c8f48f04957b2de44f4cd191349265656485d315d904de9c4864315be2e1a094cba11f42304c4ca89e917d5005e00b81288013002409b4ab980122f7a55bc00918b52ad600490589567005c00490e49257005c004892a9563005c00491ca8523002400b8290822b005c0048114896f002400b84b6955b002400b90489553002400b8c02954b005c0048bfa9543002400b8dea953b005c0048dac9533002400b8be0952b00247f2409d801202723f6c0090fd92a4600480171ff1135e00b800909ad069600b8009034921e6004801710f12a360048017156d06ae004801703552a2600b800922a9245600b800912292a1600b800920e5071e00b8009038d0046004801700212a0e00b800920712a0600495c894fb00245414a798012005c6db4a75801245fa538c0091cd529b6004941494d3005c00496ec94cf005c7a84a6580123e4252fc0170012297a46fc009002e237a530c0170012518252ec017001256c252ac017001259da528c01700124542526c009002e354a524c01700123d2a15dc009002e0aea523c01722e5077600481dc93b3002400b8d6e93a7005c0048f34937b005c7c949ad802e)) (q (ReplayFast.packedGroup 6 0x1facaae427d9662045c58c832715fe0e941178721175e0da45cb947b00262edc08c85570626313c213827d11fe249c49e89ed2aaa123c86c8b7d233629e213ec721175e1bc41b48b9700262edc51d8cdd19be25246e68359102203242da85b70c1a12cc7d38751013a04bc52380811f4202a42f4422f96fa20b41ec8827074208bc4428bae845f2cc458c832706d22e5ca3d80130aae2edc57f8a3b0fa60c4c7b28ba904fa313c213885b01023e849b0858923c63cf4a1f89ef13da27c4117867f020a24a469689b911161e4404e8e7490b71a44ab5861d0b26338ca168217093e31321b4c013176e2df41b4871d0d1254c40e68baf20220e849cf8ec124fa5d1c58c85f11f022cc42ab8aff064e08b4263831323c624946218b8b082a442c4838b4686d32ea4a9880e10d16004c0e6899b10b6230c2c9836106be357c6138369103e04940d794e093372d6c5d081cd175e1bf4009899b0aae2cc45be8bb7273e300cba38afe9337004c4cd9531039a54f4a708e7b273d266e5be8b5b138e172c2e9953d16da2b8c73d899a938f019cab5885b0b26131c51a903f1aa5266e0168ba8912b02e46f4485da99601923e4c5170e951eb617c91768ecf11b4794470f978a09aa35ac08b08e2134a19ec33d24dd16f6b1486890e3a3dea2d6c18321f5151e44a8ede8977207440c931709b61e4467d8749045a2f6a058c5930c4e5a3c0ad91350162271a1decdf1019220642d686c7109a07e42098a9310450c7e064922a860f18e472d8627053232720afc3bd02bd0bd640c85b485b70f3c162d577073509b607a85b483a722d448b415f8e1e08140af41b588520d7488480c90d5a12cc3b340b38f262a5a04cce2516c1025e00980818132018c07180b315e600fc5c088211446020404b8b8b23e206d4586820506520ed454c41b581022e1c442898f0b360b12040c08104da2b5c0da809900c6038c0598af3007e2e048f883c1170a12ec0e9426d8fa606d404c80e3016600fc5c08b8509762e2c270885d04f62e0a0e9cb8b08320d9a0dac4130132018c0598af3007e2e0441081b5164a074c04b9169127e2e1448e8a5914962c320e9c0b315e606d459283ab0132038c8f88413007e2e045c5844306ce2e1c442898f058906d62098099016600fc136844303a606d431e82d3014509b604c80e323e2018c0598af3007e2e044108097110227841898ad70782122449f891d14962c347d98b8483a70264aa8841300c602cc01f844328560ce41e681b51be648341698a5301460064635851704da166c01f8b81171602cc5798b870f1e4d0c3a9874b028a4eba0dac3cd01c62e2c04c91f101662bcc01f8b81297a166c5c3836707822b5c07580808133038c0598af3007e2e042de8b8b170a026458681b505b64e6c5c388850d6a35843a881d308d611a43d5800f0af25c3418f41d38b7a2e2c01f8b8101c6026458680b315e64e6c5c386b51ac21d4444282db068206d476c8b8503a6151c17a8071053644847158c9d21f61eb451842f58b7a2e2c0718b8501662bcc01f8b8101322c349cd8b87110a1ad46b08751036a0b6c0e985470eba1d7c5a78205144605ac0c184450b2e0964ab983d315ae269c4f18d570bb218620e9c341059e282422481830b2d06d607185bd1716026458682db03a61ad444280b315e600fc5c08099161a08145c285bd1716288c1da8429169e35843a881b5089611ac23487ab001e15e44058307091224fc7a689a715ad06d61a088851d221024205829b05420bd42a38259073e06d43d58cbf001d151e39087a7100d074e04c8b0d0b7a2e2c0598af3007e2e049cd8b86813302641ec8ad703a6151a1b3c753062646620e9c099079a0f6401f80b3170a2e042de8b8b15e60b145c381d326861d4c18983671d421f1a162cb7101c62c940598af3007e2e0463486b517062f7c5a741d3813202cc5c283d9079a0e84071833b170e0b143488ea105fe55342048825011e197c0e94099807e02cc5c2833b170216f45c580e315e60204415882d110a1bc45c3875309c20c4c5c186911d421f1c1b78479013245f23e3c413086a3fdc740408196c202045a7418186760dbc1b68df308f20264b6c8181002a059c06e46b581662bcc01f8b810df231a45c145bd81fa2e1216dc03f170202cc5798a23164a5174550427ba05a045a11ac799124108a671391111f4d08567e78228816700fc5c080b315ae45ac8e896b917061cb45c38013110229ec07140ff9e7e3f3c10a40b3823200fc5c0801301c602cc4428881170e2e2c3a984e11706483c4fe8b0d164a517421486b51c2e315c07f9003156102ce00980e3007e2e04511882b104e2d3c1e883d70de21c945928b0d17060c9c5b891d909b629c201fc03f04f502062e58b70807f00fc0408885170d02062de82db15e602043e48b830dfe02cc1da8b0d169e39ec6078b70810302043e985bd1716288c3c881450f261a2c5c1871d1d821b9c93e8b0d045a2c94a2e8a9c816716f416d87c71b661f245c182c507a62d3c5b884db0db608b4059844b2ae647c2059c08117160b6c57983130f922e0c3e38db30b7a0b145a78b71112638a426d86db046a08b440988112a1e422408c8a2310ae27c44fa89b911461f946c691e10912123c0ba85250ade2c342098a83115a31ac3fc888b01f2032405947c98b7a) (ReplayFast.packedGroup 6 0x1a0433f87ed125222f444885a904ff029c1c1425d812e183c02883d9105a004c03a80e30c86310412e89ed1e0a172c22c8b1e84bb0cec307859f194a25248e78ff5082605040c0836d2cda377413f897a844f01d44fc421598961414206413d827a07bc0288ec11e1507be028859f00ea5ab400980e300ce3c2c5fd95ee827b01442cf80752d5a012c00980e3079a3c2c760801b24fa01a40339729012e3a0c307813d0c864b7c03195b50a3607bc4f68f052c82284422580e107dd07be30780510672004c0718969194a212c98791cf250a172c3a8875b082601745768f6b16aa484c4b283130f26003c63085430ae504f600980e300a23c2c76080750036167c03380970c1e3a0cb56972916ea2d3457887930626468c031813d12d232948e784130ff2089c064844b0b52215c2788e06827b004c071859f00ce025c3078b750f26468c0318af100a226d44f689ff10ae1d445bb844b113618f46cd8c2e81e301bc407407580a222144c78f0a80d3073c086813c80a3167c0f780511d8a54ec03a80970c1e160c0788069110a002c028821513c625ac48e958f040a09744d98ad084bb212c3888290842b2c1404b407580ea03c60f7801301c6167c41880f1042a03dc0f0421583de03c469b821516ae2d443a99142842b025c30780f100a207bc2cf8ec50bb22b2c5648bd9134903c6028804900d207bc00980e3106208544df405180d207bc418801301c63d34442805113fa317c2e5858680a301a47a68885003649f40f7801301c620c4399805103c101d62cf847a80d301a44428c5300d22214a9d81ef1062167c00980e318d25c8403382630efa2f8404b867d0b06183c21488390f82278c25e835080d354ec03481ef1062167c00980e3117e01d407880f7012e01cc12e89dd07b631fc7678137222503c60f780692a7601d4418859f0026038c031885b01e20f6c4f68ecf1e12019c09b40759062004c2cf88bf01c61f342e2806701ee1a4403192d71fb603c449389ed0c6e0e045f48075113d18de5938acd0ea60354a2145c58026038c2e2809680eb1e44116814280d32c4c0f788310b3e004c0718069117e001403a406980d207bc29d88310b3e004c071888518d25c84033943516aa098c5f080971ac218dc5fc406983de004c071859f100223fc307809701ee01a4031889f0e8123fe00980e3000a14ec6624801910a314a128c759174907be400825103de025c30788310026038c41685c507b623fc3f0480184a207bc04b860f0026038c418872b100223fe2e587c09003025c307883100261f840714251aa76004c47f871d0e561c9c37881ef012e167c071880100c60d0448389a504a20f4c58289dd18fe24945a695471ed5249658289e51372278c6d9860f0b962bc45ba8a5706261e4c22587e5072e13bc68e490782323c2a47fd27d1e15094656a96e715a107be2cf801301c6019c07b81ef0e3a1a2403188ff04a217c41298f8117fa127c7ae8791162603c4b7942518b3e019c47f86890e3a094247fc59f00ce1c74633859f01ee018c0f7801301c6051447f89ed2a7a50ba47fc59f01e22c4a3f6c96712d631fc3f68ccf2006351c49045c58b8a23fc56a8acd08b2458a47fc60f01aa3c04496485b80c6227c07140518682004c071859f01ee025c3078583106201444ee8c7f128a1dec3218f051472170c2f385e908961e4434884fb02821d1c205973f2e1d1dee5858b7327362bc212ec60f0b0601444f1896b1096277463f88310fc21edc32180350ef5096e12d825d2ade0c04794484b804a00842d447559d220a8c336cd1f081d18de1938ae883df019c34481ee8c4302a40b7814e8b8705146ea8c9482a3054446c892087df30bc31e41ef81ee07bc3aa42159e7e0852040c1290c4202042e1888107de2c1c7d98b5487df188431b83ef159518de4408fb30c424da2040c63702520204336806290034ad4071466d8026038c03f92b51b1d020631b81290c42170c031801301c601fc3368145018602044009435065237b44f78c371191200600980e3251a363a336c0630cda200400980e3110201fca5c889e900318848288c3c8cdb18848bd4637825203f45aa863701fa04cc5b346378252188407e92cc8c4318dc440898f00fe18840618ced1af6524472b8bed03a22874339463780fe006c00980e30c6e22044dd882b074227846c786f122d6263c040866d01fa4f1c0a2875116ee465c57c466d80260204071888100c63f6c9468ae716160c4c5898fb71e0a104c912463791022784009807f22d6263c071863712ae20022cacd4725522482276c24518f50e96033884b00d109f613e81c882532d6c094911e87171e6c1198db886d3291c356427d916623a2117c57300ba2592094d39f06d22e5c11791d1174219f400996b90e5a304c3788b5b176e2df409493172ad637044cc422f84fa08bc7a6927d06d22214399427d845e3d341e9927d06d21c84025827d07160ce413d80eb1a42504c9998ddb1a06294c6f990fb0cda165420885bb19061ba4ab08ba884fb0da40098bb703c22ea41a091c10d225cfcb878de9120e0a8c6c9422f845e045c57f8b31174208dc0098bb706d22e5c58c921909da2d6a117c22f00262edc5988aff06d22e5c08b8721163251ec5d7827d103220742c980f50b2a2ea418994df189e0a8c209938b1d22))) (q (q (ReplayFast.packedGroup 6 0x2f3428140058016004c071834d1062001406e8b8f145600fc3be8b29142a24545ce80c90ea6230c8378aa2807f0374002803f0026038c0058351012e0294031946d07ea27b480d41b3923a0aea052c00b000a00fc1a8809701ba28ac5c784290026038c41883e706823bfc0d98a1507a22e743a98be715be161c4f189dd131216244b8895118fe2514225845b142221541cc80a50f3203e44e985950b92126444641b38016001401f835101ba2e3c00980e3069a20c457b865904c635845ce87510366206426240dd807e0014005801301c60d34418831704122214413882b074203741a8831100c60d0477f81b3103203d426282a31d7a1fa43fd85090c6605fc33841b386823bfc1a888851e9a226c0d9862f0c664cc491d8ebd053616dc8198411081e11ac16787ab1c550c4604b845307ea0ca44f68f0f1e0a3d3c5788a1f040a2a6206ec00b007e08241a688010622025c442882b07420c5c00282630026038c41880dd064e11641be860d0f6e2b143f040dd88522c9c5748a0f163e2c8cac1867d13ee358460882050c8638543ae80dd1aae184c45688b903de11744f78a991322254419691a511150df600980e3069a043c0108b8c86232214413956d2d223af2104c3170026038c002800b10620df41c492cf04121874188437d8026001407183171062161c62f873324fa174c41e43178016285400980e3007e0014214883118be161c18b838907a220b43788351012e04dc1be83832a8e23521c1c341012e162426d834d106227bc4f689711b6632942e488370ba603e43a889a51b0a13143c9904a86fb018c2be83f513d90d4630e956b1186164c51a9420862f004c071834d06221874866810f00361384513431181c6116441885871042025c09b8589287e0df4614403f800a20c429d8be513ba31fc01f8a15044f139c00980e3026e590201fcb9b000a14ec5f289e313222e446e38af8800b10a400980e30016073400282612e8e54f4766803f0e56062c3458124807f426cb088add18ae4002002c00b039a10a400980e3069a20c41138311113e018c12e803f005a001418b8a2f15f20ed418986ff027a38bc3ac89a113da27c44fa8ca5129226e445194b50fca3a5c8f0861308ba116c44b88b12e76237447486470a8a07244f7891d1b6642244de85ed26a2053a18bc00b044e004c07181cd113e018c418834d04ba00b45d24311844e002c0e6801301c60d344188b9d15ee0b0c031825d005a2e6a161c5552399089e00581cd0026038c44f806304ba089c5948ac116e9097630e956b0b26324c91a929b02c5089e00980e300160734214834d106200fc113860d1b0e190c3f0422781c6227c03192cf069a20c491a81af04122cb457487930dfe45c459587510d1637a41518c9d0e923b649c5420988520c9c22c810f004628cca1b8a06821f116448a8d551851002e00980e3009e286c0338b6500160824113810f1642530409dc4591539043e027822715de004c071834d05861bc439382e72a3e012c3c9917104ba0d045b3875107a634543458f6f0276128c256810e858749f412e4275839a2da212ec04f22f5089e027801301c6089ca9e8b20844f013c50d84591d0630a2104c013009e20c40cf8a15009e004c5b1806716c2002c308861301c62d942148a1b069a2bbc18b8d35076a30444fb8b4b112e22b446881ef13de24744d3929883df351c87788b881bb0ed433e89e313ba264448e8db318fe46941aa8d051a8e21e2005c01301c6013c5b2806716c210a450d834d1062355c4f189dd132236cc63f8d4721de037434e819f110a2d2c37b81ef00162bbc18b83b51832469443c41ef8026038c6ab89e71146278c494804f14362c8490e8a611c3e3c0422c83a319820b0c73340dd809e2d8c00980e31aae277463f8b6500ce2d840e68b692a8e2d7a03ac459164101466848f68809f167c0288075009e206c78583d9003620b40f782090d321a5c34880dd00ce1ccc9fa825d04ea0b6a0f7cf0b00a20f64416804f0d125ab435881ee8413004c0718075000a014478583d9009e206c2cf853b0412089c03384e705231a5434980dd2295089e785805107b220b437880750036013c33d801301c6025c307930f1cfe38444ee84f118fe28e45a642098a76004c0718075000a167c978806301ee38647a785c2827b0c44714404f827a01d4028859f009e0f341138b7916e62d3410487530e1212f404b8e83261e183c4f1899112d63f2cb3f85a8844f01d44fc804f027a089c1048096844f004c07180751062190c2e58a1716a2317c01a89fd15d90826027813d00ea014400980e30b3e019c07b83a500c6082469b853b000a4b52104c04b079a004c067806905b1033e19c809f07d2094c31e404f827a01442cf8013044e3c2c08c83d9105a1bc412e806701ee3b3c0318fdb05225c4c2cf801301ee018c7ed829100ce01d4028834d01c620840678af52b860eac9458e9d1e5624ec146875118fe353402740cf8ea60cbc2c0841901a64b8497893df13c627744f3864b0c9a1e6c5418991125e0cd445188b907d64a2c24680cf11da0abc1048fca85232dcc5918af108320eac1b3425d80a20f6441686f1002601d4418859f01c6025c741860f04ba4e245b98b23169a287c76784590ea612f4578930f199a4bd470883ab13c61e6c3cc86491026) (ReplayFast.packedGroup 6 0xb740cb80a919a511ee5a785d116e110863f287df057e1494457440f92260c521fac68511210fbe1a3968887d31d343a495530ac2496a1edc69101ea22542da43d1913e2b9a154c0f5055102c621c8627016206bc64d43c78cfa33ec7768ec685671844159435f9b7a16d2058c627016221041af403fab4200fc1ed8b02807f0f1c08b83c71cf62c9c07583d1007e2094378872d1d9e14cc5968b2901ea19f491885b70c1a39b42598e1116610f6e1e8803f104a0f6c767831087b70f4401f882507b6404418843db95d20f4459383db16624e6c4428b2c807f0f1c01f882c87b722041e8c98f160645ac574882701020c44390885f0e3a4e6c59343c796420e960278080807f0f6c57483d91606209c1c18b31007e00f45998885165a4e6c59382c304ba018a01fc3db15d20f6458183831662319c596939b164e10a459283110d125a1c59982c300c600fc91a85f11646310c12b887b1d5a27b43a887fe807f5a1c410860d266220e42fa89dd0b6216ac63f803f1a7a446a1c4d2350b6a16cc06f80e909921a3c430438390620202104cd571a0210a460c8e4106ba205419585e90bce133c0b7854d04110df619c8c1486b313246a84033902e23844648937128e278c1f585e710760a3401942b392fa278c15942ed98da26f2120c23b08aa0e020e2c9d7114627345f8845721b2122a0cdc7d9022a0666244819b0921026693c86d71162075c7dc407987861c0c11b882317e649ea00fc3c30e2a29dc18989d5139a275c4dc8cb318fe228c00f8359046202642449301091e01e420988330852106445785911b1a389c47289630f22152c2b982ed02420714a11824103322c2459b83390796409c6e2846d072e0be461641998c1e389204cc3c3062629dc4eb88a313aa26e438a823101323634419849103360d64659801f20c222bc4728199039108c621695f281330bbc38a83c314ee27544dc8359062632cc00f89d71146273c652809900f6066c22b8491106610ac2148e2724ee22b445888f511e213dc1e18a7713aa32cc4e78cdd06261c546ce82711ef208c42e8820d17fe2d7a1acc7592789007e00f802304e102661778099078629dc4eb88a313aa26e44e78ca50e2a183c1be819982323a3203cc3c314ee275c45189cd17e231fc4ea89b9139e3294189871509124c040ba848f1066363471385230a960d6450d9277115a22bc4d588e505da01e40908199070e08dc3d24359878629dc4ea89b90e2a275c4518313091220cc6c68e270a96273c652860f1446175c93b42ed878629dc4ea8cb3139e3294189871503920e0c176835886fb286c5b086110c260df41c18e2710661d6c83c88af2a490e0e3eb854b106e22e421588ac86fb0c4c8308d8d115e20cc4728369839212421acc3c71f690c5e30986112a8e1e4c4f789ed13e236cc6528931129226e4a879089084222b4524890912b2222c2f68337201e13fc41985450fb90906569860f15ad08a668c93f481070da4130834d26ca020c66f8ed6810709849b280830ea208a45c78205076a18348798241139e2e8466e831716ca220c4278413221258e218bc84d082644241ae831f0d5909061da90f3139e337c66e82050c1a28ac214875f06aa44241ae832b065a1ab4064817b151212cc2dd8b64810708a43068b8f040a0ed4130834d010644344f1831719be273c41b94e904810c5e10283b5221246046b08241973e01fc5d04083971e104c2148ba100fe2e7c8c08083286908a65c78205076a09845158b9d14c60c4c18b82290a460c445cf8823139e27544eb8cdd19be32cc4518bef2aaa09c4120817d00ba253c1ac91811f4e204c33f84f30d4a13021acc261076a08142918823139e337c4eb88a319ba2fbc4ea8cb32aaa09046938751211a2e82114cb9d06262e3c1308a63040a0ed4306837d0452247c66f89b91966273c3f28e2717a23f443a887530a561d5c5cf8ba1108e2134924887308262e8caec879908ba05dc7c7422986fa0c5c5ce8313171e09845318205076a18341c187e7045226dc25989910d56204c3528359270e2d921c1c205076a098430687510ea614ac3ab8ba1070626dc4809555109a104c120cda304810e0e1898205076a098430687e51c4e1d44295875707062e7c41189d5196655547e88d83048328acaec835d03be05cc12088f911610e0e3a88847109a4924439841305de2e8caec835d0f321174640437d973a2e3c1da893f19ae2f441b4c311173d0c5e188832706ee0ed41a6860d173a09845158b9f0e2a50c44e789d519ba337c4dc8bf7062e2e3c1028d2702be4a745d0841306d23594713436982f6148c02e88ad1306186c7ce85a706d10c5e1a68b9d173e1c541bb82612862275c45189d51372273c66f860d0d3a2e6c1be93eb253a116422a845703f20e0c291831687072e8c01e868b06261f947138791151a1d442a18d6b0e8d0c5e5c78b9f064e0d345ce871506ee0984a1889cf19be2fdc4eb88a3139a31fc4a483b514560df49f595d922d24a742fe845508ae05cc0fd88b1112e22bc7c788dd0a8a18842a48a2b062e00f45c189bd0bd90df6209842920562e8218bc37722262e8a188c00501010b3e65680e91be1039e0738d1918a908266ab89dd128a216422e92a90852165445e88d9137a17a406ec62120ca0cb40a740a585463a4476c8c9c807f)) (q (ReplayFast.packedGroup 6 0x2c440c80f51d4254e4209921f086a331c3c893bb05d206c423880e310ae27b465283090dd64aac29686708613459409440b186763bfc01690411bfe36446de80c7037602c4174830905360fdc502430988f21d2c9a2921e85d331242ce40b18e8a11e490f85310a5e16e2032c02d007a338c23f806505f611e490f850d265501962c99041016204a401e802d0c3a182428a8503042e098c348800510024bca016c065005a0ba430e8a3485d300b4032834101860ba41e683d30612265c1b5912126b655d21b5c02d01860d040328593103e0ba41e983cd0612265c8f7839f03e2058c25285b686130ba41e6802d07a601946718469001e0c2481988c2861318748a642e980ca00b41a08593103e55ac6f0882c85b301ac0c18f1a8323064422440a5ae1e0292016c01300590aae0f685331d31098e07a82c681ff474407f402d805a0202104c69907dd062e5089640805b20c4071809700ca0d044108209005a27f4634818b07222bd45c98263079a0aac7618b73232e1e4469e91c11d4237a4b9f8c0b0cd9098e5c989fd0722098a0c5c0650e3a1c12016c0651062001416c953d031600b4589418b80ca54f40e69729012e038c1a083cd1cf63434358818b028a0ba49988bcf04320db41b5875116ee3d1c8cb8ba485d30d040378ce4831701941a0818b1d4237a41f4866685b3019400282091062038c04b8341161e2e3c2cd8d0d17261bc416c8af505d239949c442e980ca1d4429d96c9103203d475087b72ac20ba43e742d9961e166c071804d010e2b642e9858684131a740328831012e038c1a0882105b20c241c18c6910be28cc5bc8afb183a37dc3218b15040a10a41c88be5131227742258c7f128a28e410487911a7a18347948eff07b50e460328751238214ea1c1c8310d3a0c441c192f3110a3d343a0438390620b6418480e30d3a166c00d8b9d026e2e9453183cd0d3a038c03283412d92206407a8ea106860e4411683e903ca112c996973f1fee0db2184c69d00ca27f450a831125e6397c5d2933107050b66071869d00ca20c41a087d309c21d4c16c89fd16a60c44837870925e6397c9988383286a3dfc63f830887070d0477f82a9042213b216cc0e30fa61a7441882d906224bcc3998d0c85b31d4c34e80650682098c6868c1d0de232c469080eb082610cc0fc887f266248aa131c7d31062025c032834110421dec05a8d3d23823054b9f80f52e1e1d5205aca3913da27c465289b917ca511a032c3830252013c131806505b22c22032c26300ca03dc42386e10fda0d041e695430f824c5477180b485b30014094426380ca0e0c07b88470dc21fb41a08c150d2231a4094804f16d20b641e6826285b304a40278b69105a1c7416c826280cb004c0718383025203dc42386e1009e2d7c2fc8e830fda2bbc1a083d300ca30543488b4b212e2da4189871704c649f438e8b6303021d4c20987c7106e0fdc4f189e5197225c44dc80f90b9213bc6644263809e2bbc584939b16c61c7445b406587a6004c0718383025203dc42386e1009e2d7c2fc8e830fda2bbc04b834100ca03e408695770d2e207c25684a310b61eac77994d70e8e2d8c13182250ea21da46b0921b1611216e094804f16ca038c5778b690626551c3c986ff13de31845a5897109de1722427c0051611211e1c18129009e2d9a41ec08d0116330a40bc0f7297d0ba623482e88dc3366c82140c189521b84060839e901f3adc03847fba9521b023f6c383142a1fb23fcd0ef0b291fb6a9e8129009e004c4fe819e8fd30084011835c8cdb19b420447e1864e3cf23eec06316891f5e0718bb48b1b16349d24561a4261d343a4954d0ac22cea3e8c3b923191f16102918102be0d540bc809c8f830ce41cd8ac300c90fc62dc83f109921afcb3347b78d32365a284c98b065a142213fc0ab04fd121622989ad090a236445782af20391e661e5833921e222ec64c4101999e0cbc0808003021109be40c863b099209ba3bec68f0d123464abb83cb10b91c5638a82708eaf0cec1e5846d117633cc87d83988e5b1a548b0472b8d1a1f42393c32d11211ad60b983568d4b119493643078eda0c1c10c9667099228b2332ce91088a06e432cc183002918f60dc86b4858b0b1434993db09c61bba31bc56f0f2a1f721b5d21f09921b1c10c836b1cd51766344889b0e3e37aa2e2c6db0d0a3b1a2e1c3cb022516b626b86d88b570d043b98691182a03d46f592ab05461ce47ec8c832c85169e03680e90b76047c266447b867a049a0dac2050369025e04b847b17111646150868b1cf9163608f80de8ae70c6c3a88555900e1994404454586822cec299c5ad0821148e2148a9d064e53e2284c58d12e91416037806d266219c429693a1255603d2133c3272315026e150829b0136003c283931904cd13de29c94ec89e31d7445744cf82ee1862262c0f5195e0aa2260c21106d609b225ed0c5117229d2246c67d1a0a2aa21a9c6ab06a620da22bc45712410c0655d8331070108fe55d823e83af543c44486d70daa075c4c5888d23b64092174c34105fa0c042cb84090b5a0e7a16ec5ad081102f643b8f45087602f443687c51859054620a8329127e24f448e893106ae0faca6182e9034602a40b7815084cb105419483b913de27b44fa891d19ae24c44518d5906ae208c1f594c309160adc244826502e6) (ReplayFast.packedGroup 6 0x3bdc12f8c4c816702340458e5329fa135411685c92306040cb9140b18e4a02c40478214816306bc009802d08fe102a052c073001609742874077826601ce1d2806596ce002e0058073005a00fc03280f7012e40441d0801301c61164040871d01621b2c34e804f14362d7c40b8f0513de27d448e88a30a462c249af83d7014901ce005802d007e004c0718081009e019407b8b6500e62bbc2fc8459075634ac4f789291b6602cc13a4073801603843458081009e01946e4884e8017020402780fd0026019403b8073033e002c4428e49161101ce016803f0026038c040804f00ca01dc22c8a1b01ee1a44392920f16122a7411681430f2243b442b8b6913da329403940778102013c0328b630026038c07b802d007e2bbc0938b65017e2da403b845927360eac1b38b0908264d7c0c08825102e02c4052c25708c101de016806501ee0204027812716ca02fc03b879116c62bbc5b4870b0ea6004c0718097232e2d7a03bc02d00ca03dc040804f024e2d9405f869116c603f40ab82a305360a84052807709ee05743a394f3031e12a427285630cdd063e016806501ee02fc040804f15de2da43488dff27362c220aec5070a1613920abc081009e01945b18aef005a03dc0938b65017e2da434880fd0e921d3cb9f8c0b27360204027806501ee2c2419d935f08f219b425680c4817f1a443d388850e42525437280bf0dcd049e040804f00ca2bbc5b18a1b005a00fc00980e301ee025ca6086f908b230441d58a9516bd02fe3d6931b0e9d02c634882a123ee53bc40640a5a3761b92032c065016203d422285931d22060c00a81ad072219940998671014a487c29c852d255502962228e9103060292058c0b100ca00b482080bf024e140c10b80b702ba1a44624815702664cc4398826282af410405f81270362085a093c0bf00ca3bfc34b8407024e1d342508157108a40c20abc0bf1dfe101c34b81270e9a128419d81a10b6d049e05f8eff080e02c43c88065005a1d44093884517da055c094860d0026230c0718dd70c0233320abc065017e3bfc2038127108a0cec5f680b10f2200b401f80c9153e16c4009956b04d9049e2d987511dfe0cec263812717da3af42da80c9153e0cec094904101621e44016803f0026038c5ee818f19c63094a16800f0c7e1ef41744127817e101c0328126817f02c403281cb017e1cf420682d7240e16cc2618c34817f019405881cb1dfe02fc18485b70986055c038430980ca02c40e580bf1dfe0cec0d0c0c9153e3bfc19d80b10f2200b401f801302660684136c0e317ba063e04b801301c6190c655813300260cec016803f031e5c9c1d18a1523a209b20c7c0970026038c099808106760c94016803f251e063c1dd8a1504db5d1c979418f8026038c0408c6923a2217c2de8edd016902fe03280b103963bfc19d86970f2200b401f950b019206340c780e9030e103442680bf054204a400980e304be003c0e0863f10aa1f344f7891d251e1d0212fc5670ab619c20e5c1af0e86085a0abc81b035e1284ab1412780d6211416540b18162055c0d7881b00ca3ca414d80f5024e05fe3a38bd70a16516a093c157035e049c24f80651e5203d412f85b2824f02c41508127001e1cfc0ab840707f606bc19d881b053600b47ac84b1098601c40999035266220040e58192824f05fc05880651e520a6c093417f826602c439f875102ae06bc19d881b00ca3ca40bf80f5005a00fc094826d1dc23c44764887109c6038c070813705d32a8c979426d90363c5c074880082af019479480f51dfe37a468a81570816097c15485b3247604cc76c425f81620a6c99841578162019479480f51dfe0a6c0ab80b700e2556c0328f291bd23bfc0d8c0b705e905fe150829b19c64a8c9ad800f0abe453463b84070da102c60328f29016205fc40d8c31035d05fe77f8163082102c60328f29016205fc77f80b7082105fe0bf80651e5203d440d81af0e9e12842d9417f81620324032802d007e183442281b100e205fc16b8bed081204a440d833b00261d3c0718f010c560e0a0bfcf291a221d2490f938d10361a5c05b92bc816305fc05881b18a7e14c43a540b180ca05fc42280b082ff0194794826c8163019479480f500e202c410b92af1de63b842db40b180ca01c43988f29005a206c34b86910d163ae4009826280cb00b40328403080a06dc77f817f02c602dc6f4815705d20bd4058836b17da18e43f587c8816300b4058802d00ca10142018eff02fe03d40b180b702ae06dc1748de90d2234541fc944503621d2c9a2807105aa0dcc13141b18a2e42c429885b882ff019420290410b26100c77f8699036e00b4174955d0163004c3f5406580ca0c248208699054654e41c880b1193a4aac3db94632ac214b49dd800f036219c2058c3092a723034058970f02fe3b64032839105461a6400c802d00261fac28b955d0a6e097c9ce43918546481c375430982660c2477f84010d2e03d4225802d02520e443a7874d0f220ba43a8825f011a06c40df847101c6333430685b309864e721c8c12906123bfc07a80b100ca112c016803f09421444a2280e329ee16dc30680c9070713ec04b8f011616316c32189f31e090c26099801306110dae4398438861300b407a82170d22140c0588263825203d400292f31002098c8568ca081630194044844b005a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145888885160e07346448a1515ce20ac1d088270ea255b45858c5b1dce174c539402d8016004c032807300ee00b4a9e9747007e3f6c3e6807e805b019403980770016004c01680ff1d9e474401f8fdb074201fe040800b1b5e20c400980e300c6287c5858ad517ba178c52f811b148501de04088310026483cb56938880e7019400580772d5a01cc0058063010220c400980e300ca01dcb56920f0832317c09b85d3147a021c075881d067216d43068d8680ef019400980e30102002c0318077005a03fc76791d1007e3f6c96b83a100fe474486684e680ef019400980e30102002c031953d2e8e00fc7ed92d70f9a01dc03fc0971e0a27bc4f689290bc6308456540778016230c30e956b0256357cadc40658026038c005806300ca01dc44f807f2b6e0f4433b8b130d1602242c988c30c3a357c91a881f03d202e2044c3131416004c071800b00c6020420c8453012e316c3218f0513ea228c24483a120223f9c0448b1080ff01dc03280b300fe27a2059ce7b132901fe73d801301c6002c03180810832114c189807f1a1a1bc438e8361012e190c2c48f0513ea228c24483c114062b6c052c79301130c5c8d1407f9cf6002c03180810832004c07184530d3a00fc778832f22d224fc49d892918fe44fc6b48f050e3a1a2405f809701e6428203bc0770016004c07195b715e2002c03180810026038c03282c3161501de00580630102106400980e308a6019473d80771a1a2bc45bc8ad50e3a0c4c1e08b7509121e4c7b8407796f22bc400580630026038c01f8d312a2a01940408419104245a44fd893b16ea31fc38e86891bda3aec69e4065957a019400580630102004c0718453083201dc04b807f15e20d9c5b9407f8832114c3218f0525c227d43a988a30b4901de00580738b26230c30e94212ad5019603283a1105a1ccc00980e30016018c03983d104f6307477840738016018c04084190026038c22983a1105a1ccc69b883110420eac1e08313007e07848168ad915aa1d4c6f189891a7a190c1a8809680cb26941e08afa809b14ac0e3402d810220c4009800525e5006e0f3912e801701cc016807f0252006c0058005110a2d545bb8b13131e5c02016c07700ca1a7400d800b028a00b40098133044e4e24486804c805b002c0a280770036019471b869d005a00fc53180b328de030c044809716ee2c4c2c480a48167002c0a28ba500ee002c032802d007e161457c40778036002c5cd40659042019400987d680cb0204016803f08b203dc4f789ed13ea247465288a300ca02cc03b83271aae0e8c48285230c1a043a059c02d007e116407b89ef01660194005853b1cf6006c024936d01c20514b9480fc81c302cc00581cd0a7502ce027800b16ce002c5c8802d007e116407b89ed001632945f280e1016627bc58980fd9b6624a4016803f08b2006c0058e7b2d5a376460b8af881c3002c41080e11a7903de00d800b200203860e68b90817f2e4473d8adc8167013c0058b6713da329441b8835082618345f280b300ed02d66e88af081671bc4416801b07ae02cc91a972905521a3c19e80ed113902ce0058b90814b0c9c64b8af880cb013c032407780162c4a00dc077014a006c3a880b300e61c740168a19098e1a2475685f11886095a059c01b001614ec04040b1864e299a00dc01b0d1202ca00dc0b1012e00b401f801301c6002c6348145014a01dc059871d20220f7400d85f1184608b44f7892924322b9c33b8e9a816702c4005807318d2051400980e30102029403b802d007e02d43788b55016602fc07083b115cd02ce0058077014a004c0408c6901c602c404b8145016503861d380bf918a025c4d0832713de27b44c8891d194a20d4306959d24ce12cc57c8e0d0b7502d60588097005a004c071800b18d2051404080a500ee20b41ee80b396ee02d400d40b180e631a409980130016164c30e956b04ba58a4a818d530f0a1944349849f025e394a052c0730016022419d812901620294139809681631d4429d86890e3a4282052c5e1005a00fc00980e300ee01cc08b8ef1011231a40058145025202c46a089ef13e227d449489b91146375c30680bf014a0384344871d246a2abc116801301c611641c38103134a2b2418980b281c3002c634801301c600b40588d4113e226e405289e9005a004c071800b00ee31a40a280b11a8227c44dc8d372bbd02fe00580890026038c0168d4113da329409480bf00e631a4009800b246a1a2438e83fd1d3d02fe8ee8073017e3fac17a40bf805a004c039865f19a201dc6ee81b926a645f400a806d154d02ce3f18a87091d02c600980e300164352052cc690016051403b8af116f237946c64077a41e01dc03991d1005a1f34392800b007e004c63480e3028a029461189ef125202c434481250092379cb6d93a105a208b48c1832716162b2c31591d4816300b400980e3001601cc6348145014a308c4f68ca5012e01dc09491d1007e325430680b10cf6206c17a80c920664af45ee844b0fc22c4a058c02d0026038c005807318d205140528c2313da329403b81290a7620dc20987250162207407a82ff048e0a74a7e40b1805a004c071800b00e631a40a280a5184627b46528077025214ec41b8413192a18344f789711252025c8e887cd0e4a00fc2da85b3019240cc5ee85890c8602cc98880b1093e) (ReplayFast.packedGroup 6 0x25d446388c9047608e40838105127a26344998d6d07d60fb40a380f711c622b40e482af090d03de484888b200a4692079c0b313860384062857f0b123f745be8b392462316c071c8230002273a070c6cb187e19f4067c5d116a1031606285d1166a41c463840c5a5f6467a061c005018502fe00280bf01872ef459740bf875e001401e80970ad62dec5ac8b950b12136c37b867d12ea25bc4cc8cfb06f2172431f88688173001486892a7165d02ce00290ae81371ea443e865710d1022643e868b0f521d943a38089007a4fec2bc90b101365c5c00784712da5026e002887d0f521d9404493fb0af21a2c3a3803d0af64a5428b886f052a05fc32740898eca373a040c87d08e901fe1a0812d132d006e00d846d068200f4040808b00fe0e7c12782f904aa1024208858f0306059a03fc005174e0014040803d011e11b42a282fd204e022433082f91b7e01fc1e58675279901fe002808100fe00f4047846d0a8a0bf481380890cc20be46df8341013652bc1e792bd0b6a4f3204dc0050682020403f881f003600f4047846d0a8a0dc4a3782f9053a32d434980c280ff006c01e808f08da151417e902706e20be46df83a1053a025c07a8efb079e01fa044c08b011e11b41a0803d1bf64d2417e85448103018c1a0803d08da020404d82ab1b7e02240fa881f01660f2c05c8d9a816700141a0803d08da020404d82ab1b7e02240fa881f017e079c1f2810d27924ddc059801b0f6a51bc03180c3a86a2be45c89181162502fe2368243079e00f46cd8063017344dc07d409b89a6026c16e4081803611b41a0803d073e0204126824509a60dc41a5858f05b2059a040c34108da0e7c040881f03e2096437180b3985a409a040c34108da0e7c01e80b304b207b4040841106e20d2a059c005068211b41cc8e7109a603d406280b3054e10240c19469089102ce2368e7106820e641d0801b007a025c03581670c7a409c3d7807fa8de2ea40028d3f16ce018c00fc60f1ba5006e236834100fe0e7c00f8e991b8a33cc17c8eb5003602cc12c8689103e1b1c25180c48167001403f834108da02fc1cc401f868211b403f839f003e07b417c83ff09a5007e1a0846d00fe0e641cf837101720b5c3c5853d003e39c412680cf016634e200fc005007a0d04236837108220d2c040818302ce02dc06280b905ae1e2c29e9737082601fc1cc83a1175216e4b8783c9003d02e603f80b90186033e1a0846d073e1b7c12a80728187001403f8371068211b405c82790e6d02e6002834108da01fc1cc80b9017f0f3c85740b9800a0dc41a0846d0822060c209807f07320e841cf8ba9007a02e405f834b0102059c92d9349016602dc81386610d860bd400f40bf868211b403f83991ce21a2405986c2817311b41a0803d011a023c04082590f861a241fe902681670d941d6407f88da0d0401e807f0a66102203fc07f08da0d0401e809b05fa45e40028341007a11b403f809b05fa37ec17c80b30816104c6df902705262ea433080b927460f3c95e8efb19764f3205cc005074200f405c9577246a007e5d3826b139e329441c801f073902e6002808b262a0f9415493cc816701fc01e90fb030a549c0a0834108da026c17c8dbf07420bf4813863f1752025c4288371246a52bc7ee806304d6273c4a485e905ce007e00f85f2814b1a3425186c68137134c153806b21f501fe2368341007a022414e807e8113503c040407f800a0d0401e846d055636fc03f83cb215d01fe6169027052e0d0401e846d055636fc044810d026201fc007408986e230b481380891c1e0442044c005068200f423682ab1b7e0f9400c87c309ca0fca040c4090cb2104203fc25f032207cc00a8cf280ef1d2404d874680e730b44384069985a4fda033c2a108d230ea032c7af19fd018e0028ba6809f0cbc89d8bbe809b00142ee403f80023a2a016c03d012d004e40d8290801b131c69c400b927e27bc0ba848f199e351c13e40058102013c002800d00162c249078081009e20c40098a152d5a067a005c00d0102013c0028a1b0622002c8e88ad28017020400580630026038c2f1893d124e106422983b7091600b44fe803e805b0edc7b3811b12290036040804f000a002c0318aef001a2c2400980e30bc624f482a8b6918d20c42006c0050102013c5778a1b0016018c00980e316be00341d083ab078200fc569927d1e9a1bc44428b6900962d9c034802d00ce2d9404b85f91d060292016c081009e00147a6888516d2004c00580630832038c2298ec10d22033c5b185f90ea62622006c081009e00145af8aef001a00fc74383390102013c5af80130016018c20c80e308a63d344428b6906ce0c4c5b1848916ce3b04334893b16ca150404b400d800a020402780130016018c20c80e308a600344c7888516d20d9c4fd8b631d822d92006c32f06ee2d7c20c845314364ab4569892712523294498893f13de498465b901f199e39a402640058016018c040801301c600b463481cd110a2854413882b0de20e84002859b07b23f6c032892712523374652893f13de3c3c667863f001a025c7a7906f0c861924847867d15e2287c5a68ad51ada10640e340658016018c01f832f227e3d9c7de908a800b00b4442882b010231a40028a150016018c5738b1100ca49844f189291c9a29bc3a040658016018c040802d18d2)) (q (ReplayFast.packedGroup 6 0x3822283c00125f10b4626183cd264e025c1f781b905a1140e3448d78899714d426544f7937a3fa444844e98d1213a41c6919507dd000e001814e89df190c09444b1ab4e4aac00783bb07be0fba1e9c3d300d64aac25842358f3608d2261c6910f76130a276c7471de60f3403844e9876210e422484a089cf00cc03142d1801e14841684107820e041411d40cd828622e411d80cd1159136696985890251134e33e87931ec50d4e66e8ca506a50e361c683ba8903190c2c484db0901130e1e98746896f1d6445744b188ea0eec256c3d307ba0fba255c15b012d12a60968ba1175e09b466a44a7912604aa252c68f24810b1e16380b28943058c1f444878f6247ac976800f0af23e7c404447f879656d223ec66b100d11d61ec83db00e111cea7289ca881705841ef840b103a0fa2234c0a90b51042e2dd85b30192206421f86c7109a049412e810a80771a2438f844921d209345e986c10f86127c6288dad01ca00ec1cf431b84ea0fa4298851884f71c7c34487b304960c6c376880904f61b02232c31d235511263478e4688731a3426386c0886b104c214884d025910861d8889a87fb058c04b435986b21e621cac72b02c50b161f7957f012d0ac67d18e33296e0fa214fc6950d26037a139c125026209749314259868210dc6584255937a22c20e5c1250742072c1da82730289088605980c18b863a1205dcef51a262bea052c0bb014a36b43e193d48177029443b8d4a814b02946a58dad0f8633fa052c0c100361d442038255016609641e588631b5a0ce40168da70556390c1fb82c5072a4de405d84ad09c602942b48221241a15d423e40138d2a1a4c19c83cb2aee4d8c009425581820954344825884ab101c06082550f5e21c419c829f05621b941fe881f09521392158c71b0a764e7a14fc33907960ac41fe871b04b314ec5d4425584b20954616825904a651bc6d380f510e21f0c92d8c3923f509669d8801b0ea20ce414f881f2b0e03d443893130f5e51bc157821904b2372c602429f86720e5c1e591fa81831d4420383390d221ee43a4842125da11cc81b829f01823052210c7510d221ee43a4834506724f946168069001e409c2ae8fd9264234ec37782c9071e0db2208c5d101f510363078583194a2524932440796164c24092440580662c4a1d9c1070765100e2c1914f239d0eae5e2813107560512009c689002510063ef85250fc90ffe4ed8db52a8d0fee1d883d707dd0fe610982e886971bfc73240778f6e01da17cc43f0695083e34682f8817b11b405e406b80d6083a00ac5e1002905a62f0816882cf17840b343f78bc2366a1f8c5e10a2d025e304809687df180c04b43e98c0a025a0b1c163012d05660ac809687cb189404b43e38c52025a0aac155012d056e0ad809682c3058404b43e18c4e025a1efc655012d0f76328809687b7188c04b43d98c3e025a1ebc61d012d0f4e289809687a3145404b43cd8a1a025a1ddd4fb012d0ec62c980968133008c04c43ad88b230a21d4c6890be10dee631837a84cf0ea413343a7804610821c5c46507150e9600c8eac874713a4097439da32612da1c9c3411c9d0e461db8c00870f0ee45f743838c6a4e021bcd0d7024d0dae1c9812c86cb5b0407b4361ac5a04c21a8c72921450d2e31d83f0807b00f43ab43478dfa18da16dc0e505b50c5e34a8ee88623008c54843098dfe136217fc02315010bf60378f1285f324e43be42e9868e13b205ed20301790b9e1d1928e85bb008c55b42d986822cea16bc6f112050b46348880c85870afc35142af8d1e199a014c875005105c6019817085571a2488c42a7a98e018a14ecfc900c50a5e603812c852b3c8c3eb42939786049a148cbc7024909ee24f941a84f3181c04b42758c16025a139c723049a455c9f68cf50956206c35b426d96320ee409642638df61b5a002c0050b5509760028bba84b30014364424f800a15aa11dc0051571089e002952e842b00149a741f5800a196a0f9c0050ca507c600285fe83db0014b3841e9800a3aca0f3c0052c9d078600287f4839b001460d41cb800a528a0e3c005248506fe00294e6836300147ca41af800a55620d6c0052a91068600295cc832300141f1418f800a32d20c2c0052819060600293ee82ff00146a1415d800a4a920abc00507c9051e0028886828b001457e4143800a28da09bc00507c104ce00283de82630014597412f800a2eb2096c005176504ae0028b58825300145bd4127800a2daa092c005162d045e0028ae08207001439b40ff800a2e7a07ec0050e5d03de0028b9481e7001439c40e1800a1cd2062c005177102fe07a8085055254342db409b800a2ecc5a38b9712462bfa028c0510dc902268699238810319fc52440338f5221f443583710065013e002808880671ea443e80812892013c00280330113584c5cf404f807a1a4471181bf185a33ac17d9239101a129caae403388961ea443e80810112026ca228849007a025c027860d00662ef44e180bf018a2ce205fc9c3017e03162c483af01c2031205fcb7d075e37e2019c005146e15ac5bd8b59168a2ecc5ca85890dee136c20c867d12ea231c4648033133226344ee89330c8219147768d6d10760fb445c875f028e22b2027c005007a025c059811910a202fc06180f3146e15ac5bd8b59168a2ecc5ca85890dee106433e8ddf009e) (ReplayFast.packedGroup 6 0x20640fa8631044a0a8c05c85a7050e4e346058b5d173200143c88d2e823f02cc318806d141a16cc0749085023e0b141248bed2d1e395c22082c90319092612489ef05f109260fa8cd716ee070641185d11f7d047e31880b30b66421450684772c7a20fc08f824882170a7c44d41019472215c2298b3881730a8c74882d908960d647828b5d173212ec5d140b188d60702018c3c11e0a33645ba402b8c6202c40159149017238c46bb80b30c6200ac1378030817318c4058802b10ee452405c8bed0ee6062419f40b9816221dc318802b016602e465687810bf502e601880f5103a21dc318802b261600b403687890bee39bc29c83830cde073c32b8c2d002a511462240b181621e3403180b101661e345d58631209a01b43c68631162604042da85bb01724082080d20300da4b5c441825d019203a466d91b9082638fc61983570de224644038c7f28e902c6080812900da040409280b303c21f5c12e813100c602c43ee8415064e04bc085868b064620741d880f51e0a478c32189ed045a42a4498814507d6084c331432380da18c48158e570eda1a2c91a8415064e097450685210192037c14c87490f224c8ca17410b824a1f7420a8327025e050c0fa80f7111e042c2bf83b101ea3c148f186431e7a07544f789f1287e134c33f891d125226e40828547230e4642085c631141a16cc064908506ae0b149838918816304a4098806d04ba18c4058902b0eda07949c683b109923c14651810a816318c408f8125064e050c08c859f01ee169cb478bed08264e3412f8f050c863cf44f789f5287e19fc48e88a3020a02c41ab817309150636842923b0e990406059806d04ba18c40c681012056104c19192d706862c6c5ae8bb10e2630cc06484110b690d0e31880b3031a04041918fdb00da4b5c81584130d3a09741a183b101f63c144f789ed13ea24744948cd71262228c06185d107022c1c5ab8b3527d60d549aa900c868701b4318902b25ae104c12e8a0d071203243788c3326050c8e3b6902b00da09740f2938d076203d407d939109921edc109879101760ef458d8b030c860c8a080c18d01660464036825d0b3e07d441189cd13ae2fc4451810116362ccc19383431fb62d246ae84151ab630cc0b996a1119a115a1a1c6310b4e5a3c5f68413186603242da85bb05ea03d48429222820307d4036825d104627345f88c7f139e063405981190c620a1c7ed8f0910ae18fc28c8f050c922c8c0808b38850f18c42d3811f2d1e2fb49c6825f050e190c50880f501be2832143c63101f641042c6425f879a1494124d2ab01bd06360598631031a2eac036825d044a0e240f286f10562380c1454225a17a03ea0f2c5b30712132435c938e831b01b412e81f51046273463f8bab0c620a2c1d885b3210a0fbc31f8d40827f0ec40c6818301470d0c2dc406d844a43c431c8249016601b4143869a80db08948788639014602cc0758249087a10dc209806d257214b41b68287098a16ec9d282f5103a4084025908504be34841e581e51f8604fc1cb8bab0386112c4a1829c84bf03cc7ed83c50e8e359c3c88fdf138a582c9ee825f285e070c4a143c59756190c2e88f0d16a22f445ab43c197623c145bc436f95ca0dbc59942b187620ac42da436f969235a45bf436d8c7214921b1cc2b0d5d0d667ec8e1c8687025c7d183e885630ec416282b10b650c1e40a85ea844b18c411242f997560a765bb94a71e090a2e8d08b76844b213411280b3050f03ac95c826f817216ea12cc7db168508966a782f88147028c031882f044a10dc4218249108202cc69080eb0b760bd48428fc2844b028c731811700c60ce4095878d025e18c47a2884d2d1e40ac3eb877501da0dcc1b7812903f20f240a280f3044a49a400c869911fa16d41b18c7f0762551c07f4249a1e210dc21f8781099209bc6b885b8835f131403840b989461ba2051c06d014603dc031882f017204bc31888770fae07840d780eb257214b42dd881d0762051469b812909663c1418989ef13ea264445184890826213470d8d72835f045c026812a81fb0d143dc805081731e3403140a38c76018c8158307098a43c2036c28b00de06bc05c8339074218c43bf829d086e01b469080eb0b86021c95c81f9014634dc9d282f50b760ec41cb84b30a5e14f47e1844b0d3603cc6f59435078a1ab45d59307131901b614e8631035e58d4260828b00da01bc1d080b9035e58d41658049053a1dfc19c8fc72742012407e8259050e0924520429d8c620a2c03680b91cc65a3c14e428b835e02e419c83a121e2398c1b7836d01da01c410d963484b3012407e828a835f02e40d78359022e0f040a294cb043e413c3e580ed1d1e43c20d7c0b9067206bc12c8145010e02ca165c0f5012a09141a1425981720f0408b8d2101d6398c16990f11cb616ec29e8416835f04a43eb80f701720ce41d082cb0c8602cc31880871a4203ac12c8e630b76294c6f987dd21e24214787853d13de359c66b81ae85970e8429880eb022e0f040a283b107c216cc84282c5012e594c1658d0a8a630ec41f085b4817302e41d5852d812a4ae2208cb5d08221f5a292c3b10b69115e13f80da88ab115422b452180e2396c2da818d109914661d8908707dd145e44b89808a2b0f343a645138c1e4aca287c15b0a1a3c640b1450d87a21a5c3a3450b8d2a))) (q (q (ReplayFast.packedGroup 6 0x204440989cf02be337466f8949158e05e405587d11162253497e8e7881570014293851d09750166981805901421d743af8823139e27344eb8cd719ba329466f8949000231fc4518eaf004a22d445788ad122e239446b84290576351c22d89210c8e382c2a680ab05c2072487c814f0bda162457840ab840a36841aa8621102a17b202cc005260610f42cf8a3b175e0a5c57f947b1046026c4e789d513ae0f9c66e8cdf129232cc451805901560014926816f0aad016602c85290a56147c356922f10221a0433f91b50bd6236c054889082df001457f82970ea20ab492691df04562ea4225822d04121a443d38a21245a063a055c0051046273463f8d4713ae228c4e7894919be337451d844f098a109c8c38da106aa1ab4055816f02e620541958307091617a424b845b0c8e31d2262c00514762992227c0051476128422744c1800a429225dced50bcd12860bd817d06b9113e28b861a857327443a98bd1139e329441b817d139a31fc93989d513721c1c4338611057222bc6a3844e857327443088bd1139a31fc9398bf113aa26e44e789490ea61c1c15e82b91afe1f7c40888130cfe119c22788bd12b6258447c84ff0fde0e041c288531e91126606f85ba861f27443a98bd1139e329441b817d139a31fc38388670c220c3c45690031a8e22e2187cbd113aa32cc4dc89cf19ba1c1c15e830f0d5e1f9c38a84f3210100d6277803488ef400c637844e88af10bc103910c889f248411a8ce11ffd11063429117047910fe0029398887b3a1414044318c2a2fd206bc4310c2e035c8324437885e081c699443589d657fc65285bf236e00044a486431d5e3c144568aa913a6222c24c92e6883b10c4654817b1865105e0198b9a882300cc5d4406d82b63af403643ff800a51fa1fac0052a610f8600281310fae04b40a181e115410f165598b228783130c28684e501ca35f41dd8c14877b0fbc1e881e4873714ec5f24397800a2ea21c4ca9f0b710e0e4b086a886db160c75f43598c862d32119c8af116a115449088f3070208cc105434b9f160fd44ba4343840e109494e433f96c62bbc63c8b6886471a2c3dc8345055602263a487ad011100960128021004648bc50542fb8de233d469b42f98786437a078c0e101e10bb60219092847331fc5f882cf285e333c6a38ffb2e5a0e0445e82390da61b3c36682ed06f50b3e63f8bf11a8e462c52642c582c20f7c1f442b1877259f214fc1c9151d0a762478a8b091508be1858da3084e08ba143c69705b508be200822e813b2f444e78cdf19ba22e43e28ec7157602740ef4283825608962e58126800b08940028281824e04ac2e5812884df0ebc725425f84c2040a124c597001d091e1ef800e845f08bc3f241bb971e246c510824d01e5027e9d893ab0376027a112c0051d0907961dd84a083831c7c2818de701dd0636194841d0d69060634587b90e920d1407e90d30e3e48e450087ad0e56039436e411f8e3e36ea080c32b0e4d032e0a59624817b113c867409d884e027205cc407074209741da815d1b7d02461e6809700db143c0b087aa80570f3c12140298e46091c376400580da18c401580050052452405e930b10ee395c03881891cae0cfa002c00501221ddc72e4091800a1e340318631017203d48108091019502e600280b3141a03a466d91b908260324901806d26060ee405c8bc116e62d343868c32817300143c690bc812318c45358e311cb90016015806d0b3e00140a187d7025e049409480b9103220741d880f50c8602443ee8329082a114c78790a913de27b40a2891d126209140df83eb029a0a340fb81f9042603dc79e8e2d06b6291c1db88cb21c5024607a83b1103a2064094806d024a04bc095802b0c6204044f789f51b66228c08580b3012205141da87170626047c07f81030f26136c240834b0db603e40318751045a1fec1cf411f81ea20746f58253031a10d49c884890d7a112c73b410b876204a4097812b01ee02cc08580ff09b60ffa085c3b101ea04044f789710c8620742bf8deb04a603cc1e78edb26c611ac07c85c909aa0efc03141018c8628e45088d3c817301b400281250fae00ac31880b90fba0ca420a8453020202cc91a8a0d071216cc07280df01d21acc0bf86bd274207dc146829907d60ac47cd829c82031f74229806d024a105419481290c6202cc50685b301d242141628f051e7a27b433d806312622fb470940b98c6202e4094812f0fae04ac31880f7016628342d980e9021612cc07f879325b6136c3a8806307fe2134140825f27190016015806d000a047c40c881d076203d407d80b30302070408089ef19ae062c1e7824504260e6c1cb81f7021a554417d800e8383104408f41018202190c14e87910afa1db43a390d31af90606059811f01f603d4002802b0c6201b40488f330176062c4e68c7f03022c6c5d5876d20564aac1de852f2719063635c82ce812303d440e8819079e091410983972722589c04882cf0d720a0a0c5c0bb29d106061d8864301ea006440e818b1e0a28e42ec8deb0dba112c3c881811ce20e5c84e93950ac63b4a08fc005005618c40599235141a0e242d980e501be03a435c86bd0d6605fc9d081f70592213205cc1e501650016015806d03ea02cc08f83b101f607044e789d5139a33744ce8c7f000a568c78285d12be9001607d80f50762) (ReplayFast.packedGroup 6 0x26e23694af1c0901fe0028baf0cfa101c21e8aff28f60dac04d955519fa51bc116823709662cc477c846d068236fc03f839f02ae04342dd8c490cc221c2048c02500ca101c0338033012214ec01986f5080e00b4638867d0dea33746528c5d069e293a048c00508220192033c0051742105c0554065800a009421e859f0982019406292f31046273c66e8993015601f40338bb080fb19f441189cf194a16fc66e875313a22f8c66588371fa607fc0be825519cd019e00293890ba2317a032c4c100ca009421e859f01221bd433e8823139e33746528cdf132606a403e8b1b00022eac5f28d5716921d7430681bb076201b430c82c507d23aa43d583dd1666019c00741bb8dea208c4e78ca517ca1d7433e8cdd035209847578009116223ec0908b7e82471eac03341218dea208c4ea899d139e19f42c484eb12ea0c9c08084dd1caa3bb411e407d8fa6098437a8823139a31fc4ea899d05d6273c8db867d19ba32940d489d7114601f4090845d00c2074c14e407d8dea19f468282eb091a01f421689170fe232a2048c4c1004a2e8c04889cf024502460128b11145610f42cf8ca5000216fc5f28d57167e2e6c3a8875d0c1a06ec1d88619058a01b4048816b02f61eac1f484ed00e224541ee881b2242228459441bb804a2c4451587d3087a167c5ba8ca50b7e2f943ae8eaf112e234446e8009135e22c44578cdf0852461c00089490c8616244ba832d020206ec353835d0baa036a0ddc8231c1627343d08c7f029e165427e85ec83531d7c41b82bd0d55063e37a8823139a31fc4ea899d139e063c2118d94831f329484786f50cfa34148db8aa912aa471a091d0571045020e37a8823139a2fc44ea899d139e19f42848e55078e0c9c53e897480cb4c0c032802526ca10f479889cf19ba329466f8083036a2c02041c005087a00949b2806526063cc44e780830156138457d89cd12da31fc4ea899d271219f46828cdd1326048c1d883d7040a429a055cfc11739020e0128f31139e32949b28cdd1326275c45189cd18fe27544ce843d010619f468282eb0fa602ac65285bf15e239a46ab8aa91172103c118408395ee020c6ab41238cfa16244ba832d0869027641189cd18fe07bc456842d1b2901960028025174219f45db947b15fe2c6451d9365087a3cc41b589cf13aa27344eb8cdd19be32cc4ce8c7f1146404c1758d0500ca2ebc60992c119b233dc65e8e0b092a06a443c809c80cb00145d08aff28f6404c294867d1a0a0bac58c859f0fa601947348b7c80cb22644d48763084a0c3454791e5031e048c138402580ca009414a8033172606ec0f88822837700145cb94830f721a4401984070d96273c4e68ca500022fc441b8b3d0ea24ac48fb90d300d248e40dd844b045a2c9c7538380852b2e44032c40700ca3f042604267849a36fc1e7839280cb099c012829503ea009413382950e1a101c016803306e221f429d806525ae358c4f18b35123a319435088c90b122d3214ac407005a208c4e78ca519be000414a8ba516861ee42148be516f2461c3a8858923ee25d461683272b550a5601983711681099e002802508222eba0d3c00516f905be8698a20804b130401293031f824f4202dc7590c22374a02cc643139e27346528c7f1d5e46cc41b8c9f096e1652012c05927a2016c0028baf260610a421e802507620f5c0fa8823139e3294000883729162d0c3a8815f858a05462618d7480b7057c012805b0e4610f41d8930307ae054416287b102de069c34882951d7a099602884aa834f14ec0bcc0c301660c9c08c842917ca385c8de89e313ba029c494810998fe11646958857199e069c2e0810882df0ec41eb82c50f6205ba0a8c723087a36bc0a894290f4e3f6c14b863f07be0f744c48573001d054629d883713c6335c411870d16a9016e0029303004a057c130805b087a0ec41eb82c50f622d6c3868823139a31fc5f880050d962df40b78e691662155c1338a4c80b7001451d8b472a320ca420a82651bda3c3c667815127c231bc24582e3155a244c18a805700b60adc805848482df1c8c8f591570a161a4c86983fc82bf00140129303087a057c5cb8b9302f205ba15ac4590a4505e60028b970a761d4457a83d7052a028415a8b3c82bf0014981843d02be34dc5d7817915f5057e012815e8137001404d429787ae14620afd30302be05bc21e83d70762167c3a8853b0ebe1d7434887a7052a14346d7906d25ae028465485fd083a008430c415f800a10f41eb9303052e2bfca3d82e106d60d8c409815e85c30014981809b087a0f5c3a88397052b1e9c261850d23ee1edc12381e484570f443a74025a7a2009402ccbb102e22eaa012c025104607d401288230e1a130402c9303169a285c05985890c8610a411592e113122cd4225845901860f3c76d422b8a761a7ca1488df0185009626080592606273c66b8001004a28cc5a182bb0896586476d83cf21310096012870d142e0804a148b54804b337c6528cdd004a08aca14839a845708042e883c484032acc58f405980b24f420c7c05704020c345fb835d09220cb40e488cd01b50166981843d00b20a540c7415f89664e1c0af418f800a2edc5808179a1e6273c055cca519ba337c0da4059a6060164055816f8142208c3ff89ce8157001402c9303087a167c51d829715fe51ec1b5882306c6)) (q (ReplayFast.packedGroup 6 0xd762f783ba85e71ec4344871b001e0b6c132c2650e361a243c382f30aa9023e38d8689011e15e41ee834905b636dc23a43498d120eec23082531ee50b6e34483e907de056c239427b8f621c6c1c682db001e092c13d88290f0e434c1ed84aa85b71c6c2bc83dd05b6119423a42db8e3613a41f4815b0f0d09f610b80db01663a140f1c77907620f5c05685b51f5a38e407481e2842f036c10b827d05b604b40a181250fae03fc09381290b020eb4098806305d30d04345876500da0f4c8c481ed001e4484222847507760b12058c597001e0f7c0e7810d016109f610b94eb042e0b6c09280ff024e1f74096800113da24f420f83290286035c52e84531bda31bc2458ccf0f3e09f216dc2171d09074e1ff81d2851f2cfc17c8aea842f036c14787d705b6085c03142db825a04940a183d707621f7419484531f4a2a12147c0db051e2e8c0be8b1b16ba1c0441189cf00022d2410b8baa851f036c16d8217072e2c4c10b828f05d10c6e381870115d90ba60d9869d0fa62ddc5cd805780ae273a10bc3d707620b1434587650f56143410b428f87ae0a3a16dc0db0d3a1f4c16d81b3260613044e78001167e015c59c42db87ae036c147c3b1050f02cc139c0ad1c72081639484488367208c05ac0b5009e17446b741ab82c220f400c831a82471e0c5008faa81e32c4cb0881aa81c30f8c03840db804a139c06d807d0de2009409280f701c2048c07840e18fae03840984123804a1052078c1450e2204aa06dc025082201f601287d7024a03dc09681cd00fa04bc0e381470ea62f9c21b89e313ca27744f38991123a24a44dc8c7f114611dc06d813103c209cc13f93cb02e60e7206dc43d004a03dc092812d039a04bc3a98d3303fe2f9c4ee8c7f13ce228c4f289b908ee10dc48580db00c61a443ee80f1025218341eb933118e6190c2c488a705361e4497240f1804a04b4092812f01ee1d4c21b81cd1a6607fc5f389dd18fe279c45189e5137211dc48580db0fba018c0fc939b028a0ba4270815d13c624744c8814301e2045c9a8888d070612d409540f186820f3c16d8287257e003c27183be81b7400c229828f1d4901f601287d7024a03dc03e80db02620f840a2872301c3018c0a1812d069204ea06dc07d004a050c09680f7024a1f5c0e687d3081e1f7421e834101b605146b0875100c61a443d387471de601dc84293310b7603241a78da1089606ca06dc025082a01f601287d7024a03dc096814301fe19f4094807d0262078419383ad0576162c4948db32ce629b203ec0250fae050c09680f7024a07343e9840f082e04a407f867d0fba10f42cf82490c86162407082f1024605141028d61182227dc3ae80f10c2601f445887f9119e27bc4fa891d1b6623244518da12ce60cb406d839112410bc63ee87d7025a18349988839042a1dac14d89e313ba1e443ce879f0e96232463f894509f60cb44e98858824702cc21e8025028604b407b8125039a1f4c20787dd082e092407f867d025601943a88ebd17ca10dc0b583fd13c501961e78341087a0194235810d039e3d4c09c834f037201dc3fb867080cb1eac09187b7001e01943a382f1210a3d6a032c69700c90bc6779880e81c30094094843d028604b407b81250fae07343e9840f0fba105c12485890c8603fc13b8145040a35844fb875d01e2183407040f1907230644f189dd06560cb448e91fd128a2a941ae40e1804a03dc092812d087a050c3eb81cd0fa6103c3ee841704ee05146b08751016610f407880e1050e1eac3db82f101ea48f213bc12904921f5c321812d039a09dc30693310c5e085418e876b05361e44405874b0e9215e4211c69707e109de05982870246003c13b8579225a3af2143c34108d604340e781390ce606e41a742778f56003c3db85790cf2202c337880503a209dc2af82871e2d09261d883d70491105e012806284930b1403684ad0491103e194800108a624f44f6885923c2215c54c8c6f155a0b8c1028207081d068e0d185e6882b50a4031441181ee03fc37b812a87fb26446b686ab0d5222c40ff84b5137a04044644005800a12a2136c00504d9006e002801a878b0014b9f439b800a4cea1c9c00518250e1e002903486e3001439d436b800a155a113c005044d08560028214869f001495e4315800a489a183c00527110bd60028d8885d7001476c42e1800a5b6a15ec0052671067e002819e856f001499e429d800a5b3214bc0052591071e00281c6852b0014a3741b1800a06c212ac0052a3108f6002942a845f00146f741f1800a29fa0a3c005028d04b6002812c83a700145b641bb800a2eba0dac005174105f60028bb682af00142214121800a111a055c0050f1d02460028b968107001457f407f800a2d1a03ec75f09e1019e0cc836880cb037c17a4057994a355c5f2852b139a275c63f88a3237e39a47fd8921117225e4471876100ae2a3c2ea81c8804b4f44012843d0b3e0194016840700ce1bd40488823139e33746528cdf132601fc757807d0b7e00245f288fb0eba22c4041812116f1020e37a81b480ff0094032840700ce1bd40488823139e33744ea8cb300fe001413086f51046273c66e8cdf175e0e1c4c989d7114627544ce89b90cfa00b45be8589233a25d41cb84eb168e0c941938b3108da026c61680731d2a312498b826317d6065426f822f0105) (ReplayFast.packedGroup 6 0x27344eb8459194a267463f88a3141e08c43ac8be482a7001412e80db0492004451981ad19ae01de7d7882280b318fc1eb970707f50016002947880af41e40cd8177115d001600281d3000a0ac400283770022078c02b8823250e0a4a02bc05903c644144e78ca52366275c45189cd18fe27544ce89b919be335c3c986fb19b221542148d5717ca3fec3f4852b04624a140dc8a550a92015a02cc01114160a445888b151fce2c24411813d19b2116c4e789d5139a32944dc899d18fe46a49428a5111623384682854f11f2110202bcd05222e0b7488440058022015c13681b503760e4c0128cd9000a095431f8341034e190c1d883d7072e0fbc1f4868b0aee12b400783d102b601dc90981e5052e324202bd3030b3e0ddc1dc82650852015c0a989cf13aa27344eb8ca519be267463f88a32366355c5f287e90a5608c45ba95d900b2133a118c42918de400c3c986fb013a098c30c83130461015e1dc80250d3a00445ce8b7900ae1662132c3b9004a00447d78823139e335c6528cdf0852355c3f4860d0576112c01580b284c7027430c841d10260cac1318d051d8d00ae015821c81b700441b580da84930044588898519b22c520d6c0112c320aea081c12d024a1f7420f83290d3a03fc00881ad1c82278c4ee81f9119224bc361868502060984444820b029a23b4121c909201d088e998821d81ea38e20d9c7590ae239fa001c60f0b061b2c0d988550eb21d6c4f789ed116a225c4648949081a23747fa85e729fe126c0ca80030d0d01f600881f500f9085e1ec868b0ede0f341e984b0842b045c2e9812a840f1f5c008812f01fe1e4c092812d030a1f7413080010a0e04ac4cc89ed0dfa136c68b8139218a327c2e242058652107c83240e3969a2ce438980e284030ab4103933106b60c7c35741ef88c6471a0f1c0112155073e0c08b7683971a2421041bd90ce016c6044149846e273c4e681a512ea2fc43ca83b30709008e01080231a1e283a03dc58900f619140a4903c837346cc8d49283115d06ae4e780012bd5054e53b8bd515ed003e16284ad001d04e6326846310b104ce00888ea8247469c00d40df885e424451440db836a019666c81ba8023004403280db03961e9c03140658022019401984050772018a032c0b301b604a40928011076a0514032828300c61ca43b2868b0872081436180f501be08749bf406581b6018c06d80ff0252004412e8125076a051421e812b09b603dc37b867d025a07343eb837702461f7413b82490b12190c1788e1500ca1d445f283531312278c4cc845b08ba25447638cfa824719f42298329000200fc79e89990c7e193432583d707f60f1c84283d103aa126206dd3030772004606d84e70021043e6a58bcb10d103a606195eb0002249c13740db802202b6019963c8023004421e408d8d1233d45e983cf1cc23b6a024c2551e0a069a008c0db0022023405681330166012c02440ad81b600443bc871b0d12379c1a88633050d012605681cf009102b63bc871b0d121ec491981d10f0e31540388a5b059a36dc07a847d1c71023606d8011011702cc38d8deb0d1202b421c8fad074a55dc24380df039e04e2024c08b0e36012c02492c30751012638d868918aa06f4024406b8d1237ac81f881f02a63e0a024c71b0d123eb409187fc8023004406d8049021e04b409287d701fe0734031868b0eca04a4321858900d6049c3078c8f160a1e444ee8747128a4f02035c143025a04943eb81290b120eb409886430eca06ac059846b011a0d04345812d039a073c086813901d20d3c0dc80770a0a1e44038821500d6183491a83f083571a2c3b2918903561eac00793310f6e1d1c07a8511058d06ce4738854821f004406d84c126063a14a3c804f0166046408781e30365043e214811903c6208c3808b4d0c8608040878273079e07ba100c62f0c663d7c1a841ef81ea08141218751089626220f1c429139e27344eb8ca519be31fc4518eaf1aae2f943f48d471ff607bc30888e3053e22b20d5c68b0f563bca087ca17163e1164214820119ae043c09d88230c1a1b3454d40498022012409681250fae1f7400089ed08a604de7828128824718cc62a404980224c0ca3c84c12bd6000402789cf13da208c787870106b1004606d82170d121c6c13e812d028604943eb813705e60124094811707be004409882e9024606aa09bc21704fa04b409287dd00021f5c09b80db011a27b419481430e361a242298ded15321e440fc91c50dc904de13e812d024a1f7400089ed127a107c19487d7028604dc30683d7024e089c06b845318de47847878a5d27962ab49294137842e1ec413e812d024a000449387d701b61c6c3448137022e088c09892ed03c6003a111c9c10251078e09681250002249c06d871b0d1215e41ee8129138204c437390e900a21b94129827909c605646db822318a904de13e812b042e036c0f1808f844a04a2024c2f30e361ec4091804907ae0f6c23a827b0f0e023c18c800e82471c6c1dd83b11a8a0d22024c0490f621c6c34482db001e4bb409b8289024609941f483ef02b642fa144c24b05110b6e38d86890af20f7416d83e90ef2056c6db807085e71c6c34481e305e6022c1ef816106920b1413a83db08e50d261c6834885e7078c38d87b104f6023c007835d05e60f6c23a878706330c64403866b1011)))) (q (q (q (ReplayFast.packedGroup 6 0x476c33d86830d0a04ac26d85d3008a0d1c45e810711e2268c55f820b0d9e49e2022c12b03f203dc07f812f025a1d443ac875b0d8e015c06684b311e60c242b788ab008a13e2027c02f000a101c015812d002204bc07f8131064e00b40948589007203dc0e6814304ba46cc5f28d571d5e1d4403187590d1622c445688f10256136c02786830d0a22440828057253a24645f8896d133e19042e4405783f2082c12f86c2809f23247f6893f00ad00e633e914f17cd00be2609613005e0014203842900560974012869d005a1bec9aa805b1952273c4ea89d70c26329466f89b9133a228c8d98be5004622bc458805711ca00e47c58355009e0c4c188849103324d440e4404f85ba026201cc813064e04048a986d4805f00447d78005080e00440158b2d064e28cc214825d004a1a74016947d195210744e78611194a2f9406f8ab480570044027812f01fe036c0028407009e00e401783a1076a05141db811701ca1f74194812901fe0044097812d039a00b4015812708062c1430786830d0a278c4ee89e7123a24bc4a280cb020604340a691b10b823fd2086c12d002204bc00089b524f21a143418143111622247f888ad0eb2321c73f856d0475040e19487970f2a054c7f7823a81cb11b41a0809b073201cc0868c488057013c0028407005e0edc08b83b5028a00b4094858901fe0044097812d039a050c3ee83290002029c4da80f7025603944f189dd119224bc4a286830d0a032c015927902ee06cc524900f0bd217ac487864112ba13fa015c7dd002204bc09681cd0f2e1e5408a823b1216053480781bf055a112c998802a81cb013c0028407005e0edc08b8129025a1f7407f802d076a0514008812f0b120ca405380f700723be43458be51aae1d443069235043a00ac07282450426219443196d103ee1d1c26482992e0a5204038402f809e03fc008812f01b600e4017843c80f716440394039809e018a017c005005a013c094858901fe0044097812d039a050c203802f08da0d0402c80f70cfa1d4c9cd8be72b122f8c0a289e3124e266404d88c9221a115c039832d0f22075a017c005005a013c094858901fe0044097812d039a050c20387dd0652000449e896f133202f403d8117005e00e408189e3123a23241ab868509ee262c49591f88207013c09480ff002204bc09681cd02860014203802d23662f946ab8eaf0eb2015c45788ad2a1e248444584df0d0a1b5203dc04f025a004409780ff000a00b409485890fba101c19480a701ee1a2c0e68001127a02f44da8157028601ec4f189dd123a23244978c650d061a14065815324f205dc08187510ee242e46c6933103a2064c0a2821d02d206dc01541778c22184c4568a490485054e0968795022a08ec485814d200a566a03dc119009e04b4008812f01fe001401681290b12101c19480a701ee00044cc893d039a050c8d98be51aae3abc3ac80570c1a22bc456950f043a2394484895903aa2924445900f126624d448e88c9128e319403d82dc814f19f48a780d2809f013c1fa804f220a0044002802d080e42ac4288fdd08520ee437d935500b632a44e789d513ae183c3098ca519be25244ce88a316be286c8d98be5115e22b4458805711ca2564a87810112ea0d541a582dd26a201ee03d831306d1013e2608005080e0ee40128059014e013c20381ab26a9029e00284070772009402c8011168600044e7807680b30d0400d846d005a3bfc09180f50ece3a4422287bf05d6060c1f88eee800b0044002812d028604940e6812f01fe1f5c0e3879300b2097409881e1064e0eb448a813b0a0e215c54d8a990b4208b403187dd18ae18340fc8127022e082410e4059800a004409780ff01b600140948059024e029c3eb8011025e03fc3c9815313ca27744dc8c7f200607f442b8c9f090622e4200905b0fc901660028125014e0edc08b83b5028a1f5c008812f01fe1e4c0e3812d028e04a4103805913da32946ab80630c1a0fe410e40a7800a004409780ff014e049c06d800502521f5c008812f01fe1e4c09681cd024a050c0a989e313ba24746d98c7f2a1e400c0fe8c9f117a04040f383570d0a03444484153800a04b407f8011025e1f5c09e81290f2613840e6812502864a148d481b91162054c4f7891d1b66543c08081e70d0a29a20a9d00303fa327c49040a7800a1f5c008812f01fe1e4c0e381470252081c02c89ed014e036e37e812a80b3004442a8a3900b1029e2cf8125025a329466f8be51aae1d44031860d0d16029c75784a107620f4c00781f9058a51cc1ca8596814f04b4008812f024a32945f287591aae337c09e8793039a050c30c88af11621624aa3897713de36cca87810106ae0d2c9a880a70902177a002c011000a0974012869d01b605f458d8ba3176228fc59986fb26aa10a419389cf13aa27344eb81c5195228a420e8ca5137226745f888a323662f94120875900ae22c44578e9311e224841058237054a445a06dc1530336001412e80db0492009434e817714562d945949617064e2acc48a85db123a24a406882b51aba042449d4177885209743c986fb26aa04f466c81771c1632a44e789d508b2116c30a8617194a337c4dc899d141e22c4457897317ca23c42a486d5222e0b0c884419b800a097406d82490b3e054c02781778852097437d9355027a336465489cf13aa) (ReplayFast.packedGroup 6 0x1624365815d028623244a880630cf619fc3dc923921a607c43a7851b051a2924acd400180420494096800113da00341da825d000a04a4365815d00221f5c229803f1bda10f4782863f0f2234f40b783fa801b008414080250d3a0084092800d02620c9c01587d7005a0044097812d039a050c09581290b12008c0a283130e2e00bc5f291bd22e2278c4f289e7123a24a446489b911464a7c5fb91db03b6389c248854b0ae205cc119402f800a008401587d7004a1d440c0806280470084012800500461a24092800d02620c9c09681cd0e3e07046f3875101de46f42fa8e008047009434e8021001a04c4002802b0fae00b4008812f024a04b436587dd00021134493893d1eda008c093860f1c8238f417291668047001401280210fba04940968001127a0044097800d026211347b681450e3e249c3448129023e35a47258023022d00960108125001a04c4193800500561f5c0168011025e04b40e6843d01ee1d4c5f391bd13c6279c064891d1252228c94f81ff004a1f74094858900c6232434887b9070e19fc21d803910e2112ca2284891aba150c1858106804b0084096800d02620494008812f01ee2f9c4f1891d253e1d4c193802b0fae00b49ef80250d4213642f288c8804b008401587d7005a04b4008812f01ee1d4c006813127be05340928be713c624744f388a31ab606340e680bd13ba24bc065844d068624a44c88327237a4e6c00286cb073a239447b81c9047e046c1bf400d804200ac3eb802d002204bc09681cd024a050c002802f004a1f74022832900021bc449e80bd025216240068127239e183c06b85cf13ba08147208117125e251406890f50196051418981fb0922072447188b91116190427e85e6801b0014344801100d637ac12690e921ea00ec0068aaf0f720b5417086bf268e0e22012c02500090116017802100561f5c0168011025e04b40e68125028600143ee8329000224f44da80bd008a049c2c191cf0c1e035c4f189dd040a390448e892f01aa032c08b90f5028a0c4c20d84910392238c47288b9074e22bc2a685530eb2229a022c0210fba0114031400d8d121c7c126800d155d01160178005004204b40e68011025e0494000893d017a26d401587d70d961ee40c090e90ea2051418991711c4e06642a58a8c807319842dd402f804200440978125025a03dc5f389dd125e278c00286cb273605740a2875300561f5c01681430252162403189510d221ee491c82fb21a6115c0f8874f0a360bac14682670fba0ca4acd8081119100ae0088021025e011401780570056051438b812a805f011434e802102522144008812f024a050c09680050d9604c40f0891505762474494852323b624f449d8ca518fe2f946ab91b3193e400c01c402b808a21440088147004204bc09681cd024a050c0028057028a00ac0c28313009e049c01789ed13e227d465289b911462f946ab8b050372066424887510c1a08d40e181510fca0f7c68d402f804204b40e68851008a015c0158011030a013c093812f028a0c4c092889f0252050c7348c9f200624840dc89e513ba279c4dc894511464784248844b00fa190c307802f02da3fd203ec341000a1a2403e87bb29fe05840588f0a80fb31642c88f2908ea01ee1dd800e809f0d040028689039601ac40f8eff0dba03d410482a329a61aec16c804f0e99015e01080050d121c7c67a879100ae1f7404680b280af0084092812d00025bca022c85100f900e63ac817b181100be0088021025a07348e789dd128a278c48e860f0b0604bc09288b312422374474802f0bd2214c0e483a7136500be010812d039a0374092402b80c600860108406804b0d04022402189823a140158429000a0ee40128689002200bc09980210de202ec3898de701de2c7c362832703f216cc3068c188043008400283b9004a208c4e78ca517ca1d440e78181217900860109478805f00841dc8025000a00ac34480110072273c411818b016603a4378811f004708b410e83f3114a38d4998402187720094002802b0d12015c01086f10e262c7c50b832708b22a640fc86c30ea205e2010c02100ae00ac21483b9000a208c654802f139e335c30683b1194a337c5f280230ea2057c078402180ae0ee401580210e262c7c59a81790faa141a02ccbb1147e2d745998b490e26077202bc851005610a41dc80250d3a001436580111466586459682bb064e245409d891d1252077c9258d5d04fe24ec08e8108804300ac96b88511fb610a41dc88231866335c01082ba808b11b400d87b900f500ae74283b9004a00ac022805928f1013e17583f0808b04cc01583b9004a001400880e30072273c2e8818b016643d45ae40398772009400284290002277c5a4875103022d02015c3b9004a00140158689002204cc01786f1017636ec8748bd30aca52c42fa8223016500be21483b9104632a44e789cd13ae184c6528cdf18fe228c8d987e918de400c0de402b9d0a00141dc80250d1200441d8802b01761bc48748bd30aca52c42fa8302805700141dc80250396167c01684290022208c65489cf19ae337c00089df0fd22d0c5a487590eb60aeca538c150c320c9420e4005805e03fc008812f01b60014203802b005e04c419380ff002204bc0a1812d04ba00b409485890072013c4f189e5123a24a44a98db3119226e494f82e70482)) (q (ReplayFast.packedGroup 6 0x3f6c0618381045a463a010c0270a760084411402f966a1c3459e40278022009c01981f51046273c65289312d62183c017804300ca54d40698b6280cb000401780110f7200cc348806501e61b9c02880fd242228949d4822f1829019601981f50022208c4e78ca5126200bc3dc96b10d2201bcaf5836500ca4982037c00107920b2c6cc4043800a1ee4b588691172648540528064805f00cc0fa8823139e32940178079169100be019802703ea208c4e78ca52d62183c66e88eb01022764017807f15d500be0088033004e23ac1308077005d00ce742803328f200cc013808d0142208c4e687d32bd637e40218fdb00dd023600080330fa60044a14872302e2379c7ed806f13ba02ccaf58e21246101be00886cb18fe2fc4782806f1671020663e950080ff284c1878b3c805f07d441189cd18fe01fc01789d908be3c1450f407f94262cf415c8b1c805700443658bb100562d0a037c06f1645009e008802703ea208c4e789cd194a31fcb58860d1d0a00b41d8805700b23c2431f851880f32ec40698b9880ef027c000402b80de2cb2013c0271d0900a6000850d12721d1c1e68749005201c414e8299016e0dca014c50d02aa56640ac40278002009c0508823139a2fc463f8011005a0ec402b83d7005648c431f8f0906dd009e0088e8500021e9c1d880291d7a1dac07683e30b721ba4751849f1fbe009a014c0010f4e1a443a387490a1a434c49c8029004e02141258eb11fbd01be197845f2316119c526406b862a0d82032c751259620cc3a987492b8e2cb4146832f07d5015e1be800080ab34dc6e9405387621a4403783e505a1013e00086892d95004600884c0809322bc4bf40119d0a02cc000804f00223ebc41189cd17e201241ba9433283a17441b8404f800201ac024c011018a208c4e789cd194a2fc4b58860d00920d9402782590ea6034c00880c5167e2b3c59a82f50ba612cc9e9404f800203ac91893a5012a5b5a024c011018a208c4e78ca52d62010e30680b3007700040758e63246216ec11e84a3099900e64118ca7291500460568010804b16e4263957680474fe40004021939e3294b064011804206d40be825500ca00040108011007206c467c83968043000400880490042008c5d18a3f16922ec437d81dd1bf22ccc3078b6f0b865442011c0210092008c5158b3f173a276403b402380420124008869d0046114c66c8a331f5e00ea011ca1316861bec66c805b027a116c04e402180020124008802117462d2402b802316de183c6fc86f10e0602045804023800228fc3e9869d190a2c0438182f91bf2273c4ea86110c26329465992610b862b945ae8043156a0c3415f82708043012400880531fb6008459f8b29065e2d4c5cd80010fa633e41678af7139a4382010c0531fb60124008802300aa106401080251046013c4ee915a8043000420c87d30d3a33e401082f915d22bbc19791cf04722772011c00100a63f6c024801100aa008c01288230de2013c4ee9261196e1d443068439094a0aa2011c0010d3a33e405a8823004627545078a17140e32cc6944055968200040298b1d14263f6c024801119f20a3c57580b5166a2734a9f807909ea31fc409881506620ccc1bd879f1a8e135a029c0490022014c59f91050002321457b80b523e62dd2029c0490022014c03f8055004a208c17c86f115f20206000821f2996039c8fd40558002004403f8b3700aa087ca65872901ce519203fc00100a601240088c851682009418d8822804b114c4e789cd13ae00946528c7f1146498465b90ef03de54dc926852b2e7500862298419139e275c0128ca51146473c9308cb71436008202ac04914262cdc1478aeb0c1e160c4e789cd19ae1c0c6548dd312d231fc215842d21de351c7fd809d11660acc29488dd08d2053a029c00100221f4c024869d05ae208c4e789cd194a31fc8778d471ff622644d495eb0076498402980550ec101f6000806b8b8602ca02bcb331fb60cbca9f8b0119f22eaa027cc7f17e250bc3668b4104de2caa024ce85008b00041d883d7007f48c4059403b88a6008a01cc221000100be50789d91659004600881b500fe05f404886f51046273463f8f0f009218fc1cb83f5005700041d883d707f60f441af4011a8f200445c78b3d144e55c482b802399b2208c6fc89cf13ae009465288a324c20086926852b156900460108a2b167e51b45ba9057104637e400889cf139a00946528c7f211e4984782875d0c31008633e86f51046273c4ea89cd13ae3374652899d18fe228c4c981a92bfe00840118fba80431bd441189cd18fe19f44ea899d2bfe273c66e8ca50352264c4eb88a30042008e0c7802302721234012c45300c1008e20c845318de2ac2010c0010dea208c4e68c7f0cfa27544ce95ff139e337465281a9132646dc59c8e69013a12341d8842d1952183491894c8802310644118df9139e27344eb80610c2a329463f88a3211e3c3c6f68c6f1d561222006c0010436084499881ae800b0d34000c011000a1b2c010812d024a0734097800d074209741da81450252000405c8edb0fae112c0f68057087a03dc085875317ce26244ee864318fe0f5c42b84ad1a79000601087dd002200140108125001a000401683b5028a09741db8117025a04bc87a80f70ea610f40fa832917ce278c48e8991039a08044ee892f0252) (ReplayFast.packedGroup 6 0xc1cba0811f0c86010c41180a91c1627343c88c7f0f6e33c402c80b8826b008c016808300fd04ce011800d013a021c6fa8121024b1d4c8604121804642aa08fc023087e37d2015c823139a31fc015411d8582286c5b48b2115de2d942168759009301246cf4067978a008c08c860f0c22184c4198a1b16d22c84577829328fa1d6c18989d7112e228c474806681b7008c062860f0c22184c50d8b6916422d8c1bc8c4716ca0ebc4e789d5139a35fc66e8ca5137226745f881a90de622bc06d8455060101560118bc500a9046e23580d8815b02741d8881e804702b4011400191a60002052c47f0001004e0098000800b00140524115860a0002089cd730001043e67c8000821b083c000410ba23a000201ec03d0001042623d8000820f4d7c00041058b860002081c37500010406722800081f73fac00040f1a9260002077ce590001021e0438000812b025400040ed8f960002075ce63000103a6663800081cf37fc0004085810a0002072c2af0001038e49c800081c3547400040df88f2000206ec2ab0001036e00282fe81b330e400040d79916000206ac2fd0001034632e8000819f5b3c00040cd856e0002065d521000103263988000818748c400040c1aa12000205fc191000102f690f80008173294c00040b79b4e000205acddd000102c60768000815303ac00040a18672000204fc0050419027619d8000813310cc00040758432000202cc3cb0001008e26094790002003419d8059004601d404c80b480eb003402c807501333a14048c0010d121c6cb6580eb0ef2487c23d407580020234006833b00b2008c34e87d3012201d404bd63d0103000419d868b04b65b3c1824075978a208c4e68bf118fe27544ce808114362bbc5a58b2116ca01d46a386a5046e4dbc60f8813066616b2048c00101820162046c0831d09008e00083d5043e08a40114089839206740cb8ff48103001441189cf129232944b48cd7023200341f385830c1e212c98791cf05824a1455a82b30a52147c2d491b501520362035c47500d501662608e85000201640508081178a208c4e68c7f139e329400680eb011a48c42dd808901ea421425186e925562eaa046c001067618349988c950866322cb7d829b290a55342b080bf095e3cb2044c001010603ac00692310b764e9407a908509461ba432192ab1a81020e00083d7076248c2040c0591d0a01e600083cb0142003419d80eb1a42398c52981f91be60b4c209921f266216ec9d284b3210a14f46b3853b10fe033a035c001067601b4035807880b30004006833b00b101e61dd8097001e0f34683406b800201b415195390d32487c3b48514804b0204519400d801a01e40128f2080970f0c57d404380860f0c48840258002003403c8bc52c6a0e840758d211cc60b4c1cd8121031201ac9be804b01ea0092035c001001a01e4b1a8bc51a4201ac7314079816601e40068083293d01e6000800d010603ac04a8079010d020e74280010672021a03fc3070b9a067a03cc93924624dfc2db8e5909a20a9a03bc3c315dd01be0008e631a42170c035c39b007501660438e8480870f0c0414025804a04d201cc3dd048d003600684c080670ec402b4011830609e2006ce8500020164006803900d620dc0088e50804f00cc0004011800201dc0358027002200343448029008642e43b880ed00dd01de03588370826009c00680111ca200042e183390d121ee468a93e5060a0864129833d02224e4c2d796df073d01ae002800100b20044013802d001a1a243a880a50556010c59580bb04a22d04226832f104610646fc8061139e27344eb8ca512622fc4451901f07d60fb45df8f2f0bca261c6d188c7115a242483a40598022003401387af0e361a24029c87d021d00660008057007e0eec85c801904a60cf415781870e7a19e43398559213900fe000833900ae0f041dd94ff062e00640f583df1392132a013c0271d0900ce075833d0439009e0138033001a00a405d8823139e329493095ea805300a4000402b9a8e06f2013c001006600340088751055602ec41189d7114627345f88c7f19ae009c059811902260f2c7ed8059005601aca1792730fb2002a019c001004e0034008871b009e1de403880ed00a601bc4f189dd19ae31fc41180b306ea390c0198fdb1e0a03ec01f406f800220dc209847a80a70004008800d0ef21c6c02780710ea2427c7d6403faa2a0002013c001001a01bc013803993c6335c41180bb00530dd405940278052009cb0640298002004400683b100de009c3a882ab0176208c4e78ca51b86183401f8000804f000403783b1001a004402b8fdb00b200a401390b88053000400883b1001a015c03786890556014c26180bb0072208c26389cd127231fc42b8f0909ca1e4431f87490f5a1bb435e819100520b2415e83e880df00041d88011001a1c6c027877900e2009e076802680cb0c8c0004043868a1ee4044403980020ec47228da901c216e2019cb010e322d72013c3e30b69008638d804f0f4e1e0c7d590531fbe34ec10186ec801b00340fa8020801b00340508020801b3a140008011001a1cb439187af1bce02fc0b28ef7016652c45e4400d804e00340fa8e51007100be6cc8000801b009ca6c8001004e14ec00880210de202840178de724c2278c05989292a2a03ac1ea8087001a4dfca5e8325063a))) (q (q (ReplayFast.packedGroup 6 0x243ee803d003a1f5c031810f028a114c0948f0513de02cc494810503d100f60048045050100760048281001200f400e80ff00c6002409487d701ee19f40238145009228e44f78db3094d01263c880b3008702740548049266218bc04c80d71de60a6c06480eb0085012605480c30b7603d41518ea2808f027404380b2807b002401e801c80871d2c3f58422803b02cc004802b008605143ee80f70fae0464023812900de049c3f9802b00620024094858101fe1be433e87d7086230443ee801d044e4b7c65b879d0c9a278c4f289dd1132079c19a895f066e262c11d85010972127200ec009005600c407f86f90cfa1f5c2188129182227dc30b88af003a19343258920803b00c4015800901fe1be433e87d7086227dc30b88ad12b204a42c08f0f13de27b42d189911b66079c8099673066e007428088c0808f00ac00480ff028a3044229841902620eac0f48093124e24a43ce8931127e36ac739404380120a0401b8041816602a404a808701864dfc07185b709a203ba01ec00d00c500de0048062806300240a1402b801204b2013c0b101da1e1c07040258f7202742c88068802f02746d280f500ea010c3b780172171008e05b83bb04a6033a00fc0bd013a02d4204815b2ca9005e05880c08027200c034400d80d6026404e806d050a01aa005c3b1005e03c407d869302c6028a004c0b30982004c00586f10012008c006809d002e1a240688036802f002c01181f48027002c011800d013a021c05d400b801a02740058013003e048400b85cd1a4a2c84a3e89cf13aa32944dc8837082600945b1810b15de4944713854b0ba242d2012c08d0016007c00b85cd00262c841d78dd30c263494090805b28fa273c6528837085622c447c88f1115a27544dc8cdd06da00949288e270a9600f2012d47d139e329441b842b139a2fc44ea89b919ba0ebc4f5919f2322291c3f78d8a803f004c005808d0046003404e80a9010e2f144118dd3139e27543068ca51966030c2dd883701ea12cc2098113004e07e46f9836301be10245c995c315ea502c0db8715002a010499a40178026002c0468b2316be0ebc00f401380623a12005c009001a1d440238013001600943448001002e0194863401780121d4cad78016800302a40004025801a008c00480470ea6004c00580170ea20a54ba080430091005e3a88b7316ee01945bf400b8026011c3ad8751011a00240118851002e002c6928643009603745e2870f1c16273c012879b194a4a14015404b8016005c01180498b9a37d2005c013008e1d4c3a8808d001204645b98b2301ba0ebca3e89cd19ae31fc00540178026011c3a9808d00120464006809d0152021c5e28823139a335c63f828b0d22005c0058643147228443c880f518b24dfa005caf11646400c18984590015005e5b9864324a9004e018800d0012046c0098751002e029486391f729fe538a00bc031002e011e3a8808d0012008c006809d16f2048405480870096208c4e68c7f00622cb48b68bb100860a54344800181ce03d4000807509920302021c09d0d221ee43db81148063003404e8087020a01e2012c75b0eb232344e68c7f16be2dbc59084592006327c73480611811005e01181251be90026011800d004a002400b8043006204840248a1b00ee2d7c5778b65008e09ac00d89cf13aa2c8465289b9034a17443ca9276809300c400b80250012183c2e693731ba500c60118043005a012400b870f024237f40188bc50b9a025c5bf403180622dba024c00d0092010c0528217218d01260218017004a0024011800d026a0484024801b00aa1c3c06d86110c26183c4e789d506260cfc5af8b6516c633744dc87e70f2a00f62e890808037027402c801b08da0e6406c8c490ece01ccabb8597007a060c0b34049804601fc021c017004a002400680a9008604145e28dd30c1a009c2dd84c90179010e0548017004a0024011800d013a01e402a8bc50c1a3cc42dd89cf13aa12cc6528cb3106e104c08981f906c62e4c5c795c3164e456457a4017804a0024006809d04c2021c00b80430092036ca4f8dd28093005c0244043801a0274021801b08da026c06c8c4900e5010e00b8042809300b4021c00d013a021c011807e804b008c7d7400980460464012804300122f1438789cf13aa32946598c8d02421d643ad8dfd00ce2aac88285d7250a0122033c023004a00245e28043013e019c654870f13aa32cc08c8b5f0ba2047204fc04300460094004870f178a00b40908dfd28be008c01885cd012f2c8c5ba845919b100c66468b2116be2d9480a81a48013010c01280090ea2003402c810d014a146c04681210eb600c400d8dbf02460fdc6174031808e4d0479080470242008c1358867139e27346528c7f191a29440184047824201dc5af8b6516de190c9b34043804a00240068105012d0096004801782063a12004c7510046003404e82950266010c00480591b7e11b41cc80d918921edc61786972aed00260218851026a04cc0118119178a3cc44e789d5139a275c66e8cb3133a2fc4451802500121d4c3ad95c316e62c9c5c78af50b1217446cf82370292011c1348331115223bc04f400999ba00946528b9315f62e745968b7907461d7c3ae80090b8e19f411b89af0db2154426e87a3002e0b8c17781751161010e09a813300460a543a8800d013a) (ReplayFast.packedGroup 5 0xac01080070012000407b800b00520514009844b006a11b41d58367082611c423787b9005a1a443d682570e92037c1e280148027001c0058035013a1ee43488012806b0004003800b0f7200a434880f30dce01448eb400b80620024015802101ee00a40a287d70016010401a81268083001c004802100560004020813100161f5c07b8753005234dc0a286910252190c8cb92f50f2218341c380b3015216ea020c009000200a4079812b0082023c007c0071bd6041a005c0090256010409482250012001c010802b0086112c07b8029028a002c1d883d70756003c1b384130089011e23a83bc808b001c3de80070002027434891f7054259b4115874f02c60f3402f80aa808700040048007004200ac0148145062634dc07b801f07b2010c3c894ff1bc6104c2054043800e007c1ec809d0d2239f479482a100f5010600482810056008400487dd0fae03dc022845301a600f64ee803b98fe04da014c0410879006e3658007801204ac047800900c600240158001000e006c0148081034100a60148007800200c4004802b0042006c09880ff01ee071c06287530cfa00b401d81270c1e144c708883506660cc425c84bf13c627944ee80071b6626e416f894512be1bcc11d84ff0056183c2c181a3260900ee0048063000200ac01080090076027407f80f70cfa1d4c06281c7003604c40948041028a0eac1898585046e1e4401e804303f202fc05e862f01860852021c02b00421d4c3558cef04d100f600080f5103200b479487b708e20f1400a80e880770004004802b004200c40e3802d01ee1d4c062801b026203fc3ee824f01a6106422693df014e278c4f289dd2b1226446d989b9125e317437983eb03b2252a00dc0090256023c03e801a804f3df4010401b8002002407f80f7038e031433e802d004e02cc016801b019a00ea013c0090056008407b812703e60bda010c001001204ba000c00900020a02006c0090056049c695840d13d90006000803d0d121c6c00687af00a50036004803d00021c6c0278129001a04ac01387d7008604c48b689ef1252013408b810326fe02441d584611c761f72006c03d00021c6c02793310ef201c4013800d027e0422006c001007a003401040438002022c01e400b876200cc05680f1001603ec34983e507c6058c06a8070807b02cc00484e70012018c01e808300021e9c021403d801200ac01880830fae03dc3ee841908a601bc098824f0252190c79e916d25be4b8433f868113da1d7c4988176800300242738000803b00ac20c845102960fb2000c009050200240318009007a00743458765025604a42e98001022d00f600481290506)) (q (ReplayFast.packedGroup 4 0x1a44007811502fe033a008c007000a0274005802300221dbc85c80bd003e056cb36953901be33441dd873f04e90046003800b000a008c04e815123ee058410b8039017a5534a9c829b0776011a002c0090056006c0108029028a1f740088851005a04ac38b8005002604c412783ab251624fc49e8941125224c44dc801d199236342b78db08027001c009800b00221ee40168691014200bc00a83f7064248e481b86e500d20e3c06540158012001c0158011000a002c3dc93e501421f7420c8029028a1a440828115022e0444738844b230a009a009c007001600443dc8691068a03f43a4801321a6028451086dd1fbe53940804005800e002c0088751000a0192009c00700160194008c021005600c400487dd001600a40a287d7002204c4127845f07561064189928b0716291449f893d12760a344948ca5126231fc9b78bbf230639cc667846701f208b40a080af097a039411d812701ea124c0718085018d0046000802b00121f5c3ee814708a610640088013024e00f431640138056002400087dd028e1f5c2298419002200a40a2800b020a045c013803b12750046004802b000e02843eb800b0d2200cc02b803f07761d4485c807504a626241ed81f70c7e006439f80108017001c00080290d22002c01a8013288a005407988a4802b) (q (ReplayFast.packedGroup 3 0xac0038009004200c400d8029028a002c002800310a200b400b81270c1e00040328751217220d40b589e313ca27744f3890113722514451802507560c4c2259445091e497c2a1812b0e2e33246c6857100ba22bc4d888e50f4a0bb40444003801200ac0038031004200141f3800b0d3a00a40a286910fae0c4c09480110c86000409881e1075645b44f689f5194a2524451817524be003c093800d0c1e46a43c894ff1fea225c001819511ba0ccc0a7400f800e002401087d70002078401483ab028a0c4c0948011026245b44fa88a30912104c002809d00161a4405f8075022900060048281000e0004002809d0016) (ReplayFast.packedGroup 0 0x6e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h32 h44 h53 h58 h59 h61 h64 h100 h107 h112 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2903,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3902,Z856,Z856⟩,Z1465,Z2320⟩,⟨⟨(R u71 Z302 71),(R u112 Z3302 112),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z3975,Z998,Z998⟩,(R u32 Z1589 32),(R u57 Z2497 57)⟩,⟨⟨Z481,Z3510,Z481,Z481⟩,⟨(R u71 Z1155 71),Z4047,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1876 u5 5) u53 53),Z2655⟩,⟨⟨(R u70 Z664 70),Z3746,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1344 u59 59),Z4133,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u57 Z2067 57),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3052,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,(R Z3920 u107 107),Z889,Z889⟩,Z1490,(R u112 Z2358 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3337,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z3993,Z1045,Z1045⟩,(R u65 Z1673 65),Z2545⟩,⟨⟨(R u44 Z534 44),Z3569,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R Z1213 u96 96),Z4066,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u6 Z1918 6),Z2678⟩,⟨⟨(R u7 Z700 7),Z3792,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1375,Z4156,Z1375,Z1375⟩,Z2124,(R Z2829 u53 53)⟩⟩,⟨⟨⟨Z141,Z3199,Z141,Z141⟩,⟨Z924,Z3938,Z924,Z924⟩,(R Z1528 u96 96),Z2393⟩,⟨⟨(R u65 Z409 65),Z3388,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1077 6),Z4011,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1715,(R Z2588 u122 122)⟩,⟨⟨Z580,Z3617,Z580,Z580⟩,⟨(R u121 Z1255 121),(R Z4085 u53 53),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1952,Z2738⟩,⟨⟨Z735,Z3835,Z735,Z735⟩,(R u32 Z1392 32),(R u44 Z2177 44),Z2847⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3245,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3957,Z951,Z951⟩,Z1549,(R u112 Z2464 112)⟩,⟨⟨Z453,Z3462,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4029,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,Z2630⟩,⟨⟨Z622,Z3689,Z622,Z622⟩,⟨Z1297,Z4114,Z1297,Z1297⟩,(R u71 Z2000 71),(R Z2776 u53 53)⟩,⟨⟨(R u1 Z809 1),Z3875,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1424 u96 96),Z2276,Z2882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2908,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z3906,Z866,Z866⟩,(R Z1476 u125 125),(R Z2327 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3317,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z3979,Z1002,Z1002⟩,(R (R u32 Z1609 32) u64 64),(R u121 Z2516 121)⟩,⟨⟨Z496,Z3517,Z496,Z496⟩,⟨(R u32 Z1168 32),Z4052,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1883,Z2659⟩,⟨⟨(R u70 Z673 70),Z3763,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1348 u59 59),Z4137,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2076 57),Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z3926,Z896,Z896⟩,(R u32 Z1494 32),Z2362⟩,⟨⟨(R u1 Z373 1),Z3352,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z3997,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1681 65),(R Z2562 u58 58)⟩,⟨⟨Z548,Z3575,Z548,Z548⟩,⟨(R u57 Z1223 57),Z4071,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),Z2686⟩,⟨⟨(R u7 Z706 7),Z3817,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1379,(R Z4160 u53 53),Z1379,Z1379⟩,(R Z2142 u58 58),Z2834⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z3206 u122 122) u125 125),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z929,Z3943,Z929,Z929⟩,(R Z1533 u96 96),Z2398⟩,⟨⟨Z421,Z3410,Z421,Z421⟩,⟨(R u70 Z1091 70),Z4015,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,(R Z2593 u122 122)⟩,⟨⟨Z593,Z3627,Z593,Z593⟩,⟨(R u121 Z1261 121),Z4089,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1967 7),(R Z2748 u125 125)⟩,⟨⟨(R Z761 u48 48),Z3841,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1403,(R Z2196 u59 59),Z2854⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3258 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z973,Z3961,Z973,Z973⟩,Z1571,(R u112 Z2471 112)⟩,⟨⟨Z460,Z3472,Z460,Z460⟩,⟨(R u7 Z1126 7),Z4033,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1797 u100 100) u107 107),Z2643⟩,⟨⟨(R Z632 u69 69),Z3708,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1309,Z4119,Z1309,Z1309⟩,Z2005,Z2782⟩,⟨⟨(R u65 Z826 65),Z3880,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1449,(R Z2299 u61 61),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2926 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3910,Z873,Z873⟩,(R Z1480 u125 125),Z2337⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3321,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1030 u5 5) u53 53),Z3983,(R (R Z1030 u5 5) u53 53),(R (R Z1030 u5 5) u53 53)⟩,(R (R u32 Z1613 32) u64 64),(R u121 Z2525 121)⟩,⟨⟨(R Z522 u107 107),Z3534,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u32 Z1178 32),Z4057,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1890,Z2663⟩,⟨⟨(R u70 Z679 70),Z3778,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1354,(R Z4148 u53 53),Z1354,Z1354⟩,(R u57 Z2083 57),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3158,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,(R Z3930 u53 53),Z902,Z902⟩,Z1500,(R u112 Z2367 112)⟩,⟨⟨(R u1 Z386 1),Z3375,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),Z4003,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1687,Z2568⟩,⟨⟨Z559,Z3591,Z559,Z559⟩,⟨(R u57 Z1231 57),Z4075,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1940 70),Z2695⟩,⟨⟨(R u71 Z720 71),Z3825,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1383,Z4164,Z1383,Z1383⟩,Z2161,Z2838⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3211,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z3947,Z937,Z937⟩,(R u32 Z1537 32),(R u112 Z2410 112)⟩,⟨⟨Z431,Z3417,Z431,Z431⟩,⟨(R u70 Z1099 70),(R Z4020 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1744,Z2610⟩,⟨⟨(R Z602 u5 5),Z3644,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,(R Z4106 u100 100),Z1277,Z1277⟩,(R u7 Z1977 7),Z2753⟩,⟨⟨(R u112 Z778 112),Z3860,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1410,(R u44 Z2231 44),Z2858⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z977,Z3967,Z977,Z977⟩,Z1576,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z469,Z3491,Z469,Z469⟩,⟨(R u71 Z1139 71),(R Z4038 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u44 Z1810 44),Z2647⟩,⟨⟨(R u6 Z642 6),Z3719,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1319 u122 122),(R Z4123 u107 107),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2023,Z2786⟩,⟨⟨(R u65 Z834 65),Z3884,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1453 u61 61),Z2304,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2942 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,(R Z3916 u100 100),Z880,Z880⟩,(R u32 Z1485 32),(R Z2351 u48 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3328,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z3987,Z1037,Z1037⟩,(R u1 Z1653 1),(R u121 Z2532 121)⟩,⟨⟨Z527,Z3563,Z527,Z527⟩,⟨Z1193,Z4061,Z1193,Z1193⟩,(R Z1901 u69 69),Z2667⟩,⟨⟨(R u7 Z691 7),Z3786,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1371 u123 123),Z4152,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u121 Z2107 121),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,Z3934,Z913,Z913⟩,Z1516,Z2372⟩,⟨⟨(R u65 Z402 65),Z3382,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1071 6),Z4007,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1701,Z2579⟩,⟨⟨(R Z576 u108 108),Z3613,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1246 121),(R Z4080 u107 107),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1947 70),(R Z2699 u100 100)⟩,⟨⟨(R u71 Z727 71),Z3829,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1388 32),(R Z2168 u122 122),Z2843⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3951,Z947,Z947⟩,(R u32 Z1541 32),(R u112 Z2418 112)⟩,⟨⟨Z442,Z3443,Z442,Z442⟩,⟨Z1105,Z4025,Z1105,Z1105⟩,Z1752,(R Z2618 u59 59)⟩,⟨⟨Z613,Z3661,Z613,Z613⟩,⟨(R Z1293 u58 58),(R Z4110 u100 100),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1993 71),Z2767⟩,⟨⟨(R u1 Z798 1),Z3866,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1417,(R u44 Z2238 44),Z2863⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3295,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z3971,Z986,Z986⟩,(R Z1582 u96 96),(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z474,Z3501,Z474,Z474⟩,⟨(R u71 Z1148 71),(R Z4043 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1822,Z2651⟩,⟨⟨(R u6 Z650 6),Z3733,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1330,(R Z4128 u107 107),Z1330,Z1330⟩,(R u112 Z2045 112),Z2791⟩,⟨⟨Z845,Z3897,Z845,Z845⟩,Z1457,Z2311,Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2904,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3903,Z858,Z858⟩,Z1466,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z303 71),(R u112 Z3304 112),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z3976,Z999,Z999⟩,(R u32 Z1592 32),(R u57 Z2502 57)⟩,⟨⟨Z484,Z3512,Z484,Z484⟩,⟨(R u71 Z1156 71),Z4048,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1879,Z2656⟩,⟨⟨(R u70 Z667 70),Z3749,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1345 u59 59),Z4134,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u57 Z2070 57),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z3921,Z892,Z892⟩,Z1491,(R u112 Z2359 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3339,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z3994,Z1048,Z1048⟩,(R u65 Z1675 65),Z2548⟩,⟨⟨Z538,Z3570,Z538,Z538⟩,⟨(R Z1214 u96 96),(R Z4067 u107 107),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u6 Z1920 6),Z2680⟩,⟨⟨(R u7 Z701 7),Z3810,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1376 32),Z4157,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u44 Z2128 44),(R Z2830 u53 53)⟩⟩,⟨⟨⟨Z161,Z3200,Z161,Z161⟩,⟨Z925,Z3940,Z925,Z925⟩,(R Z1529 u96 96),Z2394⟩,⟨⟨(R u65 Z411 65),Z3390,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1079,Z4012,Z1079,Z1079⟩,Z1724,(R Z2589 u122 122)⟩,⟨⟨Z586,Z3619,Z586,Z586⟩,⟨(R u121 Z1257 121),Z4086,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1958,Z2739⟩,⟨⟨Z739,Z3837,Z739,Z739⟩,(R u32 Z1393 32),Z2181,Z2849⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3246,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,Z3958,Z952,Z952⟩,Z1550,(R u112 Z2465 112)⟩,⟨⟨Z454,Z3469,Z454,Z454⟩,⟨(R u7 Z1120 7),Z4030,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1784,Z2633⟩,⟨⟨Z625,Z3690,Z625,Z625⟩,⟨Z1301,Z4116,Z1301,Z1301⟩,(R u71 Z2002 71),(R Z2777 u53 53)⟩,⟨⟨(R u1 Z811 1),Z3876,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1426 u96 96),Z2280,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2909,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3907,Z868,Z868⟩,(R Z1477 u125 125),(R Z2328 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3318,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z3980,Z1003,Z1003⟩,(R (R u32 Z1610 32) u64 64),(R u121 Z2519 121)⟩,⟨⟨Z503,Z3519,Z503,Z503⟩,⟨(R u32 Z1172 32),(R Z4053 u107 107),(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1884,Z2660⟩,⟨⟨(R u70 Z674 70),Z3773,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1349,Z4138,Z1349,Z1349⟩,(R u57 Z2078 57),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,Z3927,Z897,Z897⟩,(R u32 Z1496 32),Z2363⟩,⟨⟨(R u1 Z376 1),Z3357,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),Z3998,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1682 65),(R Z2563 u58 58)⟩,⟨⟨Z554,Z3577,Z554,Z554⟩,⟨(R u57 Z1225 57),(R Z4072 u53 53),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1925 6),Z2688⟩,⟨⟨Z709,Z3818,Z709,Z709⟩,⟨(R u32 Z1380 32),(R Z4161 u53 53),(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2148,Z2835⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z3207 u122 122) u125 125),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z931,Z3944,Z931,Z931⟩,Z1534,Z2399⟩,⟨⟨Z424,Z3412,Z424,Z424⟩,⟨(R u70 Z1093 70),Z4016,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1741 u100 100),Z2594⟩,⟨⟨Z596,Z3633,Z596,Z596⟩,⟨Z1263,(R Z4102 u100 100),Z1263,Z1263⟩,(R u7 Z1968 7),(R Z2750 u125 125)⟩,⟨⟨Z766,Z3854,Z766,Z766⟩,Z1404,(R u44 Z2225 44),Z2855⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3259 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z974,Z3962,Z974,Z974⟩,Z1572,(R u112 Z2475 112)⟩,⟨⟨Z463,Z3473,Z463,Z463⟩,⟨(R u7 Z1127 7),Z4034,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1800,(R Z2644 u123 123)⟩,⟨⟨Z633,Z3710,Z633,Z633⟩,⟨Z1312,Z4120,Z1312,Z1312⟩,Z2011,Z2783⟩,⟨⟨(R u65 Z828 65),Z3881,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1450 u61 61),(R Z2301 u61 61),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2927 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3911,Z875,Z875⟩,Z1481,Z2339⟩,⟨⟨Z315,Z3323,Z315,Z315⟩,⟨Z1032,Z3984,Z1032,Z1032⟩,Z1640,(R u121 Z2528 121)⟩,⟨⟨(R Z524 u107 107),Z3545,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u32 Z1181 32),(R Z4058 u53 53),(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1892,Z2664⟩,⟨⟨Z682,Z3780,Z682,Z682⟩,⟨Z1359,Z4149,Z1359,Z1359⟩,(R u121 Z2096 121),Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3178,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z3931,Z903,Z903⟩,Z1512,(R u112 Z2368 112)⟩,⟨⟨Z391,Z3376,Z391,Z391⟩,⟨(R u6 Z1065 6),Z4004,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,Z2570⟩,⟨⟨Z565,Z3593,Z565,Z565⟩,⟨(R u57 Z1232 57),Z4076,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1941 70),(R Z2696 u100 100)⟩,⟨⟨(R u71 Z721 71),Z3826,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1384,Z4165,Z1384,Z1384⟩,(R (R Z2164 u108 108) u122 122),Z2839⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3231,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z939,Z3948,Z939,Z939⟩,(R u32 Z1538 32),(R u112 Z2411 112)⟩,⟨⟨Z433,Z3425,Z433,Z433⟩,⟨(R u70 Z1100 70),Z4021,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1745 u100 100),Z2613⟩,⟨⟨Z609,Z3654,Z609,Z609⟩,⟨Z1280,(R Z4107 u100 100),Z1280,Z1280⟩,(R u7 Z1978 7),Z2764⟩,⟨⟨(R Z786 u96 96),Z3861,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1411,(R u44 Z2232 44),Z2859⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3291,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z3968,Z979,Z979⟩,Z1578,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z471,Z3495,Z471,Z471⟩,⟨(R u71 Z1142 71),Z4039,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1812,Z2648⟩,⟨⟨(R u6 Z644 6),Z3721,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1320 u122 122),(R Z4125 u107 107),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z2033 u48 48),Z2787⟩,⟨⟨(R u65 Z835 65),Z3885,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1454 u61 61),Z2306,Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2943 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z3917,Z882,Z882⟩,Z1486,(R Z2355 u48 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3331,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z3988,Z1039,Z1039⟩,(R u1 Z1659 1),Z2537⟩,⟨⟨Z528,Z3564,Z528,Z528⟩,⟨Z1196,Z4062,Z1196,Z1196⟩,Z1905,Z2674⟩,⟨⟨(R u7 Z694 7),Z3787,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1372 u123 123),(R Z4153 u53 53),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u121 Z2109 121),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z3935,Z916,Z916⟩,Z1517,Z2374⟩,⟨⟨(R u65 Z403 65),Z3384,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1073 6),Z4008,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,Z2580⟩,⟨⟨(R Z577 u108 108),Z3614,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1249 121),Z4081,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1949 70),Z2729⟩,⟨⟨(R u71 Z729 71),Z3830,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1389,(R (R Z2169 u108 108) u122 122),Z2844⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3235 u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z948,Z3952,Z948,Z948⟩,(R u32 Z1543 32),Z2422⟩,⟨⟨Z443,Z3445,Z443,Z443⟩,⟨Z1110,Z4026,Z1110,Z1110⟩,Z1754,(R Z2619 u59 59)⟩,⟨⟨Z616,Z3663,Z616,Z616⟩,⟨(R Z1294 u58 58),(R Z4111 u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1994 71),Z2768⟩,⟨⟨(R u1 Z802 1),Z3868,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1421,(R u44 Z2239 44),Z2869⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u112 Z3296 112),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z3972,Z987,Z987⟩,(R Z1583 u96 96),Z2488⟩,⟨⟨Z477,Z3505,Z477,Z477⟩,⟨(R u71 Z1150 71),Z4044,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,Z2652⟩,⟨⟨(R u6 Z651 6),Z3735,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1336,(R Z4129 u107 107),Z1336,Z1336⟩,(R u112 Z2051 112),Z2792⟩,⟨⟨Z847,Z3898,Z847,Z847⟩,Z1459,Z2313,Z2897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2906,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3904,Z860,Z860⟩,Z1468,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z308 71),(R u112 Z3307 112),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z3977,Z1000,Z1000⟩,(R u32 Z1601 32),(R u57 Z2503 57)⟩,⟨⟨Z490,Z3514,Z490,Z490⟩,⟨Z1158,Z4049,Z1158,Z1158⟩,Z1880,Z2657⟩,⟨⟨(R u70 Z668 70),Z3756,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1346 u59 59),(R Z4135 u53 53),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2072 57),Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3096,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z3922,Z894,Z894⟩,(R u32 Z1492 32),Z2360⟩,⟨⟨Z368,Z3341,Z368,Z368⟩,⟨(R Z1051 u69 69),(R Z3995 u107 107),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1676 65),Z2551⟩,⟨⟨(R u44 Z540 44),Z3572,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1216,Z4068,Z1216,Z1216⟩,(R u6 Z1921 6),Z2682⟩,⟨⟨(R u7 Z703 7),Z3811,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1377,(R Z4158 u53 53),Z1377,Z1377⟩,(R u44 Z2130 44),(R Z2832 u53 53)⟩⟩,⟨⟨⟨Z162,Z3204,Z162,Z162⟩,⟨Z926,Z3941,Z926,Z926⟩,(R Z1530 u96 96),Z2395⟩,⟨⟨(R u65 Z412 65),Z3405,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1086 70),Z4013,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1725,(R Z2591 u122 122)⟩,⟨⟨Z587,Z3620,Z587,Z587⟩,⟨(R u121 Z1258 121),Z4087,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1962 7),Z2745⟩,⟨⟨(R u32 Z745 32),Z3839,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1394 32),Z2183,Z2850⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3247,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z964,(R Z3959 u107 107),Z964,Z964⟩,Z1552,(R u112 Z2469 112)⟩,⟨⟨Z457,Z3470,Z457,Z457⟩,⟨(R u7 Z1122 7),Z4031,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1794 u100 100) u107 107),(R Z2641 u123 123)⟩,⟨⟨(R Z627 u69 69),Z3696,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1306,Z4117,Z1306,Z1306⟩,(R u71 Z2003 71),Z2780⟩,⟨⟨(R u65 Z821 65),Z3877,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1427 u96 96),Z2283,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2910,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z870,Z3908,Z870,Z870⟩,(R Z1478 u125 125),Z2329⟩,⟨⟨(R u71 Z312 71),Z3319,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z3981,Z1004,Z1004⟩,(R (R u32 Z1611 32) u64 64),(R u121 Z2522 121)⟩,⟨⟨Z506,Z3521,Z506,Z506⟩,⟨(R u32 Z1174 32),Z4054,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1886,Z2661⟩,⟨⟨(R u70 Z676 70),Z3775,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1350,Z4139,Z1350,Z1350⟩,(R u57 Z2080 57),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3928,Z898,Z898⟩,(R u32 Z1497 32),Z2365⟩,⟨⟨(R u1 Z377 1),Z3372,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z4001,Z1057,Z1057⟩,(R u65 Z1684 65),(R Z2565 u58 58)⟩,⟨⟨Z556,Z3579,Z556,Z556⟩,⟨(R u57 Z1226 57),Z4073,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),Z2691⟩,⟨⟨(R u71 Z714 71),Z3823,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u32 Z1381 32),Z4162,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2150,Z2836⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3209 u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z933,Z3945,Z933,Z933⟩,(R u32 Z1535 32),Z2401⟩,⟨⟨Z427,Z3413,Z427,Z427⟩,⟨(R u70 Z1095 70),Z4017,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1742 u100 100),Z2601⟩,⟨⟨Z599,Z3635,Z599,Z599⟩,⟨Z1269,(R (R Z4103 u100 100) u107 107),Z1269,Z1269⟩,(R u7 Z1974 7),(R Z2751 u125 125)⟩,⟨⟨(R u112 Z769 112),Z3858,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1405,(R u44 Z2226 44),Z2856⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3260 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z975,Z3965,Z975,Z975⟩,Z1573,(R u112 Z2477 112)⟩,⟨⟨Z466,Z3488,Z466,Z466⟩,⟨(R u7 Z1129 7),(R Z4036 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1803,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z635 6),Z3716,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1317 u122 122),Z4121,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2014,Z2784⟩,⟨⟨(R u65 Z830 65),Z3882,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1451 u61 61),(R Z2302 u61 61),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2928 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3912,Z876,Z876⟩,(R u32 Z1482 32),Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3325,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z3985,Z1034,Z1034⟩,(R u1 Z1644 1),(R u121 Z2529 121)⟩,⟨⟨(R Z525 u107 107),Z3546,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1186,Z4059,Z1186,Z1186⟩,Z1895,Z2665⟩,⟨⟨Z686,Z3783,Z686,Z686⟩,⟨Z1365,Z4150,Z1365,Z1365⟩,(R u121 Z2098 121),Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3932,Z905,Z905⟩,Z1513,(R u112 Z2369 112)⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),(R Z4005 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,Z2571⟩,⟨⟨Z574,Z3595,Z574,Z574⟩,⟨(R u57 Z1234 57),(R Z4078 u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),(R Z2697 u100 100)⟩,⟨⟨(R u71 Z723 71),Z3827,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u32 Z1386 32),Z4166,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R (R Z2166 u108 108) u122 122),Z2840⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z942,Z3949,Z942,Z942⟩,(R u32 Z1539 32),(R u112 Z2412 112)⟩,⟨⟨Z437,Z3434,Z437,Z437⟩,⟨(R u70 Z1102 70),(R Z4022 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,(R Z2615 u59 59)⟩,⟨⟨Z610,Z3656,Z610,Z610⟩,⟨(R Z1291 u58 58),(R (R Z4108 u53 53) u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1988 71),Z2765⟩,⟨⟨Z792,Z3862,Z792,Z792⟩,Z1415,(R u44 Z2233 44),Z2860⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3292,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,(R Z3969 u53 53),Z981,Z981⟩,Z1579,(R u112 Z2485 112)⟩,⟨⟨Z472,Z3498,Z472,Z472⟩,⟨(R u71 Z1144 71),Z4041,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u44 Z1814 44),Z2649⟩,⟨⟨(R u6 Z647 6),Z3722,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1321 u122 122),(R Z4126 u107 107),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u112 Z2039 112),Z2788⟩,⟨⟨(R u65 Z837 65),Z3886,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1455,Z2307,Z2892⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z2944 121),Z35,Z35⟩,⟨Z884,Z3918,Z884,Z884⟩,Z1487,(R u112 Z2356 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3333,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,(R Z3991 u100 100),Z1041,Z1041⟩,Z1661,Z2541⟩,⟨⟨(R u44 Z531 44),Z3566,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1202,Z4063,Z1202,Z1202⟩,(R u6 Z1912 6),Z2675⟩,⟨⟨(R u7 Z695 7),Z3789,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1373 u123 123),Z4154,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z2112 u107 107),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3184 u58 58) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z3936,Z919,Z919⟩,Z1525,Z2380⟩,⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z4009,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,Z2583⟩,⟨⟨(R Z578 u108 108),Z3615,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1251 121),Z4083,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1950 70),Z2730⟩,⟨⟨(R u71 Z730 71),Z3832,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1390,(R u44 Z2174 44),Z2845⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z949,(R Z3955 u100 100),Z949,Z949⟩,(R u32 Z1544 32),Z2424⟩,⟨⟨Z450,Z3446,Z450,Z450⟩,⟨(R u7 Z1113 7),(R Z4027 u53 53),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,Z2624⟩,⟨⟨Z618,Z3668,Z618,Z618⟩,⟨(R Z1295 u58 58),(R Z4112 u100 100),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1997 71),Z2770⟩,⟨⟨(R u1 Z804 1),Z3873,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1422 u96 96),(R u44 Z2243 44),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u112 Z3298 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z3973,Z992,Z992⟩,(R Z1584 u96 96),(R u57 Z2490 57)⟩,⟨⟨Z478,Z3508,Z478,Z478⟩,⟨(R u71 Z1152 71),Z4045,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1863,Z2653⟩,⟨⟨(R u6 Z653 6),Z3737,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1339,(R Z4130 u107 107),Z1339,Z1339⟩,(R Z2060 u100 100),Z2793⟩,⟨⟨Z849,Z3900,Z849,Z849⟩,Z1460,Z2315,Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3905,Z863,Z863⟩,Z1471,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z309 71),(R Z3312 u96 96),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z3978,Z1001,Z1001⟩,(R u32 Z1608 32),(R Z2511 u53 53)⟩,⟨⟨Z493,Z3515,Z493,Z493⟩,⟨Z1163,(R Z4051 u100 100),Z1163,Z1163⟩,Z1881,Z2658⟩,⟨⟨(R u70 Z670 70),Z3757,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1347 u59 59),Z4136,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2074 57),Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z895,Z3925,Z895,Z895⟩,(R u32 Z1493 32),Z2361⟩,⟨⟨(R u1 Z370 1),Z3351,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),(R Z3996 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1679 65),Z2554⟩,⟨⟨(R u44 Z543 44),Z3574,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1220 57),Z4070,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1923 6),Z2684⟩,⟨⟨(R u7 Z704 7),Z3816,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1378,(R Z4159 u53 53),Z1378,Z1378⟩,Z2135,Z2833⟩⟩,⟨⟨⟨Z163,(R (R Z3205 u122 122) u125 125),Z163,Z163⟩,⟨Z928,Z3942,Z928,Z928⟩,(R Z1531 u96 96),Z2396⟩,⟨⟨Z417,Z3408,Z417,Z417⟩,⟨(R u70 Z1089 70),Z4014,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1727,(R Z2592 u122 122)⟩,⟨⟨Z590,Z3623,Z590,Z590⟩,⟨(R u121 Z1260 121),Z4088,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1965 7),(R Z2747 u125 125)⟩,⟨⟨(R u32 Z751 32),Z3840,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1395,Z2185,Z2853⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3257,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z972,(R Z3960 u107 107),Z972,Z972⟩,Z1553,(R u112 Z2470 112)⟩,⟨⟨Z459,Z3471,Z459,Z459⟩,⟨(R u7 Z1124 7),Z4032,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1796 u100 100) u107 107),(R Z2642 u123 123)⟩,⟨⟨(R Z628 u69 69),Z3707,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,(R Z4118 u53 53),Z1307,Z1307⟩,(R u71 Z2004 71),Z2781⟩,⟨⟨(R u65 Z824 65),Z3879,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1428,(R Z2297 u61 61),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2911,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3909,Z872,Z872⟩,(R Z1479 u125 125),Z2335⟩,⟨⟨(R u71 Z313 71),Z3320,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3982,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R (R u32 Z1612 32) u64 64),(R u121 Z2523 121)⟩,⟨⟨Z512,Z3524,Z512,Z512⟩,⟨Z1176,Z4056,Z1176,Z1176⟩,Z1889,Z2662⟩,⟨⟨(R u70 Z677 70),Z3776,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1353,Z4147,Z1353,Z1353⟩,(R u57 Z2081 57),Z2805⟩⟩,⟨⟨⟨Z88,(R (R Z3104 u108 108) u122 122),Z88,Z88⟩,⟨Z900,(R Z3929 u53 53),Z900,Z900⟩,Z1499,(R u112 Z2366 112)⟩,⟨⟨(R u1 Z379 1),Z3373,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z4002,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1685 65),(R Z2567 u58 58)⟩,⟨⟨Z558,Z3589,Z558,Z558⟩,⟨(R u57 Z1229 57),Z4074,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1938 70),(R Z2694 u100 100)⟩,⟨⟨(R u71 Z717 71),Z3824,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1382 32),Z4163,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2152,Z2837⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3210 u122 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z935,Z3946,Z935,Z935⟩,(R u32 Z1536 32),(R Z2404 u48 48)⟩,⟨⟨Z428,Z3415,Z428,Z428⟩,⟨(R u70 Z1097 70),Z4018,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1743 u100 100),Z2607⟩,⟨⟨(R Z601 u5 5),Z3641,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,(R Z4104 u100 100),Z1274,Z1274⟩,(R u7 Z1976 7),(R Z2752 u125 125)⟩,⟨⟨(R u112 Z772 112),Z3859,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1409,(R u44 Z2227 44),Z2857⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3261 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z976,Z3966,Z976,Z976⟩,Z1575,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z468,Z3489,Z468,Z468⟩,⟨(R u7 Z1130 7),Z4037,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u44 Z1804 44),(R Z2646 u123 123)⟩,⟨⟨(R u6 Z638 6),Z3718,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1318 u122 122),Z4122,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2017,Z2785⟩,⟨⟨(R u65 Z832 65),Z3883,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1452 u61 61),Z2303,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,(R Z3915 u100 100),Z878,Z878⟩,(R u32 Z1483 32),Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3327,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3986,Z1035,Z1035⟩,(R u1 Z1647 1),(R u121 Z2531 121)⟩,⟨⟨(R Z526 u107 107),Z3550,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1190,Z4060,Z1190,Z1190⟩,(R Z1900 u69 69),Z2666⟩,⟨⟨(R u7 Z688 7),Z3784,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1370 u123 123),Z4151,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u121 Z2100 121),Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z3933,Z907,Z907⟩,Z1514,(R u112 Z2371 112)⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),(R Z4006 u53 53),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1699,Z2573⟩,⟨⟨(R Z575 u108 108),Z3596,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1235 57),Z4079,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),(R Z2698 u100 100)⟩,⟨⟨(R u71 Z726 71),Z3828,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u32 Z1387 32),Z4167,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R (R Z2167 u108 108) u122 122),Z2841⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z945,Z3950,Z945,Z945⟩,(R u32 Z1540 32),(R u112 Z2416 112)⟩,⟨⟨Z440,Z3441,Z440,Z440⟩,⟨(R u70 Z1103 70),Z4023,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,(R Z2616 u59 59)⟩,⟨⟨Z612,Z3658,Z612,Z612⟩,⟨(R Z1292 u58 58),(R Z4109 u100 100),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1991 71),Z2766⟩,⟨⟨(R u1 Z795 1),Z3864,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1416,(R u44 Z2237 44),Z2862⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u112 Z3293 112),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,(R Z3970 u53 53),Z984,Z984⟩,(R Z1581 u96 96),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z473,Z3500,Z473,Z473⟩,⟨(R u71 Z1146 71),Z4042,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1817 44),Z2650⟩,⟨⟨(R u6 Z648 6),Z3726,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1322,(R (R Z4127 u53 53) u107 107),Z1322,Z1322⟩,Z2040,Z2790⟩,⟨⟨Z840,Z3896,Z840,Z840⟩,Z1456,Z2309,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,(R Z3919 u107 107),Z886,Z886⟩,Z1488,(R u112 Z2357 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3335,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,(R Z3992 u100 100),Z1043,Z1043⟩,(R u65 Z1670 65),Z2542⟩,⟨⟨Z532,Z3568,Z532,Z532⟩,⟨(R Z1210 u96 96),(R Z4065 u100 100),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1915 6),Z2677⟩,⟨⟨(R u7 Z697 7),Z3791,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1374 u123 123),Z4155,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2117,Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3198,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3937,Z921,Z921⟩,Z1526,Z2382⟩,⟨⟨(R u65 Z408 65),Z3386,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),Z4010,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,Z2586⟩,⟨⟨(R Z579 u108 108),Z3616,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1252 121),Z4084,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1951 70),Z2736⟩,⟨⟨(R u71 Z732 71),Z3833,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1391,(R u44 Z2175 44),Z2846⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3237 u59 59) u61 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z950,(R Z3956 u100 100),Z950,Z950⟩,Z1547,(R Z2434 u107 107)⟩,⟨⟨Z451,Z3447,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4028,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2627⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,⟨Z1296,(R Z4113 u107 107),Z1296,Z1296⟩,(R u71 Z1999 71),Z2771⟩,⟨⟨(R u1 Z806 1),Z3874,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1423 u96 96),(R (R u44 Z2249 44) u48 48),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3301,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z993,Z3974,Z993,Z993⟩,(R Z1585 u96 96),(R u57 Z2496 57)⟩,⟨⟨Z480,Z3509,Z480,Z480⟩,⟨(R u71 Z1153 71),Z4046,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1875 u5 5) u53 53),Z2654⟩,⟨⟨(R u70 Z661 70),Z3739,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1343,(R Z4131 u107 107),Z1343,Z1343⟩,Z2064,Z2794⟩,⟨⟨Z854,Z3901,Z854,Z854⟩,Z1462,Z2317,Z2902⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
