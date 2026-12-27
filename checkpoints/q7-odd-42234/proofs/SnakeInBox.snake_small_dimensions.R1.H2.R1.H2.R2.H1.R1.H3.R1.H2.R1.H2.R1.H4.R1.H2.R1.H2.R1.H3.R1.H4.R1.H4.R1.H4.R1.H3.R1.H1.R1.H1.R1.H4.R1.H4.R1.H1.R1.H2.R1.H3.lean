import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s2304186 : Store4 := (node (node (node (node (node (lf 1335443) (lf 104466155389082) (lf 9371954918370892693662) (lf 123159664394326)) (node (lf 120409073868947) (lf 13356277955) (lf 136904835670185) (lf 120409073868947)) (node (lf 127005875298467) (lf 990906280989769924) (lf 8523726942) (lf 127005875298467)) (node (lf 97318457409704) (lf 119311441666201) (lf 2080894) (lf 97318457409704))) (node (node (lf 13825851550) (lf 1135011022429847708) (lf 9445746397715736690848) (lf 139653010145376)) (node (lf 4228112407) (lf 1468220762757857351) (lf 1957999) (lf 4228112407)) (node (lf 8560118009301034123400) (lf 8781650092566125297862) (lf 141304358772929) (lf 8560118009301034123400)) (node (lf 105015642742935) (lf 122060556427418) (lf 105564391079976) (lf 105015642742935))) (node (node (lf 118208171548823) (lf 106115691405471) (lf 131407277777063) (lf 118208171548823)) (node (lf 1297071879269629976) (lf 468422745127460934) (lf 1144045712696983726) (lf 1297071879269629976)) (node (lf 1053944579064422562) (lf 753752) (lf 3277079) (lf 1053944579064422562)) (node (lf 4362543129) (lf 1135030266232406172) (lf 126456051843126) (lf 4362543129))) (node (node (lf 119309428007063) (lf 1581121) (lf 7047258185) (lf 119309428007063)) (node (lf 94569275629730) (lf 129206509478091) (lf 17249018073) (lf 94569275629730)) (node (lf 12819243183) (lf 66526963769431) (lf 3252619) (lf 12819243183)) (node (lf 136902151184537) (lf 123710025195679) (lf 119859653066816) (lf 136902151184537)))) (node (node (node (lf 110512261243017) (lf 8389107771) (lf 436900847076180048) (lf 136353804124246)) (node (lf 10537361557) (lf 112713432342723) (lf 1117020816129196200) (lf 10537361557)) (node (lf 1035927981531660455) (lf 6375989319) (lf 141304358887615) (lf 1035927981531660455)) (node (lf 450611) (lf 136904298930329) (lf 105563317338136) (lf 450611))) (node (node (lf 84672462880915) (lf 69823350956091) (lf 7181492323) (lf 138553766936676)) (node (lf 10805829783) (lf 118211393167559) (lf 8523735119) (lf 10805829783)) (node (lf 102816082665643) (lf 114912858317001) (lf 1157564759124410592) (lf 102816082665643)) (node (lf 855785096552431766) (lf 6510321755) (lf 123156577386536) (lf 855785096552431766))) (node (node (lf 118209782210711) (lf 140200686117047) (lf 127558852591782) (lf 118209782210711)) (node (lf 864779649745649816) (lf 114912455614601) (lf 909361) (lf 864779649745649816)) (node (lf 11879686309) (lf 396364601467912214) (lf 3227943) (lf 11879686309)) (node (lf 8120639513) (lf 69825498701911) (lf 105565599039546) (lf 8120639513))) (node (node (lf 7969822190145161576584) (lf 292768064398032928) (lf 57731139051561) (lf 7969822190145161576584)) (node (lf 1368103) (lf 120410416439491) (lf 16711884985) (lf 1368103)) (node (lf 16040452267) (lf 6510288969) (lf 1490998) (lf 16040452267)) (node (lf 1116998273120665752) (lf 140202833862863) (lf 128655746220096) (lf 1116998273120665752)))) (node (node (node (lf 1417373) (lf 139101174472891) (lf 123710025179297) (lf 128657491050586)) (node (lf 12684861589) (lf 112163609419970) (lf 15973834954) (lf 12684861589)) (node (lf 128104447402149) (lf 14966989007) (lf 140754602934462) (lf 128104447402149)) (node (lf 4026990642) (lf 1794139) (lf 125354526933016) (lf 4026990642))) (node (node (lf 1237015) (lf 69823216705591) (lf 128108474179749) (lf 138553901154406)) (node (lf 12819095707) (lf 127007486173379) (lf 140203773485287) (lf 12819095707)) (node (lf 129205167038635) (lf 123159329751244) (lf 1157563659344150720) (lf 129205167038635)) (node (lf 3825655849) (lf 123709890977997) (lf 136350717116456) (lf 3825655849))) (node (node (lf 1253401) (lf 105015911309471) (lf 7047274597) (lf 1253401)) (node (lf 11208532131) (lf 128106595131529) (lf 679987) (lf 11208532131)) (node (lf 1433647) (lf 118761685827734) (lf 3309873) (lf 1433647)) (node (lf 106115288719529) (lf 69825364451407) (lf 125356808634426) (lf 106115288719529))) (node (node (lf 102815008792731) (lf 141300197728417) (lf 128108608659657) (lf 102815008792731)) (node (lf 96218610196643) (lf 1053955576194228418) (lf 2072701) (lf 96218610196643)) (node (lf 8781505959783715651750) (lf 5973286937) (lf 1753174) (lf 8781505959783715651750)) (node (lf 279256166205636634) (lf 122610245099679) (lf 123158724870216) (lf 279256166205636634)))) (node (node (node (lf 148439304618014) (lf 139101174472861) (lf 9445746397716005191888) (lf 126458870415456)) (node (lf 1302559) (lf 125358017413317) (lf 130857655943338) (lf 1302559)) (node (lf 128104984289417) (lf 16040714443) (lf 141304359002337) (lf 128104984289417)) (node (lf 1499191) (lf 121510733373595) (lf 138548666662936) (lf 1499191))) (node (node (lf 87421443301523) (lf 69823216672799) (lf 495453140528414758) (lf 139653681234026)) (node (lf 14966841503) (lf 1035941177416278210) (lf 140203773485231) (lf 14966841503)) (node (lf 129205167022243) (lf 6107619411) (lf 3260687) (lf 129205167022243)) (node (lf 35737953558553) (lf 139103053766813) (lf 109963377180726) (lf 35737953558553))) (node (node (lf 48382269980697) (lf 140200551833775) (lf 7047274569) (lf 48382269980697)) (node (lf 95119098552483) (lf 8560262142083443769480) (lf 2072805) (lf 95119098552483)) (node (lf 7449468967) (lf 6510288983) (lf 3178833) (lf 7449468967)) (node (lf 136901614297257) (lf 105784551419033653416149022) (lf 138550948364346) (lf 136901614297257))) (node (node (lf 120409073885339) (lf 9445602264933595545760) (lf 128108608430249) (lf 120409073885339)) (node (lf 127005338443943) (lf 14832738507) (lf 141304224522429) (lf 127005338443943)) (node (lf 97318524526761) (lf 123709622509769) (lf 1884262) (lf 97318524526761)) (node (lf 104466222637226) (lf 140202699579551) (lf 136352864600136) (lf 104466222637226))))) (node (node (node (node (lf 1597587) (lf 1548349) (lf 1843297) (lf 125358687682646)) (node (lf 837756402579759250) (lf 13624713411) (lf 1117020816129425608) (lf 837756402579759250)) (node (lf 127005875364007) (lf 5436465223) (lf 8523726910) (lf 127005875364007)) (node (lf 105564995961004) (lf 136903762043033) (lf 92369177608216) (lf 105564995961004))) (node (node (lf 10134659219) (lf 1135012671898615964) (lf 9445746396616225063072) (lf 126459138850916)) (node (lf 6375596055) (lf 113812943986883) (lf 7449960551) (lf 6375596055)) (node (lf 8560118009301034107016) (lf 1712209) (lf 141304224751841) (lf 8560118009301034107016)) (node (lf 104465954168998) (lf 120960977551514) (lf 109962437656616) (lf 104465954168998))) (node (node (lf 118209782161559) (lf 140200686117051) (lf 131407143297191) (lf 118209782161559)) (node (lf 106113677910169) (lf 119310502125765) (lf 1076488969238724782) (lf 106113677910169)) (node (lf 11879686315) (lf 1761367) (lf 3277083) (lf 11879686315)) (node (lf 8120705081) (lf 1826911) (lf 128655075131446) (lf 8120705081))) (node (node (lf 119309428007061) (lf 35738356260897) (lf 7047258153) (lf 119309428007061)) (node (lf 125355601207458) (lf 120410282221763) (lf 17249018041) (lf 125355601207458)) (node (lf 16040468655) (lf 66526426882121) (lf 3187075) (lf 16040468655)) (node (lf 136901614182553) (lf 123710025162959) (lf 123158187999296) (lf 136901614182553)))) (node (node (node (lf 11275534473) (lf 8389140541) (lf 436900847076180000) (lf 138552827412566)) (node (lf 12684861595) (lf 125907571876035) (lf 1117020815994978472) (lf 12684861595)) (node (lf 1035927981531652258) (lf 7449862223) (lf 141304358756543) (lf 1035927981531652258)) (node (lf 483379) (lf 136903761928345) (lf 109961363914776) (lf 483379))) (node (node (lf 86321931657363) (lf 69823350956087) (lf 6980149346) (lf 139653278580836)) (node (lf 12819112095) (lf 127007486189767) (lf 8523735087) (lf 12819112095)) (node (lf 129204361732267) (lf 123709085573321) (lf 1157564759124410560) (lf 129204361732267)) (node (lf 104465886920854) (lf 68725987057755) (lf 125355600674856) (lf 104465886920854))) (node (node (lf 819742003801809042) (lf 140200686117039) (lf 1071984270166769830) (lf 819742003801809042)) (node (lf 1008894837821505688) (lf 128107668906183) (lf 60480119504944) (lf 1008894837821505688)) (node (lf 12685025453) (lf 122609976533143) (lf 3309863) (lf 12685025453)) (node (lf 35737953443865) (lf 69825498701903) (lf 109963645616186) (lf 35737953443865))) (node (node (lf 7969822190145161560200) (lf 292766964886405152) (lf 8121032777) (lf 7969822190145161560200)) (node (lf 56628540153895) (lf 129206509461699) (lf 141303956185305) (lf 56628540153895)) (node (lf 12819226791) (lf 8120967257) (lf 1523770) (lf 12819226791)) (node (lf 1531963) (lf 140202833862815) (lf 136352327729216) (lf 1531963)))) (node (node (node (lf 1679517) (lf 139100906021037) (lf 123710025113761) (lf 136354072559706)) (node (lf 14832345237) (lf 1026932878649893058) (lf 15973834922) (lf 14832345237)) (node (lf 128104984289447) (lf 16040730831) (lf 1153061708313116862) (lf 128104984289447)) (node (lf 458802) (lf 423388948615282714) (lf 126454038577176) (lf 458802))) (node (node (lf 47832447000599) (lf 69823216705583) (lf 127558718357668) (lf 139653412798566)) (node (lf 14966579355) (lf 127008023044291) (lf 131407411994831) (lf 14966579355)) (node (lf 102816082649251) (lf 123159329751240) (lf 3350935) (lf 102816082649251)) (node (lf 3825655833) (lf 139103322218715) (lf 138549740404776) (lf 3825655833))) (node (node (lf 48932092846103) (lf 140200551866551) (lf 66527500755045) (lf 48932092846103)) (node (lf 11476967587) (lf 128107668971721) (lf 6577340466) (lf 11476967587)) (node (lf 3288719403) (lf 999917878962077846) (lf 3277119) (lf 3288719403)) (node (lf 106115288719513) (lf 69825364451359) (lf 126456320278586) (lf 106115288719513))) (node (node (lf 120407194837147) (lf 141300197695649) (lf 128108608659625) (lf 120407194837147)) (node (lf 100616656707747) (lf 1053962173398221003) (lf 8389361724) (lf 100616656707747)) (node (lf 1450033) (lf 8120901657) (lf 1785946) (lf 1450033)) (node (lf 105016045559963) (lf 140202699612367) (lf 125357748158536) (lf 105016045559963)))) (node (node (node (lf 1433759) (lf 864795044787617948) (lf 8302034753247350751392) (lf 128657893703776)) (node (lf 2214846491) (lf 1630279) (lf 876645) (lf 2214846491)) (node (lf 6789194545579406164104) (lf 14966972615) (lf 141304359002305) (lf 6789194545579406164104)) (node (lf 279253966913945638) (lf 122610245001371) (lf 139648178307096) (lf 279253966913945638))) (node (node (lf 100615582834835) (lf 96111964126363120197550110) (lf 4058752127208773959718) (lf 138555109113976)) (node (lf 8191210140627843104918) (lf 1035945575865450695) (lf 140203773452495) (lf 8191210140627843104918)) (node (lf 837765199746654370) (lf 6174736466) (lf 3293455) (lf 837765199746654370)) (node (lf 66524816023607) (lf 139103322218701) (lf 117659958689846) (lf 66524816023607))) (node (node (lf 88520954929289) (lf 140200551833759) (lf 7047274537) (lf 88520954929289)) (node (lf 125905424130211) (lf 8560262142083443753096) (lf 16913465572) (lf 125905424130211)) (node (lf 7449600047) (lf 5973401673) (lf 3318163) (lf 7449600047)) (node (lf 136901614297241) (lf 123710025195735) (lf 139650460008506) (lf 136901614297241))) (node (node (lf 102815008776339) (lf 9445602264933595480224) (lf 136904835899593) (lf 102815008776339)) (node (lf 127005875314855) (lf 14027432133) (lf 140754468700348) (lf 127005875314855)) (node (lf 106114751783085) (lf 136904298930391) (lf 1917034) (lf 106114751783085)) (node (lf 104466222637210) (lf 9371954918371161194702) (lf 138551887888456) (lf 104466222637210))))) (node (node (node (node (lf 1597603) (lf 4362575931) (lf 53332690051153) (lf 126458199326806)) (node (lf 981871590655615122) (lf 13624729795) (lf 1117020816129425576) (lf 981871590655615122)) (node (lf 819750800968704162) (lf 6376005711) (lf 8523595838) (lf 819750800968704162)) (node (lf 105564995961000) (lf 136904298930377) (lf 100065759117336) (lf 105564995961000))) (node (node (lf 10403094675) (lf 1564735) (lf 6913040483) (lf 128658162139236)) (node (lf 6375858207) (lf 118210990497987) (lf 8523735147) (lf 6375858207)) (node (lf 1400875) (lf 6510223433) (lf 141304224555201) (lf 1400875)) (node (lf 104465954168982) (lf 122060489179290) (lf 117659019165736) (lf 104465954168982))) (node (node (lf 118208171532435) (lf 106115691372719) (lf 130857454854342) (lf 118208171532435)) (node (lf 123708011454621) (lf 128106595147973) (lf 1144045712696787118) (lf 123708011454621)) (node (lf 11611234469) (lf 423386749323591750) (lf 3277089) (lf 11611234469)) (node (lf 3825541145) (lf 53332690034775) (lf 136351656640566) (lf 3825541145))) (node (node (lf 7969714099905612644488) (lf 292768064666533936) (lf 66527500738633) (lf 7969714099905612644488)) (node (lf 125355869642914) (lf 129206375243971) (lf 16712016089) (lf 125355869642914)) (node (lf 11745452199) (lf 48934106505241) (lf 1245208) (lf 11745452199)) (node (lf 1116998273120780456) (lf 140202833862871) (lf 125357211287616) (lf 1116998273120780456)))) (node (node (node (lf 13423018121) (lf 106115557187757) (lf 436900846807679008) (lf 139652339056726)) (node (lf 14832345243) (lf 125907840311491) (lf 1925227) (lf 14832345243)) (node (lf 1384489) (lf 14027448523) (lf 140754603065566) (lf 1384489)) (node (lf 3959873587) (lf 1117015867454570696) (lf 117657945423896) (lf 3959873587))) (node (node (lf 10470203538) (lf 69823350956079) (lf 15638241477) (lf 128658296356966)) (node (lf 14966595743) (lf 127008023060679) (lf 69826438324327) (lf 14966595743)) (node (lf 102815948431523) (lf 123709085556937) (lf 1157564759124213952) (lf 102815948431523)) (node (lf 1515577) (lf 8389369947) (lf 126455112319016) (lf 1515577))) (node (node (lf 963857191877664914) (lf 140200686117023) (lf 130857387475110) (lf 963857191877664914)) (node (lf 1008911880453079196) (lf 128107132035269) (lf 811091) (lf 1008911880453079196)) (node (lf 12684992677) (lf 122060287959238) (lf 3260715) (lf 12684992677)) (node (lf 66524816023593) (lf 69825498701855) (lf 117660227125306) (lf 66524816023593))) (node (node (lf 1269787) (lf 141300197744829) (lf 8121032745) (lf 1269787)) (node (lf 1324087980348211239) (lf 129207314800843) (lf 141303956185273) (lf 1324087980348211239)) (node (lf 16040452263) (lf 6510288921) (lf 1572928) (lf 16040452263)) (node (lf 2287666513556575436826) (lf 122610245099727) (lf 138551351017536) (lf 2287666513556575436826)))) (node (node (node (lf 1679533) (lf 139100906021021) (lf 141302345474265) (lf 138553095848026)) (node (lf 14832607389) (lf 125357748953282) (lf 130857655943338) (lf 14832607389)) (node (lf 128105521160359) (lf 13893198023) (lf 140203706269886) (lf 128105521160359)) (node (lf 491570) (lf 122610379350219) (lf 128653061865496) (lf 491570))) (node (node (lf 1252030385236410391) (lf 69823216705567) (lf 1892455) (lf 136355146301546)) (node (lf 12819095703) (lf 127008023109831) (lf 131407411994799) (lf 12819095703)) (node (lf 129204361715875) (lf 712787) (lf 3162383) (lf 129204361715875)) (node (lf 8120639543) (lf 123709890977949) (lf 102266795671606) (lf 8120639543))) (node (node (lf 396347555681869846) (lf 140200551866543) (lf 57731273498665) (lf 396347555681869846)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 2072825) (lf 11476983971)) (node (lf 4228259887) (lf 122060220711062) (lf 3227975) (lf 4228259887)) (node (lf 136902151184567) (lf 69825364418639) (lf 128655343566906) (lf 136902151184567))) (node (node (lf 102814874558611) (lf 7121298999747529801888) (lf 136904835915977) (lf 102814874558611)) (node (lf 127004935774371) (lf 14027432139) (lf 17249050845) (lf 127004935774371)) (node (lf 4362477609) (lf 66526963769417) (lf 1835104) (lf 4362477609)) (node (lf 103916399583387) (lf 140202699612319) (lf 126457259802696) (lf 103916399583387)))) (node (node (node (lf 1695903) (lf 1135012671898730668) (lf 9445746397716005191840) (lf 136354475212896)) (node (lf 4228128799) (lf 56630151028807) (lf 1024107) (lf 4228128799)) (node (lf 8560118009301034123428) (lf 16040714439) (lf 141304358969569) (lf 8560118009301034123428)) (node (lf 279253966913945622) (lf 122060556427466) (lf 100066832859176) (lf 279253966913945622))) (node (node (lf 118207768879251) (lf 106115691405495) (lf 495453140528185382) (lf 139654620758136)) (node (lf 1318945) (lf 1035945575865442498) (lf 140203773452463) (lf 1318945)) (node (lf 1053937981860438178) (lf 6174736466) (lf 3326223) (lf 1053937981860438178)) (node (lf 66524279136281) (lf 139103322218653) (lf 123157516910646) (lf 66524279136281))) (node (node (lf 119307817394327) (lf 7084410014100092207262) (lf 66527500754985) (lf 119307817394327)) (node (lf 125905692565667) (lf 113813212455107) (lf 2039929) (lf 125905692565667)) (node (lf 11879702699) (lf 8120901719) (lf 3342687) (lf 11879702699)) (node (lf 106115288604825) (lf 123710025195727) (lf 109964048269376) (lf 106115288604825))) (node (node (lf 120407194820755) (lf 9445602264933327044768) (lf 136904835899561) (lf 120407194820755)) (node (lf 100617059360931) (lf 14832771277) (lf 2089087) (lf 100617059360931)) (node (lf 106114751783081) (lf 123709622509721) (lf 2031736) (lf 106114751783081)) (node (lf 855787295844155546) (lf 8265145767599913156766) (lf 139651399532616) (lf 855787295844155546))))) (node (node (node (node (lf 13020446866) (lf 68723839311931) (lf 53332690018385) (lf 128657222615126)) (node (lf 10805813403) (lf 111063963566275) (lf 1049465172316979368) (lf 10805813403)) (node (lf 1035923583082487970) (lf 7449747535) (lf 141304358887647) (lf 1035923583082487970)) (node (lf 105564995944616) (lf 123709622395033) (lf 102264782405656) (lf 105564995944616))) (node (node (lf 10403111059) (lf 35738356244535) (lf 7181475939) (lf 136354743648356)) (node (lf 10805829787) (lf 127007083520195) (lf 8523735143) (lf 10805829787)) (node (lf 163834346455083) (lf 1513262256791076936) (lf 141303956119745) (lf 163834346455083)) (node (lf 101167352037526) (lf 1810525) (lf 119858042454056) (lf 101167352037526))) (node (node (lf 118209782145171) (lf 106115691372703) (lf 130857454854310) (lf 118209782145171)) (node (lf 123708011454617) (lf 110514274869385) (lf 1144045712428351662) (lf 123708011454617)) (node (lf 12684992683) (lf 423386749323591702) (lf 3162407) (lf 12684992683)) (node (lf 8120639529) (lf 69825498701915) (lf 138550679928886) (lf 8120639529))) (node (node (lf 7969822186296669536392) (lf 292768064666533920) (lf 66527500738601) (lf 7969822186296669536392)) (node (lf 125355869667493) (lf 129207314784459) (lf 16712016057) (lf 125355869667493)) (node (lf 12819226795) (lf 66526426882073) (lf 1376296) (lf 12819226795)) (node (lf 1116994424628641944) (lf 123710025162911) (lf 126456722931776) (lf 1116994424628641944)))) (node (node (node (lf 13423149193) (lf 106115557187741) (lf 436899747296051232) (lf 123159932829786)) (node (lf 10805813397) (lf 125907840344261) (lf 131407411765419) (lf 10805813397)) (node (lf 57178363133993) (lf 14027448519) (lf 140754603065534) (lf 57178363133993)) (node (lf 4026990642) (lf 1117015867454455960) (lf 123155503644696) (lf 4026990642))) (node (node (lf 10470228117) (lf 69823350956063) (lf 15638241445) (lf 136354877866086)) (node (lf 10671579287) (lf 118211393151171) (lf 69826438291535) (lf 10671579287)) (node (lf 129204227498147) (lf 114912791199944) (lf 1157564758855778496) (lf 129204227498147)) (node (lf 4362543159) (lf 8389402717) (lf 128654135607336) (lf 4362543159))) (node (node (lf 963870386419851410) (lf 105015911309487) (lf 1908841) (lf 963870386419851410)) (node (lf 1008911880453079192) (lf 128107668906181) (lf 811059) (lf 1008911880453079192)) (node (lf 846773498580123812) (lf 122060287959190) (lf 3178801) (lf 846773498580123812)) (node (lf 66524816023577) (lf 69825364451415) (lf 123157785346106) (lf 66524816023577))) (node (node (lf 155037179559963) (lf 141300197728441) (lf 136904835916005) (lf 155037179559963)) (node (lf 1324114368627277863) (lf 129207314768067) (lf 1153058409375531192) (lf 1324114368627277863)) (node (lf 16040583343) (lf 8120901705) (lf 1638472) (lf 16040583343)) (node (lf 279256166205636650) (lf 140202699612375) (lf 117661166649416) (lf 279256166205636650)))) (node (node (node (lf 13691617436) (lf 139101174472877) (lf 141302345474209) (lf 125359358771296)) (node (lf 8117414157133615939732) (lf 125358017388738) (lf 15772237994) (lf 8117414157133615939732)) (node (lf 128104447402121) (lf 14966972619) (lf 141304359002361) (lf 128104447402121)) (node (lf 491576) (lf 122610379350171) (lf 136349643374616) (lf 491576))) (node (node (lf 1252047977422454807) (lf 69823216672815) (lf 495453140528414790) (lf 138554169589866)) (node (lf 14966579351) (lf 963883583378350274) (lf 140203773485263) (lf 14966579351)) (node (lf 129205167055019) (lf 745555) (lf 3244303) (lf 129205167055019)) (node (lf 35737953558569) (lf 139103053766861) (lf 105565330604086) (lf 35737953558569))) (node (node (lf 48382269923350) (lf 140200551866527) (lf 8121032807) (lf 48382269923350)) (node (lf 93469629776035) (lf 8560262138234951729288) (lf 2040037) (lf 93469629776035)) (node (lf 4228243495) (lf 1777753) (lf 3293511) (lf 4228243495)) (node (lf 101717107875993) (lf 69825364418591) (lf 136351925076026) (lf 101717107875993))) (node (node (lf 120407060603027) (lf 9445602264933595545776) (lf 136904835915945) (lf 120407060603027)) (node (lf 100617059377319) (lf 13758980293) (lf 17249050813) (lf 100617059377319)) (node (lf 1369129474381430824) (lf 66526963769369) (lf 1867876) (lf 1369129474381430824)) (node (lf 105015911211163) (lf 140202699579599) (lf 128656283091016) (lf 105015911211163)))) (node (node (node (lf 1695919) (lf 1135012671898730652) (lf 9445746397716005126304) (lf 138553498501216)) (node (lf 6375612447) (lf 56630687899719) (lf 1024101) (lf 6375612447)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 141304358969537) (lf 8560118005452542083208)) (node (lf 101717107859607) (lf 999920078253801626) (lf 102265856147496) (lf 101717107859607))) (node (node (lf 100615985504407) (lf 106115691405487) (lf 131407277777095) (lf 139654889193596)) (node (lf 53330676293657) (lf 1646665) (lf 1144045712696983758) (lf 53330676293657)) (node (lf 1053944578930204834) (lf 720978) (lf 3227927) (lf 1053944578930204834)) (node (lf 4362543145) (lf 1135028616763637916) (lf 125356540198966) (lf 4362543145))) (node (node (lf 119307280507017) (lf 9371810785588483047582) (lf 8121032805) (lf 119307280507017)) (node (lf 125905692598437) (lf 120410416455883) (lf 17249018089) (lf 125905692598437)) (node (lf 11879702695) (lf 5973401625) (lf 3285391) (lf 11879702695)) (node (lf 136902151184553) (lf 140202833862875) (lf 117660629778496) (lf 136902151184553))) (node (node (lf 120409073901723) (lf 9445602263833815416992) (lf 128108474212521) (lf 120409073901723)) (node (lf 127005338427555) (lf 14832738501) (lf 69826438225983) (lf 127005338427555)) (node (lf 106114751766697) (lf 136903762043081) (lf 2064508) (lf 106114751766697)) (node (lf 103366643761306) (lf 9371954918371161194654) (lf 119861129461846) (lf 103366643761306))))))
set_option maxRecDepth 524288 in
private def p2304186 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c23d3c16902da035a3d2c0ff08991e8e2e285d70f3618f23d0c13909251bee18b84908b6b10a437d43bd8b6a14143cd83bc8f3f1e6c38485c28f3b02cc04145b58b9214f42da479b84621412231c31f098e0ffe00d840087f70ffc00e83fa839702dc02641b988c611b431341b7836e16740dc8582836f072c0db85848f33127424f86248f2f011c0d247958026020a2b0c0d30ac11e4e2df81db0b211a860c581bf031d199e11381b704c9158e17782868ac30514070455f831a089c0db86668ab70d6c3894557847a1a8200cc55b0031151e2ad85568a73157c29c453f8ac214fa29dc5630a8d006629d80188a7314e400c430789460c1a3b8c1e30ee11da60f187688e9f074c3a746e78a4a1b9a3b6c1450ed91d0617b87408f230dec1a6478f817e0704133478d812a0f0400a82228f170024034478982620bb424b4787856a11323c2c2ed09211e0e17684b309211e0617683208eff0024035477d810e09e23bdc28b050d1de605981fa8eef04c40fc45358a6a00621a4c3df0a21066e14f834882b3056c0ac819a8eeb0f342824773826e07e23b8c481071613ba3b7c025011200b23b6c0d301c91dae06a81f88ed300241c580688ecf1284222476589020dfc2774763895a14023b0c3c70a011d7e09c81f88ebb0fbc28a475b814e021c0654349869210da3acc48109dd1d5e1758490869313341a4475582ca124a3a9c0fb03450ef611485b686cb04040d5403380660d941a4426f87760ef400b426d84de09b40d1421b8026005410d475186b21bb23a7c247007e06923a6c22703351d2e19b833a8e93096c2884747831606242da474584b60fe42884743884a109c31645358ac614d23a0c28305e1150628a850d048614c201ac019006a14e42af85408e7f145c286473d8272125a39dc429095a19c239cc189036a067239bc2250a051c0600180270e011cd600182b300960d52399c4b10a191cc614d834c8db3114436c472f853e1cb619282c08e5708a42814729894e140229bc53700311c9e14f83488e4b146c3494723898e1242390c2250a091c7e2518429086d1c760c4818e84c7098c205471b8086074c034471986e60cf238bc04300d11c5610281f08e270cd4377471186b61bb2387c335068d1c3601983468e17128421b4709894a1402383c4a10a191c16080844c8e070404224470185e20e9237fc4ad086d1bf61e485008df712b421c46f987860e7237bc18d09a51bd60e1818b040a063a379c0fb03551bc610484f28ddf0a7c1a246ed866a0cf2375c24904f9082e10584f2843f0a0c17b8296843b087c008821c843303ec09042178432085a374c1d103451b9e06283bd08390a4617f82908dcb0bfc14b466587721992371c2af050d1a4e1248510839b073434946e18ae21b7e362855c8d3306d434c46c586ba0cfa1a9c3e305520d4a35fc4a10a011aee074819a8d7308ac281469388da043a2aec57d0aa71354349453d84561412087c175021d08ee00c823b0a72157c2a943078852115c02cc29f086d014e02980590afa07242688192860b0c1418345338aba0064299853c8d3f08240f844c9864a103202cc05900a60cfa02cc57100a600c402c84c9035a1b140d9856880b315c4029805909930dec34f857480b315c401880590ada132434ac6990ad11a4e2bf8681893e1a0202cc57100a600c402c86bf0ae9016605f805880a70d7c029452381020802029c0530d751156257850080a715c41ab803108aa15b426480530ad113260ea86c480a7014c34c44558ae200c426485690a4611542bc452386ae0d44156869488ab0d5c36281d90ace135c2bb84550d1513262b885230992089411585810a220f9435c44c980621324349858089930d5c01884c88a47014c1b685750a46065c2bf46dd855a0d4236dc42509a51b6625386d7884a10da36ac425094e114421c46d3847a0692368c0fb088d1b3e12981fa8d9b0f2428246cb87ee1b2625d850c8d8f0ab422246c5869e0d440d381a501720c6c361c16b00410c1e18385008d830f0c28046bf8a9a15cc35ec3db069d1aee1b9857c8d730db42ba46b7855a0d4a35ac18d03351a4e1ab836d0d2615d234ac3710add132634a850484d3132413446b38a0a0c2c28146b187ca1442357c13b09251ab625485008d570f3c28246a989920992353c4290871065e1058196867f0cd419f46a5840e13ca351c3ed05da0e92350c21103f51a7e26a857f0d3b0ebc1a0469b81f6069a34cc18903251a5e1e385048d2b0f0c1a7469387ca0d3a348c3f106a9085e10b80168d1f15dc34585788d1b129c281468b884a10aa344c47f093e15da343c3ef06a915262b085488d0b062c0c944d189a20cfa341c29b06891a0626b85768cff0ab422445558ac2155233ec42909a5153619b833e8a87150c2af854c8cf70c743394679863a008233bc139093119d607a8477089119ce0b780208ce303ac21c466f825207f2336c25707f21452335c081074119a6019819c8ccf03ac0cd4665876e005a331c319092d198625184388cbf126c30d465d85de125a32dc2ed0cb30fcc1ce46578462140a32ac2ad0699194e151865185d20a1a327c4f50a21193614184908c97010c1a8464981f61122323c1b5038616da322c6450c4e1144317464588be115c31146418c82190e1b5835d0c01190630483590c39) (ReplayFast.packedGroup 6 0x147446486b0919712443cc48c986f60f941a7850d069a231e05a867a918b096c461c259004123060048122917f05b401048bd80920d3a45dc8b50c511a060868680898307240c844bf897e007c26044d186e61342447c45d0ce10b7616e888e8df70c7c37d46ff88521bfa3f4c4590fd122e6258844c90630744418454582ca151244ec315113920660138818916f127431648b5893618da438c02710e122ce2e384d50b8922c62d880fb0c5d1ad611886b49137055444d48af84a6068a456c0030105199e1038666915700c4454c36110c9229e0188686914b03cc0d148a3873607ea450c51b04b9227e12486e88d5b0f2c35647d186b21f4244ec2850571226e25584ca913314140508346912f12ac2804237895608dc281489583a21d4a034c33700d11926177839c88cb11cc324426b82ea09aa215c465085513460e484d1032104560d581150349224e04081fe8ddf0d8c37744cf81020e8a034c3ad0e31008e03580690046013a16cc4cf03250af616c82bd05b5224600c854b01d9223e1468491063a0a1a3fcc255097214520aac1550ff1223624f85be91170fc403e83a09113021c042488781f2111a442c49d0b85220e12685109103146c43fc4bd0496143a3a6c5ed0bb21d342e346db83121b6a3eec6050fba173243ec095011a07f243dc08b010505060a0814e8e3b06d438e487983a208f43a948778092069243ac4b5105d21ce258850e90e302bc026446988d221a2427c203109d21be02481aa90d721ac083486d8492206a435c16d0ea902fe19c80be90d3064c267842a817f0f3c1a34055817e0152433c2530a1d219619c83c5068d218e1d786ec90c30cd4269485f840621761d784f290b70e7442cc31f0921027e25b83f30a29027604e809f0a09215e0b0818290ab074c02186d290a7010c1be86bc90a3094c28a484f875a13ca426c25503f1112e07c844a86130c2421b484b82de097a424c13704aa0802359c5050d660f62423c22b0d192116082844c84730e9c27940a3847206740518504908701fc1d2848f04012106121883f842207e241ec16303011dd611a877490770d7437648398a32143241bc381069d20d619b871890670f54356480b818e107420f8387101520c607b8245035120be09b84928ccf05d433347e9853e1c7a386c33506be1c3216bc2d70fd20b6a416c475056d20ae05783a0905302c412e4827815a0332019c29f00650af614082bc904b07ec0a382009047029c20d446d82ea11b4265418f899e063a064c0ad0191208612981f8903f0e841d2809505f2005a40ec3f70976145240dc5210d612066057804a8cc310a433043d187a2115240bc3d10a011f6e06382788acf1a042b347d588be16aa340c7db0d021f5240ac27902be204e0a581809023127431a41958412062c0ca480f86ba0d12406c1c103211f6e3f587da90170c341974809858a0a0414945338936181a1ecc53307b1201e26684368ab3140438484a70c590c9e2ac8326900b0f9c1f18020900708cc3fc471b818e0df438d4801894a140a3ffc37d0f8506fe0e381bf0bd51ff61bc86548ff70ebc35247f98956140a3fbc28305ee0a4a3fac49f0c551fc60c587f08fe7127c30b4683866a1a0a3f8c1c503211fbe24f85908fdb127c31147eb89aa15fa1a2c33506891fa618783308fcf0c5417847e38fc60e723f2c49b0c691f8e05983a28fc3040c22647df81fa068a3eec0eb0d691b1e23886c68fb312843ec47db8ace1f563ea857c8fb3049424947d789ea0e823eac1c70d09015e34c856880a7014c02b46dd89ae18aa160c6dd05811e3e1ea84548dbb15d42d1c3af0de110261e58408858315d4160857e8a8b035409d42c18a8a0b042c0453f840a1e3a202c3350c190b0626a86850a7e16c42ce84d90faa0b04282434180861b72160c5ab0392160c1b583c3079216940218355069e0a6c1c085a308ca0b0420283408fab07242c1836b035a08940d28031008616943e8c3c90e1d14fe34281ad09aa06c40e381bf038a17ac3e885c50b2e14fc28246dd87021b7229fc3c3079214fc3048245048e010c1aa867b0a06069c3e9862f020e12b401080d50c6a0bb424c47d3856a00823e8c5970b8a089429f87d1034a00c4021870f0c111f463de86408a7f0f243de860882b301b41d04037833a056429f803688130c142044543864a17ca093c4a70bcd01be0378543024d1f3e25286248f9b12942f447c9825e124a3d9c49b0c4d1e8e25386308c2b0c5c3a040e1829a03822a2c5750a8a16020b9c173099515163d986150a8a0f1c2b9454586d615cc2828229046608d43e385448c2b1e8c30a863b078e14143cd822504521f1c2e385ed0b3207543de47a38f460f1c3e447cb894e195a3d1c7a30f93135430947a38a0a08a411281eb09aa1e8c2f587c70f7e165a3e3c3a9066e0cf61b6833c8f8b08a428247c380860d3a3e0c17504c91efe0e987bd808606923ddc33507520d6419e435b86b20d6c2f847b988de11123d9c7b30c8215342b947b78a0a16023dac18b09a514fe29f85368f671ecc2a687b506b2135430f47b589aa182a3d9c4d50c2915161d485398812102c18280c18a72151406047b1838e159a3d7c337068d16860e181c70b4116760e381b50b391a8610286a08f5b0fdc3d5c3f900410c46188831b05b11ea62ea85e9044e)) (q (ReplayFast.packedGroup 6 0x26a630c861b0b7a26a42d449b78ace1732029c0530ac926d624e85e88fd3177c2ee87e90bcd1c560c587149367159c28449b18582176a31cc49d0c7126be00f825c92e30a0c003464787da0082297c2c505020ada0f9c0270099022610f8089117607cc26f8089043e22ec1ce81f30c8e0e7c297852500420fb44b8452f873a07cc285839f0a5e0f7401041f383e613ea422c477108926b61b486009357087c1ce49a981d61982323c089043e089412a839d0786265210dc6470b8a06bc2f54089843e022410d89970739269e16089a58baa22b624d85d08437087c1cf86590041022610f83a311760e744cb801b0496142c27d821b011622b414b4025804a02224d1c8110c751a8635085ec93430a5414c80030f290bee16682fb0531267e1628281052905d60ba85e4933b04cc06b499b84aa266612b802083e707cc1d14997878608944cac505128d1f963f2862691b705bc46d49938fea18fa1cfc0b901620e7a4c8c991058223ba044c089010525ee227847d0582172c2ed85cd0ba625ec2ea4991858217624c7c6190ba6179c29f8592894718ec31b85b30b8e18c42518429111d263624e861a925b0924496498b866a17324c4c2cf058a0d324bdc29f0dfd188631f897b0c41098e31880c18c3218bc30282630181260e4c185fa930f18fc30583c90c3d25d64ba8602930b18641e486049307182c31b87e90c61260624d862c8e871d0c31284290c4525fe31083590c1925f631b85b50c6125ee1d7833a92f31cf425f832092ef18241e4861c92eb0f2430b497387da0f744b8c641067e14ca4b7c3af0c2d197e32f861692db165424d859092d725ac1ac835f0b1d25ae300836d0b1922ee3cc88ba92d3189c24f863a92cf10b414b4965802e258e173849092c302d40578200809f02bc013804e92bf004c00a822092bb05f4122827c92b704bc24b494d89621452446c88d0b8d25260228354927f0104010492b88e6111a462c5c3093616fa3d5c25b07d61452284c49d0ba90fde28483f7118a142c28387ab020606ac4a6834b0f49231628483f707f22314461850e918b14241fb84bd0f5514264958509118924ae4a4892b04b2096c3e9492b9292145422187a68a13142428a892f06ca25541aa450984b2096c284893f0fa6001c49581a183421132462c6cb118a14420d4c04303a606a208dc00d0235256612d80208a6714cc301492b80420abc495495788ce180a4aac2b3000d24be024892e929b21bc3d3892f129a001a4a9c37306de162a437c25b10dd254615a894f849e0944010494d856611324a5c23d03f5251e4a386389293011c1aa4947893618aa4a2c4b5096600824a1c3f90092110c1aa494185de04ea49fc101004212ec3c3493d8a62144249dc6a503e205661d381589273126c3114937893e18c20c1c121023e05240c14935896e1452499c49b0c0524c6491860a925f12ec25e8020925b14c4286492b8f5a0d52484c3e1121124a60af81808eef074c369426386c20f241d784f304c61b322dbc3a1073a01e41738016839f084c3bb41bd837a16240dd8584837b073c0de85b68193108c0648418826b04d40104927889a111c23882b6924b12f428740f3820203cc2444923893a181a107c20f041a005a2d6c2150426005a233c49f0c15117611e81a288a7114c2d5845d0c45114e22984670b59248648f862909aa189a48fc4d909ae18ea48ec1f903f604c448dc079002d1c5e0eb87168e4f0d8c3934919829a039248bc1d70f791c661f983f50041056e20e842105fa0cba060c3c9066a0d841d786fd08161c642048505013a056c06049158f060082489c34d06aa0e0402548c7834e1124463844692230c64487c3a50d0e0e74486c08d11d51de605c8778921705b4082413b892e12440b4813a85d70014175813c92130b9c00b83b500e60e8233fc4790cfd1e9e02381aa81b7036c3d34907897a1452475c0af11d5241605c88fc920701e40ff49018262124a47fc3e3119923f605883a08def0cd437b48fb816a00a247cc1e30efd23de27284df083123d607b86e891db0bbc15b48e785f20bc2472c49f0bc91fe605a825c8cf30e941ce808d0105138e26b84d5069a0d3c47484df11ce1d444718679062a227414282db11da145405a86c3118a00840b3816109c600f4004800701ae039c00a88e505e1138e1a68285062a0d3c47484e309be135c26a87f900162064000811d0742039417c88f380220f02476c4d5069a0d3c47488e70cf20a1418a851f0fd61424476801b015e130c1d0848f074e080426b88f18de223be24f85d091db008425c816905e2004c00a82f904460e840fc88eb804e020a474c511118e1432473c7eb0c1e135c28f849f04161792465c5f50e5b11841b4872c8c1f0ebc1d6860e8ff3008400387f900950b2601e802d00d50b1e16382c906011fe646287de8cf30d3c3f584d7074a0e740578027011a020c3cc88cb0ff219e2472c515092602d40b3802091c70cc41d2839d011a0bf41e04331861a0bd41984751843e0e941ce808d05fe0f02067c7510c15023e07b81a280ab070402a4067819a033c047800900cd2386048822291bf218430548dd884a218246dc1670925236612c88d291af093412b85ed040a176246ac3f7096e1432469c4b90a1d23460b784c2919f0fdc466c2a906991a8635085b29193) (ReplayFast.packedGroup 6 0x2644095842d052a11d424082970026087c37280cb0112032450b873b0e4626f23e5c7cb107b159c477473b83aa20f2064c12b085a0a5423a8481059e0a5c009821f05f61b9406580890e46113c064899313661cea064c0c9107b069447583a28f97176431887cb0b8d1c8e139885b0e45032627681db0191032e06584d50255157e2d585e50abe16fa067c5e7044e1702065c08902560d242168297052a267c0098015059e12044f380cf0a3e1444287895f07ea20f413b827b03c2032a067c349135a1fcc51080ce935b0d2450387f3075e1a821adc35b135a17ba342c6850c1504ee09d8630869314741a4412b885a04aa512c29b0dfd20ee41d85cc944720ec2ef4a2189e6082410585c8943f279c3ae831d05711636104858c8e5f18c4305861f0e5e17ea50ec03f004126c641d860a8df326c450a84a50df2140250dc6370c0e218c30d479f8f3e1c242ea4a19936626e250bc3db131128562b385d49427009c0034a078bb20ebc2e74621880a18824fec5d30452179a4bbc9770c7927de50c850090b70bb442d49e582f6053a09ac1351355046e24489bf13ca046c00380f3026a035a42cc2ed10b127c62e783c90b99046e0e8802101ee20c40be803b023527964df83e114120e824dfc2ed07ba0e724d5c493117e26fa4d3c3a107460fcc3a0458d8b96173c39785d286bf1634304835f0b2d21862e686850de1118e010807708c5208e2dc85c10b860c1c2dd477d81161df23eec11304e91ea6104849d0f511f262e685bb0bbe089c3ee47a581fa06aa330c61b0cc21862357c077000d1a161d786008a5f09dc13d81dd0eb505d60ba85aa859b00843d2800682571b94095801d0fc61d041738966828f18240a385c4825704ac372821f13ee0e72095c6e5011226ac09583df07ba0f6c3a083a3059a061e0c38484859b0f0c14b8021002623ac4f881b7928e1e7c4d2412b8dca26ac1e180890256121410f83a3036e0a4e2ac8946836f0fcc1f78187940604fa0a3c70d0b2d04fe3a3874310c214ca095c12b052a11e44d3412b82561b944d5808907e60fbc3a083a3004a14bc14b82950042004c00a82cf05a211e444084bd11d6061c06687a500ca04fc0b88103036e1a144d2413b875e1862095c1470dca04ac1f0829307420b3c1668822825722ec0a386af011204ac1e183dd027612140108a1502ca284c37489930a0a27f43e289cc84e712440b48496827704ec45d412b9176051c35786e501120a4c4f2839d07420b3c166852b05da0b9c20d808704e6005c4758021034a04ac24984a11326140c4f6849f0f03174432b85be8d5f1b941ef865b05260e741d082cf059a0b9c20d80a7010e0084231ca07002d051e45d808902761d443c08463003a006c1f880b7015a131c3e486af141e14a41e18493028e050c13d8a168d5f006c35747c987861f2424985450356284a50bc9930a0a27f43e288ee88c722ec09d87510f02285c23187850801285650a8492942f22ec09d8483058a0b3c3a8878106a20f0c50b80471427284c4c98a19894e174c3cd85c0942f22ec3a8878107da0f0c00389f9142b1284509c501132527de3728297043e004c00a89f68f031d4445d813b09060b34162878107ea087c2488a1189720082507c60b0c62187c31f8a0d894e1bf2505c0d901ad282600d84c713e9281e25c812b0925281603e800682771e0c3728297043e005424b87e3026a04ea501c021140303dc0d181ab03ae07ca4ffc4bd01f211324fec7f7093e17b24fdc3190e8127e609a849293ef0e8c3ce8001027527d6039807d13ea005a012c39d004a0e8a4fac7c9000d27ce0d1800701fa0082012c0b3004927c608181aa93df18741b6859693db176411885c693cb0b3c1668418895b176431886370b8e12b432b47f78ba208a42f242938fee0a4c17f839c93ab175411485e88c8f089c2f24089885a02221cfc4a7094a18b2044c39f13ca191c044899789aa22ea37dc3dd06410226216839f13ca0224323c283092e236c32681f7074a02e437d408981120bfc14c82cf05f627941408283073e0e9c4cb88bb076627544f684bf0c8e271c4f7823f00420fb419049ef8cca084c12f8167069a0e5c0ff4647849e191c4e349ed93ce271a4eac9c713aa0d324f5c131092d265e05c899693d321d445d464784a2191c1a6478187e612dc3c049e787de0d324f2c08913c710b437249e191b604c44efc493092e0bb4263439f885a0e7a4eec83b136d276e1ca8491063e131a4ecc6f10bad270600182ef1381275e1da801693ab02e41f686c3004205bc22649d38de214224e8c18b0981273e2ea849d0bb1270e0b7850c93171904160898b067526fe06b80068b1b0dcc1ae858c8df70c7c010439f873e02244e18395137e02e437d8020939b23bc2ec41b78b4206dc2f549cb8ba21a942f247f38fe6187a4e4c5d90b8e17b4318855f0b65265e00e80b10e820e921cfc089043e1b94001839f11760e944cb83b3074e0fbc26a89c78c82271637685329303260431149c381121b9410f800313830e941cfc08d0162020a044c42d0112087c1cf89bf10b600824dfc16f09210226216808892e319ac4b8839c862f008418b84ce8e7718dc2e386310e7616ca4dec7470ace17544c5867d0ba526ee1aa834d0706206231cc6390c7d26e62ec86810b651f762dd87dd0b49))) (q (q (ReplayFast.packedGroup 6 0x2d40498028852f0a0c2db429191b61dca141c3b113ad0a061aa8041071d088e44e835482830ba40104117802a23ca066c36b108103260a68222811b0e94040812d0252001c157821e811311bc45d40258222022401282ff022d022608880cd004a0bfc1d380890192253404683b302820a644c489c682830324066808902221444046851b004a13e4332894d0a2a27ec25d8907086211c42398291030a00140a0821f804201fc1d240c98222009404682ff085a0a6423c83b3043e032414083b9019a0a0c1d288eb0006020c3488646843f009404683b30cca033417f83a7085a202410f829913d60b3c1a689c6811b04440668025085a0ffc06482ff10120a0c1d2808d11d6000c0418691074e0a6423c89dd12d105e61a6837d0e69044628384d5004a033428380890c9e10b410f802505fe0a5c0668507074a0ecc1dc800305320b3c40483a702220d340418641003a1cec4e24111885a087c01282ff019a141c1d2866505f62024044821313d601fc24284bf064200840bc81108a0f10b406680890a0e1e741a487508a0f10b401282ff052e000c14c82cf05f6087c40480cd074e02243a883a5076a1e7431083ff0106029c21085210a0e19bc4b4479d804a0bfc2168297019a1d441da821f074a000c1ff8083003a1cec45d43ff804a0bfc21680cd0ea20ed400b821f07fd1be637c81068cdf20ec3528a228c431ac420a89e68c2b18fc2f68631108e171a23dc49d071b082c2f44059884a016208bc46f08ea0a62066c0cd004a0e5408b83ef07da0e3423d84750e76265a1c6c02505fe10b414c41fd841e07f208bc0cd09aa0e341fa83f3004a0e54216811700410ffe4f588ba871b033426a80cd004a0bfc044842d0c2a0ffc14b82990782001423a801113b604f443e838c8c2b10b4012839505a2045e13988ba819b18843ce83ef011200941cb86150cca045c260866f050210b406683c3128e1e7c28084a10fc11e7601286150766190431083a7085a271237cc16512e119be109866e8c9b19044d1895f1361188608b8025072a0bfc326865d10b209cc25082d1098200841fa86210e7610b414c84790c8f0e9c4c546218c820fd41e181310cca14043104507936218ea08bc9e3004b009426a8116871b0e3445d44c187da0fc4010438d88de0a2c4bd42d187ba0a261f08020836f1fa42f44187875e186a032c1f902ba09da027c20f1146005a012c065050600941ce402d83a21f74374402580ca0a04141800301120f0c016811707461f8c09580250f3a21ec04384fb085a268416782d1036e0fcc1f7851b0a0e00840c3844d0206013c0f2c9a5040a285a0dbc7e3074626840db80cd08f21be20dbc3c307ba0f6c4a381b708f21c2450a41b7890a280c0db411780ca0a0c09581e481c7191c2e8402d80ca0a0c1d180790c2a000c016842d02561f8c1e18281000a022408b83f307de0f7c010838d097a22044ff844d104e122c071816502be040c16782d10512013c4b38016871b120c2428289002e084c0bc84fb0a0e044208bc06505060e8c30a842d02561f8c1408005011225cc00a8289090627941018211146201e441383c30916120c001802d022e0fb451741178916120c1e18401071a130407d8117009d28c60328281050604ac4b9842d0512120c1e1848b0fc60f74517c02101f2251c35fc6bf089927960fc813d02ca05a4226497380ca0a0c1d180790c2a10b409587e30112005c10981f9025225cc01049a78bd2186c02a859492e3057c0a749678406053a297c5290a5d246e10688a382522792420c36f0be104460948111029d185621684da8883050c0fc42f7825207e2095c7e310b609cc01040658256019426a81e5885a22ea095c0c903ca04ac335839d074216dc03f814d05da04d4003412b81120324162812b145d079606480890881019603280c90112259c30a81e505ee051a30ac08901920194220c967058a28bc04480c91146259a162c73d0736286a0a3c1e50736286c1008131026e005c0488007028e0c5a149c8a30e7507961d181f5092d051e05b802880cb07942168065019218540448441019b0f0c14940658192269c03c807f0c2a000421681e50112121424182cf05a20b144f3844107860fcc1ef8021026607e410188bb108203340168a03009f013c032814709a225b2220c4411235185606489710c2a28be267800692370e741d082f7123503ce227812d145207e407480f3041a1a9e31c839f0a06289c35387058b8608ac2f441e5819202240f2878310ea1c1409c899f8042265603f82008e0b10b40648705000d259e1ce82f712cd1c1610f84ce89830c6c18f844c888304b40fc82131175079621680c901120a5c14a821f133e004c00a82cf05a211e426787e3073a00b40738441000e28ac1e183dd063e22ec22687050ed6080c10880cd03ca01ac4628189132a18d42608594932b251c4628995045628b624d85e49457267407f802088830fcc003899d08820b32514c12d01ad04460888170944f179c11585c084d720442d0849d0bd209ac2d74a1b8272080250bc5e5093617a24dec61b13671bf430349ad804203f44cec99d00410d8e2fa83630c09257e24e8a1a90471cf4003473b892209cc26346e590461712095c42d043d032609584d501910ffe00f83fe8197040c0d140c9885a032c09582950902) (ReplayFast.packedGroup 6 0x8440f89f507420e9c378883a8a570a0c484839c821304240c3c1870afd0a7618e89108473009c38083a505f20e82084c7850d12044401684b7097208e423f842f008a15fc078c6c510c1011607880c1004202bc0228049000e0e94084848f01ad0a0608b852a847315fc0888785005a12dc25c848905020aec2b1844f0666128401088610b1a0e9c11c813b073a0e8414e829f091e01cc03e843d002e001c0748a0a8b1b113c06688610b1a13ca140c2810042045c1ce83a1015e2022140c02d0042207c29582b90502287a3c2c7850afd240e15489e68f0b1e140c3c9d3093a061a3c2c02d0f0a143428a88db10b214c247ec92d0a29228e451851091f714440b7895891e712dc3c248c3896e22ea451c16f103e19ec48880208f571eac46148918dae15da344c57f09061a24242487d874202bc060487b874e23c2097c007043a036606c80d7022604ba42ec0b10a29216e0bf827490b3093401046f78bb2182c37b85c6908f095c17d8006908304ec28348278742107c0538020830f061c31b47078e0e016240fc3ef016a02c41d288098182088a357c7a1000d020e357808282570bbc09547e987de1432352c60b0d0b1a142ef86a50b991a2e1fa88fc89f313e42fd402d805a1a2c2bb47dd8c121f6619a87b48f4716544e885d48f3f126c2ca479d852200823c7c1c90b0d1cd609888928d171a2c2bc470589361752345c44f0d151bfe14380068dd31d1c0c946e38862001a353c24514011a660a682908cdf24dc311466186f20d322c4c5870b121a942cc465387620cb420c464f920601e4323c16703f518e6107823f04f5185646d808e8b3b0744297c8a50f2e001a295c005128104be06c812f029d09fe0ee80c704fd141e2e986a50bcd13e62e586a50bb912b617d88fb004111ee04082fb0d4608041f88137004110c639e875f05ce083a1ecc23f048200821cac6a50bad03c617780f0862f083c48e430d839e1992165c6650b6d0a761738300826b084427d4127808e0a94003411b916e18c2016c4d9005901361f083a0805b1604016857c807700ec003402d809a00b423f81158ace15aa07ec86b05fa03f44ef40c186aa0b2c1a7402d805a01340888489053a0e5421781f503321224086844f062e08941148115026a0c341ec84a1024e124437882e7094e0e9c08d80c087b304340cc830d062e089428083c30de20e9c1ce885b07420b9c5048a02826b011c0248007026a0bb442c8678861b18c42fd860b094e1e3c186431783160c5a1cac111089e172c2e984a7085e07d41b785030a0208941e181150062066c2e680470092001c33c82ed02690a76016804d053a1d1c18b82310ad10c5e28187a304120c5a14ec04d0ad500b60268a19072a273c23f839f0a020f0c281872b044a045414e8983036e1bc41d383a111d6009c057887b010e00b214ec225022a08d411983c3089e0e441a18917008e012433c889d069a0e3c20184310c6218dc2fd83d9053a1bfa218c225022a012402386f1074e0e84475887b010e00b44da4395939e0e7c256865711090c5e0f787d90a050c3614f8503087a08cc11a889085fb035443542e3841e252a167c5050a02129c5134293873e140a11cc5fb075e17c20a3c3170cd5013626c8025009a0a4c0fa8007028e08e2149c73d027205c417382ed0926037400b84c700f2236c50d414790b2051c131c8db017200820a3c8590e760bbc1ca82e7028e0a4a11cc08105f619ac1d289e111b60b9c1768017059e00820fac2ef050e124418e873a82e31cf409c80d705da124c0b684c682970bbc003404d809a18e2078c2a5050d01361cf82630e6e0132027c3a1073a01e41718016809b268c217804d009e0e7c25f8025089e09ac03c807f002e052c0b881f901ae080c07480f100420b7c1ce83a705fa0c8414d84f3087a18c20b8c079002e01fc25f844f0266035401082df073a0e9c17e8321053605c431886ff0c6d05c623d86e90d3222120a5c079002e0bec0a581f9040605c43188637000e0b8c143829b0e3d05c600382e302e1052e03c8017027a07d4003815d05c60e7414383a705060a6c297847b0c6203ce38f8636809b013c23f802501be03cc412808100fe13e410181f5041a052c02680070472185407b843084730e7c18680f700420ba40b8c239073901361cf84bf02e210c418681150346008400381d705d21b8c02644f9904a01fc04081f902520ffc218c6310c6e17ec0108007060e0ba4371860a87ff12742bd430d8a06127438242fb810219ac41281fb074a0a0c04a82f90781013e027826387861562027c263009e09c603f826b904a09aa131c39f0e6d013e217804f134504b6106876b1451013e244839f004a113c39b804f04d601e400b812d04c626744d680e90ed6128c2ce86a7040613cc42e83a713520cb41388357070e014a138c41904e2106a131c39f06520b7c180897905060a6c15482630dfe26f2096c39f0e6e04b4135c81f03f504b60408079000e005c171839d050e0e9c14182a50c99013e227839f0e6e122425f8025002a00440968129009e07e42958203029605c4074897d0912113c135847b10ba02f41d3866105a7107c169841c825b0e7c39b882501020bec09680d7004207e40748203041a14ac4be826b08f6217405e83a7073a0c3420f866085f700843298006859f)) (q (ReplayFast.packedGroup 6 0x10bc29384ef03aa077c2e4442f88c600cc0f188ef093e188c2f2862b0a561caa0f1c37b069e1e4428e88e88067118c01680330a4e127c31185d103c610bc45d887b0bce159a217c6030be60a7c22c86890e3e10bc31241e38a4e0e1427781df0acd0166293838903c213ba019c463093e188c301833503c60e142f98459006616fc234805883c7188c23181e308d3147424241e38ba217941038623005a13bc0f1819903b212220f1c1ad0ba216fc283818d01c6078c23440598c42118c1a480590a1912263c987f10b5511a6334859080670e141c485f3006616420e2c1c508d1088e1bf8021016202d411183a488c7118c3f9446d83be2642231c57f060f0ebc47842fd908218c2133ca210bb1099629f85ec84130b042e941b18a7e16420c8c49b1429030630387d10c3500b601684d5005a135c337802d09ae00b41328267032206c424080c106fe0d34474851f1392127c28341b1891200b20c8c2670e8e099401681910902082431485b30b8e06c407588b5085e1d32104c02d09021d1c24f8603066a19f4312842f0a0d0646132802d089e064431485fb0c16118c28e87068323099c3a38265005a113c24f85d10be616fc301829f04121c7c312842f0bca06bc0c8426784ca00b417e846d04ce147428688c311f50166250805904b6096424f85f30c060a7c38f83070c4911b6016846d01820dfc0238049069a0aa415288e90042001c27682590fbd11b6016848f043a13ac28888d911aa2562133c46d0902099c34fc6a10bb111b6227846304cf127c4b789ca84cb00b42e08481089e099c13288bb08da1a7c43d85088d3f23dc4df832e84cf00b42e08481089e099c272821c8d13127c315852b0f0119ce1d0839d113a26ea310c49f090b121431545e788da0e844df832f104e006c35345c98f961fd22e0c83d13711636253863e8a57129c31540598c5217ec02c860a8a1318a42fd863f0c16129c02c426788c6099c3fa45078abe174227cc7810c55123e016821d09d607ca244c21d09d614440f9850d103e23543394485894e174439585e488db0b9c1d8839c88c7187c30583590e5d10be28f85110a1a092c1268307896e008217ec51f0d25099e1ad849f04ce17ca169c0d1000d087610e834e84cf180c4ba871284cb0dec35e821d869a22740f241f38a1a144414e88d083cb0e7448683a481370ebc4ec407d8a361442016c02d0af900e6113853e805b00b401c807d0212136404d41b78dea17a20cdc5cf0b9201542c3413f86320bc2084c839076614640cd409b80fa00e401681090136146c451813e83370e7418c88d10a2104fe392813e813701f4084812f090606dc0cd83a1073a01b418c809a836f01f4084812f090a120c016819b07420e7418c88d1098628041ce83a10182010c01888eb00260bc4152815313cd066e084807d007200b41d389c709ea228a0a9c357134e126c30b859100aa1792084c48300fa00e4016850d0a2a146c27a890507420e740368109010e026e0a981e50135054e06088eb004e004c48982a505e1042601680390a1a13d428d807d0e86120c0418109134a15ec3da8335126504260608043021200c44678357134e22b437a8a2c81b317a40dd85c2813726943a3809a810f00744d7408384b2145203ec03900fa1364242407d8072136401c802d010612dc25c807d0a362164288407d805a020c25c84b70072021c1d08649073a0b9c2478021120a01f427b851080fb01cc03e801701b2001a084c87d0041021e01c802d09ea228c043856a813704240f8406f84ca099c0a9809b00dd053e28d850c810700e4016850d0a2a13d424883a10c92196c48282e708c627e404141098212053c11380e30bce23742ef414f8b8216fc46e85ba821317442e988dd0b99021e37a85e50bce177c21287d8807315fc084814f091200e401685090336128409782d313a60e9c1ce83a1063201b446884c3117e08740d581b711d607cc043838708360c8c24e85af08da17a2169c5090a42274c1d382d30412031c17e421d8e8e1ea444241b786f2030442989e7008e07a415287df000d066e0cd8514829f15fc01c8109005a14240a785210a22066e1128158829f00b408480390d1211fc217819b060e142410e814f0dca056411381b6829f04bc27c831911a2130c501816902c60e840a7828289f30e741d389d2860f142414e88d10986206c0b48163043a08240a78283073a22744f3837d05fb12743d1419b8a2a089428481598316274c0ac869e830b0c7418c86fe825f007400d84c282271484349411186fa012a022c5d30b96173418385d4807304243448111005a00e424488f3085e163425c80450972008429580bb030a168410e814f091e0bf41ce8785074a270405781ab0d8a1f2205dc521110500e62bf802d0b1a12e434488f308fe042408880210a56005419786210576158c3c2848f00720e84413807d0a4204ba01cc58d005a1a24227810908fe23cc25c80210a56044431082bb0ac61e1424784a1085e0e9c38085110a42105c10e8399029e02ec08980311416001c01c835f09f2141c279819b041217323c2c3a512b62812380c24d1441188640f86b10c4222741d2839d015e105435e462186aa1884415458d805a23cc084850d0a2a124429088db05ce0bbc2c685d900421eac0c588d7043606422c6c02d0a2a) (ReplayFast.packedGroup 6 0xb3c45d81cb849e20bc09b88bf0a4606ac0d181db0395061626a84d71176003426a84d70826131c29682fb0a120614236875f0f420af445f8486898f14b417d8509030a11b409c87a105060af445f8a0a8827003426a84d7009a11b41da828302620af44a784c705f6032415d89aa857b1e2414142a38a4e0e143448059057907861968413041e07843278016825b1db400b812d1236001c15180208ab7255c38687ef0b31133e267812b104514b646d89e104be0a0c1f085b685470cac15181410df514261f0820a890f26742b085e70191013e33581330252013c00341e182f618e2011c52700b20784063838900460466243811904f9138e1d88283041e2784263c2830e6a1d7c0c2447d8cd61924371446d8cd626fc2db818500420a440a6817085770bbc32489eb0505061600382ef0c920ec414c84910ac6061415d445183b621c2218c9e11175087e318862908a21424318420b836601fc17d8a1b000d06ce00d801d043d013603f8251104a0a0c026400d841600341f781b30065088e121851083670fbc26a84e3086213843f4851104aa094c33d81b30445119e24788ba8863007433682570ab604ba183c01d024506ce18c8466801b135c26a820b036600cc1f883ed001a11b401088bb060e09143cb81a313e605940b6847c860f1fcc18386310c7e27b434642c585de09ca0d9c4d509ae22ec10581b3001a13541f883ed004214b411f82c48367135c26a81b3117507d611f80208367135426b800d03ea04e439e843109260bb411f84c68327171c0c485c70b3206cc0c9452d804208fc09b847b0a57197400341f584161d4400681f5000e11ec0408241047e1a8c01044e98c8e07fa0e2c5990c5216cc0e285fa89830124010446793760e921b6c36906da162a085c34d069e227408542678b9e178c133858e801b135426b8993001a00cc1e182cf001a135423384d70b81119e26a820b001a00cc1f883ed03b2135c010861511750dfe1d288e70741003600682d389aa049e26b88ba811f093c047410b90320e92006c00d09ae1fac278820b02160dfc169852d000e049c29582d3069e23342338041004205c414880e7829a039a085c00d09ae1fac278820b09821a64085800709d214ac10581710d0a039c08b86728d0b04e407e873d0926068c176816f098d042e10584d70fd61a64278847b01021a8c15c894f0fea042c1e182ce8217082c04086a30ce6252408544c18fd613c4105852d09821a12350c34d113a0e72296c4d70d321faa006c7eb09e214b426b820b001a0dfc3b8876503b21a64169800708ce14ae1f683f10042236c1624467869e2334091804a85a711ec04086a30a560204351866b0246042e3c6879c801b1fac26b84f10416119c006869902161a8427484e5027200040b8873d09260b4c17684c70d97058c09046a18982082a085c0070d0a11ec04086a309d213944a7810b0eda2464449469989e21a82342c00708f6020435182b9069a14ae1f8852a88cf1fac27884d704160e0c3508467098304e439e849305da2274263816f058a0d32233c467000d049e10586a1024e04e40b8873d0926039c1768699098d049e00381270982093c23d4467807a02041a886a30571082e10584d70c061354233420b89ae265c10584dd0136135436582430d091b2e26b84d50fe6283c3fa8a0d0fd91abe4c6861e8d4f123c31046a185de1c8c0fa827313b61d42342c48f013e156c010463d904a04f2310c57d0041179e03c82008417135c26a820a8afb095c2ad448f891e0204424455b80fe286c00d83f5108e087e177821e891f12e409b848f08fb0bbc24c420b8afe127c2f2896f041510463bc882511c200a2091c01b00fe0e841d282f90f1a045c1e081ff012612b409182f1000a04f2091c2ef0272001a085c123023e057c085409b8afa0f0c09d862f01360f7c394863c813704ec3178411084a189c30e84d9013618ea208c5e7027715f409d841108fa174c212862088fb0f0c34284d50ab618c424f847c8ab7109435084d70c06156c2f946a18a4e0e142b3868983be1d62342c3df07861a1431989fd0a091a161e183df084a1b7426b87f70a0911f626b8622882310bc26a818b0afa04ec46f83e107ba0f7c1e18685093e10443ec860308fa26da208c52700b2159c0ef84ef08220e14006802102fa09f43618120857b002c15e46858fb218343e285de84cf0814406413b84ce135434285d3027618c2342c42509aa188421284d70c5225bc378467d89b2182a133c2670c0a1f642e942678afa0f0c133867d0d0a1ca430646858fb210be26a842f0bb119f61f983f50fd6147c26b80210f3219a612588d284cf099c3f5442f89ae23ba133c4f1085e281c133462189ae1742217c4f10f6a0cd434240df82fe037c217457d806615f22d1c5a30c75179e3ee85d687f312c443986cb0a1a0fe429545c989621474131c50d07d2098c287452b91b60082256c081095905e6159817880cb08fc032450780362802271c8c909c501561b6805489db0fbc487448f89721aba05dc3eb017512264e08648890b07444ae446982061f4a231c3df10710bae00f82ea88b3029c444442f83ba23021c5c63509b21eca019c4d50065049e1bf834f024e0d32019c4d7006504ee09d86f083c70e2c47c4087810e1452019c7eb08c600b4019837b03c6)))) (q (q (q (ReplayFast.packedGroup 6 0x77e00d801f03b625320e2c1c50749076612c87a48247048c24941cb803a0bb433c4119823214520e2c315050a0dfa0d9c1dd0f1506be12a82f6809f013c42641858e3a171a0b8c75d0a1a0934298415f8c920e8415c80af0d0d04be097885c82b714c40f9414d84da20820a5c61f04ca176209dc755117104b623585f2824f1184313411d897a241c08cc50d049614c207fc5d90e2a17b2073c11d0041004e0f282f106fe004c47540878976021a072c021117e1b2a044c3f30d91013625a8886806700cc142808c804b009402683f504ae09c202cc07f005f095c017404d89ae009402683f3001a016428b802104aa249202cc025009a0fcc2338020809b0134012800d0172039402c846f01ce022401040f98e7e22ea073c00d08de0134072800d004a02e40108025001a12ec003811d0e7e1d42072c00d004a02e400080810cd600841d284bb05da0b7c39f81e081730954483405989ae0164010800d004a022625d873f02310166012800d000e01640ed89070041016625d82b108890136012800d0a3a0f7c1a486c9009900be00d8146804b00bc02c83f1004a02e404483e107860c5c17387e309220e9c25085010c1a25fc37640d785fe0a62044c02f00b202e403f83f100360094006814700360074262800501ae20b4096406b828604f202cc00d00b221d448a405989aa0034044800d005e03f40ed80210246148c09d808d004a01640028a2b01fe08040fc84d7072e0e6c10780e703be0484163806b052a0f6c199830080b3003401780fd03b600840918523011a001c0a682a703f200340128059041a135c07280f90f32071207ec31b063e1112012c4d5005e009426b80fd00fe02e450d88ba81fb003407e84d713d20082012c00d01fa00bc093815b10ea008403f814b000e0bbc2488025087e158a0adc12701120032093c4d7024d053620089550119049e09380fd005e003445d814d080202340ed847b12a9053645d8127005e01fc05c814b000e0bbc3f1878d03f5052e05b80b90821051e31e8200824f003407e802f07c2076c1448127096a04dc24c8523029504ee0b1815f088d048e0b28169088d03f626a800d005e0c7c18d87b901fa04660e588ba81fb0034017831b063e11143c183dd003e0074012811d000e051c08b878d027a224a017c4d5001a076401740d7800a000400d8241098a0462017c02f05a502ae3e7862a805f048c006802f01ae11d426a80fd09be13940ad80ab027503f6105813a81af00bc09c812309aa003426e829709ae061411281db04a2090403f81ff0406124c0a684a101ae03d40d7402f801a078c23a812301fa0cbc0b882970022135400d81b30a12001c25680ab005e137c1c4842083c7048c26a800d052e00440fa801b0366142400384ad016a090401781e307061af20f1c00d0246135414b801103c604c426e801b036614240038905095a089405a80ab0e6a0e9c01782030926135c25081f708920adc3b481af843e22cc2d985ed035e1f020fbc4d7020a1da40fb821f8a061fd20fbc60b0e2217ea0f1c1e303eb076c0c241e384a214220f0c117078204f404a889283970bb40f0412389aa048c0e5812683c312cc33b41cb8f060032091c1cb07b2135400681e308de22ec0f084d5001a048c09d41e38396135400681db0482048a0f0c1cb07b2135400681e108de22ec0e581e3010207dc29541e389aa072c1d283a105f20bbc1e088db012612b400341e189aa072c006830703b70234361867b088d032630d80c90c49076626b81d8823b0ac432840f983be03e40be811c8397072c26b800d09aa07663c188ba8283007c00e8141073907560c485be8397135426b88bb001a0616105817190ea008209dc7a1096a0082096c44701fe03544cf4119889a0b3406a899481931cb42fb408d889222fc222406b856e19d4003403386320c542224023888e0c74224400d8046135c26a800d07be147428680330692230c4cd404d84aa0082011c00d09ba008c09d83db0065008e26b84d5001a008c1ed837b0f220d3c035804d0a4e02344668653004208fc096408d87b60d3c03586a1113a0ec4141820f011a07e411e823f02160084063830f08410136011800d07b6135c26a804d1176278414b404d87b60132035c07f016a09aa026c0c91175008e26b84d5001a0134293806b02320f0c1ee83e100460e14446802103c20a8c2738065041e0ec421180c70ab5008e0fa84d709aa087c446802312ae1c343f74119809a003429384d709aa04641c28653025a090411f8021065610642188282825b083c13582fb02e207e403f8079097e04b20b8c0fd062d046626b804d09aa003445d84e30232090423e411989c611b2035c00d0a4e08f40ea86d30346046416881d5047a0034293817100d6031c1c38653041e09e208cc16502be080413e80c710e101ae0ea823d001a149c26b826b02e21dbc02c80c707120464035417184d621c40d2404d89ae1354006804d11760f841ee8021039604dc2968201072e0e6c267404d89aa135c45d84d5001a013429680c981fa09ac17d8079123a0aec0648171000d03f600a83b10b6d0136006804d129e26fc4f08282809b0034026818504d61dbc0ec80fd035611440d141d9870a12040ec8a0309de06944df841703c621c20c2c4d509ae003410f818507860f741f087f50042) (ReplayFast.packedGroup 6 0x2bc03982e7069e005c16180dd0865052e2e78a070b0e174c22b88070679038e002816b009a002c0918021019e15f449e8225091202d4058868707420ae41d380e30b1228840a5419b86e60dac2c7417182460014067804d001600842be816b02e209343ae84a10c8a066c14d8691015e0e841d389cd0de215fa0cdc8910cdd061e1c7821c82bf15f402080e30d0e057c14082b882e305ac002804d0016048c01080cf0afa24f405a868705360bf40b884a10c8a22420b8c0cf024601340058171004105ae002804d0016048c01080cf096205c2067c4d9009a048c0058021000a05ac0cd8489030e02d434382b901c60a6c12d824d0c8a06c425080ce83630134005802102c2066e26c81230eba12840c3800b004219140cd80490d0e0a6c0d580e9087a15e20cec8cb0c45066e002804d024601f4005816b0042066c3488041037a1ba20cdc187000a013432281230eba128403e800b02d6008414d819b019e038e0208836819f1d1c0ce8267019e10dc21285e501c606c2067c0cf131d06762e886d70ba5066e0c3800502460134288800b004213d40af4187809a002c091800502b700844a6815b07f105360a685e2800b00140268123001600840ce819b030d067605a80b1038a1a1a0cdc00b024600843ae84c3033624bc4a1868706ca1e9c4aa419b809a144428d800503360dfc03684d9142e269438a82271189066e00581230eba0134261851100420acc34880af0fad05ae16581310426224c32e89990ebe001a002c00b009a001401041678de215aa082c0d50209058e4ac894c82c314340adc4f51209051631084b705da19641d2811700f225920a0c4b70a8104fe4b183c0827703fc0108257027503fe25b80fe8277027c28a8843004103fe17682cb0262125202cc06d01fd001602c807f000a0dfa096c51b0445049e0a2813c824707d42b8411d8a221b2442c411981f624aa071c0e30b7d035e28680d7000e03d4226831501cf13d41ce40d78282035c07340f983721f542d840e1893617da064c4bb0041004e09681270bf1002e026800b001a241c46d800b009a0324006801b097a0094483816b0276143400f801309c20d3a064c04d0036002c00684bd004a241c0b5813b003e03240ef882d1171032600f800b001a12f4026890702d6006c012813b124e03e2005c04d00160324070824b0a2a12e44d140e1801617ac064861d0c760ebc026893d04aa0e52064c00b02ce1824064800b0715032625c88db0eb9002e026800b0972032408c404f840e24ea005c04d003e013c0b380c91262006c08e8119005a056c46888bf01c206a43d386790e82002c00f801303b2001a005c8e302460d341c782d5113e002a070c04f0192013408e81671262007c10f811b08ae1abc07082390d0e0a6c34e80f281c30584064804d003e013c0b38931023a006c08c88bf02c6234433c874101c20dfc3ca813e81c301340ad802d000a048c0fb8687069a0e3c02e805f00c209d409080e10865058645d80c9809a032425c81da829b177439685e481b3173c2e8872d0b950326026804f029a03240f9851b01b203960db85d481b3007c00d804d009e053406c8259010622fc3d386790e820cc42508199043e03240f9851b005a059c0a880e50852115c21c843705361a1c1a6803100860e3c15f82d5001604340cd80ed0a9614ec2a3854f05420c0c26586f502ed039624d84d90c450366027814d009a03240f9851b0036007c072861b0baa17a406c85c3031a089c0ce80310d0e0d3c0b082b9070214fc2ca40e5809e0534064823f09b203920b0c0030245039602681f30a36007c016801b115a03943ae816b02c224e438f829b0d0e0d3411c804b0936017c03081210abd039602681f30a36007c456802d003624e438f829b0d0e0d3411c804b0936017c03080e50abd087e1ab80cd13ce0d3c1528012830b1c7c0ce829b114d03260a6804f0036007c0268907097a2204112816b0276004c1bf868705360ab426c8185019104b622f812c830b01b44568715145905360b3821e809f013c12a848f02ce006c00f804d12621d7428888bf02d214c40a6804f009a09540b3848f048224c428885310eba058c00d80b90af6115c17d849d0e3e128c14d8687069a012c0ee805d04ea080c0c24241809a013c05c848f0235013e12a804d0a2213dc02741f7854a244a0edc8db0a2906be31b84290ded059e1a181f4809f013c0d786648277000c2268123850a19e2026c71907de07dc25c813b001a059c026835b08ea048a0b3c00d09720fcc1f781030fc2111c23a82c5056d01360fb813b001a059c43985170a3e123c1f786a503b60f0c1f781f7091e12e409d800d02ce21cc28f8241009a1a0c3dc88e4809b003402687fb0b7a199c2d442418b9a1a0c3dc88ee83b707dc09d8167001a21cc28b804d0a3e123c34f404d88ee01320b3c00d09720fd41f983ef02d6059c0ed88b9093211d4476413b87de15c40fb83ef02760904320857510c615fa120c51b0cd108fe26c8644827704ec2b683ef03ee123c04d86f50ad5082e39685f8827707dc1f78641091e04ec2ef820b0b9904ee0fb84b907860d1414d813a843f1364299420b8dea18220fbc1f709ae265c0fbc57b07de07940fb849d0cf907de1f781f58c820cfa0f2c57b093615da0f1c4790895078622b846b0be9)) (q (ReplayFast.packedGroup 6 0xd84431406180860182092c3690675048e4568a14822f045c30d411b896e284208bc5950f8e184207ac0f50cfd04461dd8216805300a4003410b84ea110449481a281ff1a4c05d80fe8213031c1c38422810f021c22240ff87d2008207ec8d511b21d1401040f387d20fac01040e98cc6124a073c4b30f0d03960e886d2816307fc0fc80b104bd038e09c81fe808b01142eb40e1856602261a683e306a202241a640dd833627ba046c0fd0119036e4a9859706e217e206cc3ad0bfd035e1aa834f055a0e3a005c42700150356063838703650346292821704f102d6290887e815b050c0c0406780121f0c0218717015a019a011c119004603ec232867b016a069a067c0e10be502e613784fa816f149427d409f879e1ca204dc3790d6d02261a580b70119021e48584488047119415980fb08e6008c08c87a7000e0d9406d84c0809b1014002804c81070eb42f6407781ee227a039c5d10db2174a037c36d0be20dc42c740618f86069c0d283e707c61b0a01ac0350e1d017e3688465048e19ea027c3fd000a1002026c337066a17fa01cc2ab06520b52016c01f003605f409086c304e90096189831f0841003649f834e801702ac27c4005800a002c00685c905a5002e01688f30016009400283df005a1ccc01c850d0a2212e401082570135009600580050a32009401683df009a01dc037809a809b002c0028519004a175c29085eb0c76013c2e240258d4e00b2005c02d11e600b40128391000a017c026800b00c219a405d8020807300141ef86b10072008405a80b100e5002e46c800a80e71af434383a506f2227202fc6a7009b00141ef804d0a22008402f8004804b00b4479802d00e60094037c00507be01f403b84c100dd01f625c808280ef253412c816280e700b400285210a321a9c1c8806080df00141ef86bd0d0e0de420a864905710186246857f0ad215b4030818d0ad501860dd856b040e089c0f7806f03e1002e0058020809f0634113800507be013a02cc2530a2100b62bd849d00b215fc00283df0212018401680890041018600283df0a22017e1d9890480b3001428c857e809b00141ef846302de144201cc9c30d6100b62bd849d000a0f7c01680590072013402f8631000a0f7c0f981ae80bf007c47d808280b312f4286404d800a0f7c23184bd021100e6016800507be0954288402d800a14644d1802d000a1464290803900b2013424e80e4809b17642f68205009901660028519005a00e41ef808302d2208410183ff009b001442984d10b3100e601680050a32148401c83ff0c6e17642e385ed031a089c0dd804d0c62115c0c2404d8bda171c2ec82270036007c00283df02f201641bf40398af6001428c83df0172006c016825505f600e414d849d00bd00e600283df0d0e04441a6402d800a14644d180258d8a15c2005c3f50e910016002804d001a00e4258850d0a3e25340168025001601cc41487f900c20e841a7807709d6111a030c005004a002c026800d00722534258850d0a3e00b4039825d00c211d4223868b00ef045c2a2849280e71e0c0b14061800a01340068039096200944a684890016018415b88b9088a211406a84928073001426b803880c3009400680890a3e021a01cc8bb005b1354002c005005a175c30e85a3000a00b430e812309e2018401c82ed09da0a6c154820b124100e6030802d000a1874091800b009a008401c816309b2096c3ae84a100921a1c14d862f0c4e1914212886f01d210ea01cc0210bae17140398687008202d42cb807d007217aa039c4d90536056c31786270c8a1094385802102c21d72030c005071500f64a1886e805b002c026802d028a00b400289a2805b0014005804d09b204ec3f2400582460134002802d007a0a7447e804d000a048c01e829d005a0184351865b039601dc09f4061824601340308687006200f40168005053a1d7411289cf02b21ce42e34061807a00b40268123000a0a743ae822505360ad44e7815900bf046c22b80f2807b00b4002804d028200b41ff857e805b13640028123009a00b425b82ed0d46027c07f814f09da01b4112829b0552125409280d9029a062c10281ec805b0014091804d005a00f4392805f03e6039c18a8687069a00c4021815280bf013401e800504a62144288831901cd00f601680050246013400e800b007a0a740f988a10eb900f60168005003a048c026803d00be0aa43438913103219ac1d284f506321fa202fc38f021500f60028123007a0e04481403d800a048c462803d044a017c34380310e71017e026831d062a039c286403d800a048c026802d0c8a120c096874300161d74250831d130210e4343834d0ce203a402f8061030616bc24d85aa805b0014091881d056a12ec34381a10246013400282b50d0e022428d801d0016021c016804b09ea19aa016c2b5069a1a1c25d801d007a0e0406b848b08890016091800b009a008400280cf0afa05ac016807304b6012449e8687069e136c0af8187058606940d581d1020e0344219407382d6033c002804d0016048c010815f03360134091800500160084067857d02d6057c0398691015e0e841d3856b0de2064a039c123009a002c0108005019e15f40b5817101c609343ae84a102be061c016829b029601cc1d380dd08ae10dc266833a81bb1bc43184073854a222c1d087e3000e) (ReplayFast.packedGroup 6 0x8c60ca85d4845b07340ae4227874e1d2c0e641f1819607c2040c081043107de3ff80da83cf070c0f3801683e321dc010406b850a1f9a017c02f03e2247a032c23d03f2117403282770ed601aa02ac0d70062015202cc059069904960fb81b9004102be05787c7009902be1a0812500d900be057849b005d088e258851904c5061e0e48187032a16620a9c10102a5087e09c8020803f0acc00f410b847a042a001c391000508761c883fa84370e8c2b94219874215ca040c0810ae5084e174857284170ee42b94207873215ca03cc0790ae501fe03f857283ff0edc2b941f787e215ca0fac3e10ae507ce1ee857283df0f6c2b941e7876a15ca0e6c3b30ae5070e1d88572837f0bb42b941b987da15ca0d5c2ef0ae5069e17385728217074c085401b803607b20cdc24511e901c60b1807082730de447f40078272001a02bc0570ab906360c6803c8127024c04241878f1e01ea0bec363007905961e180310f5d013e004804e82bb0e742b94147838615b2027c479009d03ee12881a4809f03ec0be804f10ae1d4a07bc7ff100a03dc02181d7034d050e22b843881f3154c07c413d8aa6057206bc55301ad01162a9804481b7154c06d40dd8aa60372009c553002504ce2a9821a822f154c1af41138aa622c206cc553037d03362a985b0818b154c30e40b18aa617aa057c5530c69029e2a981e6810b154c2e240838aa614a2036c5530bf1019e2a9860880b3154c1c7404d8aa6165a01ec5530c5d00be2a98626803b154c322401b8aa6037403380cc802b1eb42858772802303cc08940058aa6136c000c03d1042094c00081ab0ed6059409e80b10afe001437c80e5030d001601e86cf00da094c00081ab104205942bf80050ae613f40088021103a12ec0268851078603cc30783928023094c00081ab01f600f4410876b02ca04f400a800500220efc367857f09fa00740dc802f014e006c179885100b20134221828705160cbc042852108360d5c0f88083067502162a9860f0c9900f6101819b0afd006e042803d0cd900061298005000203140fc40018aa600141298001015e05a44338165003607ec1368203115e21441e180310afe13f429883e5022e075c026835f09e60d1c06c41178aa600144d1808309e5006e2a9800504a60004057816910a215fc2b981170036010c30780dd0e95045e000800500da094c057816910ce21441e1857f0ae613f41f285210a0e01340f883930107050c0e68082815f051c09e8011015d00061298005000204cc08b400192c2000208bc11701e6044c2bf8187800a12740c3838c822f15fc0f78043000a127408b41f18aa620420f7c57f03da248c01880050ae621944c641ed8aa61902000c1f9000208020f4c55303d106de2a984da831320bc0104127836e09f208ec1890239034e00285728163034c093407b885e175a031c291092e124c0588319030500a602187c306aa0acc4a887bd03560d94031802900f611a20d0c2a90041062e121894c831322043d64149844a225208ec51b11020472073c0fb01ce058c44a40d1844a0f6435d80e681670a8421e408b9042214409b87ac8003022c000402f816600ba064c90104dd03160a4820080e3074c0c54007826e04c4038802105c20bac00340bb8a4a085c0688277018a068205ac521016a02ec064818883bf0cb408441db801e1c6a0ecc8050ffd072e0ab843c806711c41568049008e0a2c0198286825f04bc204823a830b04bc0c24019803215420e2c359067d06f601880e483770a6c3b38500837301ec0fd41058926059408241b7902609e20a4c08b015d04860ca85ce823f06542b5404f823e0524090401f850a0abc39d401b803e006c02740b7842e02da014c19f005106c629a83268327128408c839e831b164c1b3860482bb18743048977078a001430940a38326181201bc18d0cae1e6c11880a3061600da056c15d0159061644b853882770744011408d88f20ab41c0808c81bf074c12487bc81ab05c4010409386ba16ea048c35d06de17ba038c139026201ec03882e5002d001e0038016807f07743ed402d818e07441c3847f01aa00243bf80df007e061400b8091012600b4010832b062204ea0d7c049128905de0aa8176834706542ed41a182fe005a0cdc49d000a061c2794095812a0c4c20f4193884a180a0c4c50f0a1a092c0794103808606ac08181890041062e0658a1d034906261be8170830f0eb43084185865a0a3c16d4183929e07e20c0c58d0c6105f623c821882f312a440b417187ce22f20b7c1d702dd02361a8834d008202320b7c0430d3505ae1eb889882c70914123802082c303cc28940af82c202bc0004161942602bc001415f8a421baa0adc2b50699056622a84af0611054e46381a280c30df4030414f836a0624051406183a601820a6c0c703a609f20a5c4ab045a140a0a2c3c306961afa097c3cd013a102a02fc47300be2252033c1d70702019a042c0b3025d01d61ba84c8800f01d4003407b80f6001a023c047000d00ae015800681030204003400380060212000c0010109012e000804a82870eb42d340838106178203ec01f0036013c03e40ff8a42236407f4141894e19c209fc34f06aa0de415c413b818e0e1c20d412b86f20d4a013c23d107e155c108806504ee09e405681430da622940138007027a1164186812a825b))) (q (q (ReplayFast.packedGroup 6 0x2e4a3800989b20024009801b001e002c017806101b604e4036400f8012006c2928025005e009c06381d30e36010c007812b02c6053440a81a8805305c410f40278026036c1ab8009004a00bc023819900360984013839f00520a4c0bc850103d6029411d813902a20352013c01301b60d5c0048025005e006c29282ad0052009c1a8819f028a1952017c0130036149408b81d3004e0452012c01300170d5c017802503ee009400d81d10a4a002c20c83bb017623340b140258036066c402400b80360744195832d02c602ea004c03700260d5c00d8067001600d40048373066e018c06381150036149401e83e3004a032420e40098036002c0338037006a004c1ab852506e60cdc03180c703ba01ac4fb83c30dce0d342108009113a0c3c39d406b8036084405c40638b26164436d8584801700dc00e801306ae006c2928743073e002c03580c700f6140403183c30222107203dc5c30b5e19c4316406b8e860dcc2c98583111e1612033c037003a004c017809306ba028c30281410b4900de0098357006e019c035809700db00f408a406b8036004c1ab8091022e031c08a801b007a12cc1958901047d019e01b80f9002600a41ab801b0a4a08441b9896d018e15ec031c4a50e1220041e18225084209ec1918172806f004c1ab81b3001600bc1a18097007a15ac1b9836f006e161404685b8807b006c29283d90079002e009802f068606cc1ab80630e8e011c4d28373066e002c01b85c28017002c2694047803614940e681fd03de011c20c82f500d5018e00d821106e625b405c801a805f006c0488109022d004e26c8581005e1b84009868e806b006c29281cd03fa07bc0318219034e06ac4058819027d00be37081e50036149401a802f01ce159c2e88227026900be00d8067086a06cc0ea85bf02f208dc0a785370a9201b42e880d1005d01b634080ef0d6900d637081e50036149403680e70ace089c01a406d802606cc434403d839e09bc01e40138112004a033c01b039a07f40d380b680c707340bb402f839e09bc01740558e422252027c45f10d100f609a801a806b04d42b5402f8036149409a40298ace048a00dc4d90aba00d40148057007a07b400d83f7005d00f6014854d01a500d6070802904460792017c4530d1d00a601a85810a0200a401a802f018a02c404d858107860f1c395807b009a00f4105824c807b16b401e809a809b07fc123403d80c6005a01ac029005e160425084a7006a00f406280b10366013c06c81c100da0334089804d06d211340b7829b00ce04f41a24035805e160404d80290162015404d8029005e1604253803d095612a425080c5016214f404287b7044a08a4117807b019e0ea401a8337015d00d606283a903da019c19a833d0069033e480815b042a07ea02ac4a1018a04f41e384ff00aa01ec10286a88053136407084d9005215b202ac90102b6082c10a8079043213a40924029819e026c017858101c61b8407a872b0ba21d8407b802910ea0492014c02900aa164207bc6b90b7d03d622f814710d1038e250805701c6051c434857681c7113c36880f8819f00bc2ba409b89b20792031c13100c500be26c802e8103159c2e940738b3e03dc2c3402f805e15b2023c1ef069900be2c08047010200bc37080cf06f203d439585010786026c39880728137038c0d7809a81eb022425080e30d1d033e1de83c301121ff434740478b021b8404080890d1e00bc3708081008e038c2508737019d038e15687e10205011e040802f0dc2011c15680e30942140c115856881c70414226408986f2113c00e82ad0111013e05881c102660364026804f019900be040802f01c603d44a34103900a1ff207ac0f5093617544ea81bf05260f0c3fe40f58bca02ac39585d0805f251c04080e3005e038600e868e805f0afc201804701f200bc50b85a101c2043c2d740e1894a126c400814b02ea08bc26583050361011e15683790ffa03d423c83e7100a03841a881e31426011c0b4884b0401038e36f8532810315742c080810ad9033e25a84b303e2008408181e900921bca040c1f3045215ac06781f3010215bc1b78225039e15340714081845208940c4856b0122073c2a686c10101062604884a10ad615340c441f383e6140a0fac02100fe08620f9c6e103e602740a3826883e712ac1a184030ade0dbc2a686b28313240404081f503e60622071c1ef0103073411681a7035616b400b808100f2038a0fec1ef0459033e26c802f0aee051c16c842b019d07ee03c81fa83af0ce41e786ee809f075c02741bf8f8a1f342804155842605520b5c16b047505764008606818706fc0ae408788e20ab4043404181860102074c0e903f900261c080090489042629280b902220424196821683fb04c44f583d9040e07f2015c0c704820f64015820d10b500ae06381e70496069c107802b002d092e139802103ea0572120c1bf13d6092a0d9c1b30ab9086e2598240836b0614207840d074e0f0c0ae415b82b612420d9c1b50ad1056e0d38016801b2014006409787c6056a015c07901c6025c01581ab0435010602083810365093603c82188497079c0bbc1bf02ab07cc0ae40b98a4a09fc0bf80b880330f341e584ff0996055400c8176830b0f1c1d58184848f069c0ae4245859206ca120c1bf092108fe292826f084508e622d84570199) (ReplayFast.packedGroup 6 0x1a52001c037000600440d681b3000e1ec40e48593018e002c319852101fe09240af8005007e12140bf80f302c200d4027400b800e000c00881b30f6207242c980270c0a0664130800b0032065441985d3001a0f3c19c86ab112e05aa006c013116d002e3f68007802206cc00187b10392002c003800d001e00142cd860d0672127c315802d0bfa06f4393400581fe0012007c015008d0036008800700161ec400b8011036608f4001807b0b3a0f8c157834d066e0eb41ab833a800f00440d98003001a007c00787b10366000c0ca80070bb600b407f8044801f000c00881b3001a1ec400787f4803f1ec401381c910da166a006c00b002207240e381b3000600a400687b1032a001c016808c801b0654039400b802206cc00681c900061274370885500161652006c0d30346004422b81b30006129c0068029012a1ca41eb83d50f6206641308195000e00b428185cb00ea08ea006c1b3000607bc3ff80068017002c0064017813e15c2008c0110dc10056121881a80231a542bc811f10aa000c0128015033207ac13080110122129c34683d10a020f4c11d815705b2050a008c0030022047a006c1ef043201e4006824702ee005a008c45710aa127402981ef01b600441b98594803305f4016818c8023198409c8011053620bc09b84a1030610dc101818e802b03fc000401383ba00aa001c03700ae007c00180d3049200540098009875a0022009c7b10026034c1d584f304060064002875f011621ac437811a802b15d400180d3003e0eac00a819509e6080c03680e510e21b3a00ac0030492034c1d584f304060064002807b01fa005449a401981a60eac0b34003803e000c3d880130aea0d0c001801f0582019c2c082610032020442f807e80331ec411c84a70d1a140400c80528007007c00181c90ac9000e00f8003002725ac02940038b0200940e88067003e004c30c849d0d1a186c11281950b3a173c010808900921df40014013804a066400f82610026164c1bb8195010a00842e94013804a04341308457093a129c34687610a0208940ca80210026167411885cb0356024a010c23d00f616740dc8213055e024c02c401f806e007c02b401987960f342538375080e226c00c8537047603ac2aa80b2803f007c0108041005e0482020c1d3000a2154457807d0e9e041c08d87a0805f008412480d303a6037c0ca85cd11560692010c5750b02008442a802f025a1812017c4a70dfa15c2010c581003e0824253868d0dfa08943df89b6803f015c0ee801f01a60924452802f0082001404787770e9e00ec08d80208083010403081c500a9010609081950f761732017c24903ba1ef200fc581004a007c0c9802f10aa020c24e89bc805f0664086802f00c601ac02684290d1a115c11982350081007e2c08043003d01d614f81ca808700bc42a86e0803f160403b80630d1a140411283c300ea1674021801f06a900be0868261005e07840ca85cf0ba6172c34680130e5100be01780f0812b06542e6406d80da20d42c34093854a1dea024c04901f50246034859a811b174c2e681d70b95002e0e1800b03cd005e10780168113074411e807b05c60b742974085878e0eac34b8897025d020e03180750ec601aa03fc23d10aa252c0fc875b015a09ea03dc0e503361302003c007030d001600380048003001c0004077800e060203ac007130d01b60038a0680d7001c31b4067800e020a031c0070c610186003861e80ab001c305404f800e0882026c0070bb1011e42a859a80431d5c0104041800e18c40ac85370a9218dc07685b4802f005c0948182807b173443c85ba806f001c2bf4035812a130a014c19511dd009e021883103b1009600381b6803b07bc3fe401b879206ec407401186f200a2003c55d09b2001a007c0770021001e07080070036034c05a811d0c861532003c58109b2001a004c8350b1d001e0078009003600d40038025004e02ac31280370ba20b0401e801d0c4601044ba87288083010c4188761024a28941aa403790aa25d43844027804a001c01a800f0332002400d80370582043401e839f004e200c3ba86ad0ab214dc4c2854901da1b52013c04310621d840928026807b05bc0a486cd02b900de0038035001e00dc0c8801b001221543bb80310936030201bc0070036003c01a8009006e1c14003839f004a00d4007801b10aa126c4d9403790f205bc2ea89f10e11009600380090cbd001e00d800f006a002413080250c2e001c2e882c10d0200dc00e8623094e1ca41e189750086140c1a780190702150a01bc16f0dbe180a003c009004a185c01a8007001d00be021802f008220c40d0402780861f0c1aa83810536009a017c3810c95001e0cc801b04c207ac11e855710aa00bc41f86430ec20f1c10e8137000e128425584a9094e141411d8099013a02840108075081a22a42f783230c0a0aac1904035806a15da017c01b047a155c0e7883f026e001c0174035804a013c0e4879e804b117c01287b110d100be03f80790042005c248831f0099009600d8009001e117c2ba80250d1d009e36c819c804b039c02a83c90ae1003e007857680270c9400c400f8366013a006c125018607d2005c13101d1002626c800900260d74306801b06e6166c1b785fd018e0d5c292800b02720034007811104de05ec46d827a801f006c29281df016d)) (q (ReplayFast.packedGroup 4 0x15b4000c55d006e00040d98007000500060028001022e014a000c0570012002c00080c7022a213c085400b8d2a00242b38003000215ac0e980c70da601c4085845d041e04040e1815500750026001802500be015a002c00503661ec4001813b0049001634a800300020094002800900d21592004c00300020094002801d01b6014a002c13b0682076a000c0370002001406980dd0d3a0022000c057000600141fb864301a600940ca869d0b9e1804000877702ca062a002c003000a06cc003c7b110f2047a002c0050c86014c34a80050c860654001802500ce16040e980070b9e1804369845d00e200c408080bf00760ac41098287051a083c10d8064800f000c0338005004a001c00581950ad61604002864304c201440c281d300060094033823d0da6117403880cb0202049c01d80bd0562084c0da8287064a10b400d85ee8017074c23880f1047a1b4c03880cb02a600ec093828b00ba016c01c82d6800f00140ca8003004a160434a819910f2046401e85cf09421bf2002c0050f62001c005806f00a5002e0038003004a0014033858108e21b1c15684a10892140c280816d044a0f0c00580a7010e049c06b80a90095002e15684710e0600cc1aa4007800a0b0434a88550ad500160018005035a06cc073802303c9001600180250276) (ReplayFast.packedGroup 0 0xaba00dc0008147032e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2304186 : (runProg 6 (evenMask 217) (s2304186,get4 s2304186 0) p2304186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h2 h26 h42 h54 h56 h58 h59 h61 h64 h120 h122 h188
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2304186 := ⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1480 u89 89) u125 125),Z2433,Z4124⟩,⟨Z625,(R u65 Z1670 65),Z2693,Z625⟩,⟨Z939,(R Z1952 u118 118),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z939⟩,⟨(R (R Z1212 u72 72) u120 120),Z2258,(R u2 Z3937 2),(R (R Z1212 u72 72) u120 120)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1532 u90 90),Z2486,Z4146⟩,⟨(R u7 Z703 7),(R (R Z1768 u3 3) u33 33),Z2806,(R u7 Z703 7)⟩,⟨Z1002,Z2005,Z3300,Z1002⟩,⟨Z1365,(R (R Z2325 u105 105) u125 125),Z4035,Z1365⟩⟩,⟨⟨Z507,Z1563,Z2627,Z507⟩,⟨(R (R Z760 u8 8) u14 14),(R (R Z1820 u34 34) u164 164),(R Z2854 u120 120),(R (R Z760 u8 8) u14 14)⟩,⟨(R Z1056 u69 69),(R (R (R u42 (R (R Z2143 u10 10) u34 34) 42) u58 58) u170 170),Z3427,(R Z1056 u69 69)⟩,⟨(R u26 Z1387 26),(R Z2381 u106 106),Z4071,(R u26 Z1387 26)⟩⟩,⟨⟨Z563,Z1587,(R u56 Z2659 56),Z563⟩,⟨(R (R Z892 u66 66) u90 90),Z1881,(R u122 Z3090 122),(R (R Z892 u66 66) u90 90)⟩,⟨(R u71 Z1144 71),Z2229,Z3854,(R u71 Z1144 71)⟩,⟨Z1420,Z2412,Z4093,Z1420⟩⟩⟩,⟨⟨⟨Z187,(R u26 Z1488 26),(R (R Z2456 u64 64) u176 176),Z4129⟩,⟨(R u70 Z664 70),Z1720,(R Z2698 u120 120),(R u70 Z664 70)⟩,⟨(R Z949 u67 67),(R u7 Z1976 7),Z3246,(R Z949 u67 67)⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2268,Z4019,(R u57 (R u26 Z1220 26) 57)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1538,(R u57 Z2499 57),Z4151⟩,⟨(R u71 Z717 71),Z1777,(R u56 Z2814 56),(R u71 Z717 71)⟩,⟨Z1032,Z2038,(R Z3311 u120 120),Z1032⟩,⟨(R Z1373 u123 123),(R u42 Z2330 42),Z4040,(R Z1373 u123 123)⟩⟩,⟨⟨Z519,Z1567,(R (R Z2644 u113 113) u123 123),Z519⟩,⟨(R Z786 u72 72),Z1832,(R u56 (R u54 Z2863 54) 56),(R Z786 u72 72)⟩,⟨(R u70 Z1095 70),(R (R Z2194 u59 59) u171 171),Z3501,(R u70 Z1095 70)⟩,⟨(R u26 Z1391 26),Z2388,Z4077,(R u26 Z1391 26)⟩⟩,⟨⟨Z578,(R (R Z1612 u64 64) u160 160),Z2663,Z578⟩,⟨Z898,Z1889,(R u122 Z3094 122),Z898⟩,⟨(R u71 Z1152 71),(R u42 Z2234 42),(R u2 Z3909 2),(R u71 Z1152 71)⟩,⟨(R Z1427 u90 90),Z2416,Z4097,(R Z1427 u90 90)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1511,Z2468,Z4135⟩,⟨(R u70 Z676 70),(R (R Z1741 u66 66) u106 106),(R (R (R Z2747 u113 113) u118 118) u125 125),(R u70 Z676 70)⟩,⟨Z981,(R u71 Z1993 71),(R (R Z3260 u123 123) u125 125),Z981⟩,⟨(R (R (R u26 (R Z1292 u10 10) 26) u58 58) u154 154),Z2276,Z4025,(R (R (R u26 (R Z1292 u10 10) 26) u58 58) u154 154)⟩⟩,⟨⟨Z474,Z1547,Z2583,Z4156⟩,⟨(R u71 Z726 71),Z1784,Z2843,(R u71 Z726 71)⟩,⟨Z1039,(R (R Z2061 u72 72) u120 120),(R Z3316 u120 120),Z1039⟩,⟨(R u26 Z1377 26),Z2357,Z4045,(R u26 Z1377 26)⟩⟩,⟨⟨Z527,Z1572,(R u56 Z2648 56),Z527⟩,⟨(R u65 Z821 65),Z1841,(R u57 Z2928 57),(R u65 Z821 65)⟩,⟨Z1110,(R (R Z2220 u105 105) u123 123),Z3550,Z1110⟩,⟨Z1406,Z2396,Z4083,Z1406⟩⟩,⟨⟨Z609,Z1629,Z2676,Z609⟩,⟨Z925,(R Z1901 u69 69),Z3158,Z925⟩,⟨Z1158,(R u42 Z2238 42),(R u2 Z3919 2),Z1158⟩,⟨(R (R Z1451 u61 61) u157 157),Z2421,Z4105,(R (R Z1451 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1523,Z2482,Z4141⟩,⟨Z686,(R (R Z1745 u66 66) u106 106),(R (R Z2752 u113 113) u125 125),Z686⟩,⟨Z996,(R u71 Z2000 71),Z3293,Z996⟩,⟨Z1322,Z2311,Z4030,Z1322⟩⟩,⟨⟨Z501,Z1553,(R (R Z2616 u59 59) u179 179),Z4161⟩,⟨(R u71 Z732 71),(R Z1795 u67 67),Z2847,(R u71 Z732 71)⟩,⟨Z1048,(R u57 Z2076 57),Z3386,Z1048⟩,⟨Z1381,Z2365,Z4065,Z1381⟩⟩,⟨⟨(R (R (R Z553 u4 4) u10 10) u140 140),Z1578,(R u56 Z2653 56),(R (R (R Z553 u4 4) u10 10) u140 140)⟩,⟨Z872,Z1850,(R u122 (R u121 Z2977 121) 122),Z872⟩,⟨(R u7 Z1129 7),(R u42 Z2224 42),Z3689,(R u7 Z1129 7)⟩,⟨Z1410,Z2404,Z4088,Z1410⟩⟩,⟨⟨Z616,Z1636,Z2683,Z616⟩,⟨Z931,(R u70 Z1940 70),Z3200,Z931⟩,⟨Z1190,Z2254,(R u2 Z3927 2),Z1190⟩,⟨(R (R Z1476 u89 89) u125 125),Z2427,Z4110,(R (R Z1476 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1481,Z2435,Z4125⟩,⟨(R Z627 u69 69),(R u65 Z1673 65),(R Z2694 u120 120),(R Z627 u69 69)⟩,⟨Z942,(R u7 Z1965 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z942⟩,⟨(R (R Z1213 u72 72) u120 120),Z2259,Z4015,(R (R Z1213 u72 72) u120 120)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1533 u90 90),Z2487,Z4147⟩,⟨(R u7 Z704 7),Z1773,(R u56 Z2807 56),(R u7 Z704 7)⟩,⟨Z1003,Z2011,Z3302,Z1003⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R Z2327 u105 105) u125 125),Z4036,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z510,Z1564,Z2639,Z510⟩,⟨Z771,Z1827,(R Z2855 u120 120),Z771⟩,⟨(R u70 Z1086 70),Z2170,Z3446,(R u70 Z1086 70)⟩,⟨(R u26 Z1388 26),Z2382,Z4072,(R u26 Z1388 26)⟩⟩,⟨⟨Z569,Z1590,(R u56 Z2660 56),Z569⟩,⟨(R (R Z895 u66 66) u90 90),Z1883,(R u122 Z3091 122),(R (R Z895 u66 66) u90 90)⟩,⟨(R u71 Z1146 71),Z2231,Z3866,(R u71 Z1146 71)⟩,⟨Z1421,Z2413,Z4094,Z1421⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u26 Z1494 26),(R (R Z2458 u64 64) u176 176),Z4130⟩,⟨(R u70 Z667 70),Z1722,(R Z2699 u120 120),(R u70 Z667 70)⟩,⟨(R Z950 u67 67),(R u7 Z1978 7),Z3247,(R Z950 u67 67)⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2269,Z4020,(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨Z448,Z1541,(R (R (R (R Z2565 u18 18) u34 34) u58 58) u178 178),Z4152⟩,⟨(R u71 Z720 71),Z1778,(R u56 Z2815 56),(R u71 Z720 71)⟩,⟨Z1034,Z2042,(R Z3312 u120 120),Z1034⟩,⟨(R (R Z1374 u89 89) u123 123),Z2332,Z4041,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R Z521 u67 67),Z1569,(R Z2645 u123 123),(R Z521 u67 67)⟩,⟨(R Z787 u72 72),Z1833,(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z787 u72 72)⟩,⟨(R u70 Z1097 70),Z2214,Z3505,(R u70 Z1097 70)⟩,⟨Z1392,Z2390,Z4078,Z1392⟩⟩,⟨⟨Z579,(R (R Z1613 u64 64) u160 160),(R u56 Z2664 56),Z579⟩,⟨Z907,Z1890,Z3095,Z907⟩,⟨(R u71 Z1153 71),(R u42 Z2235 42),(R u2 Z3911 2),(R u71 Z1153 71)⟩,⟨Z1428,Z2418,Z4099,Z1428⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1516,Z2470,Z4137⟩,⟨(R u70 Z677 70),(R Z1742 u66 66),(R (R (R Z2748 u113 113) u118 118) u125 125),(R u70 Z677 70)⟩,⟨Z984,(R u71 Z1994 71),(R Z3261 u125 125),Z984⟩,⟨(R (R (R u26 (R (R Z1293 u10 10) u18 18) 26) u58 58) u154 154),(R (R Z2299 u61 61) u173 173),Z4026,(R (R (R u26 (R (R Z1293 u10 10) u18 18) 26) u58 58) u154 154)⟩⟩,⟨⟨Z484,Z1549,(R (R Z2590 u113 113) u118 118),Z4157⟩,⟨(R u71 Z727 71),Z1786,Z2844,(R u71 Z727 71)⟩,⟨Z1041,(R (R Z2062 u72 72) u120 120),Z3328,Z1041⟩,⟨(R u26 Z1378 26),Z2358,Z4046,(R u26 Z1378 26)⟩⟩,⟨⟨Z537,Z1573,Z2649,Z537⟩,⟨(R u65 Z824 65),Z1842,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z824 65)⟩,⟨(R u7 Z1113 7),(R Z2221 u123 123),Z3610,(R u7 Z1113 7)⟩,⟨Z1407,Z2398,Z4084,Z1407⟩⟩,⟨⟨Z610,Z1632,Z2677,Z610⟩,⟨Z926,(R Z1902 u69 69),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z926⟩,⟨Z1163,(R u42 Z2239 42),(R u2 Z3921 2),Z1163⟩,⟨Z1457,Z2422,Z4106,Z1457⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z1528 u90 90),Z2483,Z4142⟩,⟨(R u7 Z688 7),Z1746,(R u56 (R u54 Z2754 54) 56),(R u7 Z688 7)⟩,⟨Z998,(R u71 Z2002 71),Z3294,Z998⟩,⟨(R (R Z1344 u59 59) u155 155),Z2317,Z4031,(R (R Z1344 u59 59) u155 155)⟩⟩,⟨⟨Z503,Z1555,(R Z2617 u179 179),Z4165⟩,⟨Z735,(R Z1797 u67 67),Z2849,Z735⟩,⟨(R Z1051 u69 69),(R (R (R u42 (R Z2138 u34 34) 42) u58 58) u170 170),Z3388,(R Z1051 u69 69)⟩,⟨Z1382,Z2369,Z4067,Z1382⟩⟩,⟨⟨Z558,Z1579,(R u56 Z2654 56),Z558⟩,⟨Z875,Z1851,(R u122 (R (R Z2998 u90 90) u106 106) 122),Z875⟩,⟨(R u7 Z1130 7),(R u42 Z2225 42),Z3756,(R u7 Z1130 7)⟩,⟨Z1411,Z2409,Z4089,Z1411⟩⟩,⟨⟨Z618,Z1637,Z2687,Z618⟩,⟨Z933,(R u70 Z1944 70),(R (R Z3208 u118 118) u125 125),Z933⟩,⟨Z1191,Z2255,(R u2 Z3929 2),Z1191⟩,⟨(R (R Z1477 u89 89) u125 125),Z2429,Z4111,(R (R Z1477 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u26 Z1482 26),Z2437,Z4126⟩,⟨(R Z628 u69 69),(R u65 Z1679 65),(R Z2695 u120 120),(R Z628 u69 69)⟩,⟨(R Z945 u67 67),(R u7 Z1967 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R Z945 u67 67)⟩,⟨(R (R Z1214 u72 72) u120 120),Z2266,Z4017,(R (R Z1214 u72 72) u120 120)⟩⟩,⟨⟨(R u65 Z399 65),Z1534,(R u57 Z2490 57),Z4148⟩,⟨(R u7 Z706 7),Z1774,(R u56 Z2808 56),(R u7 Z706 7)⟩,⟨Z1004,(R u56 Z2028 56),Z3306,Z1004⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z2328 u105 105) u125 125),Z4038,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z513,Z1565,(R (R Z2641 u113 113) u123 123),Z513⟩,⟨Z781,Z1828,(R Z2856 u120 120),Z781⟩,⟨(R u70 Z1089 70),(R (R Z2191 u59 59) u171 171),Z3472,(R u70 Z1089 70)⟩,⟨(R u26 Z1389 26),Z2383,Z4074,(R u26 Z1389 26)⟩⟩,⟨⟨Z575,(R (R Z1609 u64 64) u160 160),Z2661,Z575⟩,⟨(R (R Z896 u66 66) u90 90),Z1884,(R u122 Z3092 122),(R (R Z896 u66 66) u90 90)⟩,⟨(R u71 Z1148 71),Z2232,(R u2 Z3903 2),(R u71 Z1148 71)⟩,⟨(R Z1423 u90 90),Z2414,Z4095,(R Z1423 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1509,(R (R Z2460 u64 64) u176 176),Z4131⟩,⟨(R u70 Z668 70),Z1725,Z2700,(R u70 Z668 70)⟩,⟨Z951,(R u71 Z1988 71),(R (R Z3258 u123 123) u125 125),Z951⟩,⟨(R u57 Z1229 57),(R Z2270 u106 106),Z4022,(R u57 Z1229 57)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z1543,(R u122 Z2581 122),Z4153⟩,⟨(R u71 Z721 71),Z1780,Z2817,(R u71 Z721 71)⟩,⟨Z1035,Z2048,(R Z3314 u120 120),Z1035⟩,⟨Z1375,(R u42 Z2335 42),Z4042,Z1375⟩⟩,⟨⟨(R Z522 u67 67),Z1570,(R (R Z2646 u113 113) u123 123),(R Z522 u67 67)⟩,⟨(R Z789 u72 72),Z1837,(R u57 Z2926 57),(R Z789 u72 72)⟩,⟨(R u70 Z1100 70),(R (R Z2217 u105 105) u123 123),Z3522,(R u70 Z1100 70)⟩,⟨Z1393,Z2392,Z4080,Z1393⟩⟩,⟨⟨Z580,Z1617,(R u56 Z2665 56),Z580⟩,⟨(R (R Z919 u3 3) u17 17),Z1892,Z3096,(R (R Z919 u3 3) u17 17)⟩,⟨(R u71 Z1155 71),(R u42 Z2236 42),(R u2 Z3913 2),(R u71 Z1155 71)⟩,⟨(R Z1449 u157 157),Z2419,Z4100,(R Z1449 u157 157)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1517,Z2473,Z4138⟩,⟨(R u70 Z679 70),(R (R Z1743 u66 66) u106 106),(R (R Z2750 u118 118) u125 125),(R u70 Z679 70)⟩,⟨Z986,(R u71 Z1997 71),(R (R Z3263 u123 123) u125 125),Z986⟩,⟨(R (R (R u26 (R (R Z1294 u10 10) u18 18) 26) u58 58) u154 154),Z2304,Z4027,(R (R (R u26 (R (R Z1294 u10 10) u18 18) 26) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z1550,Z2594,Z4159⟩,⟨(R u71 Z729 71),Z1789,Z2845,(R u71 Z729 71)⟩,⟨Z1043,(R u57 (R u42 Z2067 42) 57),Z3382,Z1043⟩,⟨(R u26 Z1379 26),Z2359,Z4063,(R u26 Z1379 26)⟩⟩,⟨⟨(R (R Z550 u10 10) u140 140),Z1575,Z2651,(R (R Z550 u10 10) u140 140)⟩,⟨(R u65 Z830 65),Z1848,(R u122 (R u121 Z2973 121) 122),(R u65 Z830 65)⟩,⟨(R u7 Z1118 7),(R (R Z2222 u105 105) u123 123),Z3645,(R u7 Z1118 7)⟩,⟨Z1408,Z2399,Z4085,Z1408⟩⟩,⟨⟨Z612,Z1634,Z2681,Z612⟩,⟨Z928,(R u70 Z1935 70),(R u122 Z3196 122),Z928⟩,⟨(R u56 Z1181 56),Z2240,(R u2 Z3923 2),(R u56 Z1181 56)⟩,⟨Z1462,Z2424,Z4107,Z1462⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z1529 u90 90),Z2484,Z4144⟩,⟨(R u7 Z694 7),Z1752,(R u56 (R u54 Z2755 54) 56),(R u7 Z694 7)⟩,⟨Z999,(R u71 Z2003 71),Z3296,Z999⟩,⟨(R (R Z1345 u59 59) u155 155),(R (R Z2323 u105 105) u125 125),Z4033,(R (R Z1345 u59 59) u155 155)⟩⟩,⟨⟨Z504,Z1561,(R (R Z2619 u59 59) u179 179),Z4166⟩,⟨Z739,(R Z1798 u67 67),Z2850,Z739⟩,⟨(R Z1053 u69 69),(R (R (R u42 (R Z2140 u10 10) 42) u58 58) u170 170),Z3390,(R Z1053 u69 69)⟩,⟨Z1385,Z2371,Z4069,Z1385⟩⟩,⟨⟨Z560,Z1581,Z2656,Z560⟩,⟨Z878,Z1879,Z3052,Z878⟩,⟨(R u71 Z1139 71),(R u42 Z2226 42),Z3757,(R u71 Z1139 71)⟩,⟨Z1418,Z2410,Z4090,Z1418⟩⟩,⟨⟨Z619,Z1638,Z2688,Z619⟩,⟨Z935,(R u70 Z1946 70),Z3211,Z935⟩,⟨Z1194,Z2256,(R u2 Z3933 2),Z1194⟩,⟨(R Z1478 u125 125),Z2430,Z4112,(R Z1478 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1485,Z2440,Z4127⟩,⟨(R u70 Z661 70),(R (R Z1687 u105 105) u113 113),(R Z2696 u120 120),(R u70 Z661 70)⟩,⟨(R Z947 u67 67),(R u7 Z1968 7),Z3245,(R Z947 u67 67)⟩,⟨(R (R Z1215 u72 72) u120 120),Z2267,Z4018,(R (R Z1215 u72 72) u120 120)⟩⟩,⟨⟨(R u65 Z405 65),Z1535,(R u57 Z2493 57),Z4150⟩,⟨(R u71 Z714 71),Z1775,(R u56 Z2811 56),(R u71 Z714 71)⟩,⟨(R (R (R Z1027 u5 5) u17 17) u22 22),(R (R Z2033 u8 8) u38 38),Z3309,(R (R (R Z1027 u5 5) u17 17) u22 22)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2329,Z4039,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z516,Z1566,(R (R Z2642 u113 113) u123 123),Z516⟩,⟨Z784,Z1829,(R Z2857 u120 120),Z784⟩,⟨(R u70 Z1091 70),(R (R Z2193 u59 59) u171 171),Z3498,(R u70 Z1091 70)⟩,⟨(R u26 Z1390 26),Z2385,Z4075,(R u26 Z1390 26)⟩⟩,⟨⟨Z577,(R (R Z1610 u64 64) u160 160),Z2662,Z577⟩,⟨(R (R Z897 u66 66) u90 90),Z1886,(R u122 Z3093 122),(R (R Z897 u66 66) u90 90)⟩,⟨(R u71 Z1150 71),Z2233,(R u2 Z3905 2),(R u71 Z1150 71)⟩,⟨(R Z1425 u90 90),Z2415,Z4096,(R Z1425 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1510,(R (R Z2461 u64 64) u176 176),Z4132⟩,⟨(R u70 Z670 70),Z1731,Z2742,(R u70 Z670 70)⟩,⟨(R (R (R Z977 u4 4) u18 18) u148 148),(R u71 Z1991 71),(R (R Z3259 u123 123) u125 125),(R (R (R Z977 u4 4) u18 18) u148 148)⟩,⟨(R (R (R u26 (R Z1291 u18 18) 26) u58 58) u154 154),(R Z2275 u106 106),Z4024,(R (R (R u26 (R Z1291 u18 18) 26) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z1544,(R u122 Z2582 122),Z4155⟩,⟨(R u71 Z723 71),Z1783,Z2823,(R u71 Z723 71)⟩,⟨Z1037,(R (R Z2060 u72 72) u120 120),(R Z3315 u120 120),Z1037⟩,⟨(R u26 Z1376 26),(R u42 Z2341 42),Z4043,(R u26 Z1376 26)⟩⟩,⟨⟨(R Z526 u67 67),Z1571,Z2647,(R Z526 u67 67)⟩,⟨(R Z790 u72 72),Z1839,(R u57 Z2927 57),(R Z790 u72 72)⟩,⟨(R Z1105 u118 118),(R (R Z2219 u105 105) u123 123),Z3545,(R Z1105 u118 118)⟩,⟨Z1394,Z2394,Z4082,Z1394⟩⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z1626,Z2675,(R (R (R Z602 u5 5) u9 9) u14 14)⟩,⟨(R (R Z921 u3 3) u17 17),Z1895,(R Z3103 u123 123),(R (R Z921 u3 3) u17 17)⟩,⟨(R u71 Z1156 71),(R u42 Z2237 42),(R u2 Z3915 2),(R u71 Z1156 71)⟩,⟨(R (R Z1450 u61 61) u157 157),Z2420,Z4103,(R (R Z1450 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1522,Z2477,Z4140⟩,⟨Z682,(R (R Z1744 u66 66) u106 106),(R (R (R Z2751 u113 113) u118 118) u125 125),Z682⟩,⟨Z987,(R u71 Z1999 71),Z3291,Z987⟩,⟨(R (R (R u26 (R (R Z1295 u10 10) u18 18) 26) u58 58) u154 154),Z2306,Z4029,(R (R (R u26 (R (R Z1295 u10 10) u18 18) 26) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z496 u3 3) u9 9),Z1552,(R (R Z2615 u59 59) u179 179),Z4160⟩,⟨(R u71 Z730 71),(R Z1794 u67 67),Z2846,(R u71 Z730 71)⟩,⟨Z1045,(R u57 (R u42 Z2070 42) 57),Z3385,Z1045⟩,⟨Z1380,Z2363,Z4064,Z1380⟩⟩,⟨⟨(R (R (R Z551 u4 4) u10 10) u140 140),Z1576,(R u56 Z2652 56),(R (R (R Z551 u4 4) u10 10) u140 140)⟩,⟨(R (R Z840 u89 89) u113 113),Z1849,(R u122 (R u121 Z2974 121) 122),(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1127 7),Z2223,Z3649,(R u7 Z1127 7)⟩,⟨Z1409,Z2401,Z4087,Z1409⟩⟩,⟨⟨Z613,Z1635,Z2682,Z613⟩,⟨Z929,(R u70 Z1938 70),(R u122 Z3197 122),Z929⟩,⟨(R (R Z1184 u8 8) u22 22),Z2242,(R u2 Z3925 2),(R (R Z1184 u8 8) u22 22)⟩,⟨Z1468,Z2425,Z4108,Z1468⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z1530 u90 90),Z2485,Z4145⟩,⟨(R u7 Z695 7),Z1754,(R u56 (R u54 Z2764 54) 56),(R u7 Z695 7)⟩,⟨Z1001,(R u71 Z2004 71),Z3297,Z1001⟩,⟨Z1356,(R Z2324 u105 105),Z4034,Z1356⟩⟩,⟨⟨Z506,Z1562,Z2626,Z4167⟩,⟨Z758,Z1799,(R Z2853 u120 120),Z758⟩,⟨(R Z1055 u69 69),(R (R (R u42 (R (R Z2141 u10 10) u34 34) 42) u58 58) u170 170),Z3425,(R Z1055 u69 69)⟩,⟨(R u26 Z1386 26),(R Z2380 u106 106),Z4070,(R u26 Z1386 26)⟩⟩,⟨⟨Z562,Z1585,(R u56 Z2658 56),Z562⟩,⟨Z884,Z1880,(R u122 Z3089 122),Z884⟩,⟨(R u71 Z1142 71),(R u42 Z2227 42),Z3823,(R u71 Z1142 71)⟩,⟨Z1419,Z2411,Z4092,Z1419⟩⟩,⟨⟨Z622,Z1639,Z2689,Z622⟩,⟨Z937,(R u70 Z1949 70),Z3231,Z937⟩,⟨Z1200,Z2257,(R u2 Z3935 2),Z1200⟩,⟨(R (R Z1479 u89 89) u125 125),Z2431,Z4123,(R (R Z1479 u89 89) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2304186 ok2304186)
