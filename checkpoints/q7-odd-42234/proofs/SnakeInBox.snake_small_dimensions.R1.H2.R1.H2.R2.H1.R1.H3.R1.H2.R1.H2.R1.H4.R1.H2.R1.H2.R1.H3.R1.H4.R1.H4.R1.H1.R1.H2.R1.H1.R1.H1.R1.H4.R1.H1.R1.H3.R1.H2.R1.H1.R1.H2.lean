import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2451234 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227913) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 116558433779736) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 123710025113761)) (node (node (lf 1433759) (lf 3506485) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 139653278580836) (lf 4094009381) (lf 4094009381)) (lf 129207314800843) (lf 1071984270166769830)) (node (node (lf 18143619751945) (lf 3391851) (lf 18143619751945) (lf 18143619751945)) (lf 33538661834789) (lf 6241820755) (lf 15906726061)) (node (node (lf 10671579287) (lf 16643981317) (lf 10671579287) (lf 10671579287)) (lf 103916399648939) (lf 53332555767885) (lf 1851570))) (node (node (node (lf 1089541) (lf 3227925) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 128654135607336) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 6913024035)) (node (node (lf 3422724115) (lf 3178821) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 14027432139) (lf 15638257833)) (node (node (lf 50031738707987) (lf 3375481) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 120960574849172) (lf 61030076833871)) (node (node (lf 123705863954585) (lf 12483354682) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 139103053766861) (lf 1711436585126035516))) (node (node (node (lf 1630343) (lf 3277089) (lf 1630343) (lf 1630343)) (node (lf 128105521160357) (lf 123157785346106) (lf 128105521160357) (lf 128105521160357)) (lf 1468216364241534982) (lf 59930430971941)) (node (node (lf 29139004497941) (lf 3227987) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 7449731147) (lf 59930564976683)) (node (node (lf 2214830107) (lf 3359103) (lf 2214830107) (lf 2214830107)) (lf 3825639449) (lf 52233044189211) (lf 140203773485287)) (node (node (lf 12013838499) (lf 16912539772) (lf 12013838499) (lf 12013838499)) (lf 139100906021021) (lf 53332690034719) (lf 141304358887647))) (node (node (node (lf 1417373) (lf 3457325) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 125358956118106) (lf 102815948431523) (lf 102815948431523)) (lf 15638077637) (lf 1062975421309026468)) (node (node (lf 6641530511650192507012) (lf 3342687) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187619) (lf 1513254010252525584) (lf 1062978719843958954)) (node (node (lf 12684861589) (lf 12080021509) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 122610245001371) (lf 15906709713)) (node (node (lf 88253503491431971867082756) (lf 15033573472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11732696719070832476190) (lf 17114587355) (lf 1157564759124410592)))) (node (node (node (node (lf 548899) (lf 3260685) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 126454038577176) (lf 96218610196643) (lf 96218610196643)) (lf 5033746499) (lf 1013431976714698912)) (node (node (lf 1187857) (lf 3440955) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 139653412798566) (lf 11879686315) (lf 11879686315)) (lf 1053962173398221003) (lf 57731273498665)) (node (node (lf 88520954929301) (lf 3195245) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608782356) (lf 51132995624981) (lf 139104127639757)) (node (node (lf 14966579351) (lf 17046683653) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 68725987057693) (lf 141303956185273))) (node (node (node (lf 565253) (lf 3424537) (lf 565253) (lf 565253)) (node (lf 26940786647049) (lf 102266661453876) (lf 26940786647049) (lf 26940786647049)) (lf 14295802051) (lf 15772459235)) (node (node (lf 5570256915) (lf 3162439) (lf 5570256915) (lf 5570256915)) (lf 3154468903) (lf 14027432133) (lf 16712016101)) (node (node (lf 120407194837147) (lf 3473785) (lf 120407194837147) (lf 120407194837147)) (lf 12819308711) (lf 1818774) (lf 69826438291535)) (node (node (lf 1008894837821472912) (lf 14630838362) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4094074925) (lf 123709890928797) (lf 140754468831452))) (node (node (node (lf 237585) (lf 3211559) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 136351925076026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15503843527) (lf 13134568226422340206628)) (node (node (lf 83417800140907063963435012) (lf 3490133) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8781505959783715651750) (lf 14027448523) (lf 13355938164705535279146)) (node (node (lf 4093911069) (lf 3473791) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 52232909905995) (lf 140203773485231)) (node (node (lf 15235080355) (lf 10201735192) (lf 15235080355) (lf 15235080355)) (lf 1135011022429913260) (lf 69825364451359) (lf 140754603065534))) (node (node (node (lf 253969) (lf 3244337) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 138553095848026) (lf 129204361715875) (lf 129204361715875)) (lf 127557309087880) (lf 13208364209916567371846)) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (lf 11289668610479358230546) (lf 15101206735) (lf 59930565189709)) (node (node (lf 2214846491) (lf 14227767301) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 120960977551514) (lf 17248886961)) (node (node (lf 125905424130211) (lf 15436226662) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 17114587343) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 139648178307096) (lf 127005338443943) (lf 127005338443943)) (lf 13356277955) (lf 1153045214430625952)) (node (node (lf 663569) (lf 3309887) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 138555109113976) (lf 11879686309) (lf 11879686309)) (lf 5436448843) (lf 136904835916005)) (node (node (lf 720660063086346376) (lf 3309935) (lf 720660063086346376) (lf 720660063086346376)) (lf 99517816152213) (lf 5704818709) (lf 15906676909)) (node (node (lf 2214846493) (lf 1187975) (lf 2214846493) (lf 2214846493)) (lf 846779546229620890) (lf 105181121531399715324264476) (lf 16712007864))) (node (node (node (lf 1613957) (lf 3244315) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678582280) (lf 125356405981236) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125908377182403) (lf 15504007363)) (node (node (lf 12013707411) (lf 3195211) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 15906611405) (lf 16712016041)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (lf 12819161239) (lf 8120967253) (lf 17114718443)) (node (node (lf 6644080675) (lf 15301927012) (lf 6644080675) (lf 6644080675)) (lf 8389107741) (lf 139103053717661) (lf 1153060608667254972))) (node (node (node (lf 630813) (lf 3424553) (lf 630813) (lf 630813)) (node (lf 58827831877675) (lf 123159530176596) (lf 58827831877675) (lf 58827831877675)) (lf 15503777987) (lf 128108474425541)) (node (node (lf 117108257235091) (lf 3359067) (lf 117108257235091) (lf 117108257235091)) (lf 3288703017) (lf 13893198023) (lf 130307900334283)) (node (node (lf 6241624093) (lf 1106053) (lf 6241624093) (lf 6241624093)) (lf 66524279021593) (lf 12765570287955625001034) (lf 16040960233)) (node (node (lf 1351717) (lf 12080783412) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 140202833862875) (lf 17249067261))) (node (node (node (lf 647215) (lf 3195187) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 128657893703776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 50033081278531) (lf 128108608643271)) (node (node (lf 10268893331) (lf 3457381) (lf 10268893331) (lf 10268893331)) (lf 12148170899) (lf 1843409) (lf 68726792429645)) (node (node (lf 4228112411) (lf 15033171973) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 53332555817037) (lf 1153052362329948336)) (node (node (lf 99517413531813) (lf 16644186232) (lf 99517413531813) (lf 99517413531813)) (lf 1144019321196232862) (lf 6510338141) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 119858042454056) (lf 15503515811) (lf 15503515811)) (lf 15235342531) (lf 6778806339)) (node (node (lf 1712273) (lf 3440961) (lf 1712273) (lf 1712273)) (lf 15906218149) (lf 7315529805) (lf 1908967)) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 14765695172) (lf 139104127590573)) (node (node (lf 6509830173) (lf 11275395112) (lf 6509830173) (lf 6509830173)) (lf 4094124077) (lf 123709890977949) (lf 208915598770236))) (node (node (node (lf 581639) (lf 3522845) (lf 581639) (lf 581639)) (node (lf 101716168335497) (lf 138550545711156) (lf 101716168335497) (lf 101716168335497)) (lf 125908377247941) (lf 8634112179769926238370)) (node (node (lf 15944596496403) (lf 3178833) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 6376005711) (lf 61030211084363)) (node (node (lf 981871590655615122) (lf 3441021) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954029718) (lf 189122443116568) (lf 16040911055)) (node (node (lf 6644129827) (lf 15704580202) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 9298167940976408625308) (lf 210015244632126))) (node (node (node (lf 1417361) (lf 3195179) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 136353669906516) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13356277897) (lf 130307497435301)) (node (node (lf 99516339658901) (lf 3539291) (lf 99516339658901) (lf 99516339658901)) (lf 11879686313) (lf 16040714439) (lf 129207851638955)) (node (node (lf 12684861595) (lf 10200743941) (lf 12684861595) (lf 12684861595)) (lf 12416524441) (lf 12765570287405265141786) (lf 16040927441)) (node (node (lf 29140078370853) (lf 14228267092) (lf 29140078370853) (lf 29140078370853)) (lf 8523341871) (lf 15101321375) (lf 17249050873))) (node (node (node (lf 1695889) (lf 3375413) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 126459138850916) (lf 7315234859) (lf 7315234859)) (lf 12175256455500821782594) (lf 131407143297191)) (node (node (lf 10671546515) (lf 3424615) (lf 10671546515) (lf 10671546515)) (lf 12550824099) (lf 6107586627) (lf 13429788191944442740780)) (node (node (lf 10805829787) (lf 15435874309) (lf 10805829787) (lf 10805829787)) (lf 11584834534455803985946) (lf 68725718605909) (lf 811059)) (node (node (lf 6641602578041397330052) (lf 17046839422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969645944864) (lf 12986944728738600452128) (lf 3482023))))) (node (node (node (node (node (lf 548871) (lf 3178765) (lf 548871) (lf 548871)) (node (lf 56627600613411) (lf 119856968712216) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 141302345490593)) (node (node (lf 1695903) (lf 3522869) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 128658296356966) (lf 7315234853) (lf 7315234853)) (lf 129207314768067) (lf 1071983720075411622)) (node (node (lf 2214797333) (lf 3441003) (lf 2214797333) (lf 2214797333)) (lf 33538661834773) (lf 5704933445) (lf 139104127639781)) (node (node (lf 12819095707) (lf 16644087928) (lf 12819095707) (lf 12819095707)) (lf 103916399648923) (lf 68725987057749) (lf 2039929))) (node (node (node (lf 73733) (lf 3277077) (lf 73733) (lf 73733)) (node (lf 31338833174565) (lf 136350717116456) (lf 31338833174565) (lf 31338833174565)) (lf 55531042086981) (lf 7181459523)) (node (node (lf 5570207763) (lf 3195205) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 13758980293) (lf 16712016101)) (node (node (lf 10404224882845128286226) (lf 3408249) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819308723) (lf 14966907031) (lf 61030076833839)) (node (node (lf 123705863938201) (lf 14227767303) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860085) (lf 139103053766813) (lf 141304224653533))) (node (node (node (lf 9739988966106397196292) (lf 3457315) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160329) (lf 125356808634426) (lf 128105521160329) (lf 128105521160329)) (lf 1630403) (lf 57731139018789)) (node (node (lf 46731190542357) (lf 3375445) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 6375989319) (lf 61030076801067)) (node (node (lf 1946378261) (lf 3383707) (lf 1946378261) (lf 1946378261)) (lf 8120639541) (lf 51133398278219) (lf 131407411994831)) (node (node (lf 15235063971) (lf 17046683655) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 69825498701903) (lf 141304358887615))) (node (node (node (lf 1679517) (lf 3522861) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 126458467762266) (lf 129204227498147) (lf 129204227498147)) (lf 127557309087940) (lf 1062977070777794724)) (node (node (lf 7822122132367603810436) (lf 3375457) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187603) (lf 14027448525) (lf 1071985919098699946)) (node (node (lf 14832345237) (lf 12080685108) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 122060556427466) (lf 17248919761)) (node (node (lf 88255274378863047984037892) (lf 15301640209) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325103) (lf 14967070879) (lf 3162371)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11342766243) (lf 128653061865496) (lf 11342766243) (lf 11342766243)) (lf 5570617411) (lf 1153045214564941984)) (node (node (lf 139273) (lf 3506491) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 136355146301546) (lf 11611234469) (lf 11611234469)) (lf 1053962173263995074) (lf 66527500754985)) (node (node (lf 84122774184073) (lf 3309933) (lf 84122774184073) (lf 84122774184073)) (lf 11363446580124630417428) (lf 46734814781461) (lf 139104127639725)) (node (node (lf 14966841503) (lf 17046741118) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 68725718556749) (lf 17181909224))) (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 57727649128485) (lf 116560312827956) (lf 57727649128485) (lf 57727649128485)) (lf 15369543875) (lf 15369789635)) (node (node (lf 82814444134824463330082835) (lf 3211591) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243499) (lf 14832771277) (lf 136904835899561)) (node (node (lf 102814874558611) (lf 3506553) (lf 102814874558611) (lf 102814874558611)) (lf 12819308695) (lf 1622166) (lf 69826438291503)) (node (node (lf 1335331) (lf 15033171975) (lf 1335331) (lf 1335331)) (lf 4094074909) (lf 139103322218701) (lf 140754468831420))) (node (node (node (lf 368657) (lf 3227943) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 138550948364346) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1892551) (lf 13134550210374361710628)) (node (node (lf 83418980732527781374738436) (lf 3178841) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1450033) (lf 14027448519) (lf 13355929156955920744490)) (node (node (lf 6241394717) (lf 3506559) (lf 6241394717) (lf 6241394717)) (lf 3825541145) (lf 52232909905947) (lf 140203773452495)) (node (node (lf 12013887651) (lf 11274616849) (lf 12013887651) (lf 12013887651)) (lf 1135011022429913244) (lf 12913153249393756454942) (lf 140754602934462))) (node (node (node (lf 385041) (lf 3260721) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 139652607492186) (lf 129205167055019) (lf 129205167055019)) (lf 127557309071496) (lf 13208364209916567371814)) (node (node (lf 10256524826167014998022) (lf 3375461) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1482931) (lf 15101206733) (lf 59930565189677)) (node (node (lf 4228128799) (lf 14228168788) (lf 4228128799) (lf 4228128799)) (lf 34638710399027) (lf 122060489179290) (lf 1153052362330144976)) (node (node (lf 99517413499043) (lf 15704342545) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 17114587295) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 98967321215016) (lf 15503532199) (lf 15503532199)) (lf 13624713411) (lf 1859683)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 139654620758136) (lf 12685025453) (lf 12685025453)) (lf 5167996997) (lf 15638257893)) (node (node (lf 828746454143238280) (lf 3342703) (lf 828746454143238280) (lf 828746454143238280)) (lf 103916265447589) (lf 51132995510293) (lf 16980484301)) (node (node (lf 2214846489) (lf 10200743943) (lf 2214846489) (lf 2214846489)) (lf 855786745484361882) (lf 123709890978005) (lf 140754200363192))) (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (node (lf 89464347826477860678565896) (lf 126455917625396) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14295867589) (lf 15504007331)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 8707854109071898132676) (lf 1908905)) (node (node (lf 120409073901723) (lf 3375485) (lf 120409073901723) (lf 120409073901723)) (lf 104465954128038) (lf 6510256153) (lf 16040943823)) (node (node (lf 2886000675) (lf 15435874311) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 8265136760400524181660) (lf 2089087))) (node (node (node (lf 630829) (lf 3457321) (lf 630829) (lf 630829)) (node (lf 58827026554915) (lf 125358553464916) (lf 58827026554915) (lf 58827026554915)) (lf 15503843527) (lf 130307497681093)) (node (node (lf 99516339626131) (lf 3391835) (lf 99516339626131) (lf 99516339626131)) (lf 11215841098488869093392) (lf 14966972619) (lf 130307900334251)) (node (node (lf 85837127663781805736280084) (lf 1187845) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416622761) (lf 12765570287955625000986) (lf 17248936173)) (node (node (lf 29139809902627) (lf 12482723857) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 123710025195679) (lf 17249067257))) (node (node (node (lf 9961593105864873607174) (lf 3227955) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (lf 58829174300739) (lf 128108608643239)) (node (node (lf 10671562903) (lf 3539301) (lf 10671562903) (lf 10671562903)) (lf 1532083) (lf 6107603027) (lf 68726792429613)) (node (node (lf 6375596059) (lf 15033475168) (lf 6375596059) (lf 6375596059)) (lf 34638576050203) (lf 68725987057755) (lf 1153052362061512880)) (node (node (lf 125905692598437) (lf 16912449553) (lf 125905692598437) (lf 125905692598437)) (lf 4094042145) (lf 53332690051105) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3490067) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 123156577386536) (lf 15503581351) (lf 15503581351)) (lf 1017924579749298371) (lf 6778806307)) (node (node (lf 1204243) (lf 3522881) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 6241755205) (lf 15638257833)) (node (node (lf 50029859676187) (lf 3424627) (lf 50029859676187) (lf 50029859676187)) (lf 846777897163571348) (lf 120960574849172) (lf 9298226494919463764140)) (node (node (lf 6509830169) (lf 12080021511) (lf 6509830169) (lf 6509830169)) (lf 4094124061) (lf 121510733455565) (lf 208915598639164))) (node (node (node (lf 1122439) (lf 3522847) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 139650057355316) (lf 128105521160359) (lf 128105521160359)) (lf 8412670172895966150788) (lf 1876069)) (node (node (lf 29138736029715) (lf 3211601) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 7449747535) (lf 61030211084331)) (node (node (lf 981886983952629915) (lf 3473789) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465551376534) (lf 189124053827608) (lf 16040911023)) (node (node (lf 87650737709102135901454371) (lf 16643981319) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 1826911) (lf 210015244501054))) (node (node (node (lf 1679505) (lf 3244331) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 138552693194836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15638077639) (lf 1062977070778040516)) (node (node (lf 117108525703317) (lf 3277149) (lf 117108525703317) (lf 117108525703317)) (lf 797232803100295312) (lf 16040845519) (lf 1071986469458690250)) (node (node (lf 14832345243) (lf 10201636888) (lf 14832345243) (lf 14832345243)) (lf 16711622825) (lf 122610379350219) (lf 16040927409)) (node (node (lf 55528357437477) (lf 14630469649) (lf 55528357437477) (lf 55528357437477)) (lf 8523341855) (lf 140202833862863) (lf 141304224751841))) (node (node (node (lf 1302663) (lf 3391797) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 128658162139236) (lf 3288703013) (lf 3288703013)) (lf 12175328513094859710530) (lf 1071984270166999238)) (node (node (lf 1237139) (lf 3457383) (lf 1237139) (lf 1237139)) (lf 12550824083) (lf 6107586579) (lf 15906726117)) (node (node (lf 10805829783) (lf 15436128358) (lf 10805829783) (lf 10805829783)) (lf 11584825526706189451290) (lf 51133398294557) (lf 679987)) (node (node (lf 8412490009117514285188) (lf 92369177608216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441185969377509408) (lf 123710025212113) (lf 3547567))))) (node (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 123155503644696) (lf 56628003282983) (lf 56628003282983)) (lf 5570601027) (lf 141302345474257)) (node (node (lf 1695919) (lf 3359035) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 136354877866086) (lf 7315365933) (lf 7315365933)) (lf 981897982156300482) (lf 1908841)) (node (node (lf 3825410069) (lf 3457387) (lf 3825410069) (lf 3825410069)) (lf 29140480991253) (lf 5704933397) (lf 130307900350669)) (node (node (lf 14966579355) (lf 16912449541) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 53332555767837) (lf 8121032761))) (node (node (node (lf 172037) (lf 3293461) (lf 172037) (lf 172037)) (node (lf 57727649128487) (lf 138549740404776) (lf 57727649128487) (lf 57727649128487)) (lf 11953868503918561476612) (lf 7181459491)) (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 14832738507) (lf 1908965)) (node (node (lf 10404368998033204142098) (lf 3424633) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416606375) (lf 1818822) (lf 69826438324303)) (node (node (lf 725166411895472272) (lf 14228185172) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860077) (lf 123709890928845) (lf 141304224522429))) (node (node (node (lf 11342651529) (lf 3227941) (lf 11342651529) (lf 11342651529)) (node (lf 8560118009301034123428) (lf 126456320278586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15503777987) (lf 59930162274341)) (node (node (lf 46732801155093) (lf 3391829) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 7449731143) (lf 13355938164705535475786)) (node (node (lf 6241361947) (lf 3408255) (lf 6241361947) (lf 6241361947)) (lf 31339638497305) (lf 51133398278171) (lf 131407411994799)) (node (node (lf 11476983971) (lf 17046757502) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 69825498701855) (lf 141304358756543))) (node (node (node (lf 1679533) (lf 3178801) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 128657491050586) (lf 129205167038635) (lf 129205167038635)) (lf 114362498449544) (lf 1892455)) (node (node (lf 7822230220957683957892) (lf 3408225) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840803) (lf 15101206735) (lf 1941613)) (node (node (lf 14832607389) (lf 12482723845) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 122060556427418) (lf 17248919729)) (node (node (lf 95119098552483) (lf 15302008932) (lf 95119098552483) (lf 95119098552483)) (lf 12819325087) (lf 140202699612367) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 136349643374616) (lf 127004935774371) (lf 127004935774371)) (lf 6644392003) (lf 9445746397716005126304)) (node (node (lf 270353) (lf 3522875) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 138554169589866) (lf 12684992683) (lf 12684992683)) (lf 1053962173398212802) (lf 66527500738601)) (node (node (lf 101715094462601) (lf 3342701) (lf 101715094462601) (lf 101715094462601)) (lf 11363464594523139899412) (lf 6241820741) (lf 16980484325)) (node (node (lf 8191210140627843104918) (lf 1187847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 68725718556701) (lf 140754200363192))) (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582308) (lf 119858847760436) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 117111747289283) (lf 15369789603)) (node (node (lf 10134659219) (lf 3227975) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 14832738501) (lf 15638241449)) (node (node (lf 120409073885339) (lf 3539321) (lf 120409073885339) (lf 120409073885339)) (lf 12416508055) (lf 14899789974) (lf 13503516619794991923246)) (node (node (lf 2617548835) (lf 15033491552) (lf 2617548835) (lf 2617548835)) (lf 8389107765) (lf 139103322218653) (lf 140754468700348))) (node (node (node (lf 630801) (lf 3309863) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 139650460008506) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13893165251) (lf 13134568224772871192612)) (node (node (lf 86321931657363) (lf 3227993) (lf 86321931657363) (lf 86321931657363)) (lf 26941189365801) (lf 14966989007) (lf 13355938164155175485482)) (node (node (lf 4093878293) (lf 3539327) (lf 4093878293) (lf 4093878293)) (lf 8120639529) (lf 52232909840411) (lf 140203773452463)) (node (node (lf 15235113123) (lf 11275477032) (lf 15235113123) (lf 15235113123)) (lf 1135011022429847708) (lf 15101321435) (lf 1153061708313116862))) (node (node (node (lf 647185) (lf 3309873) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 125359358771296) (lf 129205167022243) (lf 129205167022243)) (lf 1663051) (lf 13208337187768711561254)) (node (node (lf 1252017190627065862) (lf 3391845) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12550840499) (lf 1712333) (lf 68726792478797)) (node (node (lf 6375612447) (lf 14630469637) (lf 6375612447) (lf 6375612447)) (lf 34638710399019) (lf 1810525) (lf 1153052362330144944)) (node (node (lf 125905692565667) (lf 15704662122) (lf 125905692565667) (lf 125905692565667)) (lf 17114325167) (lf 9371954918371161129118) (lf 3260675)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 102265856147496) (lf 11745419427) (lf 11745419427)) (lf 15235326147) (lf 6913040483)) (node (node (lf 1319057) (lf 3375425) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 139654889193596) (lf 15906250925) (lf 15906250925)) (lf 6241755211) (lf 128108608659625)) (node (node (lf 828750302635278472) (lf 3482023) (lf 828750302635278472) (lf 828750302635278472)) (lf 103916265447573) (lf 12544200348022960848916) (lf 16980484269)) (node (node (lf 6509830175) (lf 10201653272) (lf 6509830175) (lf 6509830175)) (lf 1548349) (lf 123709890977997) (lf 2072701))) (node (node (node (lf 188423) (lf 3391773) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 128654940913716) (lf 97318121824421) (lf 97318121824421)) (lf 15369609413) (lf 15772442819)) (node (node (lf 801725406134829203) (lf 3293515) (lf 801725406134829203) (lf 801725406134829203)) (lf 11879702699) (lf 1695823) (lf 16712016041)) (node (node (lf 120409073868947) (lf 3391869) (lf 120409073868947) (lf 120409073868947)) (lf 104465954128022) (lf 8120868889) (lf 16040943791)) (node (node (lf 3422871587) (lf 15436144742) (lf 3422871587) (lf 3422871587)) (lf 68723570810909) (lf 9298167940976811278492) (lf 69826438225983))) (node (node (node (lf 9887797121271134814212) (lf 3522857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 126458065109076) (lf 58827831894059) (lf 58827831894059)) (lf 14027382981) (lf 125909316706469)) (node (node (lf 117108525670547) (lf 3440987) (lf 117108525670547) (lf 117108525670547)) (lf 11879702701) (lf 16040714443) (lf 131407411962059)) (node (node (lf 10805813403) (lf 1089553) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 12765570287955624935450) (lf 16040960209)) (node (node (lf 55528088969251) (lf 12483436602) (lf 55528088969251) (lf 55528088969251)) (lf 4228341791) (lf 15101321423) (lf 141304358969569))) (node (node (node (lf 1302673) (lf 3277107) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 138553498501216) (lf 3288703019) (lf 3288703019)) (lf 58829979639883) (lf 131407143526599)) (node (node (lf 10671562903) (lf 3359079) (lf 10671562903) (lf 10671562903)) (lf 1466531) (lf 5704933443) (lf 13429720636300764741676)) (node (node (lf 6375858207) (lf 15301640197) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051498) (lf 53332555816989) (lf 1153051262549885104)) (node (node (lf 125906229469349) (lf 16912621692) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969646010416) (lf 6510338081) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 125355600674856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1613893) (lf 7181492323)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 7315497029) (lf 16712016103)) (node (node (lf 50031738724379) (lf 3539315) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 14765695124) (lf 1957999)) (node (node (lf 87046200935750735069642768) (lf 12080701492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8389107771) (lf 139103053766869) (lf 1711436585126035516))) (node (node (node (lf 1237127) (lf 3178785) (lf 1237127) (lf 1237127)) (node (lf 97318121808009) (lf 116560715481146) (lf 97318121808009) (lf 97318121808009)) (lf 1630279) (lf 59930162520101)) (node (node (lf 46730922074131) (lf 3342673) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 5302214727) (lf 59930565173323)) (node (node (lf 981886983818403986) (lf 3506557) (lf 981886983818403986) (lf 981886983818403986)) (lf 1515577) (lf 1794139) (lf 17114718415)) (node (node (lf 11208532131) (lf 16644104312) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 53332690034767) (lf 1720444884026638398))) (node (node (node (lf 1286277) (lf 3260715) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 139652204838996) (lf 102816082665643) (lf 102816082665643)) (lf 14027382921) (lf 1062977070778040484)) (node (node (lf 117110136316053) (lf 3342685) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 8781650092566125297862) (lf 1071986469458690218)) (node (node (lf 10805813397) (lf 11274616837) (lf 10805813397) (lf 10805813397)) (lf 16711622809) (lf 122610379350171) (lf 17248936145)) (node (node (lf 55528894308389) (lf 14630920282) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 140202833862815) (lf 17249050849))) (node (node (node (lf 1433735) (lf 3424565) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 136354743648356) (lf 4094042157) (lf 4094042157)) (lf 120410416455883) (lf 1071984270166999206)) (node (node (lf 1302679) (lf 3539303) (lf 1302679) (lf 1302679)) (lf 1482805) (lf 12470404363979179180050) (lf 16980484331)) (node (node (lf 12819112095) (lf 15704342533) (lf 12819112095) (lf 12819112095)) (lf 11584834533905444192282) (lf 68725718605901) (lf 203416228479026)) (node (node (lf 8412526037914533249156) (lf 98966247473176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1441184869865881632) (lf 141302345490653) (lf 3383707))))) (node (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 125354526933016) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 6644342851) (lf 1153045214564942032)) (node (node (lf 927837191354318982) (lf 3391803) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238059478307651620) (lf 138553901154406) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1053955576194228418) (lf 66527500755045)) (node (node (lf 84626873552489231146975240) (lf 3178861) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608782372) (lf 51132995625029) (lf 130307900350637)) (node (node (lf 12819095703) (lf 16912523388) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 68725987057741) (lf 206716307046456))) (node (node (node (lf 303109) (lf 3227927) (lf 303109) (lf 303109)) (node (lf 31339370061861) (lf 139649252048936) (lf 31339370061861) (lf 31339370061861)) (lf 11953940561512599404548) (lf 15504023779)) (node (node (lf 3422773267) (lf 3342661) (lf 3422773267) (lf 3422773267)) (lf 7449485359) (lf 15906480331) (lf 15638241449)) (node (node (lf 10404369013426501148690) (lf 3449251) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12416606359) (lf 14899789974) (lf 69826438324271)) (node (node (lf 1008894837821505680) (lf 14630469639) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723570860061) (lf 139103322218709) (lf 139104127525053))) (node (node (node (lf 6198790635083801870468) (lf 3309861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 128655343566906) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1695943) (lf 13134568226422340206660)) (node (node (lf 46732801187861) (lf 3424597) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 7449862223) (lf 13355938164705535475754)) (node (node (lf 2214830101) (lf 3441023) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 51133398212635) (lf 140203773485263)) (node (node (lf 12013854883) (lf 10200743953) (lf 12013854883) (lf 12013854883)) (lf 851282596235411612) (lf 69825364451407) (lf 140754603065566))) (node (node (node (lf 918828892453732484) (lf 3211569) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 136354072559706) (lf 102816082649251) (lf 102816082649251)) (lf 127556637982856) (lf 61029942616163)) (node (node (lf 7822230220957885309060) (lf 3490145) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840787) (lf 1712335) (lf 68726792478821)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 1116994424494424216) (lf 999920078253801626) (lf 17248886993)) (node (node (lf 99517145063587) (lf 15435874321) (lf 99517145063587) (lf 99517145063587)) (lf 17114325179) (lf 140202699612319) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 138548666662936) (lf 11745435815) (lf 11745435815)) (lf 97322144410151951708749891) (lf 1153045214564843680)) (node (node (lf 401425) (lf 3309885) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 139653681234026) (lf 15906218155) (lf 15906218155)) (lf 1679437) (lf 15638257893)) (node (node (lf 88520954912905) (lf 3285391) (lf 88520954912905) (lf 88520954912905)) (lf 11363464596172608667668) (lf 6241820693) (lf 15906676941)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 105180088500219139439820828) (lf 17181909176))) (node (node (node (lf 1351813) (lf 3195163) (lf 1351813) (lf 1351813)) (node (lf 89464347826474012186542088) (lf 123157382692916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125907840311491) (lf 15772475619)) (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 15906480325) (lf 2040041)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (lf 12819259543) (lf 14899789974) (lf 16040943847)) (node (node (lf 2885984291) (lf 15301640199) (lf 2885984291) (lf 2885984291)) (lf 8389107757) (lf 139103053717709) (lf 139104060407996))) (node (node (node (lf 368669) (lf 3408169) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 127007486173379) (lf 13134568226422339960868)) (node (node (lf 99516071190675) (lf 3277145) (lf 99516071190675) (lf 99516071190675)) (lf 3288719401) (lf 16040730831) (lf 131407546245323)) (node (node (lf 6241361941) (lf 1089543) (lf 6241361941) (lf 6241361941)) (lf 8120639513) (lf 50033349713947) (lf 9372022478413690945710)) (node (node (lf 8338730055520019054755) (lf 12080021521) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022027194524) (lf 123710025195727) (lf 140203706269886))) (node (node (node (lf 385055) (lf 3162419) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 126458870415456) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829979623499) (lf 13208364209366475784230)) (node (node (lf 10268893331) (lf 3424613) (lf 10268893331) (lf 10268893331)) (lf 12148170915) (lf 15101206733) (lf 68726792478765)) (node (node (lf 2080595991) (lf 14630821978) (lf 2080595991) (lf 2080595991)) (lf 33539064422427) (lf 53332555817045) (lf 1071986469257216176)) (node (node (lf 125906229436579) (lf 16643981329) (lf 125906229436579) (lf 125906229436579)) (lf 17114325151) (lf 1843297) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 116559507521576) (lf 127005338427555) (lf 127005338427555)) (lf 13624729795) (lf 7181475939)) (node (node (lf 1450129) (lf 3408193) (lf 1450129) (lf 1450129)) (lf 12684992677) (lf 7315497035) (lf 16712016103)) (node (node (lf 828750302635262088) (lf 3359091) (lf 828750302635262088) (lf 828750302635262088)) (lf 103915996881045) (lf 121510330671253) (lf 139104127590605)) (node (node (lf 2214830105) (lf 11274616839) (lf 2214830105) (lf 2214830105)) (lf 4094124085) (lf 139103322218715) (lf 208915598770268))) (node (node (node (lf 319495) (lf 3490077) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 136351522422836) (lf 92919941079177) (lf 92919941079177)) (lf 15369674949) (lf 15772442787)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 5436465227) (lf 1925227)) (node (node (lf 837756402579759250) (lf 3416479) (lf 837756402579759250) (lf 837756402579759250)) (lf 101167016493206) (lf 8120967193) (lf 17114718439)) (node (node (lf 3422904355) (lf 15704342535) (lf 3422904355) (lf 3422904355)) (lf 95509714816837451367415836) (lf 9298154428528259072156) (lf 210015244632158))) (node (node (node (lf 1286289) (lf 3162411) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 128657088397396) (lf 58827831861283) (lf 58827831861283)) (lf 15637995717) (lf 128108474179749)) (node (node (lf 117110136283283) (lf 3490139) (lf 117110136283283) (lf 117110136283283)) (lf 11879702697) (lf 14966972615) (lf 131407411765419)) (node (node (lf 10537361557) (lf 1187973) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 12765561280206010400794) (lf 17248936169)) (node (node (lf 55528894275619) (lf 14227767313) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 17114603743) (lf 17249067233))) (node (node (node (lf 1433745) (lf 3309875) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 139653010145376) (lf 3020251173) (lf 3020251173)) (lf 58829979607107) (lf 131407143526567)) (node (node (lf 1253527) (lf 3408231) (lf 1253527) (lf 1253527)) (lf 1466515) (lf 5704933395) (lf 13429788191944845393964)) (node (node (lf 86441664369572614550798358) (lf 15301910628) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455804051482) (lf 51133398294605) (lf 811091)) (node (node (lf 125906229502117) (lf 17046683665) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969646010400) (lf 6510321697) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 3195157) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 126455112319016) (lf 1384489) (lf 1384489)) (lf 55530505150531) (lf 6913024067)) (node (node (lf 1812111379) (lf 3490115) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 7315628109) (lf 136904835915945)) (node (node (lf 50031738740763) (lf 3252619) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 14295793812) (lf 69826438324327)) (node (node (lf 123705863954589) (lf 12482723847) (lf 123705863954589) (lf 123705863954589)) (lf 33539064504365) (lf 121510733455517) (lf 1711436585126035516))) (node (node (node (lf 1368199) (lf 3211553) (lf 1368199) (lf 1368199)) (node (lf 101716168319113) (lf 119859250413626) (lf 101716168319113) (lf 101716168319113)) (lf 56630151012419) (lf 59930430971973)) (node (node (lf 46732801122323) (lf 3162451) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 6375989323) (lf 59930565173291)) (node (node (lf 1286173) (lf 3539325) (lf 1286173) (lf 1286173)) (lf 3825639465) (lf 52233044189259) (lf 17114718383)) (node (node (lf 11476967587) (lf 16912449543) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 69825498701915) (lf 1720444884026638398))) (node (node (node (lf 1417349) (lf 3309867) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 123159932829786) (lf 129204361732267) (lf 129204361732267)) (lf 15637995657) (lf 1044961022799544484)) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 14832378013) (lf 11275378728) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 121510733373595) (lf 17248919785)) (node (node (lf 55528894341157) (lf 15033171985) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 14967070927) (lf 17249018081))) (node (node (node (lf 1695879) (lf 3473717) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 138553766936676) (lf 7315267629) (lf 7315267629)) (lf 129207314784459) (lf 1044962122311188646)) (node (node (lf 1253401) (lf 3359083) (lf 1253401) (lf 1253401)) (lf 31339638579221) (lf 1744981) (lf 15906726093)) (node (node (lf 14966595743) (lf 15704563818) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 68725718605853) (lf 1859763)) (node (node (lf 8412526040113556504708) (lf 102264782405656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1597507) (lf 141302345490641) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p2451234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7423447a78bfa1e9c62ccb8713e1315e4a38c4d924e23e23d3c9f9189a1e9c4e84c558efa245c3fe887911d60c2c288864a91871b6c4f647a78b9a27744ec84f30bfa311c2dd856d0132025c1a188c30ffa23444a085530f6e1eec08c871d07a20f5c4ea82f3071a1e9c3b84c538c5e1b6a626cc4d13b1230e62589211186026404a80930f0e1a14234846b0a46107408880b70a29313604a8093189a14d4628c9c9189f03dc08a4c4d86aa312e29a89c89893015c4ab80f701f6038a623c05b00ae16e42e685b6988b1c3432e4c438032006c31c4af79322255c3188af698830254049833d069e04544e44c3f8d0a1dcc3ba87370e1a27a434389e4987b07741874c3b8132025c39886fd0ee130e638e876e986f1c743344c35812e024c1ad8bf2986716742b14c31872a1eba617cae50c9130b610c86829857086433f4c298b2e1eb2613c4870ad5309631c87809847253444dc3f70ff71fec44d4c218e3e19a2552caa511dd307e1ab82eb0631307604b809306b6093260dc71f0cd530662b68c17883a148260ac6e70f31304e17782f1003d304630b86e90846191a3f3c9310fcd303e0cd83fc957f2afc0394c0d850209ec1fe4c0b8d9a1b1c24b8478981303041844c078686301616f8397060d300e16f89d49637026404b87d116353006350867a97ff200c02a4bfd8e9e1dba3f2c3d107151f8e3f287e297d7025c5f54bfb875a1e6a5fcc0c506112446039872d102e237c4884bf784a2095c2a98551023a048423b846f157122be49788ae8797104c251843a87930f2c03083c897eb1eb43d585b115692fce109824a97e31cec10b867c97df2bcc2424bdb88a62f6a5f6c4ad08752fae02c805b01321c6c3ba4be98c4e197a566c5a3159923fe3cf89330ffa23fc48b86c50a921df25f3c4490cf5220e34c867c90a7080411747f990a61fe449487869033220c40c878697cb13c42344be389e2181a5f0c77505761daa5efc20904912f76105833697b71ce433d4bd98d3619f25ebc97d0dce25d25eac29700cd2f4e3cb8bd1967a24ca5e7c65b0f4614625e6c6af0f212b3e56787b6961f2c3c4754bcb92f22cd44ba4bc983ea1a9c32e4bc78c521e025e2c1f50d4e12ee31486fb0cb912e625c84ba9787112c23448198ff624b23f9c0730fe620625e0c3a306ed2efe3bf86dc977b04d42b54bbb8e521eda5dcc3570f212ede2dd87ba976b0ef43d74bb3826a0e4a5d8c70f00cd21563fd885490a3249c4284baf967a23aa5d6c35b17571ac43c84ba997461e6a5d3c7630cc52cd6014802716692e9621b865a956b1c4c55a4ba3954a21f25d0c6150cd12e7e30a866c973b084c33e4b9b9712213a5ccc4470a552e5e2f4874b0f8d2e56225867a97271edc59e88e297230b0c0434acf959e25025c7c3570f1d2e3643d8896897712ec3db487b926e21ea5c5c5cd0a512e2649b88ec905723a44154b7d96fa1e1a5c3c6af0f152e1638f866e970716945c0c4330a312dfe3fb8924905b24bc4164b7d924a249c44c4b7b8f76131c3dc4b7980e60494408882f926220ba5bbc7fd12821eea5bac3bd07192dce2ed8ae896e31a8c3c54b6f85d60d5c19a4b6d873a1e6a5b5c7f910a52da63be88791286245a5b3c5df090215aa216c42d0a312d9638c806696c711442974b618f362d7e4918b5d926e24d25adcb3d10f12d6634b878a96871ac45a14b578b7e1eea5aac4f10c1d2d4e2eb852896672ccc4294b518bc614ba5a7c39706e92d36241856a9697164c2b24b498ff6220a5a3c923126e21ec1854b4585d60d4c19b48c9919223a444048c5926e23125a1c3610f212d06478887e967f248459ec94312812cee5878920967317842974b378ae61e6a59ac6150c952cce48a892896630bdc17a801e9097247c4254b2f8d461e32596c375110b1ff44424b2b85be2ca6013802506152c9e21b846a964b1c0c3d54b238bb2183a590c44b0cfd22b648f88ac963f18743be4b1d8e1a1ec258dc7370ee52b8e571887a96330bac1ab8336962f1f7c3c54b15889614aa589c83310bb243c42e4b1185be0e8c1834b0f928623d2586c6150c912bce2528af296170a8412c4b09915e24bc4504b078cbe1974257871100cd2bee26c8afa960b09b43714b038e5e1b8a580c6170dce1b1257fc6170dce2ab43628afd9266250c47f4afb858e021a57cc7d30f8d2bde319801e95eb185c3664af3894e1ea21c1c3830ac92bc612e838e95df1f443e54aed8e2a1eaa575c62d0f012ba63e88ae78e7a1f1a572c8ed15c724dc4914ae1940a03145174adf922a23ea554caa900152b7618381d10cc12b6e1f585eb0f9d2b663e887c895af05941c64ad5826a1592478c7f911e12b4e25886da95a318bc3c04acf8ffa230a55bc00b03be2ada566c5a100cd2b2e1e0870895931b74371829b094e019a563c7d10f552b1637e87ae95871cc436e4ac18fa21ea255fc8110fd301543f488048fc71f8c0054abd8c6a120c3704abb8c6a18dc00f4ab980162ade02a87e3125e200a385c70b101d2ad638a80668e1724bc45c47098e161c240334ab389022ac62f28562955f1dfc54d4aad875a1e62555c44b0a492aa603987e712622042553c81100e52a963fb89389547105420986da95430d6408a4a9f81ee14aa54ec44b1537084c33f4a9981ba147a54bc02d015e055c09b807500cd) (ReplayFast.packedGroup 6 0x1e62687c28b0715343638f87b68e171c2c0394d0b84da0e2a684c5bb0f6d341e176838a9a0b10ac32d4d0388861492680c5e10f9d33fe21a865a95930e4c1c5815915912ec63888bb0915324bc4544cfd84260cca67dc219067533e62ce87ad19ef15942b1829b02b22bcc0334c2b8c6630aa2d5c5b10b5e019a120c5ab0b5a019a11fc241047e11aa67ac06300ca0f1a679c18b07e133c63438787167619b2677c31d063205840714ced873a291a675c0310cbd33a63e98b8699cf1f4c3c54ce592321df2671c1e90cb933860c38528972300fc5c84cdf8e7e0fa43e44cdd85ae1cfc3b94bf597ea336e01680310a3d3366351866299af0fbc2f587ca999f07746678c4699ab061c2974cd38c2a185c5414cd1973608ba407c92f101d333e5a08306999b104c2434b0f8cd22c3c3234ccb805a058455a4cc9805a00c42904cc785be0c1a662c3e70675330e373879699830bcc19d4cbf813202543074c1392ae26446094cbb8e5e19ea463c927118d32e6179878091df249c4774ca78a662722414c9271051316665c89f1194e1f6465c8c58994f32e44f887a7194e32e44f887a700ae016c2b685b90a52149407d8cba997b1a8c3c84cbb93ea318465d8bcd13d2015c4ab835706b6274407089cd17f6147c49c841d124e328c47789e518db18543448c6c9977114457b8b3196621e0265cc8030f4e14a407b89c90a6e14d44f0859313b12aee03b805912ae264455d4cb18a622762654c6871952279236cc6d907252aee0e68abb04e12cc64ab8991166132be3138c9985d61e02401c7a70132025402b805b100616cc64c85b690071e9c5558802993b1f44631c7370f8d200e4f4880319612cfe59f87b6900732bc4f88c6313ca1a1c40185a713c227743d387a50fa227e42df8c9d11ea32d664f87ba996332bc4f889e918c6279430a86871006169c4f089dd0f4e32c44fc87c70e3a32bc4f88c6313ca185434387a7196e23ee494891511f632d265bc8f50f0d32c62df8cb10f6e251c47cc92711f232d63348cb3887a1492658c099012e1c7438f87710dfa27b2657cb870fb2200a656cc570f6d200e3d38099012a015c02d85b50c1e200c655c7df11ea27c2401c7a70132025402b805b0b6a183c3ef89f110061a1404c8c6313ca024c3438bc313d1263604c80970dca1b9c3b7872f13d9200e3d38099012a015c02d85b50c1e200c6464925841a19f2401c7a700ae016c2da8c6313ca27d42b68099012a183c4ee898d0112254c3c38923124a24dc49387d7126a251c4fc8bfb0f2e1e6c5b689d10de61bc437383950762275402a89ed05da200c4978c9d101e1ee43dd84c70b9201cc3958ad113d132865af878698c7318c02b805b194216da654c685164d329e04c80950fbe183a652c3d10665328e3548b2699431a945934c8d8fbe27c2634c3d107ae31a2631cc8d0d4a318a64fcb3f0f0d32761e8807500ae0f5c4ea82f3071a04e40598528991b1e9c04c809500ae016c3868c8d0c5232642d98c9b8d4a2e9264cc7dd0c1d325e3868099012e1f643518774991b1c3404c809700ae016c64686270d1e196c3ba87dd086e16ca64ac9cd06be2742646c70d0132025c03b80790e9e1f446464c9387ae1ee2648c341191f0e5c16f8308991b1a943ba4c8b8c2e1922409c81300e53226347865a990f1c345634c3f8132025c61f48e791d2239a642c01b026a309a57ecafd0d8d320e372865c99030e543cd4c7f87461e6a593c09901262c9a63ec6b10f1531ee4f687310ee1250634c86a513d218544f248ed85da0e323fbc09901261a14346846b086e27923d3c7f713e223d43d347f597a21e6a3d3c7f511da1e9c4fa87f713e227e42dd856d0132025c3c3868512821dd43b986e50e3a31e63cb8c7797a21eda4a0c7f711da1e9c63b47fd8a6e27223fac8ed0f4e27d43fb89f90b7615b404c80971242248c3fe87f5128224d43db87970e3a1b943b88c778bfa1f823fbcbcd11da27e43d389f50b7615b403c807500b2015c1ab835b079e27444e683ad0f3624cc49c87fd0fee250447787b70f761c741e883d713aa0bcc63b87df0bda15741c64c778132025c3c586850d2e1dc435189e90dca311c4f24c6b96ba2392630c095012603dc1ae81148f4f1e9c03c80750b3a169c2f64c5185e60e2a61bc43d186d30ee05b8c6091eb0254049833d069e3142476c05700b6175c2f085b513c2026404b87d1187623b43ba87710e3a1cdc4f489ed18d61874342853713921acc4e6834d0f0e24843fe88f518eb19a4639c43d153d31c606e89c891db1e9c2eb8c7113e2278404c8095012623b429b89c9022a045c291851708c923b619e805700b6175c2f085b50e1a279463889f10fa230ec4f6861713c2026404988ed18c62c6c38e89e90d0e1e1c49087fd11ea19a421e846891db0cf44f886e50d0a1d443c387c91242248c49287fd0fea1fdc47a88ed113219241e88685067a0cac191852b0f0210f433889e90cda1acc4e681dd044227441fd835503362722638c05700b6175c2f085b50fa22e1a630c41d0a3d311e0ee8b0c8f4f016c02b87a70bae17842d947a7988e27643d38c6113c131be19e878e98db07743254c6b8d5e27c2634c9d518cf0bcc1c64c658a6227c2631c099012e1dcc3d1876e98c314c44f88c5f8fb22e1a62ec6e50c8d316e04c80930896)) (q (ReplayFast.packedGroup 6 0x2c545ca84db031217b26d6c65f0cb60a640fc4dab8e1a1daa6d4ca85143e0d1c3c34da781ee0cd26d2c39f1b4707641834d9f8e06367c2d587a89b4313ec27c811f1551367e38c86290f560a5c14686610dba1b8421884d517dd36764578bfe9b3318a438186db0f521eac5798d989b3718a438187a90f56196c2568d9982ca16ca6cbc7fb12993656351865c9b271a443c54d91928e25144a6887d10e61fec6c7c30906ee351c1fb8141013e05a46c6c125019620844184d8b8c3a1c7c43b89450f6d3626218841a9b0f1a3c33d4d858d1e360e3138ba49b03192455386e90fd135fe1ef83dd157d35f63bf8334902f2d64537439983b60e641688251102d35ee1ae878e9af3048455c4d779042201a6bac6fd0f5135ce34b8a6e916b277400b8013002a22d2005c4250016229a6b8c2df10ed205e375881696b70f5c4938b5b0f7535be4178aa69adb0d341a18a12924f0e5c493425f84be1b7a6b5ca730ae6299a6b4c5e90bd6005a6b3c4cd09ae11a26b2cd4d083214aa6b1c26d1591358650d8c0f13f5357e53b857314d5357603c80750bd9356e540868d144d356616082c5039d085e10b86829aaf09b469986dc9aab34cc36d4d53810a134c6a8c6e3051e09ba6a7c6990cf53536020803d0a55352e0cd85f89837187460d4d4987ae1eea675cceb19f72a3c3738a8099e3061409b4ceb951e30fc5404ce599a6333e3738646988f2a3c540839d182930fe30b8646938b00bc67549c1805e00b418e49bd8c6e26e61778780936b18d43c049b1885211924d6c6310cf526a628e851901be33344d2c1370ad126865368537140d2676536857314c126664ca85b50a31265628f81630a3126461788780931f03ec19a498785121b724abc063026d2546020803f0d0524760df891c92870774588493786ba281a498c31d06360a5c0fd492f8d3a1e42493c2df067e0774183428f8db60a3c371491f83360d2c1fe491d851607e248dc1db1619245e3448cce803f25ac00f4915930e2452487c973121d24264c1890891d3262c47448df92fe237a46bc96311ad234e4ad88d291a325ec46848cd92ee2332460c95f118122fe4b388be916b25bc45a408792ae021a458c9571161224e4aa8892807700ac01d4023811600cc011408792a2021a00bc017010d005600a80868027004c043401f934a007a48ac9c1003d243e4d6801e921326f400f48e9938a007a46fc9b9003d235e4ce801e91a7265400f48d1936a007a466c9b1003d23064cc801e917f268400f48b59352007a458c991003d224e4c7801e80fb01f400f407b80f6007a020c041003d00fe01f801e80ff01fc00f403d807a007a02ac89300a9002e449800a80e7237c03947ef91be1fba44fc8df1169209646f88249013243c40447f1921e1fc23f6c90f0fd921ae487886a9077247c41d4835923e20d23f5c91f0fd5227648f88cc908b247c4224827923e209a410c91f1041200648f8800907324c441c488d92622422443c931116121664988858903f24c440f44fd925e13f241bc92f106d215e497885690c3249c4304877926e33920a9c93702a521d649b88d290e724dc44348439286210a438c94311a10a1e44e828682ef22740bb4815913a2052437c89d1119103e474840e901b23a440640ab91d202aa431c8e911ad205e48a8816837724540dd477d923a1df2430c91b0ef9210e48b877c89fb22fc27e483b918213f2207c89f081d0ba643a82e8907321c4174483790de0ba241ac87305d1206e43b82e8850f218c143481790c20a1a0ddc843037505de41d817682a720d40a948159072054a406c83702a502ae40d80aa80e7205c0394809902a01ca02ac80d00a9201e40380548fe3202402a400b8fe2002a3f7c7ef00151fb63f6800a8fd71fac0054b058c6e2c12587c615161d30d630a8cf0970b18745c24bf185ea33ea5bac2ed16e92fb63448c4696071f4461f40eb8c662fc201ac03501d511063178b0285a7023c169419d811a0672065c0250195078601381e083c7009c0f140ed806a03b2103c037040d109e01c8440884b00a4213404380521092011c0230085138604884e081930094064469f8d3e30d216dc03117d9038601680e081c700b407140e5805a03920d4c09705b5069604a81a4808f02540d4403b8076011a585c27516152bee0208afa81cf00b407341a7812a069a10ec03f043910ee018843a83ff00bc0ff41fb805e07ea0fec02f03f907e601781f89a2b00b468a4ccd894633321e5c03107951aae35587909a8f066c1a083f69a8b05942dc8d4380ca0f3a6a0c4810ac52c7e2298682923324dc48c8b1e9a7f1acc3ba4d3d89b613343b944cf8eda133c3ba4d3b808a11a2482c9151209349e022811692030c1c43ec92710f9204649b8900900b34ac3928073102224c44028d270dde1bb402a4d39886a198a69bc935124534d60c2838c9a671bfc38080669a6309941c5480f901e01ca697c28f04e134b62eb87ca9a571624694c3b50f35349e3cc8797076a0ecc2c380549a4b17143dd4d2381820ed41844d21829e0c22405c05511be202a68fc6e50cc134762b98a4e9a37185452947e78fce002a5dfcbbf0715229648f88a49a3309ac1c54d17816e0c22451c93111453456057815701c9071e0e381c50715344e3bf86290c5a09c41c54d118ae61e5a49ac937126a) (q (ReplayFast.packedGroup 6 0x14f41eb8397067e36443dd4d8d813e36326cdc7090f5536660ac81610ad21484684c4d319992b3e2ce87ad0f520a6c6648cf909fa05840338af30ad202bc67844fd8b3a1472166c4fd059a28ac47dca2f170e14c451b481791721382166c4fd05be0b345288a7714ea286c52f84f3102e29cc1a388fb10f22d2459e8843125a184c3c386850d1614d45378a05172a376c38e8d0891f7294450d8a5f1bae29b41a384f313be25c44d58a7705be23ec56785bb0b8e17246cc830b061207441ca8b2514e214d45028ddb0f0e248c49488c503761454537841d0d262fa26ccca5f0b92171c2dd8a511436375c536834709e6277c4b889ab05be02fc0628a051bba251c6ed8787124621dc6ec8a711b32366c38e86930f7229bc1ee861f0c422aa26ecc5c90b8e370c6ec4ddb9bb6286a6eeca1b16fe1e1c6edc68b14de112c07b852c9bb318943f38dd9154d2b3e5288a5f1436375c53688fb068e13cc53b82df1bb60c2c18481d1072a2c945388d8b14de189c3478be9172a107438e8acf0a29376e5288a5f1436375c53688fb14ee352452880bf018e0d1c52f84f313be25c44d582df128e25145bf886110ea1e1c2a985510d0a047c1438d9b14e123ee50d82df11f537661ee87270f7123ee2b683470a1e23ea6ebc34709e60b7c3468787124621dc30986150c2e29bc538844b0d3232ea40bc4fd059a294452f84f3102e37565b88a6c963b21bc4a6481794360b7c49388791086185440b48fb86120e5458e42cd89fa0b3452e8a6b11f614c454948fb94ba13cc51388fb1b8b2dc45404dbf8a66284247dc2df0f16249c43c88430c2a36fa166c4fd11f60b346e285bf1ba714c452745818b0a16043f44dd1868e369616f8da49b8b14c46e2450b86161ddc285864a9b8b23ec1a38a5b1b8a373e3c386850d1a1a2c5298a550c4e112c386867f0cb6197421581bd003e36de17b8780859b0b345348a910b7e2d6c206cb7114fd0b361668d490b7e293c2068a66926f14cc501440d8b7e14cc6bd8a02859b251443a894705be0da449b8a59130226ec4f78a6709e615bc2df88610aa61544309811d0242047c2368b5b14fa0a1c5458d990e061eac3d486e102ca0a3416085b304de12b40df8660850f10344a28875129a2fdc312846f08ea1af43f387e317fe2a9c1cf81d9059a0a1a49bc9370b7e35cc4a3887d124d35ce5b88a609ab713d427b87e2926f2d6c4a687fb07ae0e5c6a3878b0f1e1a8c49b48fb942e23ec63ac531144523ee50c85bf07ae0e5c3dd894d0ff6351c63a44fd91f613f453a8a1b14be29b45178d5b1b3e29ca6adc2df143629dc3c7878b1ab629c41eb8927072e2d6c43c8885167a0ddc1ba87b90a96093c38e86fd1086184c36e4d5b8d0a0cf416f8a1b03ba185c6db894514ee0f5c3dc871f1ae513f647d8d5b09fa28c451685bf14262e1c51b868d1ac1373627d87ea9ac30f5c1a68cb489fb356c47d82df09fa35841a38d9f14c216fc1eb83970f76251c4a6887d16fe1fec1838db39b661e1a6cfc3470d1a367a6e4c6f700aa24326b0cd6114c229f42df8d490f1e25343fd83d7072e351c49b4d6196b616fc533878f07ae249c1cb887b112e351c1ae8a0289fb13f46ad88fb143a286451085bf07ae0e5c3dd8947129a2dfc3fd8d4718ea288c6b687870d0e1a1450f862f1b5d31d66bd89fa9093096c42e882289fb356c47d84fd143a273450c88490d0a1e2c5118687143e2aac58a8daf031218c431985ed1b922302424c5bf18ea288c3c7884916b2287a424c33d0c2e265c4ae82df0e3e362c3db84fb09f2251c4a2894d189a36dc3fd8c1b03ae1f9c424833d040e0d7415183971ac131d630b8c75143e14dc4fd8dc781ee2c5263ac5bf0e3e1edc4a38537189a31d44fd44fd9ab623ec16f84fd1b8e16ec2df8a6114ce185c0ee878b0a4a1e3c342843d067a36dc47b8c2116b2298a6e3c4fd16b6371a6e5c9e713662afa6e3cb8714f913f616f84ff068e371c2df8a6112da276c30b81dd0d1a1e1c4918b8910f621dc324864b060e0c2c05186e90dd610141d084fd17fd371e6e386850d1a1a2c3fb8a7915562c546d781890c6218cc2f688cd1b93359c078803a9b8f0d1c3c38dc592422cf46a44d5b91f628ec6ad8b87152536fe34b8a889b6f2e2443d864b18760c2a6adca81144e356c1a38d9f8f0e248c43d892691f72dc46db85bb11f629dc4d58a7512e2277c4b989e11436297c5398a2f1b3e0d1c2e385c914e22aac6e28a6e93bb36fc32e496f81ee14a247dcdb70b762dc46e385bf12de28644ee8a2d14d2299c1a38d9f14ca2aac531868b0e3e187447d87869b8f36dc2dd8b7113162a4c4c489c313ee27e45138a9514d628ec6cf83470b7a17045478aab151237163458787124606ec4944dc38c46370627c887683772b7c16f861d10ee13ec27c8db90cd61c8c40987eb04ae074c0dd4db9840a080c5544db796e236dc5498a2714760d1c16f8db915121a2c3c3892310f610dc28f80b7072e0c226dfc1d1180d36f638f8b3f967e1e1a6dbcb711b6e28e45128a91068e36e4543868b0f0e248459e87b70e3e2a346ddc6290df6326a6dcc6270d1e36ba085c437162a112c28f810b08cd36de3528cdb086e2c9c28c85ab0e32198c14b87aa9b6b0d0c3c34da9872e2a1450f8da90686301c6d9c22b07e936c63138daf9556) (ReplayFast.packedGroup 6 0x320c5364e1d9436277c4b889ab0a7a0cfc70e4e1f85be24e4499887d10c222141bb837503721b0c12d804f03b2049405f830c9c3b0b7c1d18e1b16f60e7e4a3894510fa2d744398d911b4a31fc1bb858b073e20b45ff4e1b85be0e8c404880f1066386c63f87990b1616345ff8b2d9b4a09e459688789c370b7c49c893310fa22141cf83769c33286c16f83a314e60d1c40c8a6d1c32248c4908b5d10e62cf43cc83750f721b9435d824f0e3a33e436e8a709c3329cc50d87870d1614d4637ca6f1b8e2812567c53d05be0e8c2c18c7f127224cc43e8885167a0ddc1ba87b90f760ab42e285c3159e38644e58997101220cc637839e9c3324e429e83a3067e0ab443e82df198e3694184839f03a61414419886110ba1b0c12d4e17818e0c32567c5bb11f714c42998e02873f0b7c6c88309017e0492166c369059a0e7c4e88a3911f62b3c5154e158c2e28d26fac53313f9376e2988a2e9b671a645ca440d8c3618643f3439f859a0da41cf8a7513c210345678a50881b29dc50d89df135614f420688e1124e375267cc6270c5229bc67bc71f14e123861cb83d705be21e44428b3d06ee0dd43dc87bb02e60ab426385cb8fe623842e5440d943629dc19f839707ae29cc2068c0719ee251c4a68b7f0ff636ca67bca7714360f5c3dd85bb0f721c741cb833f14e6206453689e112e60da46fa8cf70f562b3414986a50ed91036539887916922cf449687bb0a6a1e1c2dd8ddb14090e7e67c839f152a1034709c533141d03b627a84f70fcd029605280ec9c2318a432e4e0f838a09ba206ca250a622a441eb8e0f124e1032707c879167a38363dd8d6f8b7625ba1cfccf9059a0e7c6b74e01872e38026b7c531152614cc6bd8a1098eb0bd417b88e8873f0e7c63a833f1add382e10c84531be5381e045808f046537fe15382b10459101e20388769beb37fc6fa4d6f873e31d46b785bb05be0f5c1cb8e011c0b14c4701c96f141935be29e8d49165f251c43e8da51b220b7c594894d0ff6251443983d7072e37e41fa837706ea331c18482cf035e02fc2988125137620c441987eb10ba37dc12d439f873e0cfc5974c9798c22722602cc9713c92cbe1cf8e07165e0b7c1b48dff1ade16ec3da8e03180a222470287ad072a0ddc08c85649c1317d41fb4e059bea1b9416f85a3072e245c7028ab49c070da438e87ab0f52168c1e382930d5e1db26b7c39f165e30144a38d48965f2cbc0ee83691a9216ec6ff8df51add37fe02b805918b20f1c3d64df59c0637d467b4d6f86d21eac3d48cf50b460f1c3d582930f52168c62c83950f6a16ec0ee871d06d237fc43d88971a8e35ba6ffc7ab05261ea42d18c59072a077438e82df06d20c240628d6f9bfe35ba589c1251626096a6ffc6a30ed935be02f8dff140d2cbe59783df1c112cbe29e8b2f0b8635ba703ce071926251c602c87d1809381e649839f1c0e170c2e28d6f87ae251c43e8d9103ba14f4705894d0ff60e5c1fb808d1ade1c344d74e0b928e21f46c8894510e607640e981dd05be14f41b487ab0f520e5462c85a306120ddc1ba83c7017e049402f8833105e21744a687fb128e31340e883f707ea0234167822104562a9c12d8c1b135e26cc3138691160d381e3db894d0ff6381c1ef8df89c1325343fd8df89c0f14f41cf87b7165f251c4a28873129a1fec5974e0596b225ea701c70d12ed2cbe43e8d9105be2ca41eb839716b6351c1fa8cc706120ddc1ba82cf05a2074c05f8125106220cc42e825b1bee1fac4c989af06ba2cba6fbc4f50c4621821cfcc6f139a257c1cf85bb19ee2b342d185a105be0da46fb871d0f6a0e5c6ff89fb1c0303146a38b8d061137fe294852501ea03c409b856b09a2105c2438d4d0e1237f631b8dfb84c61b726fbc9cd12be0e7c2dd8cf7159a09cc2e28997139614f41eb8df70f710e7e1eb87bb18de25343fd894510e6251c43e839707ae265c4e5853d198e37e41cf8df69bf30e5c0ca83f6873f0e7c16f827707ae0dd26fbc94710fa36444a687fb128a21cc16f83d7072e35bc1fa8377061201c4435c09f024a20cc43582d29beb168c55a4d9185be0e8406383089adf25343fd894510e6251c43e82df07ae0e5c1bb837506120fd404f8125054235ba67cc2cd170e33e46c88a949be7005c009803e9be30c240a183769bdf14dc5074de58d8e125c3664d919522289429e8d909b33189c347865c82171e1c342868d0d1614dc53f8a870216283a6c8c34713e626fc1eb8d8f0f721eec26385bb0b8a37943c3868b15562a1a67cc36919f2262c4fc8a2714ba2a4c2ce83470f5a1ea467b83950536206454087031b320f1a67cccf91b2229626f6c6170dd21b1a6c0c6170e4e36026c8ca17068e268c4eb8d910b8a170c6f4cdcf1bcb248c496887b10e61fec6ebc2df07ae0e5c6eb4cf99bca0cfc6f2859d0f5a1ea414d839519920da46f48d490b7633e42b2856300b601e44f88a97103214844f28703199920660ee868d1032331a6f5c1dd0c9d37a62ce87ad072a0b7c6f0cde1128d379e0ee8a7c9bcb16743d6839505be288c6f289471ada37826f2c59d1992273467b8de38b7635226f0c87d1bbf0c246eec0b70a39363e4a687fb128a21cc4a3887d05be0f5c1cb8d8e9bb30ab45bc4dd786120ddc1fa8d4707ee027c0a082cf019620844094cf78f5a33dc3d44d9185be)))) (q (q (ReplayFast.packedGroup 6 0x1a2c1eb8e691556298a734c2df06d216747348cc90aca158c28c851d10f204642518157110a0ddc54b839500b22ad43d74e6f8b760b7c1b4892310f639a4736c96f140539a62ce8cc90a3214742b28563016e055c05781370826128c184808300ea0e5424387090f5d348616f8d20859b0b345398d4914a214d47344e6b8d262e52734cd6f1409399e2df8a4f0a62299a731c7030f5d34861d08d209c03127c3f442cd9c020b32702c7030cc13806299853714b137a616f83a118112b3e16f8e00859b0b34511878f8a62285a166cd490b8a170c1668a5b13ae268c52c83471bd10b362dd8e048007000c1668a3b145e2b3c731878f129939961d2879904f20dd23c7c7fb1af61e3c4fe4e6380060b3451d8acf145e39545178d7b13fa2db449f87fb0f1d3976379891a8f1f1e3c19e8e5787ae3902567c003059a28ec5678a2b1cba25145ae8b6d0ada395a730c53713f9395e5178a371cc2284c6b0868d1cad39862dd853712de27f272ec003146e28ec51785371cb9397e1ba837905ce049272ec9fd1ade352272bce1d146139562f88d489ca71a14346868b1462360c5194df58b7e3522567ca2f07ae2b3c4998b3d0f7616ec4b78df49c830e746b9c19b07ed2b3e5678a2e99f327440098017002a235a567c58316d9000e166800319f2289c19f8a270746357c63f8acf14ba24e45bf887d198e250c0e88a811ae62dc45494d738f0e1a143458e4115112b3e5678a7699f3000c1668cf91ae537565ae8c7e99f30cfc67c4d1d8b06347267cc003059a33e46b9ca1b14320f5c7114cf980060b7c16683a31ae6297c1eb8cf910f22d244428b3d127e0ddc3dd854118fd33e61eb8dd514be0b7c1d18a73103229b472a8cf918fe397443c88851cad33e649c893316fe2cf43c387b90d0a1a2c38e8cf91ca539761d182df1cb70c2405b8c7f1cb315b428e4e57967a0ddc2a087ba9cab29cc16f8a510af213cc63f893912662dfc4308b3d0f0e184c3dc86850d161c74729cb9514dd390621b8be89c7333e432e4d7380060b341eb8df11c4625b44d389db1c72394c5338d7310f22d2459e893f1c821eea6b9ce23128635ca729c3a310321e1c53086850d1636c45314e4b82be045a724ca071b8e29e2711c5730b7e31fc5e887ba873f0d7465e40038006289c19f839e98db0b7c724439f873e000c51382df059a0e8c636893910fa0c244a18a81016e38a452e4c6d94ba289c6ef8a93074631fc711887f11e229742b68519083a38745ac8a8118da2a2271fc6150d12192a711c56d16f1377e52e82df074620645408e4b074620645408e2314b92de616f8dde80070e7c29e82cd0006286c1eb833f165b277c4b889ab05be0e8c71f8a73165a24e4499887d110a2cf418483770f721eec5bd8143013e320c0b98b78965b0b7c1d18c7f0f32127c5968e4d028a053c1bb8e518612393e43e88889c9b163c3f888da9c7f294416f83a3103229b471f8e4b927221f4724c3091c8f02dc7144e3f94a20e8c40c8a6d1c4731fc6c9c56d1c39000e1cf853d059a0f5c0018d93067a35b47114e2b802a2302711c78f144537666b789fa9b2725744e582df074637c46c987bb128e251443e8b5d10e6331c1848c7f06ee0dd413b81af013e161c403880b0fe2211442f883303c6049460a806f04b5364e6f8899713960b7c1d185c50b86391c49c893310fa221459e830906ee0dd43dc809f1bb1000e19f800290bb0054484483b9ade2832001ce3f0a7a0b7c1d18df11c46378449c893310fa221459e8b29198e3694184894306ee0dd43dc87bb03a6027c15685c5024a20c4419882110ba032c12d871f0d86218441d80031c8a278c6c989e69bc30b7c1d18c7f0ada391c6f087ba9be30b7c1d18df09c4714f416f83a31c4624e4499887d110a2cf45948cc71b4a0c241bb83750f721eec0e9809f055a171409288311066208442e80cb04b61b0c430883b0006391429b89ee9c470b7c1d18c7f0f3215b42c38b2d1c46391c3dd8947128a21f44398b290612250c1bb87f1016e027c41180cb0a6e38aa723c5f118fd38fe19f8e3e9be334ac49c893310fa22146f84e3f9346275c4b4853d05be363c3dd8e3f1c8a348e6958ba31a4539162e185c505be0e8c7208939126621f44428b3d06120ddc1ba87b91c8702ec6ec4e418b86171416f83a318fe1e642c38b2d0fd2202c553890b1c821ee44a3894510fa21cc6e283769c830b7c1d18727055a0dd437a888910fa250a596c2df165935de6bb80ca9c7f14f471ece2f0b7638ee6c787ba9c730b7c1d1892312422d7443d8873167a31fc69583770f76161c2e28dc49c6f00140654e358e3e2a12719c0f7066a14ac19c82f505ee1464208803e9c631afc12d4e2f92de2802716c4370cc538ae52c8a7d1c5310dc28f4e2781ee044a712c51d14b1388e1d189ef13ae206470e89e29c4314dc4dd4e1d886e146270cc4310a31371616f8da506121fc404f883302490e7e166839f14ee289c567c33f0b0631fc49c887d0a62250c6e28a92873f0b341eb8acf143638641cf833f05be0e8c70e87bb128e251443e8b5d0612143c63f4e1d85be0e8c0b98377111221f46eac9431ba90e7e70c8a1b0a7a387419f89df12e20b7c1d18c83073e1ee2641c2df07461c9c39582ad14e229bc1ba862f0d2e2224437887d127e331c4a1879903a2) (q (ReplayFast.packedGroup 6 0x311e1a2800314721f646234c318ada30c2664c2e706ed31d61a5819b07f5311e1a28a39145e28dc6238531145531b631082030cd5311e1a28a371426311c518868d068a28ec5178a131ac216ec2df8a2d0b3a159427e8c6b92de39da623c3451476284c0018a37145e38742ce87a3145a394c2df8d6090ff0f5c6b943458216289c1a2833f10fd2cb663585f890ff289c53b8b2d150207744a1887f169223c449f8c7f188e15b42c18a5d0a3210742148e3f18ea2b445444b2d94ee2cb45a4893f18fe15b42c18e1d14b92cb65138b2d15260e8c16f8c6d14ba375c641c39f142131b61d18c6c965b29dc1a385311bbd0d160858003152a1f641a248e18336032a1a2c10b14ee2a4c1a287698a6229722a0c53714ed0d160858a2715260d1c54a839710322a043868541124621ec1a245418f0e1a143458d8315110d165138a93068e0e5c40c8c6d1501027605b8520806b027401a410b85be000c0858769135625c44ef8a1b0fb229d41d183d7067e15045288b2d0f762dec3dc8c83068a238449c8933127e21f444287fb1b220ddc1fb8173165f39f40ce48e187ae25c44ef8b2d0f720cfc1d189ab18fe1e642bc86e511c2249c5888a6d03a21a8c71c4b2d867e0e8c16f8947128a253443e8b5d10e61fec6c88c7f06ee0fdc2bc858b02d237122a0c33f07ae0e8c16f84ff165e16ec596854118fe24e449f887d0ff625bc18483f702062812597c33f07ae0e8c16f87bb128e251443e8b5d1cb50d161d182df068a375c43c8b49110a24fc1bb8c7f02e615e470d41b9837238c22a0c2df0ada150428e8377016e39423c7c87d06111da63c78b2f0ed2285c2c18c7f12662cf41eb87bb0b7627747374769965e1e3c3ca810b00060da41eb8e2314320f243b487bb0b76376407f83411c823a0c44b856d1ba91da650c84ff12be27341d182df128e25146c7887d16ba21cc19e834118fe1e641bb837513f615b43728119049e147428c8791016e036c3b4830d03a20a7403384a30ad12cbe3c783a305be33241eb8e231a46385c2c18c7f1266221459e83770f762dec3dc81730b7637c46e78b2e9c2f348c711833f1c7937862dd8e2e9a470e8c16f8de1068a388c6918e3a9be325bc4c94b2f85be24cc4428375055a0ddc49c887d165e01cc4048aa710be20cc70f84f701da04940e98e169bc3160c6eb8d8d974631fa691c3451b1a0b7c6918e2312d2268c7224dd7868a2fe26e7c96f138d36c65d183089b1b14cc4eb4cc98f1e0e8c16f84ff199216fc2e283d71b620cfc6f88de1127224cc43e8885061236341bb4db1868a37841a2893f0ff639026d2c35d1799332627f83d71c4633243dd4b2f804a009c1864acf8ae631fa4eec341159d1e3e3c7800302161f64512478f8216000c3c787d914b60f5c19f8acf141e35bc19f83d7159e283c5ad839f14fd21261ae87908f1f0b7c27f88490f1e26fc4c28a690b7e0f5c1cb833f0f76251c4a2894d10fa21cc3fd8cc7061236941ba83771b520fd40e9811d02420b3c065881d10ae1f8c6e1825a864b18bc3c4867d064a1e02424c4ff0a7a0f5c3c78cc90f7616ec73887bb0b8a2dec3dc89f3137e14f416f8345072e36a473a8899112e21f44398de90612390c1ba478f82161f6400142cd89a2121a143ce7f0ac5042e001810b0f2a1f820ddc6fb0cb5042e0dd894710fa2dfc0858a75143629cc1a387870d0a1a343458a6d14de189c38689dc821706ec08582cd14460cfc085800303760b3452c89ef137626045488a23128a21d44a3887d05be36443c78e6714ce13cc2b788770aa2154c309846d0242047c1438b5b151629f438186e10db624743ab865c8f1f06ec08582cd14b2288c29e8b2e859b0b342988a5a859b251c5bf878f068e14c46e7410b837613fc08585bf059a39a2085c1bb02160b345118a9114ce36c473d8a85067e27bc4dd84ff129a1fec4a28873128e313443e82df1b4a0f5c1cb8df91bae0ddc1ba83f5198e0c24038811d0242074c11582210196306c4244e7b9446251c43e8397067e2d6c6638a7d03a23116347862718893926545861714f936c64a687fb1b530f5c412c3971a8d0b3608581bb128e2dfc1668a25068e1e1c342868d0d1629fc6d88a86859b06ec085853709fe0b3450c894d0ff62514439894710fa0b7c6b683d7072e301c1bb837507ea0c2413d811d02420a8416980cb104a21b2166c1bb128e2dfc29b83470f0e1a14346868b05992f3e0748b14859b251c5bf894d0ff621f400182cd07ae36a2166ce490c4e10dc5e7410b8376251c5bf82cd144a2a441a3810a859b14f427f81bb059a39a65118cc9867e363a166c3690a6e0b344fd859d0a3a034406d8519199225bc2ef80f70a56104473d8040859b14f427f83471b1d06ee1668e6914ea286c6a485bb03763a164b78a04837716ec7428a5f0b92171c539834712e6277c4b889ab155629bc3458787124624a40dd8a710a4a14a422180fb1a9a3a2617a8e878c6e1e02742c0ff0b3a3a0e2b28e819cee1472734ce691a9139fe0c285689cfb20244204e7b99e20bd42b487810c6e333273cc215066539de0ab80af01c139a616685bb0b7e39a45488a670b3a159408c83d7107639d616f83971a8e0ddc739c873112d39a629b85bb059a39a4738c96f141d39a62df85bb1cd239be4b789fa9cd316ec1a38e6f0f0e) (ReplayFast.packedGroup 6 0x1d5c3e5405d834a183a017c031005e25ac4c1805d0e1a336202fc2c304390176043898b001a003c008891512d6260c77c88d70646017c02e8031005e336435183cf0dca1bec32f8be9155a25fc30988d1127624cc38f8905167a324c36387b90fca22fa043c96b1306017c018802f0fa61a8c3c68be906b63bcc1f683ef0352021c75d8d3d15f13be6191802d005e0d5c18e4ef78f32336e5ae8896938b080419d496b99b625ac29889730d4a271277ac2e310ed3bce191800f0f921f2c75d873f0312087419d42a3855e0a8a0d6c1b5035a0c1a151c2a307e938163148e048193145429a80c89de304cc2b24ec191a614d47604eef8af21e6a776c7d916b13bae3ef8b589b470ea46d14ee987520c1c13dc27b07e93b9e2c18c7e9dcb160c5fd4ee384d60e4a770c4c30cd13b7e13586e29dbb09ac1f483929db70eb41fa4ed990ca0b4a76bc7bb16f6172a76ac9730d5e2712769cdb10f313b4639d82bd0cf93b3e392880e8fcb093c3f24deb8de237ac764c49b0f2d3b1e04f81229d871a9c3314ebd8b7e1eec2a983d102320e326fcc00f001a00447604df18a6e234a4b3c40308f11d461ea8df887030f7c692414987f605241fa4327870209ba191c011001e00341918327122a1f743a889728eab077c1d48306864f0044007800d1d823af4193892d0ff6248459e892310e62d744b3875513160044007800d05ba3b244aa894f00420f5c1ce8c9316da39945bd837706ea0fdc0a5858b0fd237c275ec32712422cf43aa898b0022003c00687bb07ae3b22193c75112e6259c008800f001a0c9c48487870d0a27162788ece92cf0044007800d064e24241a18ebc8ea30044007800d0ea1257e13586dc8eab0c8c006800f00221f5c4b98751864e24242988ec086473b0c3a8875513160c8c3e447558ea20044007800d0efe25540188021005e2714491892912422d744088adf167a1d544af89770cbe1984353868f0dca1bec38688c111a225fc48a8c1b0c3a1c7c36287990f2e0ebc3db820518421ee41d884951cf9257e76189c5124621ec008800f001a0c9c48482eb05e6235c4b38cdb124e25ac4af853506b2256a3aac011001e003419389090efe1d524e2c7511d860cf4008800f001a0c9c484877f0f0e1d5634289c512ee1a1c76347519d860cf4008800f001a0c9c4848031005a1d443c386851d9e147c4b5853109e225ca3a8c011001e00343a8898b0e3a248459e8c931d911d4638e8ec3067a0044007800d064e24243bf8031005e1cdc39f873d0e622344043897f0c3a1d4433089770d0e1e1c4948adf0cd210f42f58cd50f951d463a887551d9f00c4015846a9d870044007800d1d863b02766c7390cf93b2e278846a9d930bcc45f4ec79b6625ea617c68d03ba30bc3c34ec5831606141c74ec38022003c0068327121214d4713895a9d83336c00f4ebb8e7e3aea193cebd0022003c006832718be245230cc6190c361f8a193c6af064d389e016802b1c4d0c9e193833d0f210c9e3bf89c512ee336c4b58031005611ac3c58791064e03141ae895a864f336c4b582dd0022003c006835b11820774185887d12720bcc19389670a5231fc2ff858312e53afe08b811302f6069a75ec2eb12c53aee39e80869d73031c75bc42308422ae275ac8431265322e26985688e0f077c64547058e0e1c140334eb381ba0c6a758c06300c21c6a757c6af08d53ab61e183c500cd2f563d587a90cba05945ea4eab8df61daa754c1dd144d3a9e1c6828d07253a9615481b304b13a8e0fa865c9d430eb419f81dd1d313a7e3098e9d9ca2191a74dc78101620be40204e9991de21f474bc6491d2b1de41834e9387ce0e2a748c49300853a3e30d82e110c12ade0eb8ab6994b08046524cbb8c5e32ea746c3b30de61e62745c61b05c221da73fc357066539f601c87e91cf139ee2f4874b0f9d39e62618175154d39d605d82e3061139c602284669aa31dfc6a84e6b8d1a1e1a734c015002e00f2733c5c7177520661a388189cb71cbc33e4e5389d2181a728c41d0a312d065a08e3e9c8b10e46444e438b8e1eda71ec41d013938ee3ee87a89c7314d45034e3189e6154a717c0ad01c1388e49187869c3f1f743d64e1b84ee0dd2571cae3061109de0d7827704b5385e2e6896e9c1b06c40f14df182e60ab45534ddf8c3e2182437c86f127d3766090811d01952fe61a08bf89baf164c28e4dd58bb217546f94dc5806600dc4d781dd045d2d9638b8b64997f381c0ee89e28f4f32fc04a80990f4e18426c1c5a70a39311e30b8842815713cc16f80bf024202aa54bc6271cd50d166cb87ba8447169c70e400380060d1451d8a13145e311c6c18dc50b7616fc2e285c3145a0f5c4e7899b04461ee4292844b14661c7c3958a35154e2a5c49f87fb044e38344fe4a97939e25841b48b6d1b2215b42c385830ac615943f48a2b08fe09cc54b851c9b8b0f5c5178a1304461eea192c5f707ed089e1a58e56844725145ae8b6d0b0628ac2c3856d073a1e646c8894d0ff6251c62688ef07ae273c4b08e1d1462146460a86f3083a28d43f48227064a28cc34486151c7e19ac110822307e90c963978324844f0f5c4e7899b0e3a0c9451987290e5638fc553819507ee089c1fc4325864a24ba6c8c589074e1e6a6c7c2f51cf1360e62387950fc2000a6b9c2830f31348e35286291749))) (q (ReplayFast.packedGroup 6 0x27e438e87d10ee526a662c851d17fa3cac4f8868508ae14ac29280ad0d6627344d488f112521e1c1a3835118e227424d4cbfd083a2ddc4f2865113ea3164309807500f2191c32586e503ba1ea43d78ac113a21f742f683bd13512ff662c851896ef189c314865113ea1a9404c809700ee01e4386876f0eea1f443a74af783260fda328cc590ca12aee09a83908ca33cac4f88099012a194430489e10a6e25bc4e446d18dce1922328c6d10ca2026404b807700f22aec4f286270d4a3cdc5fe4abb9576278436889ed1e5627c43ca805900b618ec373871b15ee3ce479589f10ca227e42dd88eb11e22cf449487bb0a621e1c1e889d90a6e0cf46aa89c895771b444f68f2b13e219444fc85bb0f2a01dc03a805900f2016c2e687a7116a2aec70e89e50e361b9c6558af70f0e2b9474f4af79e5627c404c809701261a14343876f08d219d44f44abb9e5627c44f689d909e615e43bf853513922ddc57b8abb13d21c7c3db894516ba1e6c5b683951e0627525bbc9ed0f2a1dfc04a809300ee01d402c805700f2006413880f10222033c58a8d1519f20f3c4f483911806362a368cf2b13e219444fc85bb0efe0264049807700b618bc31486370c6a27a44f288b10d0e1b445bb8f2d08ca11ac29186b3188208743c38921167a3c5a5bbc7a70ca227e479589f10b761e5402c80570a3a32ac05780d70f0e0f3c4908c6916ed1b4632886350c6e22c404c809713c2357478f85190a3a02bc05685690a561b4436a84570edd3c7e7958cb113e1194679589f10f2a19443728f1f13d23cdc4f286871e3a27847998797127223bc79cce9f19613cde04c80930d4a194c2354f1f80b2016c31786270e3519463288f1d13c23c7c7958c649e6b22ec2704f3380ee01d403c85e10bae22d42b989e08ca3175c4f0807500ee01e42f088b50ae6105420e805b1e661a1432889e51e5a115c34c851d0a5602b4458863713da1b9c7918ce49e67026404b876f0f821dd2797c395061d3cae62c8f2b13b214645c38099012e01dc03c87d31e5e279431386290ca2194c5fe4f2f970e1f7c4f087d313f21f644fa8c591e56276428e86af0f220cf47978af7131a3cca797c05b18b23cac4ec8519082a18ec3578791067a2e1c3ef89e10fa627e43ec89f50a3a026404b807700b201e47978f33116218dc38d8bfc9e6727d403b807500b2015c03c80af01a2035c4e48cf9079e066c1d68aad18d23cc666d83f69e5f026404b807500f21b94373876f13da1b5431b88b1015e02b42b485ed0a513cae04c809300b613fc7958eaf1e5b105421d4f2b8c52189c5c38099012e024c03b80790fa61a8c3a7876f0ca63aba794c1350ad13c9e62b87b898f7026404b86e50dce31ea792c73113d93c8e478893b0f2d3c8667489f89e3f14644ec4f1d8fae1e9a78dc09501260d5408a4f198fda0ba278bc33b07a21eea78ac0dd0a39341e1de8d069e270cdc02f83349e23006c0714f0f9ce60dd2786c26d0dc13c1618e831902c23c12785c2ed06323c261dc83bb00cd3c1e177862d063a0c6432e865f02c212bc782c29b00cd0d861b0836300753c0e1c5839107a204643df8e311e03218c4a54eff8c5a198277ec4b102ca019a6e6c4f91b993b562258b151b661a044d680f10c6600fa760c2b70edd3ab673485ad048225ec74dc3bf0f5539a63d687a9078225ea719c709078a1eb2713c8ef10fa3a543254e0b8d36084433e4e099c1217c43cd4e09927e1fec7044dff85de0bc42964df98f722dec0b582a7154d193e01480270c9d25664ac89c7101537ce02a890d0de9375631e8e949917322c2b2400d801a3ab26cdc00d1ba935960068e6896cb00345b24705801a1c126b1c00d1b352f560068bd49aaf003474d4d55801a38ca6a6c00d1c1534ce0068df299df00346ab4bb1801a358a03ec00d00f92c1e0068d5480f7003403d403d801a00f203fc00d00fd00fe006803e808300340204951801a2542566c00d1ac916ae00685aa959700345d84241801a0902564c00d15912ade0068d32956b0034677497b801a2ad24bbc00d159925ce0068b0680cf00340334709801a1c224b1c00d1595256e2518484864f0a34193460182b204da296c00d1a990c8e145826e845b007c298890e806318bc341402f8846108455b40218c2a00ac010802d005d0086586891b004100be6dc8aa7045a09fc3f4402d840a37fc335402b83b600860ea8ab88023075c170830a801f03f419a400d8022003c006802112c600ac1ab83551d822422015c0210646258a010c021067a0044007800d1c4e0d044694021806200b40158011001e00346fc8ed5121214d4298895b12e603dc088802112f6112c296860108c9008601789770022003c0068ed5121237e429a895b1c4e0d64460868d03ba1e1c4918b890042144471f4ed59bf23b54299895b06ba389a6c6cd8d16211d16317874512bd3bee3a087c89df31a6c5ce4ef38752077c1874021805e25dc0ee8b8910f62fb471f830f06160a141d580209d7713c42324d3d832e030c40a4955872e0b7c48b494f876215fc3cd4021805e25dc4aa8021093a10844a78bfe95f317243dd49c181fa0cea4c5c3b501820c3a4c1c71f0f7125fe165876e929f253c01082e305c21f8a4b5c3db157d0c8e19189c08fcb158c26d86da82d705ac0b687ba8f1b0cc429740878f9e) (q (ReplayFast.packedGroup 6 0x36e2617c347185d31664bc8dca92ab0cfc4aa4c21867e368a602c70f1c89246e344891a9807136c6a94bfd8c3a30825f5c6891cb92f9e39d8e0a972300e473c42178c66085a5bbc6371e1900c63a08030964f100c748416f85e63a4a052c16f014906e613c81b8960718ac6c449f5857a383a193c1cb064d0c8e0df83228997119c265846a93cb2f9c4ec49e18892353a4ecc0570026005c00a89509393062419d46519446084c542409380ae2e4202cc0151a65015e02c89e50d4a015c02c89e5164e024a02bc05713e901d649c879a80af01d4372865113b2300c4e4805713c23184632465180b227943288ba4956b0f443dc49f593ea016460249f9803207bc55a49f185f21e024eac2e30195274617983e7066522c617580f706aa0cda070c01901c11ff61758ab518820064789409393a2276203ac07513b2015c4f0809318c91fde1d18ed2812f0d8c3c8409380ae278403a89d918c2329a03ac05913ca01d465189f080eb015c4f080750ff902262e18bba80eb01d41ac805913ca1fdc03a809303d222c40688088812701d41ac807500b2279404b80930d4e09324e6c0dd06be0c723fbc05913ca10c45fe407987461e6203bc3650f2101d64e6807513f21fdc4f84075939a27e44f886510f0201dc03a807905e60bac4ea8cf9068e0e8c69b8786953b1a3c33e49f980b2328c4f241178d221e4202ccc9700b1025620b8d5081130254049811680b301644fc8b030fa202224f4c1bf03f502264f88b7713923164044409981ba1482044c9f501322a74373807700ea01e467c8b0313e20d0c3ab8b77139219446d9808913d12c6e13686dc8133026454eca9d13e22ddc4e4807700ea01e465b892316ba31645568cf8813301644fc8099012e1b943738f250edd2c0e4f8805913f22c6c3428b0317d52c6e4f88b7713922c6c63d8c5980ae27842988c591e2a276263dc9f518f601dc03a807919f232dc68ac92316ba2ab2673c3ad1d42330649c879896372c6c4f84ca984160cca60ec35f01ba349a609cb8910f63a5a58dc05913f2304c4f486991635304e62c805713c2194403b807500f2199429889d9183a1eb45f987810a3a23cc1ca82dd182602dc5a48cf906860c2263dc05918f627e25bbc05713c22ddc64bc0591e4132560cd83ad18b70fdc1fe82a505a5307660e805913f21f4462c87a90dca27a430a80990126339c23589f1083a32a43234c1d98b201644fc87d10f521b944f486150d0a3a725f5c05913f218ec04c80970ee61cc45f54c0380ae14cc4f04bf388521462441c73711052a7654e89f096631cac3dc82af100527464f880571805254e5c4864691eb006c070469f8fea1ee20ffc5830f2d016602c8c5900ae27843288c970a66276428c84291661016602c805713c227c40ff89e90e3e14dc4e488f5011303dc044427d84fe0a141fe40898d0e32dc491887b1712185404a8093011201dc03a895300f2044408a8f1b016e0d6467c8ef3139a07746178e3f061e12741d583ad1b9107fe4f8805713c214dc6e389c880b709f416940598d3e1a1431d805913a22a744f88bf313d21a244e6835b183a016c0ff4bf3953a316c4f84a9d8d0a19443468687139a2a744f449d18d0a025c049898d13e21a3434389cd13d20d4c5f9498d8d0a2ee2401c6150cd51a7e34f83d7192a275234fc98d13e21a7c4f48615192e200c4a3894d189a1fec335820113a232563288cb893a3015c4f087b300ee01d44ea83f11b522744646c2eb1cfd263634f89e90c2a32dc494892115be2cf433487bd128310f43d3c5bb0a491a7e3288941139a1a7c4f88cb712422cf43d349419006251c4a28b7f16ba230c4f8894113ea263455689d118e30d5c497498d8d2e2632634c6e70c2e3054324839503a20c624d4c1bd03f52506401894716fe230c77689f091870d3473548038ca21e9e6498cb913a9016e04b8093049a06f412540578f4e323447a805713b2200c04a80990c123c744fc8e1d13ca16ec02d843d0a46112c4f48ca9186a1e1c1008921167a35243dd89d507a2330202dc7a700ae2764401809900f226a470e89e518e227d4328809300b611944d88469083a121434289410ebe1d5c3c389231712191c37388c29897052c1fb480380ae27642c9880298930ec45e1c58d0f35015e78e89f918e2312c27f8099012a024c02c805718b218242dd8c4917861eec07b835502220f3c68a8c68978731c44fa8c4b1aaa27c462c807500ee01e44d488b50af2312447a8947128a2dfc5ae8bc30f0e2fec4f4868b1929312627f80950126045c62481149787026404988f50f0e1a145e14e9f818a0c3a6aec9470f6d312e62589f11aab1f7c3d34cb1873a1e62655c4830ac52a6e34a8a9a9353026404a85cd0c11194632889f513522784638c7dd0f4d310618e80ad1569300e29889e096ef14dc4f849a99e5627c44d48cb093db09fc1fa49a998b22ff420a851d135218dc45880ad13da14aa11dc33b04760cd24f6cb7713ca01e403b807518b214745fe8415135218dc45880d719f2184c79589f10c5e27a4343841d01a227241a4878712462e2432581dd139a01640ff8097012610f422b8c350402091a4d4c9ed13522ddc4f28f2b13e202640498469089627a4343843d18062b7c4948cb698072ddc4f28f2b13e21a1c32889f50c26026404b8c210cd2) (ReplayFast.packedGroup 6 0x8ba59dc68710062cec3c350058a6229da801c5310b9a29da800c2051fff1c8c3354fc3802a3f0a576c3c315d93ff66458ccd0ad13fee39987351b953fe63b8876b056a0a2435381a89fef1a9c7ae4ff585ce210a7f9c7410f9d3fc63bf831c9fdf18bc3a08b949fdb2a6406e851d095a16ac00681f106412246292852908a603d46e543e191220f827f5c6270d2a19f26bcc11d1af13eae2258faa9fd3056409d4fe38bd63f8a76ac6991da93f9e3e88f909fcb03c405a4fe38bd201627f0c0ef06cd3f4617b82f50a593d7e31386931e99328e0c282f3072634d4146827098c717ac2f486710f8a1f0458f8ca30efe276258fc5eb0bd219e410d8b1f0efe0bd47e98682963f086c19d8fcb0a46085a33cc2f70026086c7a446718ce217a42f5867901f60bdc00983ed1ebd19e633885e90bd61cdc3e483ed163e359456689d88ce319e43388c628cf300647df867907da0fbc7dc46799f7e0bdc3e786791e9119c633887cf1fa22fc47e9852e8ce30fb41f787c3163e3ee4338807f0c6235a419886828ce335943384fdf85ea01ea7eec0f70a4e34b43e383ef15f53f6e1c982bd06752b6639f8ad89fb3083c19d4fd7841e0ce2557c6a1088a2aba6b4c017089a35a27eac0f306712f6639b8bd89fa711440204fd181fa3e9a7e5c9c106763d247d38fb11f9600f24e0c3ef13813f3e1d683f69f9b32dc33f4a9b8c4e2a6a7e5c4510d053f2658a8fc781f63ec27e2caab099a26c27c4c2b90ee1387e3d48f891c3d3f0e009801711d13f0626d818b058e00527dfc0fb0a5d3ef642288069f7717ac07e86790a5d3ee622884530026010258fc2190c6600543a58b1e8ce33dcc4ec86710a5d353610d8d4d0a5d3e361ce8e411f1a225a7dbc2eb06a636227dac0671f6710e428c4fb18c6618c401e4faf96ba34427d6c67d043627927d5c6a10d013ea67a7851c9f4f1d2c3a68dca9ad335a42974fa5888e149a7d1c3e70f9d3e8639a82d70edd2e4e5c985f89f3f0bc417788e89d9f1c9c7674f9d84260cda7cdc5650ac604b423f80669c030eb444c8939128e3b6c1fb8aad17f609fc6fc814b1c012e365c683069f330d741ad803a9a630efc6984f9786b61e427cac35305d63c127c9c34f14153e465fa8f891f1f1eac3d485af001932b638f8cad18353e365ae8b369f171eb43d48f898e2600325b4c9270c2a2da27c3c26900291d9e30487670c153e161c8818302713e0e1e083bf00cd3e063d687a907822d927bfc46f157d3df61df85aa9d5b1f747564afd8c2e30543738afc92231ee45bd891093db0a144f6427b850209ea7bdc13900ce060c1df826107153de67bc86350c6e23027bcc6db0dc20b043998e2a9dfb3bf450e868b14f13bf6343868d143d015e02b8efc86c3015c1b04f0580ae3c12785c0571e153ab602b8eac9cd3015c7344f0780ae3c1a006c0570019366e02b8d9a9acb015c6b24b6580ae2d92382c0570e09358e02b8d6297ab015c5ea4d4d80ae3532677c05719dd2ec602b8bb0960f015c583401580ae0052009c0570025005e02b80169ad3015c6b445ab80ae16aa565c0571595090602b82409593015c5644ab780ae2ada665c05719952fd602b8bf492f7015c4bd497780ae25da4b9c05712e500ee02b803a95f7015c57d406780ae019a384c0570e11258e02b89629eef1a1c0ef8b0d050a0c1a7bac6990e7211243404f7380ae01640098017002a01043404f718c2a1a1c3234c4f86b2313a7b7c6fd0dbd3db602b859f0b36019a7b5c0dd1ed3057c28e46d18c2e1b427b3c3591b4d39d61a08e749ecb1f5c6964f6385320c7a42ec057002e21727b0c0571ec217ac2f480129ec3015c2f585e9002a35a44844f5f8f9232dc19d4f5d80ae07d4751865f095e3c127adc7df170d3c2602b8f089eb30a5c7abc165079920fe40f883e9eab160c6614f5380ae1c2436e4e2b80ae005c7154d3380ae0cdc33f8d330cf93d460ad8e0e9a6b062c69a4cd199a238fa7a7c0570b4a16a4033426f8db61b7c31b82bf04dd38ce02b8e330f513d3602b84371c3a196c32f899509620a640334f4b89a2105c2424b218d422c827a4c0fb06753d1e0f48d589e8b1d343e74e0f8302383a084c10902ba06927a1c5790f2d3d0609683909e7f1a1c5194f3d85b2092a79dc6b308d13ce62ea8f37888e1492799c71f146933963598ce49d8f155c2a881731d8d3cae16a87709e4b14d44fe4f2181f201ea78fc18701693c7614481a89e37029c0914f1799262f446584f0d843619f2781c8771ddb25143df4c7798ee330a750c29707153a765ff885704b13a5e6588e9397a23522748cb3d10e21eec3db8551056613044884ccf8c2e333a73fc4a5090d39e675a87969cbb290c0ee8a149c8b01842dc4e0f816604da705c0570f9634cc3e34dcb80ae004c6b24d1d9a3a29442bc8a5e9b730f2c2b5856302b612b42dc4da381ea14a26c4c20f0665011e0d3804702ba01140894d5582c20f3a6a9c35b0726071410e4d5187da35423a3c5e90e8e1f1a6a8c7490f9134de2338469095210ea699c18715f533e620e846699cb01141254cb7858a0162653c0fd0a51016602b80589947015c2f58d69002a004c64bc03f007a0cea085c2fd021531ee35b8ce48e0f1bac383498f85ee263a632c05702ae019a015c027005500be013802e82171ecc0854c61806e))))) (q (q (q (ReplayFast.packedGroup 6 0x52c1fe50e994aa439e2988a6ea1cb1eec851871f21c10c8619e8320816702cc01e50e3949629042c18a3ca1c30f5c52250df8ba6159486181790eae1d6430648bf8d4a22fa3f2c4810fc943761a18a3aa1b70bac1a98318a1b312042e78562a1af05c409250d586f60ddc155825aa1a73ef40f050d193b2085c4a84ae395c61e1a867c58314dd42c636d82c10dc13f7e17b8fdea15f07c418c48f191e22eba84fc4d5199922fe8578457117e427c6ba87af0eae42c421984fd001a05841e38dfd219543361d1837aa19714ac864c0ad0a593e1e31b8f870db9431e0018a491486285472e8a451ada42fc3c348bf8d6622fa862d0bb0a3942de143847f0102430c2b281890ba602d485b9016a18704a409890b700cd3f8619d83331fc200f245fd0af08ae22fc85e50c19ada2cfa85fcae51c7d42f6295878101f618dc01e50bb8ac642d42b450b79bfa01ea45fc2eb05ea0bdc46b89151182233445f839d10322422857d0af213e427422b90b6a173400c54950b7a13e42c47fe84fd216b061481a50b1a13e42c2859c8f1067a0c846b650afa05241cc15c868508ae1a6435985bb083a42cc85a90af175d42d62ef85e30a56263c6e58d8f0a5942be19e88f191e21e1c491892117122cf43db901f215e428a859c41d2043408454950b188760f2c2b480631c1e14aa857c71f18f62a1a856ca73141a14cc52c4ceb95022a3c54a8ceb154a330a84ec563213a0f2a855ca43148e397430b864aa1530f5c52150a787ae292a852c71f19252ebe52483d7175d428e1eb8a46a143077451c509f8b3a0b6a09bc013026d42762b18aa30106333284dca8b2133295c84bc53114e133b683b879b198633b215cc6af057142461769090a12b0994370432f8a62286a15cc32f0572424e20a8cb89e5b062c796508f8f02422e17d82f90a590ae615c846108ae41cc845859d0b260cbc3f08f89211d424617c81fca11f0f9429285df20b3005482c508d8bc241d457d87c689530bb4254508b8572422635282da87130e242b5486f873a21bc63f508780062932842ca771b7e2972841c59900cd420618f831906aa038a83fc16302ca0c7a83ec35320b50cbe352832ea0f70d5482d5079830e060c03d82f7016921be4378374a0ef2db452150758bc21492197c6af2052062c15c832f0b2611842ce907307e21f847c4c2c71f1141ce2f090289e5b020c0c18ccd0ad50cbe15c84ad08ae3cb43c0832f0a55159e3ad829c89533c2418f42b9a07a0ae42b384a920b1159e1f185668573159c15c84a920e332ac56a9067807a01042934d418dbe0e242b445678d4a159a4abcd410025159e25482b90ace40f45518957095240f482c4c039b96010459c4aa3956215924abc4a90572159c1638aa300fa115c833851c8acf0f2c2b3906f12ae158c60184db1e5a019413749578796255c2b4506f858e097c137506d98ae260a116c22d121141ae00984d31e5141a656a905d0ac5419e056852a85731a9415c50659ada1e1a831ca49146e0b7c1bb506185d6310419b505f98ae2ff2595c2df072e0dda1c3cb2b12c90ae615c84a91ffa04d41c38781082a14b282ecccd082601fa739c3771ce621fa82dc2eb0639397672e8a289e673ccc51950598bbe415282bc529207f14946e580fb089a0102811d03f1a914066546871f150d403e1af831a85730ae47fe8183156340d428e42b985720f2c558900f2032159c25490230bbe005a811c3cb0ad238ae09a852c956340643578ab10796159c1e8841d0d0a408c2dd85df0026217435988f1069a38aa811c3cb0ac52ac61e5856708ae2ac46e58b38a0330ae41e584a90ad204d41c3807d082a1e02478c8f119d61eec4a38b7f0f0e408a15cc2b90796159c82b901912ad415e1e5856892af005c00989570875415600b80130a59414e30087ae85730f2c2b482b908ae14ac70781590f5d0ae61e582b90ac540d6057903085730ae416384610ee21abc3e29034a0a314cc4ff504f94b614c453a4ceb99d62a52826ca4b1472249c512504b94a641262988a6ca08f018c03283cca08b0eb4518502583d60a72254c4a9204a40f4821c3e3002912a6812903d0952005281ec18b03061592254d03d0951410629b8a10a07f365c11344a9810212a400c851d20623ff281ec637206d12a635284a8a077099c0e749a587d20fac00a44a9934a409400e843b079612a42b186af0316005415c83e920761ebc1bf8568a0773f0481a5021952a2a0481090399186289a4d2c6a5134940de16382bf0db9269600e843b0796159c03180191349400e8018a5c975f2ebc54950358ee217343f048f191d623c459e89290f761e1c54945678316060c2b3503387de0fb400a503182ae04da817ca95151a32b45434bc185be2f02072c113022a0574072502d8c3a19aa815ca570c3a2952814c4570a4940468088a52a04f192c63d8a3503ba2882812c5df1e6d408e5458a7d199e2a425d7ca8b14fa2a145488983175e31ea810cae519d538d671a8a8aa03f29ec38f8a78a03b1f5c303501b952640168028a5ca02b405454a50198bbe158a80bc1a90fc21dc280aca93144e2a0467d8c2f1475404e319878099a7334c53d861d14f140462c18a6ca01f159c1bf87aea01b0f040334f4185da1b7437f8ab71e123d02805c18703020e4a804ca870af2298a803c1dd067e) (q (ReplayFast.packedGroup 6 0x43e5a584f10b262f8c3b3875f02f2055411681a508ca043c28d46018d0a1a948328921167a248c43d8b5d171235b4886910b0e3e324c352868520ca248c5ae8d6d171221ec886910b11e2443c5ae8b8905ba0bcc48c8ced0c02141c51e510f8d0a1a946b6906512462e245ae887b221a24a456f910b1836080447883d106660cec07b8366a21b334c53d8a351442295c1909027075a0774289c513061d442e5198a79075a3052884c0fb0886010284bca570b9a425a7cacf95208e436a882c34d069e27ea877ca450e3e291a872c0d70a41431e5a2862b219142fe6498a3ca16f324c51450b3920a2522077c0ef0079414e06f9052a1572af448450a187460b7c1ba509b832e2afa849ce1713f5424640886c4a113160c53b50839eda15922f2c5e515cd42061df8976a0870f94821507385f20e4c164813300292aee17d8abaa0d740dc0c58f2897a72f4c3dc50539eda1482814c44308354056864851e9f7f15b423685629ef304d456a8ea7071a15ac7b68e4502ca12942dc4f2b9eda1462794c01310b93a867228f9a92bf1cd44af4e458b2a420a709cea103f1357624087330db535662c9851898cf3efc6334d0b9d4e3db2678c0651c8933ae83f908098cf23342974af191f629ca478cd6d20ca24845bf8b3d0f723ccc478898313ce26cc4bc8e01150d23c64f589b712fa380454648cd8c5618b401e48bf950a2ff454547fd802e04cc2b54461875a28da190cbfb146908b6116902885730a34370422d8d5e33c423082b9045a15741908977117e333c47885971a1610542dd841d0d0a356434c86b30ffa2a4c64c88cc8ffb16ec8018cd3083a426c88288c1128e23bc5bf864b0f0e074419e87fc91e30efc5784461845a0c844bb88bf0bca179c3e88461002e1cfc7954321845a12b468585cd0b7205940b1806119e222fc00e855d0b7615b415c841d0d0a17846ac8ceb0d321acc0fd8c67218e0c844784d59885622fa685c429117d33c645f8415045a156c8588cce917f08b415c88bf095a33c4352843a99e315747b68cf11d4e0bec2964cf185f209841c94ccf8bbe178c00b4c9785da1e025d7ca5b1c2629d2466c8c10006251c47790aa8ac3000c525422d8d5e08b420985610ac518068548ccf214d15861168413003615843008569050e414a300c5e1045a15842098415070610ac2b4801b19e201841438601217616ec00e841d0d0a1a6435988cd03f642cc5d748cd949a2a541ce9014918343943db47e59456077450b4567841e0b222b0d09304590f2e26684db0ee10e0e14387e52162005a19cc7d319bd08b635786b307960ae445f8339070615843528699045a1a1423085668ac32ddc2b086568acf159c3bf86d91e52325a36cc77f0ac21b622b3c41d119a128c7c18567119a1584179839304ca09ac36b806702c2230485b906a87970ce445f82b911a21acc1e548d185f2342a1e5c8bf05720f2c3bf8e2b07190f2e34c86a508ae0e0c19c88bf045a1a1420e83cb0acf159c46043cb8b7623441e590cb0a39234679482870db63de448488d711d21c7484448cd8ad20e14370465785f2195a2b3c5e705f604d476e906a87071acc352822d067222fc7cd82650aca04cc2b184810d320ae420e868507060e2c5df90910acd0e0e56a8383052e230431b8bb11ab20052460c90911ae233446888c120ca077485f48df971238fa19cc6b3067222fc46f8d090ad204b434c90730d4a08b434287af0b7610741ca83bf00ce10cc85c909b146e2a2c5118a7d1aba2a1284dd06512462e2466990c1220a3ccc32581dd2077287c38f8a2086731acc19c501595022a3c8838a94867341cc352822d117e237c68482870d320ce417c82b90d0a40541c581c7123a07342ef903aa02b334c80a85bb083a0e54882909b1516441c54848dfa0e622fc19c82f90572158c2b288df08c2427c099812d04c20e2c1df82930ee21f84304896f0349426e83289231712334c8829027203a192a834ca5d1b7b14d450848df8ac61594251812d00cd0ce634c88bf05721a1483485bb1a123ca448488d111be0ce42f08dbd11d10ce601e803f067a0ce2844c347167d35760ee833f0e3e389c6ae501da1422892687c8110d8d195e1368392845b22fc15c82ed045a195c25685171eda3c2468784a88caf1abc32b4df1887212a232bc8bf045a0ae478a851d01be035c32b843305da3c24033838b04c224246f8890e8caf08b445f82b90d32147406b80df1e2a0bb4342846108661acc80e8f0900ce0e2c13282611212237c83488d311a2230447485bb06a236f2116d0890d5e1a6435288bf176a0ae432b8f2905da107434290ef0d6608b45bb90730ac60a1c2dd85df002a099c1c583952042441484d905d220f31ec5528c14a0bb2a445128a870e3e4172882ca7d143a407c82e51039516230c510503ba0760052877c8bf0572195c877505d869a2cfa80ec5d12039195e17684a307963c2432b838b11da12a409a8c6504ca098482e510184360cca87fd0c91e2543f685d8ffd199a43ee0419034a1f329e450f892714652d060ee8b41124d416e175835720b61e040e18930917f1abc45f50cfa19e2a1a749ce9316d943de292843d17f943d65b68bd1192543ce3cd839d17f628a2878c39d075a28a2877c5cd0ac543b64588a0ca14b29bc8528a408ffb0bac6d387fca1d7) (ReplayFast.packedGroup 6 0x5b41fd83f705960e743b88a410dca1c043cb856d1f3500f673788c30d4a39bc2dd802d125a1fec45182fd212e00f4885511f840a1cac401511987a2429c1768f09071623441c6826503f6319418f510ba216296a675c92d0ff6248c5c48ceaa21b127c323510b9c2e22ae29a8a0e807b1a14455803ca12f0d34447c2eb011e023444783fa9157248c7648921167a1a144948adf1662185488185ef0a7a03b43dc8b7b0e3a172c0b5834d0b76059c491892915be24b43fd88aa9acb099403348ab97122fac342861522062cd45ae8c4907f60fdc3f48bff073a22ac1db8d5b10ee20dc04d8007084e19b411086490dca149422384431f0e0102449c6ff08fe1654259488f811e02341e883d707fa274c1ca838b11a20e3413281351c8a32ac449403d92422cf44948adf166217bc30a853d111e0d3401e4c4b925a1fec4918b5d0762312c3cd403d92422cf45bd89d712522b7c881892d0ff617bc2dd853d0b96059c0b583f70a4a0e541ce8b8b088e110c51e80fb007a35941f188d0911f275c30a892915be440c3da888e9d932d745c486f11d923dc2451c6850c2a24a456f910312462e2459a8b6b0d6e3cbc4518a390042296a451c6850c2a24a456f9103212e228a881c039006e19b284bc53d0bde03b46b6892317122cd45bf8e011c2e3c92076c61512422cf44948adf16621ed40ba88030cd200dc0764f2f939e0d1c65f48a392422cf4342892915be2cc44918b89166a2d745bf86151456268c3f289d7068e37ac32588a30f6a3802737c5bb0d4a294c29a896f140d387e3098c989bdb1cac6cec3d90f712f0e1da8bc2911f05d433480ed8986172a016c6a519a600b40768a7b111e440c4918b8918ba2a645058d590a6e29c262ec685083a31741164d818fd213842c481990bf127a614589e8911f295c84b8535111d25ae624896a99d727b448d48f18f6a442a447c96f14150ede0048203084e19b20edc4230de2191a076c02d0d4a1a140768a1f14f20edc47881db150e223c3dd8b91928e2dfc46148f18d0a248c4a287870f760cf41a883d114120bac6d341db92f226cc4f38b8916ba1b4463d8cc3182a076c20e849b02a223c44a38b7f0f0e14341a88a5515322822478cbff0f6e1eec1ed8ece876f29e466986850a7a213449183b7150e23c452a90e712b3165c3ee8e1e91e316748898f90911f0f4487082eb077a341c5ba8135025a25ec5da89770b3a0a2c675484d8b761e1c1a8883992de28221dbc6e712f2279c5c48b5d10221b4463d8cc3182a0a040ea849b02a2202c02a885f116e0c8458086cb0e4e0e7412c4321897e259a076c02d0d4a334c342871f01da0c841db8b3f195a08041a788b113f5102e3db894510222d744a388ef18ee1b4463d8c151602126c1408151097a36744b343b79396265c2dd83b7069e39ba1dbc71f0f0e2cec491892912422b7c59e8bfd1306130c1ec817500e6204c42688ad040e102c0da88768643334c1a6832086d72e245ae8c6886431c7c17e853d0f0e2cec59f8923125224844968b6b15be2cf43fd8bfd06d61e54190804b00920234026808f1c0e0ff41758c9303a20e541db89d30632223c756835513be14dc4ac4321930605d426188110406081401b871f1722204c42c88ad1926102c190887686d71e1c4908b3d130624a456f8bfd12461c7c59d8203040a2cfc17e85bb0a7a0dac7df89f286d705d4261881116ba00dc5c8881310b222b4205887706d60c86190805304b237b2205c4c30816109a1b5c36906d630548534321910e216441c40ed8d4a287438f8cd30d0a0d343c3892915be442a016c6a519a61a14190879511e227ac4db897d14f62a0c51a8a21185e07741a386e50f0e08b4491887b1b02295c010c1dd068e1e1c4918b890c961084617849d12522b7c5b5802d125a1fec4908b3d10f603b4394802107b63cba010c347101e241c37b804f1eee0b8c0104f2f93da1bdc483890b101e202c0b58ef587560fda076c1dd068e1e1c4918b890c9610844948adf16d600b41a3878712522b7c63686690cd6248459e8923167e1ee42618175172231840768ef491e31a941908cd30d0a443450f8a3314f230bc0ee83470dca1bac3c3822d124621ec6c08a551466287c1a38a7903ba23c26c0c59d0a421ebc05b8f2e91e31e1c4908b3d124621ec5c489791366279c88c872511e21eec1ed8d81018e0eac18748f18e4a1c9c3c3892d0ff6248459e853d0f6a23c40b585c507ee29bc1ca8597223b1f743d851198f0e248459e8b3f0f7205d41ec9118a23705e40aa81a4a23316ec29e88f10b8629bc88bc597222b1f745f148f19366279c478510d8d0a4432889c75f222308b428c48399072001c23c86c50d9a1bac752510f9d4a1b32886d06512522b7c88648a38f0e248459e892915be2cfc33487b9172210044518042a2172cfc82ec9410cd1409e722860691e314c42e5460183ba1b42190c6a519a61a1429e88f120ca248c4948b8910222b7c19089f3150e29fc54690a7144a417480c8a3918362ff480e836907b21c1c61784c31722192c3748859110e1004752847915e90c8634286a520ca248c43d8b5d171235b46698601221629ec51a8a210642409c1d681dd0ada107404ec09d061d442e34286a520ca24a456f892316ba442c886c71f17fa25048604fbf90222d746618fbf1601))) (q (ReplayFast.packedGroup 6 0x1a14116884d1722287c5438d81000628cc52281dd068e1e1c59f892312421c745ae887b167a1eec1e889e7075a02726c0ca6f045a2a646b0c53714112e460168021109a08b422d86a519d61a1459acb3512ba265c4e58a25143614dc4fd8a9920ca35b48608a1312462dfc394872b1c022d7476483db171634ac55f4b358c2a13fc5c8800320ca35b4860892312522484495892d0e521cac5c48b6b15be2cf447387fb166a3cbc88187bb07a221ec5c486150d6e0f6c553880f103e223445c8d6114ea292c51c901d185e38fc73782f3093a0b8c89286f7072a013c1688ef3123e032a6b0c87b16ba2e247648beb0fd236041d88a2f0f3607740a7830e97232a644618921167a1eec1e891271ac2144e2898a4093cf15b47b6879b04ca0e545df484d8b9a00f222dc02d004233ac2dd8b91005a0084675845b150e16ec01e8a6f143e0d344268a4521c20e74704484d805a0084675845b150e1a1450f884d12462d745c5834d12422cf45c48b7f0b7600f453789791366279c08783d107b20bcc84b91251bd63c245194ceb8dfe11fc27684330b3612ca22dc02d004216ec22d8b918e023db48418c650a39116e116802d004216ec01e868508b6289450d89cb132e25745c8853720ca2a644fd4b91924624a44908b5d1d922b7c59e8b8b1662425a22dcb9108b6230a478c537138d144e29b89fe88b724a456f822d0c2a00b401085bb007a1a141a6845b11e20d3430a892915be440c4918b89166a24b43fd8b7f0f7233ac38e89150a26000c2b08e011451144e2dd8a9911ae15b42894915811a023c1fd48d78aca32ac8728521218640c2289c92915be447c30a910312462e2459a85130ecf37bc53a451396ba3b245b690971481116e1a6892d0ff624a45b5802d0d4a1a1422d808d011e3cbc1fd8f0905da0f44892445b869a1a144948adf0c2a440c4918b89166a2dfc08787b520b9043e116802d004216ec3dc871d02aa043c6558ad51f3637f446b8e011229043e2dd803d0fc23db413286dd0efe043c149845b0ee1055678482ed0a32043e7b6826522321b7a01ec59316962f8c3b390d919561d7c3ab815502f208b408781a51f0e146c0688040804300b4352803d0042287c53c8a550a26223c873451394aa144c276889321cd144e5438a550d0a0d344618d61124624845228b8916ba21ec59e87bb07a20bcc89283951e121e643cd8a331baa0774197c5130c95008601e86a5005a0cbc0108a53111e4122891cf831589409e0018a428043223c813888f0dfa08b434280209cdf1854617834d1186248c5c4887b060e308471f83ab093a3722010d10b004239ba88cc55f072139be4618d61124228f459e87bb07a239ba010c6151186248c494892117122b7c59e8b3522064484010510b8dfa11fc27685a10965424e0018a4080431eec30a86fd0f2a1adc0109122a01b13b42594e6f85e634c68928d312019378600687ae911f165c3ee8d74865f00f4352802d065e294c53f9049143a1a142f784f1112626bc4f186b7069a35843c38b3f1486248c490892d0e521cac5ae887b167a1fec62487bb07a20f6c1798aa7101e223441e9125072a3c243cc879b1462162c37a81d904fa0c3c062819c865f00f44478a17144a0cbc3428a171396265c4ae8de1069e424a6f0c787167e248c49087290e562d7459e8b8b1bc21eea447c88f0c2a00f4352802d0d0a230c4918929124224ac5c48b5d15be2cf44738b352206447c8908e6f14b629445c58ec917761eec1ed8aa7101e22e46c04e6f8fc2230c1a68b3f1cde1c7403286ff08fe13b480bd0170ee20ad436f488f869a17344474e6f8c2a24a456f910312462e2459a8921167a1adc3dd910b17d639ba447c6a50d0a1e1c49687fb12522dac016803d111e4462893cf0905da44961c6838b025a3592447c685111e3cba88cc6850f0e248459e8d4912522b7c88f86152206248c5c48b3509e2224c88c8a5b147a3b245f58b3f17761eec38e83d107b62a9c17987e9027e2adc0338dfd1d4e099409a8abd003d446634286150f0e24a456f910312462e2459a84f111261adc88c8beb1cde33aa88cc6850f0e13c4449910b92522b7c88f86152206248c5c48b3512422cf435b8bbb0f763784737d119004228e26f0cb5d1d9225aa01ec02d0b7639bc01e911721d216ec88b8de1204f0cbc50b4de18d0a0d343c385bb222e409c52885371bc1409e2dd91172216409a891c531224628ba813c5bb222e1bf4342853112522b7c30a910312462e2459a87950d6e008451785312246248459e8b7b204d448e1e883d714820bb45da8d3112ed409e342853112522b7c88f86152206248459e87b90e3a16ec29e85cb02ce413a01ec02d007a295474290e691271bfc1168892807b00b401e8a17065e3a162dd80ec97171bcc1d7879881db13c45c580fd1ff6413c380875f204d00f62dd8685007a03b43c383511d0a14c46f040ed807a39bc01680ed06a237842dd85311d09413e2928529088e110c07d8f8720cd03b63f0904f01da44864eb910b8a62277a076c92317122fac764868512522b7c88f861522062cd45ae85bb212e2944076845b88b6149284bc5c30b8a2a9c3f488a38b120ec43cd40ed92462e245f58ec912522b7c88f861522062cd449687fb12422cf45ae85bb0a7a312429887e901da1ee45bd871d154e) (q (ReplayFast.packedGroup 6 0x3ff4290425f956e1cd412f450b971221ec28588769763310c17d878096b73e0c3d74b35872e0d0c1fa4af194820b7c5174ae58296316a42ed0e515ca1ccc39a903d10b92b9629090e501be42ec55b855f08fe120446b89090c6e41aa55ec2f519512ad66a48a289563075c86a40218d6600824f3c707154a3a324eac5870de21e5a4bbc3b903e20bb418c43a58de60e943cc41ad835a081a45fcf6d2106158c23f8c650a3522ee7468bfe912718dc6ae80150e6a3e1a2afc6350906106c61b8b06881701942c98b4b1956437c558428f8c6a120c147439996da29121c4c47f16ed096e23f816300cd07fe1e88392821f0bec7bc8f1f002500f631a84831aba257c3fe402d8e3a1ee2010c6a500422a1453e8a23005a1b943af803d0dfa1c543898a8b12ee1c7c08787b7128e23bc5f68a37001a1eb2087c03d005a1c544bb86fd0ebe008435286850b7639a484e8398807b00843528a7d0d0a14f4548840b004207fc5248a910d4a00b43728a7d150a1c0455b86ff1d2e04fc5248a230b76043c6c0803d0005043e2dd8a49152218544f789bb13021a1452c8e8514e6170c2e2855f021e35fc12d41ff80422a443528a7d0d0a14f42058021152200b43728a230d4a29f45428701156e07fc6c08a3713ce2fb20ffc6a5150a29f45118a91071204fc372861513de26ec4c0868514b222fc53981ff0b06157c0878939126624f43f48c4d167a239c45d911f1776224a45fc5cd1d410e26096813f0dca18544f789bb13021a142dd908314b23a8453985c30b8a07fc2af810f12721fa4626911f154d00b601086a50d0a08b4016838913aa0e644b58a8b150a288c6568201149229f45ad8a3712b22ad21ccc96b1492288c53e8a59150a2a2c38f861513de26ec4c08c93128e25244a688ef10fa31341cc87fb1822249c45f8c1b200228dc261820112b229cc2e288b1154e28343f4834b073621fa4eac02d045a25ac0108a8507122a2c38f802d0d0a27543db8947189a22fc21e8a591d5a29cc2998a9f14192ad65398a590a6643b2426c8bb109927562dd802114b200b488b8af0871300b4116802114461a9453e910b13aa0e242ce87af1bc2148451b816116b6019c1df8a488713008452c86a5005a2754116910b144629f41c48a4916b628dc4ac800d1bc21eac53989770eae37f455a853314192ad6175835506360c64067828b21550e26010802d045a442c1c482f31a62062c1f18f2909021ccc7b78d4104ca25da1c4c021005a08b488582f3071234c24b5c59d0a3100b601086a514fa1a1429e8a91005a102e4b58a8515161c7c4f7898108161edc62b88be93cf2a94556496b8d4a29f454885bb0d0a2a14545871f1f7e149447b843d117d00b63528021005a288c53e8a3713aa2d6c4b58a4887130f941f18f2909021ccc1c486de92d725ac2f185df1e521cd4135895f07c61b6436f49d58b7625ae29480fd1ff6413a45ec63705f22ec2449caa709c205ac2fc44b385f63de222dc9391c0205561ec896a805b0084548822d144600b454c8d59141a29cc0aa8a49204616ec22d851f01ae26f4833415599d6449c0aa87330e6a0f94794402d80421a9453e802d15090ede100833284b7185412d872b1e4e447a12dcaa7102622b412d410f97d61bcc087425b90b21adc3f4813f1b220e9c2dc893912661594626888502320edc12d8378805b29645488a23096600b45248e930b0629cc2e680ec805b288c548809d0c2a1a14176802d14e6160c2af8893224e019423f84ed117a1c7439987350f6e3ca44a2813316ba32041c648bd8fc2405a449c58313de26ec4c083d10f76251c4a2894b189a2d74473911f189201543f488bd109a12d4447c3e507c63ca2426caa709c206542fc402d89e2224c7849127005a174c2e78f2920d609ac31b863515762422259ca91045a16ec426847f09da12cc2b6845b0ad604644478a4907ae0e745b690f512661c7444286df049e0de2447cb77026a2422426c5bb1522027452c822d0c2a27bc4dd89810d0a3a1453985830b86171422d855f111e21345248b6d127e1fec1138e02909b449c4268ab4911f02744a38945189a2d7488f9096909b27bc4dd89810e3a1cac55387e9027e019c2dc8dfd15aa24222afc6f103b6043e55281fe813b2fac5528b8a805b3c24176802d15aa32ac2b18909090218dc136895f072204cc42e402d9c8a099455e8abb072224242af8b7680431a94342802d0042027450e810f0dca1bf43808ab714fe360451883471a2a1e1a087c09d0d4a00b40108ceb021e16744478de12246409a087c6a5013a287453c89af13c6008427f802d0d6e1a1453f884d14da279c51883470f0e248c490892d16ba21ec59e87fb1a56043c59f8bbb0f761cac1ed8aa7155a0eb45fd881f111a161c37a81d905a23084187891f13a917ce7b68f9a821f1a94342809d143a279c51883470f0e24b43fd8921167a248c5ae8b7f005a00844268003148629b453f89af13c625d4675810f155a2fec1ec85f30b0e09f484b49e7813a1a940168021109a08b454c89a088b718d42419028813b00b4010809d0b3a1bf4888409d805a0084675868508b6027437287010ebe1d8455b8f6d13ce36045728a1f150e339c5194ae58d4a36043428615166a41945728c5c9b033db45c8c0df0a39279e308815d1bad027622d802d0042) (ReplayFast.packedGroup 6 0x1f7457682411f15043e09a810e9c6f1a346734df9811e37e2437c2df10dd04f67bd813c99a31a246684b1f85ee38da3a6c74d163d328e0408ca29feb1a1c5984fe58d12447a7eec51721f93f162238fc49f87187480047f785be1fda3b4c3550ed1097e030825e992b1d2464a4f9f85be4332616c63318592a763138a9c9ef3175c7ee4f478c5a3d1a677c63719dd32a63168ca88643124c19049678926259a602c6271809256e209895a80af0a6c02b4f5585be160c75a8c7e9ea3023404783fc9c231c0c7084f2f87b21cac3de4f2b813e435258ec3d719262c745954e578a5244242924cdb96da336c72b4f2983ea436a783c1ef1e0d3c7e256865a9de31c7c48c89450f713ac62998a4086cb0d943c94ea18e22196a74ec3d71d390c8e85883230dc13a761ce82df068203143c7c78f1c013a163ba82bb0e9d038e057815701c539be34486d09cc312c425587749c8b000c51e4e3781f63c4a4dcc9330f3d01fe31689b880fb01ec03f807d184d27e617789f89c070a44149831e9bdf1abc0104d9186ae26f4175905b0f023c4c31a90c89ab33ccc51d4d15a03e2a02680ca570e3e2972665c5631ea215aa654c71903da1982614c1f70cc1304626a8486962707d483e4adb82b2019a569c3f507ee0a840b48b128937126c88649099462185451948fb83e2436a42ec47f15a5157e3e88c1080431a9401042f18b062952116c4a50ad5021e2578518804300842f08021010e0084654822d07d20fac794873d15b508b611680210fa23502116c021045a1f5c68a422d995200841168d590eae340452c8a730f8a23ea116c0211a8200843ab8d01045a1a146548a9114fa29241ce8c15127e1fec5ae9107083a29cc01087c507a22a445248def146e2a645068e4106961acc511422d8042350401085e119522a2c6c8875f14e62a4447b8897045a00843988ca914922a1453e86150d0a34041e88ccb112637bc51b8c2910ba2a642af8f6d141a2424720899105e2035c19e8ff103e224c26f7c897104a380a6c8ca4915222d745b6856d222536061a389429a8317846a04d618dd6246a685c55d1a152b6e56d8d010a520fa479b8dca984f04dc00b8c269a2b34546964ca9995235640104d5d87da1f226acd0750bc2382c2944d41810e34568468ccb8bc23382654c0210bc2008465487d712de2562654c0210ebe08b483a851f0a52111c22180872066432264ac3e9117a01f21c1c63509060e0a640c731184531761f38086985301848294c238bc21f1a5dec52d019e04d47f2496b9846260a4b1c9630f5925664748a010a622812474c5370a6a294246bce61145d22fe09a807e8f430d0c519476985d625bc4588da70bbe178c04947619ac229ba3adce3914a5102e31b81ce807b0d0c4fe40218d6600843528a930816289c5408a890c2a1a141a6878712462e2462e896b00791c8e66587a888171acc20546d58146032a01ec03d004242e2205c6a50042289c54a803d15022a2430a8a93195240e41a6893912462e2443d8c5d081629dc801853714222a6451d83ad03ba0c3c05b860d97f615b428d440b9ab242e21e4cd5b1fea1f8a1c4c43d173d03b637f8388807b00843528a810792102c5268395152600f451d88190c1900f6010803d079203b40068713045a146401e802112b2406a205c03d0042102c01e83c9077e3e0c389822d1e55102e36a911714ed0f2601e840b004229dc1e486d517ea1d7c3d746d58ed22a4a205c7dd18510f2601080ed952616742cb9004807b00843528a8115262a2454a8ca91272102c1ca8c15151e00f482380ed07921e6c3cc856d0dca32ac2b1822d1f3e235c29090e50e3a1b5c36a80dd062e23a450881cf069e17ce1008b3a807b2a541ca8c15151e1d6c2f98701007a1d843918a948eb72a541ca8c15151e29743ad88bf0dca0a6c3d08ea1211122fe54a8395182a2a3c655876195aa23a477888928eb72a541ca87238ada1e6a306c6b3144d102e6548939113222240108a950d4a2a04549898913ee1a145de860d149a0e746588c150dca33ec37886f301da13fc2b28119081629dc6c88bff100e1fa442b882110ce1c8c51d90dd10320b7c5718c951c6e4352391c56308fe1594655822d11ae1d6c36b852121ca319481288e8881708b420588be81db1a940108a95195224e45268cb119f62db452e858301da29da306c6a500422a045448615195224e45de8903152a2a4c4c489f70d0a0da468a8cfb151e3204556879914760ebc0a882ed1a821d7c3b08eb11b0229742b28563026611b42538b010d96019c391829906320c7c19e80dd0f0e0694491860d171229dc36885871ab9360654a8a8f15023d543038a769a831a94010822d0a3235026aec1af1d393506640868514ba1acc28690209a2b2b5465588e904da0be44688391030604b455b8892977b2a54549856d19022db45de8a4c99531a940108a8119522a4a640ca95150234545494bbd990229dc5de87010be61da25decc81007a35744498d4111d212045de4d5d82664014841826515760e4417c88e89a83224c7e188e904d62aea640c5991c8a2adc6408265007a1ccc39a8abb1f8623a40998d3185f20e4268accfb0f2e24e4654cb7f0d6640e2640c265007a37f455d88e898af142c47b4c43857e0e3261bc2df108530462ce8bf51aea1ea44bd8ccb02b2)))) (q (q (ReplayFast.packedGroup 6 0x1cf431c8ccb206640c209bcabb0f9e1dbc79684e7184d04c677e878680fb04d42198429086e17842af8ccf2192427439b909f0e7e1cf42b1856b199615b42cf813712aa04c4796807d1fbe082c19d50cd808a044284ed0c9026a10cc2f090c30b3e2aec3e78f2d2139432609a85e12192427c39f873d0ad608b4099906ca19317847d150c38bc204d42b18f37199904c60988c26826b14642cd859f026a3da42f090c30f9e1cf46538c26a18704d428c859b0b3e3da42f083ef213b3cdc6135051a13a15aa09ac5e1199e430409a90c902660fac861856b0f9642743ae8462826b08b409a90510ad543262f08f691e6e41b2861c3eb0f9d414627390509ed3178439f8aba92ab3da47688954848f011412350c18d3200824aaca37149229f454289551445079616a86b30412079412250bb87da085417a833a9ed33bf48328f69124542e61ac8045049532fe4e78cbf1395159e16b8566981f290460789fea16729fc71f8a249ec7015c7b150b194fe2e8454350ab87da3f6284ec4d1082e39fa77fc1ef1dfd2c265938b0912cd424e222841aa11b249c51150899956158c2b2847f02522adc8615081a1ae0dea835c9c50cd9416e36f82890edd413e15a876ea09b0d5419a50218e22198a02cc3e700b1093616c81f1049901661798fa31d4e1cfc39e813300b107b631681ed0cb90a6616c824d05321dba809c3ed1fd93f3653f8a39185e2892098c1311cfd3da643d8b5d19da413453f42fb8c4e10c44f8878105f600fa768ca8b14fa1b9c5484d439996121c73f80631c1d08461088680990b06641fb4bb385da12a41dc828b07212d461798d0a95770fb43e747db85ea2baa0aec1a702ba3da23ecc6291e9919e687c8a448bcf1f6c3c5410f82660fac2f3808109660bb42b28abb19e2413a00fd003021e1f6431886330c5e007c099818b15a9007e5a890030fb21dfc08785df1762007c00983e30cf1007e3198631003d0436313844b08ce14ac3c8810d00752d46775900295ab020403d82fb096503ae07580148feb1fd43db47d9821e400c34b89510fb203ac2f180148fb3400c08785e30d2e254433e87d9007e004c7688bb28fb31a5c4a8801b0fb1254626b84db0cf51f667e9905c896740841c9447d8bfe1e2a087d0031dd6043a227c2650e021b72087d0030fb2043c319862f20d604d456a822d0ad633c4042847d12a108b609a822d15a9043e801869717b6400c34b844f05f21f64259810f0cf92aee6a28564917f018c6a1444fa0061a5c55d873920b619ec2b5844f117d2aee3ec84b320061a5c33e81870266043c2b582fb00f6105c5a849518b7209c40b28aba84c309841c8422d845a3212087cc97021d19f682e809315f619f233fc6c521661ee2259d0030d2e1f64259906b17b619fc3fec2f9202519fe3ec84b320061a5c4a8803f1f9a420420b87fd0ad61cec096867d0b720adc25884ab0edd00fe01f80410cfd3f362b185650266417420b804092a312cc7e6872f156e25440968b4ca1031f6467890030d2e19fc33d873b196e09c40998c971a8a0e3a836c017002a419a835c6310c66419a7e6c4b31a821d1400b801500823f34868505d8cfe32dc33d505b89aa134433d43658fbe0d92828c4d108c5400e7ad80e49e8313a43074edf956e1b7a734c61d0d8d2ece17d8bb29c8b06a41448293071536e60b583f69a83340409984b30cae01ea680c0810106400a072c0e5199f1f4c6a0878a992b340452a4c4392fa26dc4f58abe91a725d44d789e3157d007e469801e976303dc1ae8f411b4d092e16b820f0495039607280e786ae2f32072c0e7175a03948498e45000641424f8c62d13e12b366218390921f18d42418ccf0e6a3b7a073c6af0f221f645d682f319720d5c7cc890f01ce119c5d884470886010482181cd07162b346a285230ac636e424384a108d5039e179862b0c5a039a487c2f3163e26d4073ce570a5a039c81447d98fb2325473485a312f5234e4698533121d416629680f10a55414e3738a349d0f03f46e54b1f85f23a1a3b4caa50c99117e282830881cb03dc1ae879101ca117c29540e58ed203dc1ae8b1f01c9413e138838e9cff15ac73f8564959b2b34818c1c90675119e23384151a6d40a62ef85e320b1362617983e31b11409e8368bfc81cf04d481380fb07c602d41c6816101cd2f7607b8bdca04f0bcc4b780f706ba369c2ef90431e253d060498336885f10bc32d4db19b621e6a076c2ed0c6e09b48138f410e660054099839101da3c22813c73504d63d0242ec85d00cd40963878cfe998b0bb47848f0b063607dc06c806680b301646e582f31989408675382708d570d6c355501b8d4606ea80bc3eb0f9532563d490810f551ad664a82fb026a3b7203bc6b500ed400e24187fc992b1d241358c950c6a120c3714d5385e60cd46a9833aa0031eec3db83d10e3a22f2087c081026615942b584a51a8a33c42dc839102c6043c8008487003a09c2800c48304da01ea0ddc62903753fee1008c8c9fdb0d647eb43658d620d925f0c7df0d5e13c45f04d3b89e234ea7c5cbff100e1f8c42280bf06120c3419f81e2900b1c9c402413d803204f258fc019163d1d361f6874c9e9317bc0854ca38316328a77dc35f1fd9308e17b8f48972f1d04611862f1df62e5c3e385eb13b20afc3719037094e024c7a586829ef7) (q (ReplayFast.packedGroup 6 0x227e34e844b1556136c8564321897e096442f889f00e6172419050258d4a40921c7cb5d10ea1e6c2a9839502320e3a88eca210dce28726a8c2bb0029350e0088ef31a860c3a66bc5a72239222e1be888b0aad1d1e3a38d5119ae0052725c0d91c953c067808552a2a31cf400a514f81b20d5418d509ba1361eba2eec90d0df1034e069852c8ba31c642e845db8bb617728a6c7d50f15452e32f83189b2b18a437d8d948bbb177400a488b90c6222a67ec2130d3633f47ce8fc71a65452634d8f969fab0d647ea5147901e45164328c5aa2871ccc39a8014a2833bcc1858011061e0b8c1d58eb69abb0cfc0ee86890c2a2e2443d8bed0c963bcc185849d08421dec6ae513f88862a7a89ec17d02f60cea20fc7e7083e1fa289dc2ed072144e636e84d50dc144de1768ad11b2144d636e86e3094e1212899c18b00293a7e1d68e9ea26339dc1c6509d9e120c5484e4ee387c63b8a897c083010a0fc2896c56f14d531e62df8c789e0b167c80140d581aa14b2257c62717d219742578f049a6309b4698512b8e560f743dc51299e961b7a6e0c61f1b8144962148462a2472a4454990f51491447e31884510a4a1754856c52b1d9a14927dacf5f015934de7a78fb492b305ec304423981be16a428e40ad889614ac2928189015a3ec434c905c846f256485640ad889614942958189003602b488c86991226417469b8681007608e411b8ff0a233189c349905d92a24172367c62f094e3d2c36751178b7e294266acfd30d06024c0c58cd48d9f1b3c33d51138e5e18bc6d95111825215a2886c57914b9442e37f84ef0ed543f6109869b1cb543e652c857914cd244e39d8912a1db366c29749138e720052396caa70fe61fa44898ec90e59396e3178e5aa1cf2a443fa8a9280f717a42f5844b00f600527efc3551b4d01767f58b530bae16a407e805c9e771cdc6d94d778fae175c3e64c4f808a3cea54dc4f31cf101062218040829b075c0028011060e05346bb417f90e224ca023c04512de03dc627817f008d00fe449803f04262a6c57d8187066e11447ef50e58bd617a400a42b38f6e0acc3dd50df8d5a2e925eac4ad17a943661f780148b5b1eb42d68d62a1af28644938a609f0b0bb41de8f851a0d300e2eb8c028c031a3430050d18dde0ecc3cc466b8ef20b8417187eb18c2204c395866aa193155c24b8796a1870d0c70047098e121eba79dc4f11e75365e3dc8d971db52da616f8b68a0ab1abc5f24015802a4152560c70d1581430603082651ea542be21e8526a13b147c256851c991325ec06f8d82808301141af80f501e232240204ffb94ba160c54a4f5d85d63d72766c52303124172611c3d11ff51a563bd8349061100fe54d845104261a543138ecd1126308c01f82f517e23d1c743509b895a0c7c83f85170b654226303860f02be0692390c4750e421b125b0cb610f0d0ae602b81650c6a198425684130572019a83ac9db002e27da836c5e30a49330674c8cc0a0cf16ec555505b80c216d2826c62f192d40ce2df8e929eeb2a542df8a689b973dd46e54d5f9abe2a52818c53314b540565218a4b182a291a67dccfb15293fce5308a690dce29923cec39d0f393fae2eb86069aab3a9c6aa838c9faf3c242198a989f77422c1c64f8f8ada1462130c2f904c13da685780668cbf07dc03345e783a20c3a23ec87d118e0d0407f8a5d17f203143bd82df061e29340e8801f14d614cc53b8bad144e00ec0ee8a810d52179c54a85790a2a1074235865f08fa3cb63168e569cff34745348a750ade296a6fec5d51f49361e3d587a9077e09026aec87b10ee3a2c18782e31a871f8c1d58bfe8f1f0eb43c74cff80ae3e3a67cc43d19f1333e1fa83f7059e426a665c06716ca33fa644c01d03ce3c1c5ef8015088e34da124c1e70416092263ac2cf07a631d2640cb890da2075c3838b5d0c2e330c60a849b06020ed443b88071b9a39325ecc62719112cbe06f8e28802714a407a801293b329243fb8a36930f189c3c04017802e2f6464045e58e02261c3b645d183ee19720a0cff307da276202cc16902822cba00bcbd90bca2f647b480170ba234b402c801299571bb43778806984f0f9c3e54c039a5a0b1c3e34bd98fae005a59cc41d0d0a198a4e0c73f1ab926967dd89c08bc304cc73f455b8e221dba116c6271b0d005e2f08525088e17847b48013002e338455d410f841a2f6200bc5e1002e156a02cc1870306414459c4013802641b200bcf690bc201641168017180641b4099810f003a39fa00bc3eb134a005c8334c038bc22bba4eccff30e8218bc1f789d895771cc43e74ab3824a0dea551c0cf1625255e319893092ab0a2c13846b585d61ad2449c2131fd51ad6079904c8abf28f42988a408ab741d429484431a8508464b981f300cd04de19e8fd71ad904d66cf8a1681f330dc490407b8d42084202cc1371eda0164398859f156e37f414785e1026a01ec07c8528826b016466790c10bc204d409b87311eda167c55b855b1bfa0a3c00990668ab7139c240905a826f016455981350bc21cc484489571956005460141358bc2333c86080590e62020409a859f1eda2adc14782d511261dbc292852908aa405209ac0590d6a02042f08aa280fb3db42ad825e80b301f42f08ccf2182430c2cf8f6d0b3604d421b84290a2e01641758c991ec6380c09b8737213e) (ReplayFast.packedGroup 6 0xce45739166a31303440894e71888610a473851878dde34344c18e7d17f940568718cd322c6440c5eb9177218a40547e18a7aa30b3d3c5f14d3f89e234fa694c57f1a51458e8719162a30715b45b051819c5602d28bfc7d719be176c3e3489b87621ee434f894d0296226a8bec5d5155545ee16983faa2f334ac77051778de21bb453d4331985a03ec19886310d0545d62ea85d9002945c6616845101f645c28b9c69b04261a028b8c681043643b2871c699089630ac58a80fd21c5133e3b684cf0e9d458e53c86e71505453e3ca8eeb1dfa2d828a2cce919f5438e489845101f503c6295852501ea03c482e501ba03629b2862d05314f61bcc62150538dde1b9c469501b8dce29c280ac6e70de627ac55f8a829fbb295c3738a529dd70cf47ee8eeb14493f7688e833d1dd70d345e68ed09dc3414c5184e9194161b9c5034db78bb61f320c0cdb7030200626dbc0b30302006a6c2c2d91a7d34ce05188e097772eec3948ee0981f34cc1994b598b920f6c3dd4769875a3bba2afc07d0abe292203ec07d1b4a27fa03ec07d1dd629043b4853314791da6607901500fa00ec3b48b59086e36143b18eae981f452403e4769975a43146078a3f002e3f7472e901513fe28a41a0807d1692317c52590f1061e02dc6eb851f083a10a43b48d918c5e36da607cfdd1cba405450a8a2913fe0d0403e90c516921fec62f8a4b203643c44c58933060e1dec5ac8871202a27fc7ee8a290682364403e866512ca274c4cf87df0fa6303c5208a4d059e0b446a385bf07b615447bf8e90a18b24fc62f901b9fba28a46c88bfb1495405617b807c9fc7064c1fd4fdd98e201f270ac9bd01ad364603e8eeb1482317c5258573147e01f463886971b2228f42b6851d0a320bdc74190290436396c7ee4769948e292c8788a4d1486385480a8e5d0dce1da2758c1bd03f1364627f8fe30bde317c8714cff8d3a227a55cc44b0b9a149203ec07d073e2ae451e89ff1d6233ac03e4ba58d522e9255cc07d157233ae3518b169573290455c807d073e2dc421b86a913fe00ec235819b09be33a480d8763149a43bc5d2862d1c3a395c2b68b078b762e4a55cc6ab00f923e67ae8b131e0e23ae31580d684bf335467f8e3280fb33a462f8a4500fa28fc7ad825f175a285212fca4b148229342df8a430d120274073821f149629042b98a4313a6267c5148e5d21e243cc673833f175224e449986f10ef60b8c170887d1c4e21c455c830e80fb2eb48a28a4318be292c5228a4d0c2a2854344807d148e43bc373825f0a3210743238b0f11d62cf421e85250b76343212fc6e70c2a15b43cb8c77127216ec47c407da28a01f431a8483218a3c147b68b0704be450c8148ca680fb45146c88a291d1229145218a150d12317c5258c5301f614a42f190292286339c67586e500fa1abc28c851d08aa03543b782d500cd45166d289ff147a3d6c758450b83ae142c74544c7898e0a9c40751159bfe0c7a85ec8b112de083c6cd4fe39eb629027f0c5d91b453f7e29a89fe9f4f052c8a24abf9d923fd455f477786b2011a185c2e3017e0c2a285c7770ef6142a771c40d0c92191c0eb841e9d3f21f45fc4ab9804a2ae2667c34b199d35a67e88fe098a73f4485e4bdd86823a7a390c61d0e410bd617a8bdc95ab04bc56a42ef85de458a557c2eb229d263e2d39114919b0bcc771474185d63f7a296c74118a504e65578fd081af035c296412b825614b2097c12f0a5903ee07d852c819b033429640d181a214b2067c0cf0a5902c6058852c815f02bc296409b813614b200dc01b0271006600c8138889b0bac22685eb0bd2024c466444d889a35a417588cd866a263c4668c989ad30fbc049444d810a020c03f89f905d614a407d8c410a5a07d4226821d1f4e08b2551ca0114063bbc507407f85d63f7c07b88b107de0fb46b48fe31a9a01fc10e8aa30a5945be4ff8535147945b60c7860889cb139422384628b53036c2d4916b886e146a550c045154145a68458bc6a2cf439480bd0170029459653a819b141d458e0f781ce932326444da852ca013402452a4ffb9ff629da6dbcdb71d1214b24f2c98f157a14b22f3c7af0cc60e542f34743802a1d0c4f24f8582c616ac2ce80d705163e12283c7770f2e141c323507b8efe0cdc0e48f129faf037483d4c798ae631e27e9c38f12893ec61768fd71d653ae675c830e9573154c2a8814308062ae26b1c9450f7533563d685b11ac503c60788fb097532ea41834bb19c020eb44804afb8ada377217bc35d12de2a7c2298afb03160bdc3bf8bb095f7263c7e942f7953e114c4b7818b17622bec17a82f719a93f4e7e9852317e119f60c5867ca2c3107471f410d821a227a7fecf6d0a3214747fe843318c9457e06e8ebe99ef29bc67b8a76a2bb34344a08bfca2b7244c3404b95947633ec55649ad89ce11a244fc89f1729114622889ac9d37058414b8317078d1c667c085ab0e323a6a8acc73122af175c3e34f41875a28aa729c6b1162d06967299157034a3d028abc15f1e812b9e2f48ae6a25b44b452e51558b7e3432106c20d16413dfe23a8f7ea22f000c50a4bf5a22e293a391cbf50b4e1c8c6c14b73810602043a74ad996e62b644e090d89c2b385430b810b148d454e1eb8a3e816b02d42964ad995b2176c5774e159c2a28c2856ca4d05be28ea5eacbd50f51))) (q (ReplayFast.packedGroup 6 0x32ee34e8cbb088a18bc7ad80e7211e421a232c4ab08c93bae1768637213a035c18f4ee18dba1b8426a84849d230e2c1f283e300293a0662f8a949c87035c18d407b80f62aaa705c6310c66035a385c3570d121c2a36cc2f3136a1b626cbcc2301da0f445db90708db332e474490711c5623342b48c8b002a40f436c4d8585e603dc6d38f1320f609b48218fa51f82134c3714d738e5e1b72696c4210c9534961d98d731d290b3e19f82cf07b21c9c6cb4ced96b2203c7678e42995339dc6aa4c3b91d638a2340c0cb000a3caa196cb15089611a4196875d0d01308e89380ed08fe1bfc2cd8569070638aa60ecc1d180716ac1e18c02983b30745b280df078a148432c84312229307660e851891d718b44754c1d88723782601c5b10b562d940fb8c03063e1dfc6ff84310cc1300e2d581f70b622d9428b8c0297c31c641768be10b5616743d181f721360c7c601c661195223aa5f0c70d17692e1e58a80f5223214925a8c5db202d253e47a80e12195238e17a90bc913715fc40347d58e7e176a3acc7d5113645342eb873f0e7a1d6400a860f02fa34b244dc7d522ad1e4e7868db68f0b18c407d470b85d60dac47b89451836308c4c146478c8e251447b915c8c8f2e245ae86470f2e10747c74611927223bc43e864d18760c3a208c79500423b442088da51d2110463ca80211da245143d9879500423b4435790e30dca10447ee853320361f7c2788be10f261dac7cc874f09b24152208c79500423b443578bb91dc20d041d691630f6603fc8718cd322ee1b942088bad0fbe447480d8003033601f43c28ff30ae616fc5fd87f50c2224cc38f872b0e52352c59e89b713d6138414c870a8f0b0bcc3578bb91ffa1e1481483e304ba0e4c5a88e808f0b01841d686af177214942948f371cae3a0c21e80fd01c215b400a851f17f60b5422a8939127e1dbc62687fb0e3a0ff433482250cdd18468b1879500423b44357917711ca238c5ae8b3d05660a6404490c5177245e2208c79500422e1c768402188221e540108cfb0a6e406c301c7d70bae2d4c705852488233a443ca802119f6180c7ee853120361f5c2eb8c0315ce104400a46038f2a438c3018785125a1fec4918b5d1dd6008467d86e51136406c27887d7129e3b841d68bfb0ada181c30885db031e1cfc5ebc8a307f9253e4a78b4b8ada3c524a7c79521c6180c3c2892316ba3bf47758b6119da0e541768eb291470b2c3b8489b8f2a438c301878512462d740108cfb002e3fcc2f7857317f6453c6768ee1072a0bb40098f1515322b34256815b0b69180e3ca802119f61acc301901b0a6e3a4485c8013a1ca3cdc00946038d661e540108cfb0dca13c43eb8cdd1b0a1dac2ed873d230a00547ee84118f2a008467d87d709e214d430781a11d2109261af915e80431e0c8b190e319a61e543018923125224845ae8adf167a092434280210d662eec7f9911d16b2253c80a42499136406c2788603125a1fec4908b3d12522b7c491916321c6334c3728795049244747758efd08222eec80a83db02d61ee41fd871d12fd104687182491dfa1e54775889b203613c4301892d0ff624a456f892316ba458c66986e507621e6c2b6857f02963fcc1fe82cb0ede1c7459f86690b7610f42b1909f08c5092644d901b04920d3c2088e909137458c3018921167a37b44918b5d22ee022414c88a321890a661ed8d248493458c3018921167a37b44948adf124620448718cd317ae45dc124868714f6278c80f86ef1306343464983db05322ffc8628e7d10ae12fc8878b84853345dc5eb916304921a1c53d86ef135e278c3018921167a37b44918b5d1a1a425c80d84f10b761e541d88c490f363f742b6857f0c123fcc5a582992235092610f91630c06248459e8ded125a1fec4948adf21c6334c8bb91031776226c1ed8249218a3a4402780490762065c8a3489ba2c6180c4908b3d1bda24b43fd8bd722ee245462589ed0fd24314433816b22f509261ac821f11363b843018921167a24a456f90e319a6458c5dd8ded22ee0f6c12490c520362f7e1d8858916c1226e3018921167a24a456f90e319a6458c5dd91031bda24b43fd892316ba2dfc5eb9177075a2fec7a890c307b64314407804f1f4d180e87187950f0a1acc30147859dd604c2301c7851fba14d474883590f0a3f74298901b09e214d474880450dca438c3d9889b17be0454301896e97bf1e147ee853501ee3a42020c443088e01140208113022a033c0d081e717be0052208c33d06863b84124c045049213c469d846b0822033c07781128f0b307487191630d0e3bf43c28ebf8eee268244dc76b0eea11a45b984d91aa11e163c291630d0e1a2c8718efd0d0a1b9444d84f1194e3ce400a82d71f6e0b1c3b7489b89e20a647488ce514f61bbc871901f13c626bc8b18bd722ee1b947709045194e3ce400a82d7041e1dbc16382c1113642a4179833b01f60e2c1c98e7702b2375c00c4ce58886449244dd0c312d6226c43e8103100e0c24187884505c2078a653c5d9194d0a66278804508d610a421983590532036c068806704160b6467242999a76011427887b321c6349c0d18067053242e426c874e983b1e543c3833d1dd60d3c1a186b31d223b8460e804501ba3dac1268ebf1e9e3c52158c66d056219a26dcc3db1b713ace1aa8eb29e633cc43cd43398fa6) (q (ReplayFast.packedGroup 6 0x301c04b8a5916ba01e437281b9012e1bbc6918a8a8c3f21ec16f83a3061a2d743cd814f0ada01e405b8cc7012e045c439850901461d6413c8e6506f605c42a281251062208430f4759814614240a7856d093e02dc01287f11046187e06583491c490f7607d80b4837321ec16f83a3061a2d743cd814f004a331c0dc850901460f7408280ca87bb2d741d1879b00f2127c084811710e60b7c40e8823105a1fc474682791cca2a041bd83df0a8a04920dcc87b05be0e8c1868b5d0f36053c03c849f004a331c04b811710ee06e41a480bb137629f430c88ba83730b7c43b8b5d00f2104435b887b07460c343cd814f093e00946638109012e045c43982fd07ba29f44d78a811be609e47328d6d21fa0dec53c809f0c42187c3f687ef1066208c42f81b90d033bbc06543dd96ba0e8c3cd814f00f2127c012811710e60b7c7468e8b0fe2202c419882310be1a0486a857907b919e62f78e4c87bb2d745e183a30f3601e443982df0a1202fc43b812502e219e20dcc3dd07be06e45594679a1422f0433c81b88c172d741d1879b0afe01e424f811710e60b7c3ac860a8f2709dc850460b86ca21da0bdc11716ba0e8c03c879b0afe05ec655440796ba0e8c305879a82f7127c08b887307460b7c0bd875910ed042635880970212101c5ae83a30f36005c04b810921f2182e2b68afa880f1f5c1a08f79141906c63eb9158821304245ae83a30f3601e424f86b10fae045c439887b05be0d0c603887716520c246908d251baa06c430988071be61adc48c86230d7e10441ba837b07a2027c3f589b30e6e1a3c3c9417b8c4a1bbc203410996ba0e8c3cd8079093e1ac42f78017012e045c439887b05be042487c8343180e2ca41848d2105061424726880713461d62084cb5d07461e6c2b686b10fae175c5a9860b02f6042428e48dd9376260455448478c522b0a3e6c73d0bd21f32203c8731b861afc20347598a8a37340d78f9e8d63005c5ae83a30f36025c6b58343002e2d741d1879b10f60b7c18480b70f2a396473f44079af20dea04bcce9012d0d961418fbd080d025e358836516ba0e8c3ca80971ca6320a358c3651e5519f64a8867c8cf301bc092436590e62d7416f8aad07ae2fec37290a11782093c3ac863b08220d94423867914aa400c30a8b79149d19e616f8b5d17f62ab4372887307ae428412787590c7610441b2887b124e2f040a2849f1cca1ecc08b82fd06d219e429e86b112ba39342f791168d632d7416f8bfb0ada21ec1d186b10f22147419e8d168cf32d745fd8aad0dca21cc1eb90a1049e1d6431d8411108e2f045d686788e671b74370873312b6146233cc63b10f60b7c17e836921ae33ac33c436590f62d741d182df09fe3b9c5fc8eef06ca400c423c62f1ae50d9643d8b5d07461e5486b8a5f06ca2a8a3accb5d17f621cc1eb8bc1028a2ab424f86e505be399408b887b07461e543ac8b2916220c2440581d112161bd435b84111b32211c27f850920063bc4804484796ba2ab416f887307ae39945fd849f022e2f040a2887b0eb22ca4405890b0dea2c4485086bf108e06bc0f1821f00aa237450ecb5d17f621cc1eb8bc1028a2ab424f82df021621dc2f785450b1d1d6619e833f0eb232f450e4759867a2eaa08bcb5d022e27bc70689f720ea1d6456789de9c1b045c4f7887b16ba2ab43728fa707ae01b40358069009a0234024804b0746249c19f89e3162207446ca8d99188625ac62c4ceb8c2a2de62a2887695f721ec5bc4117822e275c43d8b5d07460b7c1a18bfb15f60c2208bcb5d18fe21ec2c1857913be276c70689ef022e03144e38fc119d6278a7e0c87b06ca249c4e5411789fe400c036806b00d20134024804b07460b7c184830d067a045c46981dd1f4f2eb44e54e0d8af214d44e389db0b06385c4ef44078c7a3832202c405080d3e3e2bf8b6080bf0bac458805f1b4d3df665087969ed710a447a851e9e57005c793cbad012d3c8e0f882eb063a3ae64da80d69d0307cc7164dbf873a2d826afc097144e0d1c5494d55869e284266cc42901f5119654c85190a3e265401d80d700ce110c23240999806026230dc61b19ab0b94421496392c63df466a4add8efe0b7456e496392c61ea2641cd5f0f362a525e8c16502c2444424180b4974b03dc19d821b194e00525cac0d10a3d2cbe00e86371dc1220637691868cbf0a5c0b0806689d73f9439583d91e4d11f63788f2303b50d865e88f4285ef13ac21a846a812f0bdc354847d1476025c21b8cbd165e0d84565846b19b213b432f409785ee11f451d86a9012e3d6c842447d98be2a5417b8f5b144e0cfc1d688811ff62fec49c847d1905220653b8cbd086e2dc462f8a95075a1aa41cf8f991422147c23580b709be1d8c5d28cd90c5a074470e8e57061e15b42dd888111ce352a17bcf5b144e2a040738a3b05ee2a243448b9518be1abc424803b1b7e35548434dbf952a2a0467d8ce69aab1abc4248a3b18be2a541d6833f0d12077465d841d1c4e24e43cd856d0db2357a65dc2f30a3e11ac73b84e71aaa23341f28014972b0bdc7ad8a81144e039c51d8e8114ee400c8968a5d15121a244fb89891386077419f83ad17f6339c5d489390de60b8c170887d1d72389a17bcf5b14ee2e5452e82f71b7d2e560738a3b18be2a541d68a27067e2a040ee8cbb151e33ec5ca86170c21) (ReplayFast.packedGroup 6 0x23c2048c06900d6012c0368049009a07f462c81d313de1a2c10f808d01220bf432c8929125624b45b588e70ff6381c65f81d10e1a19e43ee89df1ea20e543d7856d0bf214dc2dd8dce8cf318040e989ef043e19e44ef8f4913a61c64890467983a627bc33c89c70c021ecc0fe80f70e1a13c43528dfd1b56384474246798a6a088c4eb465983a627bc034806b009601b4024804d03fa316430fc68b0f0d18060e989ef069a01a4035804b00da012402681fd18b21a2c3c3861f03a627bc1a689f70c0227cc034806b009601b4024804d03fa3164345821f125224b45b587fb197e1c3456383951ea1187e0e989ef13ee18044f987d11ef63e44890460183a627bc034806b009601b4024804d03fa31643458601069a1e1a300c1d313de0d3430089cf125a1fec4948b6b13ee01a4035804b00da012402681fd18b2074c4f7868b011e022c046823104020bac1fd83d106660d544e38f650a6e277a300c92d0ff6074c4f783470ba1074e0e986808ba30eb47a841d383a60cf45e64509837a22c20e9c509139e07f410f81d31ea224541ca839d07a2274c1768c1f191a06f410e8085057a3a420e9c509139e22644c688511052273c047808b011a381c11881d104020bac1ab8b19063a03a405b810703a51426034806b009601b4024804d03fa316410f82fd067e0eb47a8889910a214244698689197d14261d6833f1ea2225c5ae879503fa12be5fd856d1eb638748018e7e83fb01b40358069009a01240259113188612bc16e86790d26273c0fe89ef18be27cc1d6861f1ea2142444c81d1120107f634989cf0cf207f430086911b3227cc37283ad0ba1180634989cf0cf212bc16e81d10c0227cc1d68b8d1ea11806349821f095e07040fc829703fa1a3c3bf8dad0cb22f5456387dd000632e44e941fd8d26273c257804b00da0134035804900d2444c621821f11a618044f98691038207f2349c2eb095d19e6257867913de0cf44974679868e0bac4e744af8cf21a4c4f784af03a2012c026806900d601b402488d30d1a0d341b24693a226012c026806900d601b402486791886317c4f9905318be27cc638861f139d19e622586271a9e244c07e852a895f012c036804d00d601240349113188612bc4e7867913de1a4c4f986010eb2278a300c34703ba1a343008b9b1c0d1d6633c89ef0d1e2fa421b89d70a62277c29a89c70deb3f8431e4693895e273c33c89ef0d230d1c025806d009a01ac0248069188a234c0ee868d06c919e633c868198be27ca33cd113095e273c025806d009a01ac02480691886142430fc3ad067e174677b8f508a1301b40358069009a012437290530c4e1a4432e44af895e31c44f744af869a012c036804d00d60124034808f0116023425780b70a1227cc2e888d30d1a39ac494892b16d620ac118861f138e2f3c083461f840222c22e8c6271f6a1a4c06c85d11995142625780b72226187c06e89d70a62277c55c8fe113b615e4284863d92262a5a284c04b00da0134035804900d21424469461f811601b40358069009a0234024804b138e3ed44698b15118603a4495882b020d182e7bd89de895f182c342868d13c63ed41aa84ae8c170c7c2c7c39516fa3d42284c4110d1a3df2262c4330a350d961b28786880f0d1c73543659666381a0f1c28d0481074e45889c6837310a428f417b952a4064858417194223c9c549853514b9042e01f83471c45042606b851c815331b41018b9f098a109a04bc0671e9e2e0203cc86d05a500fe04b82fd0212042c54980a9000617bc43d83a305be357c184803f144e074c6e88d811386009c08b8b5d00f21e6c24f814f0fe237cc46d817b02e2163c3118f8a8153042404b810b15260bf410f81b90152437420340a98372087c084810b007e009c08b887316ba0e8c16f8a77166e01e43cd8283093e1fc41b2883310ee182c0548005035e42020dcc1090216025c549887b16ba0e8c17e879b21ba3482085c61f03c62d741d1879b10f60bf47a48d6d021606e4284461f83c62d741d1879b10f6087c30f83431a41187e5ae807907461e6c24f803f004e045c16f836510ee0f5c305cb5d07461e6c01f887321422f040d785450151078e5ae809700f20e8c3cd849f007e0a0c013811710e60b7c4dd83d721422f040d7814510161fc45ff890b11b6078c43b85451ab602a410f8a1c83c70a0c31e86bf0de905c601f802716ba01e41d1879b093e0a0c08b8bff02120b7c17e817b10ee000c6ad8678815300fc5ae807905060e8c3cd849f022e009c405885f100e21143f8883310e60b7c0f18c1521aa02a4092806f02e21e4a284cd21080f0b7c08b803f004e2d741d1879b00f2127c1b28877050617bc43d83090a1239343058407134506e601f8b5d00f20a0c1d1879b093e009c08b887310f60b7c6c083d7068e2f041848d211be61fbc28481b88c1700fc5ae807905060e8c3cd849f004e045c305889a83731514726403f90f60b7c1d1830d004a331c08b887316ba01e43cd849f029e06e431d861f0eb21fc46f98833104600fc1a488770d7e0dd41bd8171013e1a04092403f8212025c549811716ba0e8c3cd8079093e21ec16f830d004a06e431d814f0eb237cc30f8cc7067a0f5c19f8ef1144600fc54247ef96ba01e443982df10ee0f5c35f90a08eb321ec16f83a3061a2d743cd850f10f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbd209bc1f7044604dc4d58531134608c654f843708861f6c5ca413783ee03dc2268dfd026e00540d085d916a904de0fb8223026e0d246b7823086931a1434590b9132d08c62268037195a2cfc4db871d09e21a947554223935e07dc111833d12de2a7c22184471fa2369c0c58230826f0cf407b844d1bfa04dc0d085d9022a183c22e8526826f03dc00a82310e8204da118c093116208c2111c039006e30d20fbc0370072264c1a489970d160d442e8899b0a6e14d44d589a303ee30d44d741f78472088c21b8e1d1a6e26fc28f856d03ee23ac68f8f7c8ba3264c1a8868b132614d44d1853713560bf401b8039186a1e1c4d789231252088c21b8e1d16ba2b7c4df851f132a15b463f9103129e23d44cf86131aad0d264c98037007217444cd8349186a26bc29b85351356268c3568095086e34dc0f990208ba300dc01c85351346023c4d7834f186912be3878d38889b17444df87d10d0226ac22689bb095e266c2e889bf0c1626bc3868679133e2ed460186008cf311344e189bb0cf2265c345860b135e12bc4cd82eb00720f5c8138bc7136d1a062e887dd137d19e62e889bf0cf21f744d54679895e266c30589af0cde264c2268e208cdf2c4c1a982f5019e19663158c988c1717444df84af133611344dd8037007230d419e834f069a264c4cb88e31df626ac300c53113451746257899b089a26ec01b80390c02268c3058c35067a0d3c1a68993132e238c2e8460b8f2a12bc4cd844d137626bc305833d069e0d344c9899700fe238c3f0460b8c02268c30584af133626bc1758601089a26ec3ca87e10cb21e1c4948adf2206184c3c04659895e266c175844d13761a14345899703ea0d4c4718f0720c231041078d9b0a51182e22689bb0fae1742300c44d0f2a12bc4cd860b089a26ec01c8037186a26bc300892915be12bc4cd808f132e1a2c70f91028c1726ec19e834f069a264c4cb88e30e8225bc3e287e08c0312bc4cd844d13761e1c342858f98763d32257c44d137612bc4e18017134e1f5c3e889ab137e15cc1a18bfb12722dfc2c745d18a6226aa2c7c039006e11344dd8c35135e14dc3c3853113260246342868b134602444cb44af889a26ec01b8039068630d44d784af13561f744df858f136e2e1438f88f715be2d7401f892912922fec4cf87870f7215b4179868b07a2265c7b389930a6a38744d1458f807200dc22689bb068630d44d78629137e163c491803f1972267a2c7c039006e11344dd8c35135e1bec31487870d0a1a2c0dd865d132e07a4278842b1f4203ec6538dfd002912be3d9844d0bde00e401b89bb068630d44d784af1346163c35385d10fb226da2e8c44d137600dc01c8b8515be252429b8d0d1ade264a2c7c44d13760bf44cb80030d16267c3c38cb91252184c56f9102895f113429889ba889b12bc22689af006e00cc01c858f173e23f442a9007175a265a2c7c6850d123e5c4cb44af8fa6270c22689af006e00e44cd87df135612bc38f89b70b1e2e7c3448b43132d163e4e1866515be25242c7899f1bea269c6f78bb88b1f0bb43328b1f0f0218d42c789a70b7e1eec1e880fb16dd163e8018d971c56035c2cd8bb31ed912be62f89bf0c2a199401b80390cde23dc56f894919261ee43db807d07a216ec2df89a720063efc61189b6889b163c22686ab18be1ecc01b80390d462c5c001807d095e2e144db86fb0376365448e86290dc2104c8b444af933626fc33288f716ba12ba2c7c7d3138511365dc878919790d963518bb886b7113483043459c5a07cc2d542318686266a0fed007132d074e316862b1729073e0418e90822f317c533404da1ca2242024c049139601344f7835b009a27bc0248bab139502ce2258b86812b10dc4ca40919ce23d3421b862d172902363eb917f19be1cf45a8408b9e9e3872026c0950122273c02680491396022c04680b3138e14d44eb8f39194e0054107811713a60bcc1f1833b01d2073c44c889710522d7408380b71b0627cc72c8bfa839f273c7a885d1072a27cc8988d82822f025404889cf009a0e5c7a882df1132225c43e8117061227cc05b8d82816702540268049139603dc653896f0b76175c2ea89f7002a3fb41e883451229025602489cb13be14dc3bb89c6811f0d4c047409185d601244e58353009a022c0468091138e14dc29a89df13ae329c79c80151b123edc10783d1168a03a448a88991052041c05b851d1b060c747ac831a812301244e5835311c6011a026c04913960cf4026834f008e271a047c6a711f101b604a8fd080d71ab47ae406981ba27340f88fa8809b0cf402489cb069e0d0c4e388e3139d012e5f98fd08093074c4f7834d0c0201a4035804b00da012402681fd18b2074c4f7868b011e022c046809113e61e1c494892d16d61fec1188201039e1c7438f89eb1ea20fec2e88395073a0f444e789d305d623b445e833b016618d464b41cf80d201ac025806d009201340fe8c59011e022c0e989ef0d1618043c3892916d608c459f85bb04022b7c1b281d10a4a14a421e8443088e03f43348bfd1fa203ec00a861313d609a40e740918122273c305806900d6012c0368049009a07f462c81d313de1a2c3fc81d313de02444e7806900d6012c0368049009a07f462c868b0b1e01a4035804b00da012402681fd18b2074c4f7868b05d6381c0e8831906aa) (ReplayFast.packedGroup 6 0x31c4531861100fa2eb450c896d20460274275834b19b6170c2e285870b122372308c783022e29a41b28a610ca6293c5d68a190d5628b40ee833f075a1f4c5328ff30c2e184460a47d38bde1c2e17989b52226314c74484471cae03ec2f6808107ca2ca2355cf270f06045c534836518e2298c3558a65175a44da355cbad14320d943858a608ca7369449b436596e20d943e98f2686cb1a8c4248b710fbe2ccc7af8b3316421ecc3518a0314be066c3558a19069629a45318365145a0eb4001807d05e62d0c532896b07a22d1431686531c5a2d4648e8e128ca718ac3168acb0ca60354095852100ae0e325a2c6a31e992d0e3148cb89667280c527853314bd2ca60c28d5296431e0c08b43c582c60f1418d4b198d02212c1034b11898e113257dcdb315562c5434c87391d992b3e6448cd68e271c4c3d84ac384aa09444784abf9fa203ec7894ab987c6363a55ac8af08992ace7e8833a868b1ab41a24aa98d5a38741a2c09516ca0d12553c0df154725ec3d742438832339412189b0943b17a479b49f7a04a019a40bc679102d27ce032905a93df0f4481349eb83ea3b0a4f1c2eb1d65277e229915a93b710c484549d78c62424a4dbc5af0e2610cc80644b794e616ec2df8c3314cd12ae21c89b68923352c24884b708ba201203cc07300f108fe21b84b1095608fc716429180c2156c148897293a703bc08849cf87da43624e5c0df11d630a403349c7944e37d450a49c38d4a38b24dfcab5147526ee315862d019d269e17989a7002912be0fa8353095e3c2a4dbc70f0cc526ce266876e935f0a044d5c1510f11178681490510a490a1e1438133010240a4828906c850f178468084830c6a0a1c7b68265212a0a6c76249a787ca12ca4d1cefd1ef9266e20887968bc304cc2f0908321160f9475345e18bc2422c0c581891a16266c14345e18106178c2f0499f9522305453e499b82660e34753847f0cae2f44033499793e245a456a499381ee404c7b0440b84da102a4c6cfd103d607c41aa80ef1e25254637786ed0899253e2ac85550fd615d4269492f8d261a0248ac3ab1909244668d8a5492171a44226490191ee2b7c5ae894918922d6446ec6790899012602488dc91fb01246f9488180922202019c03300923b5a47cc033009233b2478c04900663dfa45dc04900663b8a263c0490066131a44fc04900662afa44dc04900662ec2190c03300920c8220fc0490066107a0a6c0490299224602480331a85215601980491ab92146024803322811cb601980490e5919ae02480330cd521360248033218520ae01980491d6d1e3e01980490f1d204e0198049199d203e024803319010166019804900b1202e02490d2801700cc005480980923722403c03300923a721e4c0330791116e019804908b5201601980491099172e02480330b950556019804902a91fe60248033212d1fce024803312211fc601980491af11fbe02480331c01186601986188fdb00cc0248ece8fd700cc6e647e9806637e2015c033009200aa017c033009200ba3f3c0491cf91f8e0198d5a8b0301242c0440d806610323c9c049006635fa3c4c0491c991d6601987ec8e9b00cc3f346f5806601246d0469380661faa348c0330fc51a0e0198049154d1a060198049102519e60248033101d182e01980490fe518060198049101101ce019804900e5174602487f08a4f0124405405580920152269c049100d117602487e8889b01245ff4351809231821a4c0490066201217ac03300922fda10bc0331e3106e65bb84a5165d069639f8d7681231dc47c481a8809b1acc23140398dc6134c89a40379bfe03740dc40338066270c04889bb006e26ac01c8537132500e601c89b312de1d3402640378066270c01c81a5136500ce04889bb05ea265c1a68037135600cc6538039136602444dd844b15562c5479c8f5f0b7600544d7821b0d1a2cfc38e8683042e1e1201bc091137600e44d98537006d0bd601c89b303fb1a841098b1508960bd45904033812226ec4d1803303f90bd66158784845f17644894033807226cc01980f1132d00ce4d18091137600e44d980330d1a26bc11785310dea26aa117c0911376268c0fec535132504de4898fac806702444dd8039136600cc1a880379b8e264a019c09113761e1c4d18039136600dc019892312522d745b5822f03a204dc4cd8dc503fa264c62289bf1dca1da44d58e17134d07f60488535137504de09b89c303fa267c4908b3d007226cc1eb90670f7507f64908b3d026e270c01c89b303fa1d0405641fd807226cc1e883e307ca0054229891306622edc2974137807226cc09b89ab034b175c5554137812218044dd40f18d42112c0784091807226cc2258cff1f8e14aa023c627113d00e601c844d008e1a143c5404780721134023861516e226ba023c0370066440c47e8855008e26bc04881fd0072113463e40918072266c2268b8e808f00e42268b70807306944c989bb026e270c2268039067a0d344cb8f79008d00e60d28993137604dc4e1844d05ea26ac01c892915be1ddc4cb868b220618743a389b6807300e401b8c35135e14c4048878685eb06944c989bb026e270c2268f78834b26ec29b89ab137604dc4e18f651376113409b89c3069e03fc00b89a707a20fbc1f383ed133e439400a8ae9137e3e340d289aa844717544b741f786b2)) (q (ReplayFast.packedGroup 6 0x29ac1b4915302d22dec6498397068605ac2fa8059112e0fd4153803280b30e5c16f887b10e60c241ba8b2b02060ab402c4169872e0b7c1a18947128a253443e8b7f10e61fec60383090f0e0dd459583f71dd20fd41158147054205a44354ae98d16298a2fac5f515d12e7e3eb8f7895df0da408b8a670c06297c57485bb0a6e39b2574c11714ce28fc1cb834315d214dc3c3853114061a145278aef10f22cf46a48a6b00261cfc76a8a630d0e2d4c5304aef85be045c5338309016e38a453090d70d0e03c45314ae9947e248c490803f167a29a46a48a6b13831f444e090e515de2ba44e74b9b822e299c3468687143243f453149738f2a045c53384ff0f0e1a1402280f114c61a1c53084f11a760bdc22389730bb203d40d086090222058c2db4b8f81ee22c43a08dfd1fc2024a471c11714ce0cf41a688e314312a5e39b8a968cbf39dc32f839092b306244ac4add8a32147421980d500cd0f8603983e0932337fc4c849db93b62b725aac615173e0ac458c4ac58afa2b12260cbfb17460eb45d48d8d061e1dec17085530aa21fd40a184c116a92e1e1758ad0813310e404c426184c227047b08aee84c316ac1498261139e0f2e1e58ae895cf2b9c66f916695c329642798918958b235449c90c88ea31d442bc858d12da25423a8c96915c2293a36cc3b121d50e0e22586991856447c07d852a864b25343fd8324865f29bc29b87771411026e197809b15090cbe10f82fd1dfa0cbc43d892320c90cbe10f8efd158a1b9453c81dd067e15b4735838312462a1c5c486d914aa14c453787dd0f620e5474a832e8db31ebc1ca8e95061e38f43254383867e39ac491887b171207742b68979075a1bcc1838e95061e0b84171864b016e053c415841d0a36295204dc33f14f215b44bc8f5b18be29bc54385730b0e162408b801715122e1c43c887b10fa221444b8939155a3a3437284110ba20e0c36c8e8910662914870809b16561d440924b8794f2317c5438f5b219e29541d681dd067e15b46ee830e958b15b453c81dd067e087c17e8ac51d3224e45c7887b12461e648328b86971f077419f8e95185e339c5c3ca8518be2a1a562ca79072a0eb45438c5f150a30bc5628cd28bcf148405b85e696fb1a9421b84f1011611ac0f9803a96f314dc53744e389c625ce85c801481b303644dd897296ef03b4838457788de15dc2a84b71943e34345104b6f9e4e3d6c3ca82fd175a000c03e87bb07a20bcc56b4b5597f624cc43887bb07b60acc1d6839f0d0220bc3f585530fbe2d5256bcca90a3a2b5c28f4b559b622c5e171812295af12b42da815b15ad205e1798287163e450c36c89b51e0a205c7b6419383260f6c4b54b07875a24e44a38bfb0f32255c570c57f12a1255e5ac8e670cf1237e3198631019e255a450c0150baa422208ac6dd1e3a1dc2079c1a101e60452023cf5b008d210601480250a29085e3f88216808f33a40738047108214cc6d289fc9083011c2c18f271082045c2df8e9300fa0bcc249484189fe400c00f8c7100fa2eb400144938b7e13cc2c1879517f60eb449c89330fea231c59e88710f760acc5ac85510aa63af41e884c1023222fc33c86831d4e2284417888700ce1f7c09f85150246100c24982e3084a311c23d47df813e050c091478b824a20bc3414467897217e2023c4ff0d5e1e447cc878b008e400c67f844b08cd1e2e3578bad14361e441ab8a2f06ba2b845028f990f1613fc08b8d1d09e61da449c88c710fa14545ee841d03a207747578ba714d91aa662f80768ac311dc2378251121501de7ad86af00ee21245d7440b9c7e144442a439f96b20acc341432d8416102a072c39f033901de03b8f5b14e901de6748a95065a2a1c03b80e514fe17bc5d68a2500761abc35486891772158480e87df151a4064686894711de31348598cf91741205e55b82651c561b7c466848100291f7e17986af17722eb401d870b197626d436c8e890a2e03ec8c046a981ca29fc6748bad0d5e2ee480e832d150e289434480770b763dd429285291cae3a0c21e8f051d1238bc0bd851f11ee107446f432d975a289434b8077043e00ec3c5832d0f2112e625c88168c331864325439f8c02210203bc0771af60e7c3ef82f30d511f7e67487df0ac11aa61ae896f153e03dc6d384d7066e14260c58092873f0d7407282eb01ba3f5c284893081cb1aa458b8a75073e283c5839030808f1aa402380e4960f33a43548b17073e45943c88f9914ea2a547af84371c3a1f643ed846b0ada406472b84df160d2d4e21b81d383a63d325a3cacb126d2d165898f12966706f410e44138c56104c32d470f8e1e3c7a597c8590d052ca60ac8180964302fc063890a935b2aac22585e320b909862d8897a827b16bc2d5859d1f0604f41304937886e074c64d47d38b5e16ac2ce8263165d0d1e1a381dd168e39aa3c1c6b309da11aa355c0db02be349a124c04506be3c5472582488ca7149c4364449889226b2306c3ad061e3a5405b864b083a1832271c04506b2138c03384cb08523cf410580ef2311138e21984e308d518462df85bb1cd90d9607b86b31a7642e455081a1088e005208bcce9022d0d8e0ac88cc82af0bb418d831913d244ec0e780e302ae006400d80ce822f045c7ad8a5e822f17bc5d6861100fa000c08b8a0306c62f3208bcf2706ca29843c1811714d2) (q (ReplayFast.packedGroup 6 0x50413681ca8313062455d81b914c200c453181bb14d229ac15289bd14590a9608b8a670d0e21ac3c38921167a001c52f808912522b7c4918b5d12da3a3401f8d2b147e227c2e29000837706ec0e5c6370dfa1f4c39941bb8376045c533803114c606e4530868704da06fc13181cb147e16ac535811714ce016451686fd0f5e0e54152833d069e0c7406e8a02854b001c52f811714ce1e1c490892d167a1fec6a4887f0c2106ee3e8896304be0c5c51f41b98c6e00743c48a3f117a09b4468865702b21c1455a81b900ca10e415281bb0eae1c641e747898f1229a437d83170fa607bc6f084391c091e2608b8a6710d61e2449187870d0a1f623c4c637007e326451646d19e9a29820c4c14111a2195c0c2801982b200620a0ca3f137a0c5a018c0311556001c0a085ed09b6135c616414183122c52010c11714ce29845328021187d00c66318007175e327401882131432001c52f811714ce050449187870a622ec45274141800e29a43688a3f16ba1ac451682eb000e29a45b68cb11cfe2b447af8ff280631b4451f8737193a2a745348a6110d60e743b9892316ba30546588a650dca050401884d10a591dce003811714ce39ac36cc2ad14311b4639b8fa2880b1a041738692862f0164516422f882232c2003c117000e08bc53385351cd90ac62789088854b3c2421c8661062e148214ac6871ef9052e5f98adc80871ab4740400792e6298c52784f1000e2984352843708d6010c5d88a191c3a01147a78b7d0e2238b2021c6a5086e06ec532861d09e2118c21e822f10d6045c533878712522b7c3348bfd0e3a29ac3eb8773092a0a548c24007845e293c4c78a6910d6045c533897314c617bc4b686870c2a1e1c4918929124224b45ae8adf167a1fec36882b10f322d8437986f10ada1e245f18c4b02961b643eb82a514d62eec1ed915307ae1a0403988a510da316c00381dd044228b440186c90f6a4002003c87b16ba2e24306864b0086001c004881b08090ac62f78117045e293c4c78a6914ce25cc53186870c2a1b44435878712462e244b68395073a0ec41d783ad147e28b43c58f7d0dca1bc42268055114e0ac43258043000e002441b840485630bcc7598a030d6e045c533822f131e29a443586870f0e24b43fd8921167a24a456f89230c2a13c44b681d10632436c18f8a190076037c4d7846b1d76317421e8a6b174219b41588bbb04421cb41ed8fe2935f10a42198eeb15691b4608b8a6710d61e1c4918b5d171218ec4b68a6513361b4460a849b135d25ce1178aaa8f83034406b83668ea3077430646c997e60422311c26b0c522b222ffc76d0bfe1dba117c9c914d221ac08b8a670bae29ac3e085bb0bde25b41178a3f22a6352402c839d1d263a5c4a68a2d093e1fec3a083f713da280c29a81970f1108be31191750f820bcc117811714ce3f6419d8a1904362ba2117c6230d0a17548ba87c1045e045c533852316521b248b8826714c2298c07d868b143213c4215804c8c472724534886b022e299c2eb8a6b0baa45d43e085bb0f0e2cfc4b9892307b6454c5ae8623145a2fec556856d17822ca4135826714ca104407d87ed1c321d42594c2f31d222ca41c94bc18bae29ac4e4811714ce29a4435878712462d745168aad0dca1f048ba85bb12e6454c17985d5045e0cec100821b057a298c748852b195a22fc8948a648c471f048ba85d714d6045c533886b0b7625cc8a982f30baa1d045018bc106760cd415e8e9107720c547d486229783175c535811714ce21ac2dd8b3f12e6454c2918bc1192e18d46294bc194ca1c7c1c18a6293933dec51680591d5a28fa3e0c5d70f811dce27886a50ee51f068ba82c3045e16ec08b8a670f822f0453089c9147e01645168a9d1162298c501868b0a6a28640478a4e9783045c533868d0d0e28647d58a6293930f8c8ba47c18f8229aa4b9c117196a299a3e0c11714ce0b0c1f18a3f00b23524516894711622dfc501834f0f0d1b2608b8a670d1a1a1c50c917314c508be26d8bc10d921f0450c811714ce0d3438e85bb167e1a2c11747c18f821c742dd8973147e1edc8a9894d0ff62724534886b073a3c5c1fa86e5179f0b2c69f49c992e628fc02c8f7b145925ce08b8a670f66136c38e85bb05e621ac59f868512e62724531874f0d0e29847ec8f4709e2148c07d842b08c5272610989c9122525ce39a91748f831f04535871d0b76045c53387b7128e2dfc435878712e62984343822f845e298a4b9c11714ce1f74534886b0f0e17f48ba873b14c61a2c50c8e1d149e14d44b98a0297830b1c8994ab59aca3b823eac0630872148447a8e7701620e32364c7d514d5188e29a8a4e855f05d415785ca892b13c4352876a88f31ee415586c70d92188c24a84bf156a11e25dbca610d0e298a5d8c11714ce1a2c3468a631ebe2982471c6f108b9131606e84c4885b10b4084486b975e21ac08b8a67069e238c5014baf822e299c5d7834d14312ebe08b8a5f14ce374c435811714be299c5d5c249174f14dc5014aef8c2a2eec44f486b90d628b2271c6b309c521ae08b834314cd1e2e24d89aa8beb2ca41c542ad94be045c53385370eee280a02cc11714ce2bbc535836922a605a46498397068635245bd822b00b20fda115c39705be226444b887d10e60c241ba8b2b055a05cc04f81430f15016608b8a6715de) (ReplayFast.packedGroup 6 0x10740e681c90ffa06ac2088273175a184c793828706d2342c1c58525072a0a4c79b8647087a41cc00a871d053e1fd42e285c30d06216412c86c7150629ec5108689161d1a5e5e684cb1f32410c1958d670a51132e5e6835706ba007c0738ffd00c23dac7cc82f30f020a1c31c8e2b0d3a3a9c1f1832b002a02d4645851709950ce60b283ce81cf0ce407386a8821b0bcc4da8b1f01f5039e34b8f5b1e4e0434003801f0d4636945d686470b7e001c79384111f5e25143db8b6f01ce3cca323ccd3082229b45388a6f14361a2432346a39eb61c2a1bfc37f01691a5e3ca8f5b003e1a8c21b8cbd1f3211ac27689988983189c65c410d9eb631c43ca810c865334443cc83ad145d043600f869710920bcc56b86970f220f941f1832913be0052023c2f315a1007e7ad8c5f00ee0ce4793810d175a011c50b8969003e001c73f8bf501ce28ac19f8bfb12662cf443884c103a21f946ca8a52821b0ce462f801f1eb63c9c03b80471cfe2fd47938047021a1abc64a8bb91e821fd21cfce67073d043634e914902191b460ca83db07ed19ee0128027061d135603e8a48855b3c9c54942a588ee11bc485429d8a6e03c4508417992422cf40bc88430c2a2a248708b5682f324b43fd8921167a248c43d84f30fd613e427d88690e9a1d644118179149a0e5c62d83090336066406541798b7e2d5c3db90e10e520e7a0a5c5ab02950576738908b01a203bc86680b502f205720abc7571649045e37086dd09aa3a4202cc3430ea900c616c829c803b117479a40078da2045c5338031145a0d0c0ab8a69054a299433d8a6100b228fc00e87b3000e1f8452f896d0b12161c3b98b9b124624845bf8b5d167a1fbc5568b8b05320f64372844d0ff219e459f87290e3a298c31790fd0e8a113c0d486990ed90a960188a2d02ae29a4152811714ce001c35b86d10ada38745308ff3055a38dc50c46d1800e045c5338031145a055c53482a5075a0d0c5b08bb10db119ee6dd82a48caf18dc58d4655840e06cc0048c0a876f087c3458367076e306a308c2f319722b44319863115aa03ec6a6833a82af045c533800714be14dc50181571b8e298a0abc157022e299c0038a5f0a6e280c00e8031145a19544908b3d12522b7c02c8a3f0c220bcc54f80f719721eec21e861307a241aa0abc00714be045c5338537140614c40ab8a4e8cab045c5338343000e297c29885370f0e293c5018157976228640788aa9176d00c608b8a67000e297c5d38059147e0bb408b8a6706aa195450c834d02ae33140188a69054a3acc06e8bb108720e548c1852080630d5402c8a3f02ae00c466241578caa0d5402c8a3f05da195c1de8eb302ad195e32a8a19022e299c0038a5f14c2230c4908b3d12462d745c4868d06aa03fc02c8a3f05da007453482a501ba184463489312002299232ac00705590626175800d155e3da202cc18914d2045c533800714be016451685310a6e293c5018037806e3c542d7800d1d650fce1eb87e907e620bc22e82751cbd11161aa82eb001a2abc8a5432587ae0c9472a4189803a0f5c0038a5f10d601ee1ce8e090f760c94749401d854a0074530807b145a045c533800714be14dc50180dd1c51043e47586551be102663168627137603bc1aa8b448063045c533800714be02646e940218e82273c07b85e91f49007608b8a67000e297c6e9811714ce18ec03d8a2d000e00c4534886b003a043c50c8e6b0d1a248c5c48b5d031203742228395073a28fc1768021063e298c0e881fb1c7e27cc60b444580f628b40c4811714ce00c4534886b021e28643468b4b16c106e606e900e821f01ec0874021806229a403d8a2d0c760bb48268781133600847058c18821f28b408b8a67000e2eac52f401d94d6045c533801d17621a1c50c8a630c66043a00ec63b006200747f98a6500f628b4534886b022e299c0dc8f7d124615b45c48c3f083a1114290403194d601ec0184445800e297c08b8a6701ba2e9a03dc07b14d229ac02c81cb147d0c5e4b187a3177e09942d541cb8fa22b9a03dca6b00f60a9453283ad0f2a045c5338059147e0d0c17e865712462d7443d8aad0dca1b4439881cb14c618bc34c89e10a5a1d143a1867b07d611147a588bf062d072e0038a5f022e299c1528a650cae248c5ae8d2b12da2fec2c38a611d1a149c4368343155a1b9449687fb10f62e241d681cb0e0a17dc62d471985c61a4a382ca61022e299c1a187508da3276c5e341cb822e299c5d886870396286232bc11714ce06e43428fef0fb22eda03dc2a5075a29ac08b8a67000e297c03d8a630cae298436881b90a6e1a145a98a028da3248c5ae8bfb054a0eb4535807b14c6195c6c98a608caf045c5338687182a2d7c0dc407b8d6e1e5408b8a670e6e195c5308ff31c6e01ec50c46579ebe0a9218ec92312422d7459e83490f6d0c5e468908b071a0e2c097826b11690a9608b8a67000e374c52f42699a0603ba0e5ca610c52437a0ddc56d0a3239fa0dcc11714ce21ac3c34189800e297c08b8ba714cd05060b78fa304d6439209ec5b1027900c67f38a2c803b00c431b801d000e297c08b8a670a6e280c50e80130e9209a489a403183120f440188a630c6e001c52f8a6b028209b40dc8a690376248c4908b5d167a1ee4800871d0dba1b942f88796837721ac08b8a670f0e1a1434386d08373)))) (q (q (ReplayFast.packedGroup 6 0x26d40844267803e072404280d30e6202047c381b1002e0fa481b906f0c6a256c24284a509423e243e285290a3203bc11b41c98e6243943e781c9088e338400a41c9a1ca14920a0c0d30e6205043a281c88283034c29687310c5e1b7400b814113ea0af40328f4b04cd0c4e5ae8017000e43c459b8a410d6228ba133d0e50f1a1f3a0a0c62f1105034e00b87010282034c5cb875f0d9e396c4fa844081a7050438086ff0e62034c133801701ee14ac7a586e313ea111c22189cf1565099e00f816503620c4c00f8017000e06ec0d881650dca05041b187470ec61d943af80d304ce15cc49c88ef16fe0e141648a48870b007c29b8a09140e1a1c30a88c31efa192411b89fb067a0d0c0e88ce5048a235c105899086c7007c5398a7514da29bc50282670d0e0d3c65043138ece2a42164cc9903010a4e3c3828d8d0e1d82069c0d30e8d09be00f823681a718dc31a826f01a617a4144c0fb0a5109be79085eb0a51034e3b286d30c6a18dc3bf86130e022adc372816503761cc400a826f003e2a441f680fb0ace0b244d480d31f9909be00f80150eca1b4c31a86370efe05043808ab70dca06c40dd8731002e001c133893916fe0fb407d85671afa0b244d4833d026229f45428a230d12339c51b80d381a60c7c0ac80b484cf32c46888a4082832adc3988140839743943e28d1882833e8c0a0836321c9059637e8ac70fa235d413386fd03961cc400b8165078e0a4c14683cb1ea618d45f78f6e84cf1bf43e881cb0e622bb43d58e33001a1f24252826e837306e478a42438a8a0dda0ddc1b10375044605b8110837718a437d81bb003e326c11b41bb8c521cc437d86db03761a9400b824309421324209848484871dbc15a828903520114234846b088e256a0ddc6fb108d00e600f81b10e62005c3a380f70eee1f442958a231522111c2218d6b139e3f443e787410676369c8728a37057a0cf401c8d8d0c52379a0c0c01f146e0b7c3e887311522118400b81b11ad61e6c4998871127221f40dd88e5112e29cc4c08007141a06043238341033614cc73a8de90b760f4c5d48db107fa303452c8491016e154427c8e2914fa250c0eb82d30d2621a20ddc01f002e2d7401f84d5011a35ac3cd4181803e005c00387cf1f461f1c1e88a490fae191a0b7c429083500660b783e705e6005c00c808103020cec85d82bd04360e2c1c98c2502b2006a0c0c019010a05bc1f382f3002e2ca415e82c104ce27447d1833d01f63f2c07b8cb90bae10540c081bb0ece10444cd89a312722dfc1894181803e05bc00c8017010a0f9c5948267057a0bcc65c80fb082a0b047d185d701ee16ec4e8825d000e2a447688a0d14e635ac7d788e50a66352c52c84df15ae090c232401985e6005c1f380190d520602194c01f15222a2c53e8461220d071e6698131124620443638a2114f630bc51a41c5803e2a445458afd14f9060625981810be9006600c90e5003e023417983e7066a0d641a9833b04260cf40b78369002e001c7d1871d0e7a00540b381c708220ca449c8b7f062611840e243138f0e096e4d0823b8d0e0cba0e3ca7f04b62a1a0e2c01f002e001c3d98a91151629f47688a8514e635ac506879915fa066c49d8f31120a0aac39083e080330bcc1f3833b002e071c11d81c500320e4c0c28fa30ea6309a11dc2f307ce0cec10e8737039343947d141c785e60f9c19d87810392087433986310cee2b547d18f73099a39143b7416f8d5e0bcc1f3833b0626071c0b782bd1a5e09c4032806105120bcc1f3833b0e1608ec108862b132e005439e89b31f450c4e17983e70d5e0cec18981c5057a0e14259431385e60f9c1c986af0db21abc382815915960bcc1f38335067642ec16282b706261a943b7866308aa14aa189c31316a11c2e10e8737045a1a3c7d184d719463dca382c2f321561b6687285288d5f1abc07d862b19710606259827100c20602357c3e705e6005c354c6af04ce1aa2357d00b00311aa68728fa301fa454200cc38b00320e4a2f9c2e305490a3e20e895284b7007c38e8a91066a0cec19e85f2819b033405a418b8c6a0a3c42e41878316061c2b5825b01691a8e13583e30acd1a766bb87cd0e7e0052303c0450d660d6400b84f10bb603cc307860708d6057c25684e30b6d085e053847708de085a34bc01f130229245458121023a0a922a0c06100ca284454a86971bc2169c2a0469792f62a520e1c51f063e10540e180fa83732a6425681b9139a3bec7848f588c8f007c5398a0d146e2a441a08f8c825f32e41798647016a04bc00a83e3066a0cec7ec82bd1d22007c84e836689fb2a545088ead05e625bc54f80f71972135c20c864701a202d427e812f0bd9191e17981c920860cea14eca77055a1e1c81c8687053a2a222f0c3bd17c115c63f884b08997005c003431186223ae2258c94f0ae215521abc6c715861b1203ec77f11bd007e5e68f5b175a007c03e8ce906ae000a0a4c899128e05241fd8b7b16b203921aec1bf12a90a1e597825881cf21d41528550810f12c40434077890a256c2528520803f0bcc00f80e700ee26d46c8881680ef2f341ae835701ce317c179801f0f023ff40308f6b00ee18b47148e2b19520f8c2f0407780ee1abc34b407781ce317c03b8017179a007c1ab835d1ffa018426580e11bae0bcc3c0851d0ada266c49d89050a3e) (q (ReplayFast.packedGroup 6 0x14b41188a2a8e6705943998a2b0a620234517473384620234296473181e228ca391d0e501fa40fa385c4f31d6a3bba03ec62700f91c163198219181d1b8e8ba86d99e6e0052161c8b105861d022f6c1a30b2e18222f1d17512dd16d61a98f2281531a24054400185c2000201cc77b007101767bc805c847f1ab411f40998c56026229ec53d0b6916de29e85ec8b6714f42db45698a7a16ca00dc53d0035122e29e848a891314f424444858a7a1212246c53d091904ee29e813a800f15a400345638ac6001a2b2c565000d177e71580068b37166c003459f8b3e001a2d1c5a3000d04a609480068abb1574003412d825a001a099c133000d16762ce80068b43168400345d38bc6001a2e7c5d3000d17362e780068b33173400345978b32001a2cac597000d164e2ca80068907164c00344818902001a23fc5df000d0d7e2418006829b11fc00340a9801202a2020c35f00810006000814c8c9f193c45d402980522142369c573206508fe11f8e1c8d9f26b46d746b18fba1c8a357cfcd02fd084635382108aef13cc2bb46a9804a2c82257c6a5095d017e1aa805e883f00a420f46a1805220aa33bc027101519ce0328bb2801700a40054657a0720ab2196d17520ad06261aa8188813337fc04c42f985f20cb2224c699089101ae1a9806a8ca30bcc748464783ee42f2303c3531eb917d635990b88bd71d9c0bf45e98e6e2a722d7c5af170104f617c813c85df18b4177420d8c6608322b5c7d115b1159e3d0810a8a5b235c0b24509a1ba0ab2109cf93030504e64d080ec81e701140798213008a04e219bcf670a120cda125c3430a5904e609c86a11f3a092c6e544b78ad6001a15fc0f712de2a7c8ba820f1fda0cdc15f82c70efe3f4420b86e2848711841a789fd0f4235b419e8a35096e001c29680f712de16ec2eb917521ba35641078fed1b121edc19b83d1145243c44a282dd21ea21cc1218ef08a5b0d3c4fe87771ad9135e35990b90fae181a25bc34f13fa35b470b877689271a6c5ce877f19f9118651c834302fd0ede26c8cb70e9e0b1c19d433781ee0d6419b421b8efe18cc10d8631076d1106315862d01f50fb607b8fec876f03ec19d40cd81de033200fc01f076d0fa600f8e3487c3007c3e04261803e09821e9c01f15c10f2e00f84b6878f007c4cf4385803e264a024c01f00910d9e00f8e488673007c8914311803e439a164c01f13b109b600f8ed084cf007c447423b803e118211bc01f20c507fe00f8d688397007c32841c9803e20ea0ddc01f06cd06c600f8a228317007c5394187803e26020c1c01f1515060600f87e082ff007c5484173803e29620b2c01f146d050600f8a0c8217007c54240ed803e29f202bc01f002e29cc5488a59055a160c11b8057149235bc7494057803e29645398017046e2a442c182ad00ae25bc076894516ba2fec3cd8a37072a0bb469a85ed09ae2a7a076c01f14e6001c2df83690f760f441798741092628da02bc01f14e62a4452c8583002e0ab402b84610f3624cc59e896f0b7640a448790010f7609ac715908b03fd015e17680ed00ae243c5de405781da0bb402b8b77228633c4085405782e6015c8388165028233c419c8b4d1f75015e31b865719de09b417c844f025a0e4402b8f9a828341c40b28cf106722d34845814082e70bb45bb80ed19e205942b5847f224e3c240a04165825a062c715414196ce2b345a681870029042e6a081331a02061a03bc299056619e201cc5510aae05cc78d4017821600e403b814102ca06c40dd801681a729bc29b85311412092452a40178d6e005c0bf8108802f087c00b800701a626145258a7514fe2a1c51c82df072e1a1c30a834315c61e1c491892d171221ec43988771b821fec7bb8c0709e613ec0eb87eb0d22216c434881d21aa316c0cd8dd881a7005c00390f10626248c0698573133a29bc51786871b69034e0c08a6d01a628ba0c0c53703021ddc503418181a61ddc4fe40d3868608ec5b04039803e034c3a3810b149200e40c0410b80ee1cc47d186a321c9034e00b81b102ca01dc069810a82ff26f400b835305d626d407d8e15016a0cd418d81831fd1042e08489bd0d9227cc7ab835305d6436c188831a8213007c3bb823681a71cc406985bb1f45034e00f873102ca06c40698a91002e35ac57382ed1f46005c00390e5039609ac76e83950dbe04643cd846d02fe155203bc01f0282034c0b281b103761cc400b8007039202140408f8704ce1f3c2dd810904d62efc36e86df072a1dfc31a846d090a3b7403288bf023202bc0fd80771fe239fc19e855511aa218c5bf893d02621e6c5484109803e099c0a08165036206ec084810b0e820b245028a7314ea29041a78efd1b7d0b2600f8267002e1cc40dd81b102ca05040e487cf0b76042408587410f92021406980811f0e0e145488a49144628345b6839d127a24fc47387fb046e0b246a5891f0d9218d426f82cb18a627cc3b7845708c90e1677e8537220a283c6df89fe8217007c0858a37147228a477e8d6d1b7d042e00f810b21e624e443e8b7f06c629f48468a4886c73bf4832410b803e2a445258a7f1b3e2892084c01f002e001c0dd81b102ca0504084810b0ae62a445258a7f144a367c51c410b803e29cc53a8a41143628bc77e810a821306c40b280171cfe15b40e4808501a61cc40408f8705d6) (ReplayFast.packedGroup 6 0x1dec16e818b030e0b8417180f71ece369c19d81b1067a08040ee84e30e4a170c3db8947128a231c43e88110926161406380290a29138e0ee80ff0cf201243ff84210046371c668810a8927149c226885f0d2209642398af4884f094c26a800109fe060c26b82ad0c2e124c08583e9084e0f44179826f01ee3d9c3a08da7067606c40b2833d04021a240ee8c571005109e000842709ea13dc0c1861709ae0ab4129849302160fa427086eb030e260c4a38945189a204427181b10d1231b44018ba10d26216c4598ea515ea12f460544e38eee05dc000442789ae0ab4249810b04a600040c186eb0c2e21844a38983055a062c0c1810b07d2362c2e185c50c2e21dc47b8861120613841ec86830d02216445684e304b206cc00484271709138e34188870c2e2bd4605800908122ff45c28689163113860c584a38b7e13cc6c5449386de0002246c165030e1ee45bd84670e3a1c9c2a3844d06f23bd2233c2990fda1ee220ac96f07820f8c39d821b1e190fc612b80488783174c23f801486df13fc186cdc704dd094e26b800104a605940c582ad00060f5c4ee82f58eee0502129c369031604ec299814082ef13fc137413b8e820b0c1f88cf31b4503a60c2813a800318ec13681730dca00042ce80e9023714740b7811b0a3105be2b190b5000d046e6848ccd21f61592074c59d0f5e16bc7c1401d8b3a060c074810b003a3432074ccb90c2218cc10d863108fe177c4d3401d8b760f2c2b284a31cee146a000c63b04da05cc0c184d70dd61ba40c586e505ea13541b7801d053e05bc00080150b5e3e0c3d7813d01fa328c294400183160ab42df83d90f7a251443a894d0ff6252c4738811128e13540b98187010605dc0a0825302ca000419e833f0362138c1e086ab0f5d000643e8617000224542e884d310661fac08d80e884a70bcc1de8eb282ef062c07f8d4b09be16bc2238f830f5e04f4026ccb90a5603ec20a89b1009a00ea0b7c2ad0b7e0f643de8945102221d44a384d50306061c2b68575176a17442698165106615d430b80e90a863a3c08dc5f310c103a603786cd04a61fac2588b1710c100761b7863b04da05cc17a84d50316135c15685bf03061bac3748617030e1b9400e84750f6e251c4a2887d10221b34074856d0aea1ebc5da85d10a4e0e540b2882310be096400282e1035e0c1c1868341019503a626a818308ea12d42df87b7128a21d440885550d9a046412785af1f0612241c8877f2116110c0b7401d86de05cc17a84d50316135c15685bf0c7609b40c186eb0dd21b94233810b1a1a25343fd848d0b7e34340c385471726007427088b90cf2046c4a682f309260f44133817701d22e622a3c199032a2372249c5bf1a1a251443a8947189a25340c38b93003a138445c88a90cf20f6c08d81770aaa03a423b8427138a2e12246c1870ada15d43d78bb50a4e11741ca816510da1a0c1ed81950da20fe419f82d288cf0bd426a84539f9232e21b7c63b04da05cc17a84d50316135c15685bf03061bac37481870dca1c7439283e90e4e1ae41b7845308ce15542b685750f761ebc5da845d129a0e541bc86830ff61b42233c18b0b7e21d46b144538d720ab4393818b0b7e061c1ed87ed089a15d40cc855510ea23944a2846686df060c35c84d7055a1c9c1f487250e3a18ec136817305ea13540c585bf0dd61ba40c3811906de0f441ed8b750fda1a040b2837910ca11342ba81990756050c229855111aa236443e87fb187a316a229c2f3030e1fac65c81ab043612ca1b7c11903160ab42df81730dca1eec4a389451296253443e887511ce1fec1b78bb50b5619cc1bece0b15f50dbe2df818702ca0de448a836f08ba351c1ca87af0ada20121bcc165067a0cfc24981b086df16fc000891508ba134c34187eb0da230c42a842f58316135c156867109ae0ab41eb8369031616fc31d826d03061bac3748617030e1b94439887506fa0bd4360873f08a615b42a387af072a0de217ac4d7055a0f5c0c585bf030e060c37486eb06fa204443a83690c7609b430b86e50d9a1ccc12a82570ada15d42b884b10f5e11741ff811f06de1a0c17a84b5001a12344db437d90ea21cc2df87250e4e1aec35c87110aea1174341811f0ab21dec1be44538aa6114c781473f8ef6153c1be47338d9a154412b84f90ae11c4639287270d72155408f811d11b90bd615684d507ae1bac37486170316061c0b282df05ea1c44439837516561aec2a28f028e230ab426a867103150bd61eb82f50ce325146fa42f585be21cc43a837516560bd412b84f90fe1135e31d89c104d9114e26a82e50d2d0cc643a833108ee1542198c87510ee38c417287f084eb273c3a58c6304e908c633882310f861f144e7827588a60cc4297407d8c6618c4175835501de3e7403e423183220bac6318e7b0f9e3d144d28014832308c451787d703221cdc8ab423183221cdc2f78ed50a59064600b8165146608c45188687099628d40c889c1147210443c38f7d124615b42bc8b891456394463d419182ca092c2b5824282db0f5408f837906ee0fd41fb827504ae1dec173819102da0a942ac42319466059400b873304621cfc12184d7011628aa2d4c61d05463ffa045c08b0b522d1a045cb7d01161c444e144d79472059451484cb0af236fc3458a130a6a135c4fe473f8ad608c60b28a2f0a62))) (q (ReplayFast.packedGroup 6 0x104c25086cd21161dbc12782c7072506562ae85df0f5e18ac2178f82828b1a9c0738145025a177c31584130cb608442568562828b1a9c2b284b70b46168420984871822019c26482d90ab5049626a800101da035400e818903fe087c0c1810b0c3a0fa43d981730316061c64983d7128e25144a68df710c221cc3fd81450f2a04941ca83971e520592092c4f706ea0ddc12a827904ae1f8c3498865120e20c416986f907f201440ca812483ff060c08584e102e50626085801d02e6060c06a800101da062c0c484d509460bcc65c89f10c56110455f85df03fe159423f83c104ce3f6a0ffc9f1197218ac2ef82f3088202d4014831503fe3512014c2f3197227c40148acd134e0f042238c66846f3e043d581ff8b423e0a0c4c01d0f660004076800303120bac5758252828b05fc2c1833881cf18b4671405585560a1a00ec001003a0a8c0a0401d851605fc00080ed01fe00740b28c03037d00760c5819b01fe0a2c0bf818301aa000407681870dca0bf41a081ff09aa08dc13e80e71a8e0f4400e82f30982251c4a2810b07d221f4408861d028a302402a4145891e0f146f240e7851605fc0ff84d5000203b40a2818b0336061c372835b01ce12642d5859d0b7e2e4c1f486270d1e0bec750423783fe13540c1800101da0a2c0bf82fd01fe1b9444a8b3d003a260c7af810a803b062c0c183d10982042c8aa859d003a2d6a0ffc183000203b4145817f0682062c0cd80d50dca36a41eb8397112e22544b58873167a042c1ba8627180a1a3c35d865b17b61ef421884870795051600080d505160ef40b28341093e062c0cd817f01da061c372835b028a01541418b8d04f905160b283410ada062c0cd80ff030604fc0a287af046e3e0c21c8c050a42042c73b88f51c5e0384058896b07a20e4c25982bd1fb207fa11bc16509aa36a41eb889710e608da1dec49f02fe03b40c585e109aa0f5c13483bd028a054473943bd830e0ef41428054877b0f5c076818704d2015443f82791e1d0a2e00080ed0dca0a2c2b683bd01fe06fa1dec3bd01d90a2e00080ed0dca0a2c1dec93702810a2e00080ed01aa1b940de42698696023c0d841bd9c52326c05b88eb02ca08ec1a08db081ab000407686e5037a035471488eb1935039e1ca83ad0f5e05fa06ac0e704d20354000828b01d90d6e1d483ab00a90a2e00184d5037613041ad8cb881ab039c06a826e84ff05544c140d5800203b435386e504fe0354087c1f51792043c33140d5800203b41de827f04d21e54156818b01ce05040cd82dd03061b940b2823b05c20b8c1a089c303d207cc06a83cf00ce3014085896b07a20e343ea828b005103560c3813f12a21a441ff80d502560f7213fc27f09a90ef613480e7000203b4372817f037a0ef426a82df02ca07d460190db1f6600321dec2ad0bc2270c0a0816506821a9c0c5819b030607cc2d587af072a3e0c21c8c050bce042c43c896b167a0f448aa801c876f177c05a435b888241ea17fc0ed02ca07d41a9835a84ff0b7c047816484d3039c16e800101da06f4134816505be135400c8cb907ce110419a8aa9037509a60de800101da023c26586e5086e146477f899518061194032853c837b09bc073c0e705fe05ca073c00101da039c0c581bd00fe05920dec3bd01df27040bf40e7855a1b9400080ed01660fa408582dd0306039c10e85bb0f6e251c62681bd227e03bc82c84470eee22c419d800304ce13520dec201037a2e1421e90590c5610ac209841a843b09a429441bd84021a146b78cac81cf0ab4372800101da02cc08581830c5a039c10081bd0cba198434284570f4e32b2073c00101da1b94059821d0216060c352862d03560ab43bd82dd0316061c0f6865b0cba10d40f481ef00ce0594001813f05c6135407b833b07a2410c4c18fa508fe25142dd856f01cd087615682dd000203b40c186e504e608744c3828504fe042c4c1894d0ff627b41fc833d031e03dc5508aeb1e25087635282ad07a20f5c7b384d501ee1d046e3833b1d62198c4b78a9f0fb6328c1db84551d8208721e2c24f1f060e2a1dec7950ef61de47aa835d8032135202ac0550bb90bfe00082a381da1b9449b428b82b604642b6800101da062c00c853d055a30141f4812684a732bc32c8abe837f387413741a78d9a05de2368562824f1dec2df8f010f6d00a62ef862b0f010006213825309aa00040c184d7055a18ec13686eb0dd2185c0c581870dca00a40bb82e105c6049c4a38945129a313440887fb034e0c0c18282ff018e031435486d107ea0fdc293844d0d4205043f6885f1c4e2c2c34286cd08ee11cc20484150a8e042c1518b84834f13fc0c3826f06de1ddc08588550361054e3bb833f0361049e17e818713061ee414c8b7b0f76119c0d3810b0e4e151c2df844d105e160424680c70756049c0a9889682ef000427f8165031205da0d3c7b90e4e06fa0c4c35504dd05de12984d50c7609b43728bb5077a000421384ff05ba0c6418d83c502ee069c145818901c50a2e89d8acd06b906fe14c8b7b0d05062616e83c5077a0c640c485a100ce0a2c89d855d12dd062616e831909fe15a403280f7154226a4458417781020d740e7402985ba1354156863b03060f440bb802902ca2ed41de83551a0e2dd40ad8319063627a41ae81bf03120204057801b0b4100a61ed83d907a2) (q (ReplayFast.packedGroup 6 0x69c1ce83d71926201c4a681650ff606ac21e8c67179206c41a58193102506ce49d894902aa1ee20d3c56308da18740c381a70d9a217c42d82a90366149c4258073040e0ec41a58192831b060c03280810216021437280011c7605fc37781b512de050415683e9033e01c4626861d030e06344a2894d16ba20443fd8c4912a2215c6598b85034e06ae0d58bfc834f3a940d341ab873a0f5c12e81b1069608941fa418d8306324c3dc87b709aa0f4426182f3170a080419d84410f0101c637686ef0c3a061c4818939128e06346248c930f721edc25a8071097e254426a87e70d9a215c1278ea504b215943288b85035606dc1ca88f70bbe21ec3158bf9192e05920cfc96f0282067c65386d8833f05fc156857921ea1bb4377861d030e0a7c0cf85c704c22404048419f82fe15e427982ad030e34346c58311128e25141d68c4d10ea1544718819f042d06d671d817f0216060c0c385bb0bae45d42cc82ad07d234344a38945189a2d7443a808b02e60f4c27985790ed20ce4718855107c6085c1c781b5056a0b0481686850bfd09763538c93128e2514626803f170a05941008ea31626039c86342358bbe1592042c00104da01943728e3a81030e0c0004065800201943ee8081010a020a116cead09a9069627983d70f7e251443a85770661021600085d501010196000808109d21b941368065010a1ce4313868f11261dbc14881a8833f06d4048ccb3170901960c1810b0c3a024415683e902fe1bb4377826d0002020427484b50ada17bc0c386e5011605cc19c818d00ca08c40d2823b06221a7c1ed819e834b0ee401440658ada0ce40b986a5096a021403284f310c2069425781a90ede13642348463007610d40fcc355198906960bf82ad21ea059411d8bfb05c60b84188869f127617241ec890500aa012423b86cc833f0f642e54083810637f407b82b0831b24e44a3827e8123000404084e9010a1b9426587d70ad61cf41368db70ed61a9c048805d00c902062b680010dca02042fe85fb031a120c2d385a51e9e09b4244817f0b76060c2eb91750bb20ab416a863d0ee21dd408583e905820b14342861d1a1a251c4a28c4d16ba19a45fd843d02ca2c0c29582ef01f5063600080810bf617f42dd856d0306061c37281730b32175c8ba85d909e60ab40cf824104e60b543b887750e3a244c085861d0d4a03b4374818c833f1b947c482ad030609b40bf863d02160fa46868339128a0e3c1608ff8831b08b426a83d706623bb208fccd50791019603280610b65020611a81730ada00040c181870dca020413680ed0ad61f742ca86e90dd60ab47568f7b0f5613540b2839507ae0b7c0fc811e81030004372818d01020e0c3ee856b0e9e1252040c001010225bc3ee82b0831b08d40b9856d0002060c372817f04ba08c40c680150c7a0a7c0d2810b055a0fa419c82670a5203dc0a0819f05820ad4292843d0d4a09c4302876c833f061c659819e84e30a7c0b981870dca1a940cf82c1209d067e87a861d09e61bb4377819f170a09847e987b684c31bbc2e385c900e619e442f89511d4a0ec462480c3032e24ec49e880d120a1534366419f89e623dc48085c7071d063600086e5046a0974118817f0ada060c04080fd04c206342d984ad033e1f5c4e787ca833f042c0bf8183055a0fa419c82f304ce0cec19a8201033e1e6c49c8c4d215e2e120cfc3950476344c1a98b330cc106360b3856d030e04fc0cf815b12a2063413383ef09aa0ab43f690f484c303f40b3823500021b940bf856d0306061c130813f033e056c4a8818d07a2099c13a84d5055a0e743f6869e84c31a3c313825d04621c3c2d9425d8ada17bc03280610b6625bc0a08ca709960ab4032817f02e6060c00a829f0c7a042c1f4861d06720bcc133825d07160e5414b8f090fea1a7c3cd816507b624e406283410b96231c43e8c4d06121dec26186691672145211ac235000106964e781a4846b169c045826c8463164c2cb8066845b3ab4000409f813e14520ffc417059907e62798df710c2189435f86bd0fe2222a08fc889128e047a0f9c5950f51047e1bb8375023e047435d8255089a1efc2e38678821f1a9c08741ef9fa20f8487f41bd953e110c5ca41898f5e3a6c29040d5870a25ba00ec5330315000600e82ad000200c406a86e50311065654c84311bfe2a6478a84ad0a7a41fc0ad81ef0199062607689370996062c077817f0ae606f40a040ef8fa22b041308c868063007415680ef0002035400e82ad0062062407686a502ca00741568031000203b40ca826f03830d54783805e832b0594076860701320bfa0c4c4cb02e6060c085861d075a1c2a018c00101da189c00e82ad0dca00c43478d990bd21cdc32d822d08aa0a443b782351d6100c600e82ad05fa08c200ec00101da00c400e8145816609ba092c65d0cb624745ea84ad0f4a15a4030815b03f207041c84031803a1ecc06a800101da060c372810b07d206240ff812500620604353814505ae1db416383ed04dd05160c581730f660fa40c1810b01da07fc018817f032a1a9c2c18181099e0b641388145072a1a7c1e882f31ece09ba0cac53303ee05020a2c1450d3e0f44628414581da3ca411d40318c3a08dc35380e7028a16ec1e08d0d05ae2514408819504f2168c2d087a500ce07cc12e803084f31ebc0038f8308da) (ReplayFast.packedGroup 6 0x12a02cc7fb18b501360eb87eb0eb221a44118c5b033234ca025c04d00962a0400d90ad0a1228ec52683970d620a74491887b061202dc1568c0703ae0164843821f14ee262428e859d02f2371c820404b809a1ac400d80d102ca03b426a818b07ae012c2df87bb128e253443e87fb124e36a417a81b08097006c0688165009a13541eb80ed0b3a046c28e80b702de120405785bb0f76251c43e8927192206c40a0804b066d02be2ce85190852147408d85af0aca046481a80af18ca04a458e863704c6039a068c01b0d62013406880db027a092c27f812f01fa251c4a2894d10fa2dfc43987fb070e1e1c29b815d05be0f5c1cb8c0716562cd41848375035e04841508dd9103a215c3488dc304ed057652189ff1cd61a1c50a80f1148903f600d86b1009a034406d812f04961eec3db8d4921521c7407e82c1148a1a1c744878712462e2429b89ff0eee06f44e38e5d22c1052e21e8b5481fb2c54555844b1b8e3f2407e8c2d180216dc07d803b1f8904f61258a31145226fc001894716fe1e1c29686870e6104be1258af114da2904517812f072e35244a3894d10fa2dfc3fd83090f0e0fdc343810318dd036e12585bb0b7e2aac5788a6d148228bc0978a6f0d0e18543c3892310e621dc2a58b2a81a304f42dd859d0a3a013406d894710fa2dfc00d86b104961e1c05b859d0a3210a4026811b029614dc0ae8c8f148627fc735868701a228541068a4482bb28c434391131465036e1e085bb0b3a1464214851d02361eec1e88c530096036c74485231fb207ba0a5ca41145e04bc151413d8b3a147400d8c6b0ac9036e5688fd106be09d2026c04d055a1ac453b87950a6e13f2026c5af1f06013437e827f04ca19440868b98809b16bc7c186b1009a062c076801b02ca00040c1836701b616fc0a58947128a23bc40882f319723f2408583e917da1b1c0d8824f0eee0e443288e77088e147428f852b027a33620a5cd0d08a6042a06dc01b0b3a0612026c01b0d62092c026814b128e2dfc3c385370d0a036c7e486ce81b7006c358824b0f0e1a1409880db0526281a06dc0db027a05720a5c2a9009a16fc2d78f8300362d5c3db83d10e3a052c18b80db0385052e2d78f8300360bcc65c838b039a052c03082cd0c7244fc7b5404d8552006c358824b14da073c026894716fe1e1c4618687143607f453742cd8f0a2c52026c5bb0b5e3e0c35887bb07a20bcc65c838b1a6a07342db8447099a2a7c02641cf8d6229b42d78f830552006c1258aab14de1a1c3c3892915be0b344b186fd04fe099416a91430eae1d740e78ce521150b5613285af21823dbc31a8f3709090b365368a6f0d0e43dc53842a980361674154818581b614640c2851c81b72e0428e8f8301b62a8a154c59d0dfa1ebc12f8f8280db3a240368780854705a46a4425f829a001c10bc2170266450a01ec34f0079070e28e8e77038605841df80e10295070e3848d3100c2052a0c2ce77006d04be53b83d71481006e15489e30546006c12f87a3025d006e7f389e300363dec0e1859d0b56147c2148dff063e07ac07d852b0a5202d422381850b6d070e00d851c806f001c6848564803700dc0e18acf183a037c2d7806711f62a9c1be813112422cf4175859d0f2a1e0400d82cd0a810a361468138859b0b048528a70858f1dec2ab401b85d616c42ce813d1f0a035c18c84190a4a14ac651832b003623b2160c5bf11810af6253848a83870aa44f181c30dfa1ebc097c7d30b3a16c4074c2eb136a385462980fb088e04bc05a80e90a51070e01b82eb057a15b42d3859d0b560f0c60180ed06ce278c47d81b1031605047f382730582135416381c315f50b1e15683d70b7e066c0c18001030e042c1f4915509d625ac33f894b0736239c24842c185d60af42b685a70b3a16ac1e18c0313c6062c0a0819b1fce0ab42df8cb9027a070c31c83e908862e4c26f804c857b0a8c154c5af0019070e58a8e0b03850a8e3d78b9112f500de2d7803705d60cf400689e306360c6406f806703e2441201bc2a303620d2c01b814085470cf415185ab05d60aa406f85af00cd0aa618d852108660032151c3c311f50a6e2168066852333ec5568a9485170bf41568ae3061e30f485681d105f2289a143c5bf167d0a0e2e0868284ff019c2d5851d02c21eba13cc6b70002061c36285610d8d09462dd8be2834b0f5c3df81a5128a09444088e6884ab09541c1810a8447088c1338ba484ab1c7c30e85950b4e05cc279824104e615b435b8001030e09e4430888912061b1473484771d5a13541eb81a504ae172412a427984821c543ee8d870482135416f816507861eaa13ac42913ad09c62e888da84db1ea43d6829b0ac615945798ada84c312042b1425589aa060c00086c704aa1b140c3835708ea1a5c1cd8cc900910916359824484bb1dfc31b86351c8508962bc8a9a842f04b41038cef0bbd081e1af86350db506d6319892483671fac6ef8692835734ac2c48b2c834f0114356846a833f019c0968564831b05342b140e78e3a3d4a048c12d000d021600c8a4a81034404743833480e307d41a9906080cb1ab4073852b0882341407d400180020194042808b02e601c43eb8ca71fd61a7427489ce80e3020415683e90dca000403280851c76060c0bf86ef036a25bc0a086ed0216067c0388c4d031a02440c381b3120a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec00685a10f5e0e5443f814102920242006c06f00162e1c018801f05d6006c0b986fd001a37842d1801d00ce050447d80f706aa41ec18c898d06be0c8a059c2eb0b761e044de8635051101be0378531016502462d086fd012102ce0058031003e006c520826f0212000c0a4896e812304d46f0406f801600c400f801b147a012c1378109000626f402f404ba1fa2e1c00140318dfa085c01885a104bd00c646682f31f060e341c883e504ca005403384810b460242005c01f0036046c31d80b3030e062c15681730062060c0a2826f02160fa430e804b0b7e15bc2799155034a362c4a3894512961ddc09388c710ea204447381cd014e15442bb87210d8e059423b81b701a2002c3a688310a2a201403787de8167046c00f801b009609bc8029099021203dc05981cd049607cc2988a1b19ee29bc136868b12522cfc56f85bb215e2ff20f9ca51142e325452a868b050d012e08d801f003609bc35280b30212070402580030abd078e3458a1680971f6c1798cb90c5611042ef804b046a0f041f18fda8097012c3d280288237046c156818301da007c00d81e3021609bc4b78a9f0eee16ec21e81b11a1a1a2482f41e38036046c0b9801f06dd046e00f801b023640120bcc17902930b0c1e0411b803e006c8258149003e006c08d85310292007c00d81f28237230c08d4149803e052400d9099003e248459e8d0d044614c40f18a6e8447248459e801f1a1a006c1868a5483e729b446180a283c7007c00d830c82f322c407b8201071214ba0a4c5bb003e006c09ec96f04dd04d62d0818c8237042450b40a38212286a025cf81046e168c5b2401f8036007c0b9804b0dfa028c7bd80ed02ca0a8408586151d5a135416f839703c613cc5b4877d03622d2415f8bf90281012e00d801f02e60ab43ee818304aa0e0c08583e900963ab426a82510235012e00d8173009608b208dc4f3030618741eb8001030e069478187bf0af60b941738945102209e2025c183021618741f480011ef6059416f839700961664236896f0d8a050474f890281070bcc111401f8036007c37e8f7b0146020c5408a5d147614d41c18ead14222a2452681e3057e13cc5b48a268107007c04181350a6a028c7bd813d06c605e410f83430f0e046c15f8687140d04f600f8083026a3ab40f9853501463dec37e86b70fba248c4948921125a2dfc43d887315be2cf43fd8b5901f237b4733868310b205241a1813d07ae045209ec87b070e2e2429a8a430b5a1a1c30a813d072a02c40ee81f79a5a19aa0a4c5ef145242dc1eb812f09e21c74451814883e71bf40f1c5951c7505e610682a8826b0a8400f411585be0e5c70d8c0681f343845228a330fe61ee41538b348107028c7bd86b7003628ac1a18a5301f2295448886870f0e248c490892d10f621cc59e87fb1d5a28f41eb82df072e301c6b88d49165609ec04140f98036028c5298f7b1456045487e81351479028e37e87dd03c5020e1ba830903ae028c2a5814315a5007e3ee801b003e297407c870d0a6a0e0c0418a1081f3007c00d8a5d15020e0c5448ead149a3dec51d8275144e2d042818b68816321ec22f8876810713c4352849501ee1dd45b98dfd1aa1007e3ee80f90e1a07cc0fb8ead04fe3dec279829d003e1a1427884950eea2dcc15d801522ea020a00fc01f0f0e02c4832401f924624a44908adf167a324c5238a45145243bc4c1891918360d0c1e882dd040205e419d80f7003d09fe07c81f71d5a1c343ee801b147a295464a83d7217e251c4a68b7f0ff609b450b8f7b054628aa136c34d0c3d07de34787dd0e1a09fa07ccead04da0e0c00d8f7b03ee03e477e853504821a1c15cc365140d09061b28a0881f313cc669853501f20aa44918241146a35c452342a986c602c43c342418e3e24a44908adf167a2ff4649843d153e27fa07cca330ace291407c878683ef294c52a8a2b192a1a1c1a18c9f217d078e3d485951ef61bf43ee8ead0c522c943d481e319ea07dc12042a3979e2cd2150c6fd0e5e18bc36e81e38fba35d40f185ac84eb006c52e87dd0a6a13c43598a11189e0114221804108d610ec16d8274853b1c7424a426d8fba16542cc826c84ff189c5ea8bd884eb33d4389420d9e7e28c20fbc29722721b8415c8484822b18bc39786fd0fba1d1422782410f623e0c277910b0d3604520e7c1330b9e15920e6c44500be1c5c21a8efe822716644b740b1867a00f407b81f7008a2a7c4b781131bfa110c0588336838729540dec5351411062602289d2830b0bcc7b383e30bc505e63c38b3f124624a449085c70b92246456f8b3d05c2306c6f68b1882df16647968cb882bb0d0419f8141057e06c209eca15057e27fa097c03d057e35b208dc11b141104a62e384bd0aa104862cc852482370afc50f40ef83ba102a02dc3fb00b60fda073c187171221ec745830b081a34b402440db80aa260a025c5990b2a158a00dc04b01ce03bc025801b0e06348a00dc0e700963d7c08582ad00360594358800103060fa430e80db09aa0b7c1eb8b1d192619fc4a3800310c211b41a2916b0a9e05ba073c0e700962b04643870d0b560a5c4e140fd90ae1132073c04b0d62006c38680db086e24dc4e18189068a000c28940db80961c3400d8c9b126e270c3bf8e290b5e2aa448e865e81a30b8438c40af887e11c4207404b9382) (q (ReplayFast.packedGroup 6 0x67458086cb02061c9c39287f700220b4c02a8eda8237013c0ec82d118420c3c1fe82e3033a20fc06540c584e6077c7798f4f1d2a02dc60b864c81472194465844d18b6065c29c40a196b2028a018c0070f0e248459e8b59125a1fec491887510f62e244c28031018a0eac6ea8c3d060e192c0508143028e1dec17082c707ee154c20183d90b8e24ba062c00716b22614404844d01471fb46ce88f88063001c4c2804b006101d634c8eca8097053c0a8830e806309c42c8402f800e00c4017818b02fe05940b9858317f624e4299814111de015c00080ed00ea042c5f6804a80eb00c4017836f02e500c6017824b000e00bc0188a511456294c52d826f00ea297426580171b8e15cc208829514a901d60038a5b14a225a41868a550d0e1e1c491892912422d7456f8b3d1d1a34ac0448299113d00c60179049005e376c003853112e229d408d80a2805f00bc0188165067e0d040d8836502810166003817f0c9a2a943cc402f870600c4076810b0c2a05cc017800702ca05fc11d8059061236c443c85011085016628785051d6a2fea017c007070600c40b9816501da05fc0c382e3005e016421084230a2218fc321823b0f322e8c448405980620e0c08580ed005e1a240d8816505be13543bd8059030a001c0b9816502fe0504062823b0f3224e4463815e80b3042c34481b10002190415f80070ef605cc0bf8141026603145ee88c90a2900be0b282e305c205cc0c385ef00ea108434888cb005e03fc29d402f800e042c0ab818702e6108406888690a1a1444171817f028206940ee81df060200bc3cf893f032e01620d2c2e305c22c344798b49061e262c1d986a082af001c17082e302e61434288817f0de6191435083b5061e21f40ab415f8266145203ac16502e601d4003877b02e605fc0998515118e055e49c8bfa80eb001c0bf850f060a0c0c7138074829b001c16f835c8297162c23e40c7876a16340638db0827f0ecc0ef8cc0826715b42bc81258b3225bc0a2401d827e34a41da8ab70b322d8410b801c8063001c0188a53070629543438a5b145613c4092813314ba1f5c5738feb147a15b46df4133800e1a1c52d878712422cf44948adf0bde25a4491880f14ae00fc51e8127000e296c7fa896916ba3a347648d290265049e09080f3163e4422092c343145500c60038383024e132c00b8cd3006229fc2088225000e064416f8019148500c609380170062104426585790706334c27987d7032214d45738f79024a27fa018c00709e2049c26587d7002e064454681490bae2b9c5f1860f1496057c16f85350b6600c450784ad144a01143c14149800e118209ac565025b04b455b8216824f04d41c1812702923bf429a82b8829314d450383430f0e248c5ae800714fe03dc3b480f2828b166427886092236159209ac383028a03fc09a8efd0d0e090209ac383024e05140a48343026a2a2430a89890f0e248c5c48b5d007e142c0ed8e8d1786293422687e310ee0b8c35081851d52192a09ac34307061e1c491892912422dfc5c48b5d15be2cf45e58e8d023604d407f8241143d05260038a95150e185434383430f0e248c49489211712142c56f8b3d029221dc2798112829318545dd814901ee2d6407941498292087c0a58c4e8293001c30a8985144a40740fb4145824e0e0c6de80e7028a1a1c0de4145807a1e1c491892912422dfc5c48b5d15be2cf45e58e8d0a6a282409ac61517763b2422d41278706049a099c9570899049e0038a33041a242451d8a3112c228e479280f701e6049c15f812f0af21e1c4d18923125224843798b5d15be2cf45dd8b591892227a093c007147215e4106841104863df2092c3a3186e26e208dc68d03ba101c4918b8916ba21ec2858e8d178637ac185844d0d421862079c5990a5103be1ac80f281cf001c45540b38b322aaa058c00714fe104455640918a6a27ea037c68915f6042a031c5c30e4a2cfa018c4f303ba1a3430b8c54801713e427d874d0dea0a9400584b080470b0c59988b080370f0400d401f9c161e0200ec56d0ac9006e130856502660052003c9c1000d00360eb8306801716f414140078036007c00586fd000e0034018818b055a05cc0b285bf0a66050407b91130eee042c00181b109aa0cfc1798023003a03b2011c18703ba008c4a3894511de102a011c68903ba13ac2798b590f76399c1cf895707a2039c3ff833b109e008c4294031801a001c00586fd003e006c80281092226000c2af82f30062007631486a5024a0072018c26f01ee0424474824b1dfa0d8c491892912422e245b58b3d17962d6401885bf16ae14c414382b307a228ac5298a1714aa1ca4340833b10020804011900680632e245288a2f14da286c0778a6e803b398c31490251f050036175801f003609bc084835501ee371c83d8780800f002c0038bc7006218a437e8fd1040e0d7c39a86e106460c9c0ab8e10800f002c00f801b00de062c156817301da00c426a83d7000e05944ee8141003a054c006404b8eee06c2006c03109aa0e5c16f82ad07ae003408587bb0c2a02c44a2401d80de007c0c582ad001600c426a83d7003605cc003816513ba0722006c03100961352003c00b00621bf4175801d067a003403185a1029a04d400387810782383c8378d7c803b01bc00582ad006213541eb801f03161bf405987bb129a) (ReplayFast.packedGroup 6 0x438c53c8a3112ea007468a8cd314f61044058893b126624fc4828b3d0ff61b146f68d0d1b7212fc34085cb08ee15240688842803b001c017800514fe411400585ef1502438c53c8a3109fe007444b89451bda36e40258957119614e40d2800714fe25d452190a905be013e3c781031f9d012e2f784830b3200cc2b2812d215100760038005001628c453f803f034a290a009c787167e3df4491853f2121002e003800514fe438c5369045001615cc0098b608017001c0028a7f208a438c5188a6d0016004e77e80118eee04e2005c00714fe2a045b0800b0ada0c940808a428017001c53f8a811a2a29ec2088b3f0b8a018a002c00721c6007400284cb00162a1c5378573002e10445bc89a3141217d4009400b800e001400b86150d0e0644265801d21c600bc27f8787124624a44968b8910f62b7c3fd8bcb002229d4546815f0e0e1dec00583ab033216a418383fd03ba075c0ce82d28017001c26586870f0e185400b815f12462e245468707125a1fec4948adf102221d443d80850d0e0e5c60385a903ae002c3f587210dd2134a008cb5d082234444078a70800b0074871800514de28cc0088efd0096248c3bb82928097001c5438b5d007e2fec5568a450ada15cc08084108023001c54383ad16c2026c1978a1e800b001c00e90e3005e1a1c3c3892317122d745e58005152a28ec53b803f17f60a44526856d0ae604b42b283c1000e248c54a803f119a2932002c0070d0e1e1c4908b3d12522b7c4918b5d171218540028a39145e04d414c8bdf15dd0016003804b14ea0014343878712422cf44948adf166218545dd82990cf22194341888d0d0224b43fd892310f62e2402780510756066462d81dd17da38fc18386f701a210045fe40058d0e1e1c4908b3d12522b7c598861517760a64341881f125a1fec491887b171213fc00283a903be3ddc7798c1305c6238413e40058d0e1e1c4908b3d12522b7c598861517760a64341881f124621ec27f853702f60014065801082f7001c50786870f0e248459e892915be2cc430a8bbb0d06207c340892b124613fc0bd877b0daa0d1c6398b5482f711745c4887705c60344327841f153e125c21e840e809705ec3438787124621ec1da8b6100b60774025417b8d0e1e1c4918b5d0c2a2e2409a8921167a24a456f8b7f15de0f6c426416b8b361bfc12f414f8782120425b4101803604b446640a1800e2a1c5dd86811096182c45b8a8d2032455432a8c1a803b180c0038101003a438c01780a10d0e1e1c4918b8916ba2f2c0a78a3b007e0a445fd8a4d0ada05ac09681cf0aca450c2e686a3002905ae343878712462d7455686f1007e29341d68615171204d443d8d2909a618340eb87eb10ee0c141458ca7065a055e8a186a2829f087c02dc6870f0e248459e892915be2cc44918ec90c2a2e245ae8135125a1fec0a7816b07b6312c329805a829f1a1c30a8bbb16622bbc03983b110da2b945b040a1805e0284092c4830249028687181011512053c44b8a33075a25146dc801d043e00bc05086b7034a03e2050c3ad0bde13fc2088a8301422ab20a7d0e314660eb45ae8c15150600fc0d28a44826b1bcc3cc82810c910456343878712422cf44948adf124604541d38f8e822b2d741d286870c2a2eec764889f0f262be2080c00721c62a1c3438a95003a087c0178031000e1a1c3c38921167a24a456f8923147204042418599026a053a080c0070d6e18543438bbb166221cc43d8a3916b201cc42f81a5022900c60038a950f0e24a456f901902f6250459f401d82ae00c48718efd005e04c44918b8916ba21ec00e8751144d007601881570202438c098892316ba3a3477e8b89179624b43fd8921167a24a456f803f005e06f40e38a15003a0eb46dc8aee838f2d7443d8b890ea106f650f809b17f5055e0808157034a28a20d4c78712422cf44ab844d07623e3a0d2c00705e6329c79c9143002a23341f1826b071604344da88bf02b203cc2428ede82af00c451d90e312123bf4519878712522b7c4908b3d17763fd4509892317122fac49687fb12c2040435b836921e242dc1eb8db918961cb2080c03121c617bc01784ff02ae04020cec7eb10d105d6241814482af10446698efd026230bc491895d101e2882080c41121c63bf451d8a33146a284c799878716762cfc0e38923124208141018b8916ba204459e8f7112361e6458087b906da0c82018c00721c62a1c30a8a95203a289451c8efd0bde00bc27f81310d5e248c4948921125a2e2443d8b6b15be2cf43fd8031000e1adc5438a25203a38fc24e861517762cc43728a390bde13fc0ab8a4b02022d642418599042e1592080c60b121a1bdc1d482d104fa3bcc08d81010465055e003898502ae37444044031800e2a1c5c48e3f093a185454a8bbb166240645468b3f0f7235840ba80310b9505a616f8b4e82bf001c4908c370109055e1d08818822b001c52590a70229053e00389851496429c16f839702d2324c6a48b7b04562cd46dc83f7054e131c43282d3009e014c7748e4f07e5051e36e85e50eda0ad40d440a395aa3ee2031c00714fe1e1c4918b5d0f320ecc4908b3d10223df42c4858712ea018c18e834908f2234a050c0a1127223bc43e80c481432ab44998b3d16b20eb449c887d0cf624fc3fd893b120a185c050883d10ca028c62d805108de))) (q (ReplayFast.packedGroup 6 0x27f40d385ed086a0842016d0f10006166400685ef00860134016878700a600fc02a8897128a2a0c50f90e1059e00ca016c923125224845ae887b005a00fc49a8adf167a2f0c1c38a45142a291c6f6868b1101013602180030b320d940a281210a52164c2cb81ff1c1e12da021d0f10006166400686b700861e1c0268053007e225c4a280551b7203e202ac68b142e25bc0484053948a09b450a404d800a013400140339b7200ca026c4f10d4a1bec7d0862900ca329c8a1806c8087000c4918b5d005a04cc879400d8006022c002400380060c340028f5f000700340268003008605fc0b282ad0316042c0b984d50b0608ec02b8bfb030600041f4893b05e618745e98c790fea24141e885bb1cd21b14127846d0716071c2b14043801a40140268003001a001431d805300aa29bc51780c112e2290450d83ad04da1a2c5b08923125224842c6857916ba2b7c59e8aad1bda22040218a7080ab001431d800d009a14c40294043825a23340a7804280a728ac0a1896914a2295450b83ad04da1a2c4918921125a2d845ae8b3d0ff616242c385f10bee2ab4686827d11f90136006810880870bcc466801b002a071c1f2838c805b050c01f8a3c801b00340168004805f0bcc65c89f10c5611040f783b6805b10dc3528e291e9a074c4ca80e10c5607ba00ec59f00cd00360c080050d4e10dc70e80951596010c71680670f0608f4730400b8a6e05ea002c0050c06002a002c00d000a0ab4005816501da05fc0c3823b003a014c26a400d801600bc002804d01da042c34482ad02ca05fc037823b005a00040c183e9038a2ab457f8939126624fc477887d167a1fec0628db90f6e260c25f805505c20032016c165055a06c4037802d09a901be0bf818707460072026c0050016061c0bf80ed02ca0ab411d801d09aa0134029c2f322fa020c65382670102005410d8be703750136002818702fe03b40b282ad0476007426a800b005e01340d88ce7034a0002026c18702fe03b400e84d5024a042c2f784ff030a0504016800103060fa409f8cc1101e064c57f81c503ae251423a80da805b329c8a1815722ea415c00a852509a22c1200ec2df007e0f5c44b89450f763b6c3dc889b1b72131c15381dd03be3b62005c005031605fc00584cb0ae605940768187005e13fc00b800106ce05344cd8e79127e13ec27c87fb04763b4c5d481dd03be0132005c00b030200140bf823b055a03b4017801d005a25145ae81950f3100b6017800501da0ab40c0800b003a0ab40c58165020213540169067014606c47e4806e805b1994342862f1cb601bc0e5401d82fe08ec0c58165030e13fc0858689005a251c4a2894d10fa2d743fd8e8d13aa34ac3cc801d0ba219044338823060e0c3c62d82e311c100b60c582990216022434486150d0a05fc11d816509fe04040d58aad127223bc016818307d245544c18aff15fa0f6458486830c9a21640ef81d704b100b60b2818b020213540d880530b7616fc0b5812d0aca12dc2cf835f156e019c8458ea705b20f44016876c80a705940bf8aad127e1fec49e88e7127223bc0c5810109aa0a640d8823b0f760acc03b83d110ca0bcc3bb8141041a066c62d805303be12e43268c190bf106ae08084d502fe061c0d5800080170604002817f0476062c00581c9128a06d20e4cb5d040e444c0c141b5800a062c0c0800b055a0594076817f02021354889800119ce06c483380a38d361eec3db83d10e3a3be48b981b508a2086c051410182fe00fc1eb8d49112e20940e4400b800a05fc11d82ad02ca03b401784ff0216002c1b481010002060c1f48217155a33044f38aff15fa24e449981d7189a2cf459883211a1904060bf823b02ca08d44a28b5d17f615b42b98100846b0ab40bf8089053208d46738aad198206c449c893f03be31343fd8b310cf221941698c5b1db6066c1e8814105e63d9a11ac2ad02fe061c0d5c1ab0b7616fc0b5812d0aca12dc2cf835f0902019c84582671d4d06ae37886f30dca0a640448f2f0f6e01dc2a386830e3a113400e81ab127e137c3fd8bd6803b3a344ea8d2b08b9002e0b2817f09aa002c373801c832b444c0004007800e0652119c0070a7908b600385b28457001c1214057800e015a111c0070bd500660038018842f001c19441c5800e0712106c0071951081e00383c6840b001c7fd41f7800e0ce20f9c007205d076e0038f9483b3001c80c41cf800e429a0e6c007208d071e0038d44837b001c4c2419d800e2a320c0c007030105fe003817e8333001c51c417b800e283a0a1c00714b5032e0038a868183001c53a40bb800e2a52058c0070b71026e00383cc810b001c38d4073800e29fa031c007144901760038a4a8097343465689451d4a343a00ec61505be00fc1d1891711ee25146608bbb18362cc41c081d71631002e003861502ca05fc0c384d505be00fc1d188f7128a2eec59883810d0201cc341882110be002c00e87990592330449c893304ee21844428f9f02861b5200ec3a305be1bcc0088d2b0b1224cc6d88ba9110a050c558400b800e05fc0b284d50746061c00580110f320b2466089390176077c477864e80231bcc471400b87460b7c2c480c11b6100168718005005e002c00887d709e20172008c007002e28c453f8411155a24e45bf801106c5002e003800514fe411400585ef1502) (q (ReplayFast.packedGroup 6 0x42c30e817f04761c2c7698e4702e5009600180250fae175c032808389e20ac4591817d1ec901960018b9f004b00140018a97004a088c012806504dd02062b98a5080ef1a9471484371c3a058c23584ed0465019601280050006005c26580190626248c3c381bf0d0a38a47a68a1d02c61dfc315862d0882273c1198335047e07ba012c0030322005c265800500321ddc012819d0196017403183970c3a0b7c345826d02be2b8c27980b71c52050a012c7770006005c00c819109960014189892300a61e1c342802516a643a2012c6850d16286c5a98024804f050c29880c0804b0e8c2b9853103c62d82006c25706f6153c3654003801a000c01285d91555003e1f2800e804b18f4002400d801a0014012802702fe0594156823b1686013e085818702fe060c00083e90c3a2ab449d8933120a2cf473487210d8a2d646868983055611dc29f868101a223fa022c3610f6d00fe30e892312422d744088b3d0f2e1b1429f8d0c804f000c6538026806b14d401f40338dca3df2013c027151202ec51d83ad001a000c002808b14ba15e429a8b61012a2842013c02506d2003400180050116009c4b08199146628ac2bc84f30066284c345826d16c23df44918921075e0ec44628875167a37b47338b5903521a0c24e8497105e3b1c28a403380060014045802714563c941b28002804f000c002808b0d4a13c4012800d004e070c01981bb007611a42238443006a005201fc68b13f500d655c8abe8067022c01980e7028500ce019821f006a15e429a8a0b075a1da438f893912661a7c43e8c4d167a0f641ed803e806b022c1d68a010066295c0c98969043e0da401a829f160e21f46268e75007e25144a68b5d10ea1fec6948bfb155a43442be895111e2149c416867910da048c2e38c5b0ab2040c34a403f9cce343434085bb1096149421e81ad170900d635284f1002a45d4450844709ca01942158753057a1372019c6a509e218a437d808322863e8436d876f002a134411e8468804f000c002808b0d4a00940068027019629542bc84f30ed224cc43882f301ee37f400a83e30a560cec4b78443058a085415b85bb0bfe154c56581190199009e002800306ca009401380630d160bcc07b8dfd002a0f8c19d896f04020b142dd862303e5009e0028003001a0d9407f808b004a17bc01380330f0e1a2c3b48933167a0bcc07b8dfd002a0f8c19d896f058a16ec3118b70806715e44918b5d17f5009e4b48a17075a1a2c1368b6112462484496857d10f62cf43fd8ded16b2046c0d44025800617bc002802502ca0ab4085803309a90096013800d000600140128a89017628ec52690ad21e200fc491826d144e022c52e81710af2068407a8045022236c2012c025004e000c002808b028614d47f0817a804b01dc006800321e200941eb800509e21a940458a2b0af23bbc87a893f0e3a3ccc3fd86fb12fe0fd2012c077004e059c006800321e217bc002808b009e009401f8945112e0b7c8788a5521c203e42bc870b19261b0c4374025807e251416f912b1cce180446785390af23bbc6d88939127a009401a4077801a02040014027804e1354002800302ca042c15685ef0067022c0198172804f000c002808b00ee15b40068027151202ec51d8a4d215a29741d18d8d0e16074430e8083151d009e001800501161a9403b800d004e06f40cc80cb00ba050c16f84f3039e0e5c04483f707ea14d40c782cb02f602443458063189e0114223844305ee00541168163031208240f48246812313cc16f878715c6248c49080bf1ae2370459e86210e9a1fa2013c003000a022c03b856d001a009c5198a2b21e22d843458a130a6a0d944fe4027800a022c2f7808105be00fc1d18c7f1b1a36c44a28939126624f40e88027110a020c46085c9009e171c01a8a551506438438590f50d8605a201ac03f128a44ac01a8680809f03fc29a804e806b227441383a305be00d429c80ab0e1618840d940838d4a12ea040c005011602048b7405596ba2cf43fd8055196101de0018005011613c40068083147606645148a2b21e215e41eb8e9300ee3cc2041c0050006022c006808302e20014045916f05be0244878803f0386248c3c3804f0af21c2c33390f4809f00fc44b82df12d228041eb804e81070014001808b001a020c54480bb149a29742bc8dbf012b1a2c1b28a2681070014001808b001a020416f809121e200fc04189450c2618a43858c95217d024616f808b0d4a13c406581cf02860e5c2798089166a0fdc165818f0c1216ec6c5819d0df6450c2ff4089913222545bf8861167a1e1c3338c928107000c0068005010200fc4a28de30d4a13c430481a3159608740f689f681030014045805d148a28f4878857916c21a2c1b28a1480ef16ec8b6400d800602cc006406f96ba20443cb86c50ada05da036c5990a6a25bc508404d94aa166429a8838801b000c002816f001900b6026869e801b0034001802d022605c2016c00d000617bc0168165021605cc26a803382fe00fc4a2889707460b7c0c380c7100e0f5c6498db907ee2dec39580e4805b0034001802d006501564f6898311f900ce2cc81430a6a25bc0bd402d800613c42cc800d21e200b45158a3314520f5c0198f33146a43d4026c96b0ada45b2019ca29000600cc509868b008704cc6df4033800a18a427885990a6a) (ReplayFast.packedGroup 6 0x1a143458051144d008e001808f144e1a2c6df8573011629da002c003005a002c0028a4500f6022c52a85791b7e1a1429a805103822822002c02d0016008c0198037000a1e1c136868500a240ec50b857921e9014600182eb03ea0d4c7948b130212058406c8f1100e231044f28ca7008737f404940378006002c0198a3d006e07d458986a701b23f7a019c003004600b4005808f00661b4c002826d0116286a002c3d712462484496804316ba2cf43fd8cb116da399c4c18005225627b424f8c42806700b44b290ef148e014c50a8929007e1a2c56f86ef0dda3f0c0d44023800600b4005863b0d6e18a437d8bc5006600dc028878704da1a1450b865d0a6a008c4fd405187ae0e74491892d00862d743fd8eef19622db44b48050806f00b44b28a3d00a628542bc84f3124624845bf868b16c23df44628b3d075e0ec47338b591bda06a43008ac5093a20cc04f8122806736ec005402d806600dc016806d14b901361ea8af6805b00dc019804d006e17bc005806500b61a2c00180650b3213c4079844100d62854510903b073a0f5c016405b801618ec3c3892912422b7c59e88c100b6187460d898317760aba02dd0a3148e25f402d40378066401403d80330016019405186850d16157c01b8003038227ec50b8a1b0b06336a01bc00303ea3ca4589866f03b6198c0e6816101c602c401b40a380160194019878712422cf446085bb027901ee52290e100f629ba019c00b00660246342807880cb18a403240798b1e000a019c0330015019664c80028067000c21b8e1d1c5201944e5856d00650176173869080b71e1c6df8923124224b40218b5d167a1fec658898300a327b424f88fc80870f5c625402b8d92000a005c04300e6032c34386150016050c05d805d037a00ac3c38923125224845c48adf167a44ac5dd81cf192607640288f710842015427980050c36101443b4055822602440a28597156d0146027807301961a1c3c38921167a324c0ec89830c2a24a456f8bbb225624b43fd8923118a2e240a181bd13da028c279800512ae186c43b8683103a241c173874d0dee1084028849b0191010e001802b0016010c53c8a81148625d48548a5300aa3bf43238e3880ab1e1c6df8923124224b4625858b00a9010e015800b00b62a2452e8a4d0d0e010a02dc02b0016016c4bc8a4521c2295403c8efd0a6a090203cc39d0f0e36fc4918921125a312c2c58b5d167a1fec1d28d49192636e458883f480b700ac2f786870f0e248c5c48ec9179601e408a805b082204542f786870f0e248c764805b01471b94048cca7024203cc8a1844708863e1c07d40798c2a1a1c3c3892915be248459e8ff512462e245ae813517963b24015800b147a06a40898fde80b71a1c3c38923171218545ae813512423df43cc8f71074e26ac210844d0a0e047a015c00b004e002c0488efd0262248c5c48b5d179600ac02d8079000624a456f855f022a05e413740918016042203cca4d040a36fa02dd01120ed00ae53782f10731002e005805b1dfa00ac039806300ba01e400180cb0c2a02ec0de82390f0e248c494892115be2cf45988bbb000a1a046a48c930b761c740ec85250a522adc21e866d04061fac43b82e706a20ffc07d86371bf6025a015c00300b63bf43c3892317122f2c5ae800b0472329c03c8091151229345408a270c2a2fac6df8cb1045e15b42bf857d0dca450c28e851909a6107471f81d50fd621dc173802b07fe035c04b84331e72098c24286de8123002c03c805b1dfa1e1c4918b89179624b43fd8921167a2d74048839d014636fa048cefd12462e245e58921167a24a456f8a45142a290c7648ff517d606a203cc4830122147202dc00b00b6032c05d800300e61a1c3c3892915be18544908b3d17760174895892d0ff608e4050821f21b60e540e7809b1b720fd413980788143000c0f881e71e9e0a6a02dc0030016016c0508239194e0d4c0558685012e13c479c81f119ca005483e81e501ad02ae027821f0f0e248c4908b8916ba21cc5e580ab15122a0430a8135073a2db42b6857f0afa146420e864b0cee0b9430d81af0a8a0dea055c92d0ff6248459e892316ba0e745b680a399620f5c1fa83f70afe15f44f6845d0fd1016e10f805a8143049400540918b32329c81a856480cb166c5c0400b80ca032c05d80730182185434387871252248456f8b3d1662024404a800a812302ec02e878712422cf41c0892915be248c408821f01120282032c0911dfa02540328512812b000c0118fd68123087c02d80030492096c032408980060d4c17589b50f023a2470a825d01f616d405a815901350196001839d0f0e2d84491856d16ba147428c8cb108523854208405b948a2594526805b1485013e17e8002807b15f42bf844d0fe2215c86a40258b3208c40c6819e800b0f7c57c4003800600143328149004a05941bc833f06821c743978737122606c40e5814100020ab47ea83e51e2e1352012c003000a35b4078803c800b000c0028191004a1f5c1a183411ef20502012c003000a0644125833f03620d0406a8140800b000c002802502fe0594156823b02ba0d040278113028100960028003025e0d0c1154005800600140b28025000a05940a98002804b0d040a040058496000e00280250c4e3cec0014025800600142658191004a005c0a680010306)))) (q (q (ReplayFast.packedGroup 6 0x26401584ff000601940648003000a00a43c3892316ba23142bc84f31082312429a8027141200bc505402980ce32e44f8862b0882177c05a80ad017601ac014401b8df618a44af80b3025a049c016801b078212dc2528078805f1c7c017403180c21a9c06284ab159601cc03e402b80261e1c4948adf000600140158a5514ba32548158b3f0cd216ec21e8c67197100ae0158002805f248459e892915be37b4440803e8057009c047803b000a00bc045807680270194001c003004e05ec02e80130056011a009c0030026009c0028031011a088a018c027000605ec1a78030808f000c01240138026000c01380c10445009601382228027007400240038026009c04f80250822009c02391051efa15b4009800500ce000c28e404783fa004a012c005008e004e029801300be025a009c097004a334c2088081004e44140658012812f00942088081012e009c13781450ada44144d140c9804e41a204bc02519a610440408027220a05d401380cb0271009604b802500bf0204013910500be2d844d182850262248c5c48bcb12422cf44948adf0762018c04d80c920d1026e01381c280c7009c3ad405f80be4432012c005025a0334012806304ca026a066c027012e09ba064cb5915dd0306050802701633a2406040978102001400e802700ce3a2408689b503de024e05a812b01810076033816b025a01e4566809b0036099400e40818102001402d8d8900ce003c01386e304dd020602980b100a2334c064801300b60202009ccd3004e2a0453d901f0126004a040c027000a019c0658d550426020404b88f7128a306c652898281973df43c3856d12460a3c28c40c9800a02fe033805b001e36241e086d880ff3d3c03f40b188220146002801f80ce016c0288cb9021a18d405f833501620dfa001c01f0005031e1348002818b043c00140c181d2000a05fc25d000502ee1298002800f001c00140b3978a000a058ce15000502b62578002811f023c00140ab81ae000a051c7410005028611c8002813f02b4001409ba276000a04ccfb50005025e1b58002810725dc001407d8952000a03ccf090005013e027883480eb013c174407381be000a035c315000501a602781e080cf0bb400140638772000a030c1f50005016e1a98002804f009c029c01700320012016c00303020bb4314812d12be01e408b83c10dae12da013c027005a0012020ca170d162952016c003013240940fc402780c2014c0138005005a000c002805b00a601cc020807500c639ac4908b3d017603045ab83d10e81014e0298061800a010e001835505da22c46d380f7001e010a02fcefd0af215f44b48a1714a6020c52a809d09d606a2016c0031fae278c14b83bb0059014e020800500a62a0432b892316ba4014030805a80a7010402f805280c3000c06e851d153215b4219899b1e1208cc254806102b634c40fd405f8006001403380690d3201f402f406980d6000c1aa800505da369c6c283d1082242645e989a30e3e025a033c00306aa3ec400240538082014a02fc13707ca1ad2029c00306aa001402d82ed061a369c02f80532085016e00180dd1e2a147c2cf859b0852019c25481eb0bbe19ca020c003000a0bb43bb80690081014600181e705f1008e011826e800b001402d9105067a0144036c00305d628744e78abd1f6e1c8c19a405b8042014600182eb00a2001419e81fd220a369c161912f19e603dc5b1805a8083000c62786b300810146002806d00a201c48824097869a287a041c34d142d01c65c7800280a3000c036800500a20d3c323817a80a3000c041806d05d6001419e8647012e1a9c0288f2903ea2c4c4fc8071088207340ed8161041e43b403389eb08b2093204bc003000a01b43238081012e000c002806d0c8e35540408083013600146aa821f069e27fc5038a0107ae0e7430a85790d3e1e6c3858e930e5224e417285bb0b9231346598b548137000c00286470102000c3238ca702420154371843d042627bc7db40978d0e024e1a78a06810701b4002833d00f502061a78a0880ff000c36482390416079c04b82d9048901ee00182eb194e08e4050831901360b64122820b041e0cb203ac34d00c501b6036807480f31a940a340758006001409d910480db001403a834f0212000c0bd82eb00d901d60848003011e000c1758005011210440368213069e282450889ff0e3e3c5a036c1b90005017629a8142807b15fc2be844d00ba00f2035c5790101016e00187411162086404980cf20f1014e23f896e805b000c7a784c500cd00ae00181fd05d613c434c802d007601d45f2844900563d3c28b8e031ec61e0433a876e8057000c17584f10d3200ac319821901d644f44ac86090cfa2fc2016c0031ebe0bac34c80ef005900168718004805b03741aa87051261002e08e857b073634f2002c005005a002c1118005800a00860108002805b008c002400b805a0014011802d00161a9403c826e80a33fdc001403780fe000a016c003001619bc35281c10005008e2eb87d70105002e00280170c06000c00284cb00163bf475f868701a5002e20887871efa248c2b98b5d045e2902002c0050176073c005802d0176032c01180338d4e0142016c0050176073c00580030176032c047802380c609b44908b3d130601940ce4005805a002c0028a89149a008c52e85791b7e) (q (ReplayFast.packedGroup 5 0xaa012c05b194e3624371401f800a000c00e85ef0016019c08580ed0c2a0ab42cc8127004a060c00083e907a20f6c1ec806f11ee251468685cb09862eec5c28689040206c402d8332803b000c00280ed031600742b982ad0b7e004c02b800b0022019c08689b51d1202ac049401d800a000c0088141003e06c41a580ed055a042c275809d0d12062c0058369003a000c002800f021603b430a82ad030600041f4802707b6064c2e28bd302a2012c2c380fc804f000c00282ad07d200040c1810b01da1854013899b002624e449d85c311de24143418c7b0d8a221c4b34027800a003c2c485870a4e117442f86830b86012a00fc003000a062c00580ed055a009c2b985bf0026007c02b401d803a015a013c0bf00150046005804300210096001800502161664093818300020fa44c1806f128900460028003031603b43bb809502e6015c2c18d6f0025002e0018005001e009c0a080ed055a042c00581b1013a1a2401284d5002a0f5c1ce8615002205cc0a5802d0af23bbc0fb8e93127e1ca42e487fb102500b6001802e8023000c002800f02820d2c07682ad09d61a2435b84d507ae0e7430a8175005a07dc7498b6d1e621ca42dd85c9127224fc0cb85250d0623bc62687fb002210f41fa8649044219b2016c00f000a0d2c275809d07ae0e7430a856d0afe15f428c844d09a610744ab8947128a252c4a688ef10e61fec71f804d03aa204c3f580af0079009e03880248017000c01684d5002a042c076821f004e05040058025000613c40a286b30ada08c40fb870105b230e2017c02509aa015400a400b800a003c0018173055a13541eb839d0c2a1c2c2bc84f31dde0b9c17281f71d2624e449f87290e56172446387fb00161a043418049108a004421080590a2a01a4082827a805b0d940124027804e0092015c1971e61009e02d807a804b000c007800509aa005415683d7073a042c07686150316015c04481b10d12027427580950282089c811819b0696226444b8f3111de2d7424d87f8802b000c00282ad00020fa478b401380060014156818307d231da007c003030d00160bf8003a1c6004c00280030082009c01a809a800b003c05680048027003c0488002801f003c00180630d0e026a007c0031dfa1a14013800500ce003c00a87d709e22e0c66e80790bb6422430783eb22360e32007c0130006003c77e40158006009c146400f80061a14002806700b6003c041807f1b1200540c084e71e6e136c3b580870109004e00180511df9000e00980050032009c015817b00ba000c0458025005700b40158003004e00cc882402d8056000c013800500624412015c0270006) (ReplayFast.packedGroup 4 0x2414390893f0ff624cc4388885127220a447780ed001606c404a86891cde050463d81d50696066c63a891f083a05b43408229104e22943f5851f164e02dc2ab80a5020d002e004805b00d900260018005002600540b9857909e600441b480090c760ab4085800b030600041f4861d008a3d0c5e982250b92171c49c893b07a20f64463890501461a0430086c70d8a050445281b708de11dc03a80bd084a145200ac005000600241568013002a00041f48c790116062a00acdbb0011004e0048011003600a2008c00309aa0054005c0650013000c0058369021603b415680110282007c01281b1002605cc00780050c2a1a242798579003a052c1a584eb013a00ac013845d089a134c341882d115e255c2e48947128a21845ae88751c6200e4053804f0012330c23d402b801e001404e861507b605543418681127224fc22e88ad189a21841d881970186205405380a9009d00767338729128e25146268875025219a2009c005000603b4156810b004a06c4275809d0d12007c00e8011001602840018005001e0da408580ed0c2a0ab4058818300020fa4009857f0afa00ac22685c910ae012a009c003000a060c07682ad0216266c00989390b76313487b402b800a003c2bf857d08ba113434188570b8e012a012c01d004a002a013c0050762))) (q (ReplayFast.packedGroup 2 0x24ec499893f120a221443887fb0e42390463a891f02da1a0416880110ef600343f54011801e000c008801308ee23c408e881506f602e41f840138aae0dcc365401180060b9c1728371009211dc2ab400b801200840048023000600140078009002e006426a839d09fe0004265810b0306062c2b987971276) (q (ReplayFast.packedGroup 1 0x400580370045000600180090016132c003814100060014007818b0336002c0638009099615cc0858017030618740008019011e13540d8879d073a) (ReplayFast.packedGroup 0 0x438c00486030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2451234 : (runProg 6 (evenMask 217) (s2451234,get4 s2451234 0) p2451234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h64 h91 h96 h100 h105 h107 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2451234 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z4021,Z898,Z898⟩,(R u1 Z1644 1),Z2470⟩,⟨⟨(R u71 Z311 71),Z3569,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4152,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1892,(R Z2645 u123 123)⟩,⟨⟨Z538,Z3803,Z538,Z538⟩,Z1274,(R u44 Z2118 44),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z723 71),Z3933,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1459,Z2340,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z35,Z3415,Z35,Z35⟩,⟨Z952,Z4043,Z952,Z952⟩,Z1701,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z376 1),Z3632,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1113 7),(R u70 Z1935 70),(R u100 Z2683 100)⟩,⟨⟨Z599,Z3858,Z599,Z599⟩,(R Z1321 u122 122),(R (R Z2168 u105 105) u122 122),Z2818⟩,⟨⟨Z772,Z3952,Z772,Z772⟩,Z1487,Z2363,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3472,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z992,Z4082,Z992,Z992⟩,(R (R Z1768 u36 36) u43 43),Z2554⟩,⟨⟨Z433,Z3701,Z433,Z433⟩,(R u71 Z1152 71),(R u7 Z1974 7),Z2710⟩,⟨⟨(R u6 Z635 6),Z3880,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1387 32),Z2280,Z2843⟩,⟨⟨(R u65 Z826 65),Z3976,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1517,Z2386,Z3245⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3531,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z4133,Z1035,Z1035⟩,(R u100 Z1837 100),(R Z2592 u122 122)⟩,⟨⟨Z468,Z3757,Z468,Z468⟩,(R u57 Z1225 57),(R (R Z2034 u36 36) u56 56),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3907,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,Z2317,(R u120 Z2897 120)⟩,⟨⟨Z866,Z4000,Z866,Z866⟩,(R Z1560 u27 27),(R u107 Z2420 107),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z4026,Z925,Z925⟩,(R u1 Z1653 1),(R Z2483 u108 108)⟩,⟨⟨Z315,Z3593,Z315,Z315⟩,⟨(R u70 Z1086 70),Z4157,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1902 u69 69),Z2651⟩,⟨⟨Z554,Z3811,Z554,Z554⟩,(R Z1292 u58 58),Z2124,Z2787⟩,⟨⟨(R u71 Z730 71),Z3937,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,Z2345,Z3096⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3434,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z963,Z4049,Z963,Z963⟩,(R u100 Z1721 100),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z386 1),Z3642,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1122 7),(R u70 Z1944 70),(R u100 Z2687 100)⟩,⟨⟨Z610,Z3862,Z610,Z610⟩,(R u91 Z1353 91),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2823⟩,⟨⟨(R Z790 u96 96),Z3962,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1492 32),Z2368,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3500,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z4087,Z1001,Z1001⟩,(R u100 Z1778 100),(R Z2563 u58 58)⟩,⟨⟨Z442,Z3713,Z442,Z442⟩,Z1158,(R u71 Z1988 71),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3884,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,Z2287,Z2847⟩,⟨⟨(R u65 Z834 65),Z3980,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1529 u96 96),Z2398,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3547,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z4138,Z1043,Z1043⟩,(R (R u100 Z1850 100) u108 108),(R Z2615 u59 59)⟩,⟨⟨Z474,Z3763,Z474,Z474⟩,(R Z1237 u27 27),(R u120 Z2045 120),Z2759⟩,⟨⟨(R u7 Z688 7),Z3917,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R (R Z2327 u105 105) u125 125),(R u120 Z2903 120)⟩,⟨⟨Z875,Z4004,Z875,Z875⟩,Z1575,(R u107 Z2425 107),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z4031,Z931,Z931⟩,(R u65 Z1670 65),(R Z2487 u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3611,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4165,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1909 6),Z2675⟩,⟨⟨(R Z575 u108 108),Z3824,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1303,(R u44 Z2132 44),(R u120 Z2792 120)⟩,⟨⟨(R u32 Z742 32),Z3942,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1479 u125 125),Z2355,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3445,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z976,Z4056,Z976,Z976⟩,Z1727,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z402 65),Z3663,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1129 7),(R u70 Z1951 70),(R u120 Z2691 120)⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,(R u91 Z1365 91),(R u44 Z2235 44),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z802 1),Z3966,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1497 32),Z2374,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3510,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1013,Z4115,Z1013,Z1013⟩,(R u107 Z1786 107),Z2570⟩,⟨⟨Z451,Z3733,Z451,Z451⟩,(R u32 Z1174 32),(R u71 Z1997 71),Z2732⟩,⟨⟨(R u6 Z653 6),Z3898,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1395,(R Z2297 u61 61),(R u120 Z2886 120)⟩,⟨⟨Z845,Z3984,Z845,Z845⟩,Z1534,Z2411,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3555,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z4142,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1863,Z2623⟩,⟨⟨(R u107 Z504 107),Z3780,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1252 121),(R u120 (R u100 Z2054 100) 120),Z2770⟩,⟨⟨(R u7 Z700 7),Z3923,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,Z2331,(R u120 Z2909 120)⟩,⟨⟨Z882,Z4010,Z882,Z882⟩,(R Z1584 u96 96),(R u44 Z2436 44),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z939 91),Z4039,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1682 65),(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3616,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1102 70),(R u6 Z1921 6),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z580,Z3835,Z580,Z580⟩,(R Z1317 u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2797⟩,⟨⟨(R u32 Z755 32),Z3946,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1483 32),Z2359,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3458,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z985,Z4061,Z985,Z985⟩,Z1736,Z2537⟩,⟨⟨Z422,Z3689,Z422,Z422⟩,(R u71 Z1144 71),(R u7 Z1967 7),Z2703⟩,⟨⟨(R Z628 u69 69),Z3876,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 Z1373 91) u123 123),(R u44 (R (R Z2245 u36 36) u43 43) 44),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z811 1),Z3970,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,Z2381,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3519,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z4120,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1829 100),Z2586⟩,⟨⟨Z459,Z3741,Z459,Z459⟩,(R u120 Z1202 120),(R u71 Z2003 71),Z2745⟩,⟨⟨(R u70 Z667 70),Z3903,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1409 91),(R Z2302 u61 61),(R u120 Z2891 120)⟩,⟨⟨Z856,Z3994,Z856,Z856⟩,(R u32 Z1543 32),(R u107 Z2415 107),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3563,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z4147,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1874 u5 5),Z2639⟩,⟨⟨(R u107 Z513 107),Z3787,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1260 121),(R u57 Z2081 57),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z714 71),Z3927,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1452 u61 61),Z2335,(R u57 Z2927 57)⟩,⟨⟨Z892,Z4014,Z892,Z892⟩,(R (R u32 Z1611 32) u64 64),(R Z2459 u64 64),Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z902,Z4023,Z902,Z902⟩,(R u1 Z1647 1),Z2471⟩,⟨⟨(R u71 Z312 71),Z3570,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4153,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1895,(R Z2646 u123 123)⟩,⟨⟨(R u44 Z540 44),Z3805,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1275,(R u44 Z2119 44),Z2784⟩,⟨⟨(R u71 Z726 71),Z3934,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1460,Z2341,Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3417,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z953,Z4045,Z953,Z953⟩,Z1710,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z377 1),Z3633,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1116 7),(R u70 Z1938 70),(R u120 Z2684 120)⟩,⟨⟨(R Z601 u5 5),Z3859,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1349 91),(R u107 Z2214 107),Z2819⟩,⟨⟨Z778,Z3957,Z778,Z778⟩,Z1488,Z2365,Z3198⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3483,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z997,Z4083,Z997,Z997⟩,(R u107 (R u100 Z1774 100) 107),Z2557⟩,⟨⟨Z434,Z3707,Z434,Z434⟩,(R u71 Z1153 71),(R u7 Z1976 7),Z2713⟩,⟨⟨(R u6 Z638 6),Z3881,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1388 32),Z2281,Z2844⟩,⟨⟨(R u65 Z828 65),Z3977,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,Z2390,Z3246⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3534,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z4134,Z1037,Z1037⟩,(R (R u100 Z1846 100) u108 108),(R Z2593 u122 122)⟩,⟨⟨Z469,Z3758,Z469,Z469⟩,(R u57 Z1226 57),(R u100 Z2038 100),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3908,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,(R (R Z2323 u105 105) u125 125),(R u120 Z2899 120)⟩,⟨⟨Z868,Z4001,Z868,Z868⟩,(R u91 Z1571 91),(R u107 Z2421 107),Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z926 91),Z4027,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1655 1),(R Z2484 u108 108)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3595,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4159,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1903 u69 69),Z2656⟩,⟨⟨Z555,Z3816,Z555,Z555⟩,(R Z1293 u58 58),Z2126,Z2788⟩,⟨⟨(R u71 Z732 71),Z3938,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),Z2346,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z964,Z4052,Z964,Z964⟩,(R u100 Z1722 100),(R u121 Z2522 121)⟩,⟨⟨Z391,Z3644,Z391,Z391⟩,(R u7 Z1124 7),(R u70 Z1946 70),Z2688⟩,⟨⟨Z612,Z3863,Z612,Z612⟩,(R u91 Z1354 91),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2824⟩,⟨⟨Z792,Z3963,Z792,Z792⟩,(R u32 Z1493 32),Z2369,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3501,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,Z4088,Z1002,Z1002⟩,(R u107 (R u100 Z1780 100) 107),(R Z2565 u58 58)⟩,⟨⟨Z443,Z3725,Z443,Z443⟩,Z1163,(R u71 Z1991 71),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3885,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1392 32),Z2289,Z2849⟩,⟨⟨(R u65 Z835 65),Z3981,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1530 u96 96),(R Z2404 u43 43),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3548,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z4139,Z1045,Z1045⟩,(R (R u100 Z1851 100) u108 108),(R Z2616 u59 59)⟩,⟨⟨(R Z496 u43 43),Z3775,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u121 (R u91 Z1246 91) 121),(R u100 Z2048 100),Z2760⟩,⟨⟨(R u7 Z694 7),Z3918,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1429,(R (R Z2328 u105 105) u125 125),(R u120 Z2906 120)⟩,⟨⟨Z876,Z4005,Z876,Z876⟩,Z1576,(R u107 Z2427 107),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z933 91),Z4032,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1673 65),Z2488⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3613,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4166,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1912 6),(R u100 Z2676 100)⟩,⟨⟨(R Z577 u108 108),Z3825,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1306,Z2135,(R u120 Z2793 120)⟩,⟨⟨(R u32 Z745 32),Z3943,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1480 u125 125),Z2356,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,Z4057,Z977,Z977⟩,(R u100 Z1730 100),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z405 65),Z3665,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),Z1952,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z622,Z3873,Z622,Z622⟩,(R (R u91 Z1370 91) u123 123),(R u44 Z2236 44),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z804 1),Z3967,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,Z2377,Z3211⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3512,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1017,Z4116,Z1017,Z1017⟩,(R u107 Z1789 107),Z2573⟩,⟨⟨Z453,Z3735,Z453,Z453⟩,(R Z1186 u56 56),(R u71 Z1999 71),Z2733⟩,⟨⟨Z656,Z3900,Z656,Z656⟩,(R u91 Z1403 91),(R Z2299 u61 61),(R u120 Z2887 120)⟩,⟨⟨Z847,Z3987,Z847,Z847⟩,(R u32 Z1536 32),Z2412,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3557,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4144,Z1057,Z1057⟩,Z1864,Z2624⟩,⟨⟨(R u91 Z506 91),Z3783,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1255 91) 121),(R u57 Z2070 57),Z2771⟩,⟨⟨(R u7 Z701 7),Z3924,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1442,Z2332,(R u120 Z2910 120)⟩,⟨⟨Z884,Z4011,Z884,Z884⟩,(R u32 Z1601 32),Z2439,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3408,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z942 91),Z4040,(R u91 Z942 91),(R u91 Z942 91)⟩,(R Z1687 u105 105),(R u57 Z2497 57)⟩,⟨⟨Z368,Z3619,Z368,Z368⟩,(R u70 Z1103 70),(R u6 Z1923 6),(R u120 Z2680 120)⟩,⟨⟨Z584,Z3837,Z584,Z584⟩,(R Z1318 u122 122),(R (R Z2165 u105 105) u108 108),Z2804⟩,⟨⟨(R u32 Z758 32),Z3947,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1484 32),Z2360,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3467,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z4062,Z986,Z986⟩,Z1744,Z2541⟩,⟨⟨Z424,Z3690,Z424,Z424⟩,(R u71 Z1146 71),(R u7 Z1968 7),Z2704⟩,⟨⟨(R Z630 u69 69),Z3877,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R u91 Z1374 91) u123 123),(R u44 (R (R Z2248 u36 36) u43 43) 44),(R u120 Z2839 120)⟩,⟨⟨Z814,Z3973,Z814,Z814⟩,Z1513,Z2382,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3521,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z4121,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1831 100),(R Z2588 u122 122)⟩,⟨⟨Z460,Z3746,Z460,Z460⟩,(R Z1210 u96 96),(R u71 Z2004 71),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3904,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1410 91),Z2304,(R u120 Z2892 120)⟩,⟨⟨Z858,Z3997,Z858,Z858⟩,(R u32 Z1544 32),Z2416,Z3302⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3564,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4148,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1875 u5 5),(R Z2641 u123 123)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3789,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R u121 Z1261 121),(R u57 Z2083 57),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z717 71),Z3928,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1453 u61 61),Z2336,(R u57 Z2928 57)⟩,⟨⟨Z894,Z4015,Z894,Z894⟩,(R (R u32 Z1612 32) u64 64),Z2463,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z4024,Z905,Z905⟩,(R u1 Z1649 1),Z2475⟩,⟨⟨(R u71 Z313 71),Z3589,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4155,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1900 u69 69),Z2647⟩,⟨⟨(R u44 Z543 44),Z3806,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1277,(R u44 Z2121 44),Z2785⟩,⟨⟨(R u71 Z727 71),Z3935,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,Z2342,(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3418,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z958,Z4046,Z958,Z958⟩,(R Z1715 u36 36),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z379 1),Z3635,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1118 7),(R u70 Z1940 70),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R Z602 u5 5),Z3860,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1350 91),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2820⟩,⟨⟨(R Z786 u96 96),Z3958,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1490,Z2366,Z3200⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3491,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z999,Z4084,Z999,Z999⟩,(R u100 Z1775 100),Z2560⟩,⟨⟨Z437,Z3708,Z437,Z437⟩,(R u71 Z1155 71),(R u7 Z1977 7),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3882,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1389,Z2283,Z2845⟩,⟨⟨(R u65 Z830 65),Z3978,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2392,Z3247⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3545,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z4135,Z1039,Z1039⟩,(R (R u100 Z1847 100) u108 108),Z2594⟩,⟨⟨Z472,Z3759,Z472,Z472⟩,(R u57 Z1234 57),(R u100 Z2042 100),Z2753⟩,⟨⟨(R u70 Z679 70),Z3911,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,(R (R Z2325 u105 105) u125 125),(R u120 Z2900 120)⟩,⟨⟨Z872,Z4002,Z872,Z872⟩,(R u91 Z1572 91),Z2422,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z4029,Z928,Z928⟩,(R u1 Z1659 1),Z2485⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3596,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4160,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1904 u69 69),Z2662⟩,⟨⟨Z561,Z3817,Z561,Z561⟩,(R Z1294 u58 58),(R u44 Z2128 44),(R u120 Z2790 120)⟩,⟨⟨Z735,Z3940,Z735,Z735⟩,(R Z1477 u125 125),Z2348,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3441,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z973,Z4054,Z973,Z973⟩,Z1724,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z396 65),Z3645,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1126 7),(R u70 Z1949 70),(R u100 Z2689 100)⟩,⟨⟨Z616,Z3864,Z616,Z616⟩,(R u91 Z1356 91),(R (R (R u107 Z2221 107) u108 108) u123 123),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z795 1),Z3964,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1494 32),Z2371,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3505,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,Z4089,Z1003,Z1003⟩,(R u107 Z1783 107),(R Z2566 u58 58)⟩,⟨⟨Z448,Z3727,Z448,Z448⟩,Z1164,(R u71 Z1993 71),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3886,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1393 32),Z2291,Z2850⟩,⟨⟨(R u65 Z837 65),Z3982,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1531 u96 96),(R u107 Z2409 107),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3550,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,Z4140,Z1048,Z1048⟩,Z1852,(R Z2618 u59 59)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3776,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,(R u121 Z1249 121),(R u120 (R u100 Z2049 100) 120),Z2761⟩,⟨⟨(R u7 Z695 7),Z3921,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1430,Z2329,(R u120 Z2907 120)⟩,⟨⟨Z878,Z4006,Z878,Z878⟩,(R u91 Z1578 91),Z2432,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z935 91),Z4034,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1676 65),(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3614,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),Z4167,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1914 6),Z2677⟩,⟨⟨(R Z578 u108 108),Z3830,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1307,(R Z2142 u58 58),(R u120 Z2794 120)⟩,⟨⟨(R u32 Z749 32),Z3944,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1481,Z2357,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3452,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z978,Z4058,Z978,Z978⟩,(R u100 Z1731 100),(R u121 Z2531 121)⟩,⟨⟨(R Z417 u105 105),Z3668,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1139 71),Z1958,(R u100 Z2693 100)⟩,⟨⟨Z625,Z3874,Z625,Z625⟩,(R (R u91 Z1371 91) u123 123),(R u44 Z2239 44),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z806 1),Z3968,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1500,Z2379,Z3231⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3515,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z4117,Z1019,Z1019⟩,(R u100 Z1826 100),Z2577⟩,⟨⟨Z454,Z3737,Z454,Z454⟩,(R u120 Z1193 120),(R u71 Z2000 71),Z2738⟩,⟨⟨(R u70 Z661 70),Z3901,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1404 91),(R Z2300 u61 61),(R u120 Z2888 120)⟩,⟨⟨Z849,Z3988,Z849,Z849⟩,(R u32 Z1537 32),(R u107 Z2413 107),Z3296⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3559,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z4145,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1866,Z2632⟩,⟨⟨(R u107 Z507 107),Z3784,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 (R u91 Z1257 91) 121),(R u57 Z2072 57),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z706 7),Z3925,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1450 u61 61),Z2333,(R u120 Z2911 120)⟩,⟨⟨Z886,Z4012,Z886,Z886⟩,(R (R u32 Z1609 32) u64 64),(R u44 Z2442 44),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z4041,Z947,Z947⟩,Z1693,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z370 1),Z3620,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,(R u6 Z1924 6),(R u100 Z2681 100)⟩,⟨⟨Z590,Z3841,Z590,Z590⟩,(R Z1319 u122 122),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2806⟩,⟨⟨Z761,Z3948,Z761,Z761⟩,(R u32 Z1485 32),Z2361,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3469,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,Z4079,Z989,Z989⟩,Z1746,Z2548⟩,⟨⟨Z425,Z3696,Z425,Z425⟩,(R u71 Z1148 71),(R u7 Z1971 7),Z2706⟩,⟨⟨(R Z631 u69 69),Z3878,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1375,Z2276,(R u120 Z2840 120)⟩,⟨⟨(R u65 Z821 65),Z3974,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,Z2384,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3522,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z4122,Z1032,Z1032⟩,(R u100 Z1832 100),(R Z2589 u122 122)⟩,⟨⟨Z463,Z3749,Z463,Z463⟩,Z1216,Z2005,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3905,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1411 91),Z2306,(R u120 Z2893 120)⟩,⟨⟨Z860,Z3998,Z860,Z860⟩,Z1549,Z2418,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3566,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z4150,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1880,(R Z2642 u123 123)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3792,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,Z1269,(R Z2086 u43 43),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z720 71),Z3929,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1454 u61 61),Z2337,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z895,Z4016,Z895,Z895⟩,(R (R u32 Z1613 32) u64 64),Z2464,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z919 u27 27),Z4025,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1650 1),(R Z2482 u108 108)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3591,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1079,Z4156,Z1079,Z1079⟩,(R Z1901 u69 69),Z2649⟩,⟨⟨Z548,Z3810,Z548,Z548⟩,(R Z1291 u58 58),Z2122,Z2786⟩,⟨⟨(R u71 Z729 71),Z3936,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,Z2343,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3425,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z962,Z4047,Z962,Z962⟩,(R Z1716 u36 36),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z385 1),Z3641,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1120 7),(R u70 Z1941 70),(R u120 Z2686 120)⟩,⟨⟨(R Z606 u5 5),Z3861,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u91 Z1351 91),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2821⟩,⟨⟨(R Z789 u96 96),Z3961,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1491,Z2367,Z3204⟩⟩,⟨⟨⟨Z188,Z3495,Z188,Z188⟩,⟨Z1000,Z4085,Z1000,Z1000⟩,(R u107 (R u100 Z1777 100) 107),(R Z2562 u58 58)⟩,⟨⟨Z440,Z3710,Z440,Z440⟩,(R u71 Z1156 71),(R u7 Z1978 7),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3883,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,Z2285,Z2846⟩,⟨⟨(R u65 Z832 65),Z3979,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1528 u96 96),Z2396,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3546,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z4137,Z1041,Z1041⟩,(R (R u100 Z1849 100) u108 108),Z2595⟩,⟨⟨Z473,Z3762,Z473,Z473⟩,(R u57 Z1235 57),(R u120 (R u100 Z2043 100) 120),Z2758⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,(R Z1427 u96 96),(R Z2326 u125 125),(R u120 Z2902 120)⟩,⟨⟨Z873,Z4003,Z873,Z873⟩,(R u91 Z1573 91),Z2424,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z929 91),Z4030,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1661,(R Z2486 u108 108)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3603,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z4161,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1905,(R u120 Z2674 120)⟩,⟨⟨Z564,Z3823,Z564,Z564⟩,(R Z1295 u58 58),(R u44 Z2130 44),(R u120 Z2791 120)⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,(R Z1478 u125 125),Z2351,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3443,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z975,Z4055,Z975,Z975⟩,Z1725,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z399 65),Z3661,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1127 7),(R u70 Z1950 70),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,(R u91 Z1360 91),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u120 Z2833 120)⟩,⟨⟨(R u1 Z798 1),Z3965,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1496 32),Z2372,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3509,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z4114,Z1004,Z1004⟩,Z1784,(R Z2567 u58 58)⟩,⟨⟨Z450,Z3729,Z450,Z450⟩,(R u32 Z1168 32),(R u71 Z1994 71),Z2729⟩,⟨⟨(R u6 Z651 6),Z3897,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1394 32),Z2294,Z2858⟩,⟨⟨Z840,Z3983,Z840,Z840⟩,(R Z1533 u96 96),Z2410,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3553,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4141,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1860,(R Z2620 u59 59)⟩,⟨⟨(R u91 Z503 91),Z3778,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 Z1251 121),(R u120 Z2051 120),Z2762⟩,⟨⟨(R u7 Z697 7),Z3922,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1436,Z2330,(R u120 Z2908 120)⟩,⟨⟨Z880,Z4009,Z880,Z880⟩,(R u91 Z1579 91),Z2435,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z4037,Z937,Z937⟩,(R u65 Z1679 65),(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3615,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1100 70),(R u6 Z1915 6),(R u120 Z2678 120)⟩,⟨⟨(R Z579 u108 108),Z3833,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1312,Z2161,Z2796⟩,⟨⟨(R u32 Z751 32),Z3945,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1482 32),Z2358,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3456,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z4060,Z980,Z980⟩,(R u100 Z1733 100),(R u121 Z2532 121)⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,(R u71 Z1142 71),(R u7 Z1962 7),Z2700⟩,⟨⟨(R Z627 u69 69),Z3875,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1372 91) u123 123),(R u44 Z2242 44),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z809 1),Z3969,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1506,Z2380,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3517,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,Z4118,Z1022,Z1022⟩,(R u100 Z1828 100),Z2583⟩,⟨⟨Z457,Z3739,Z457,Z457⟩,(R u120 Z1196 120),(R u71 Z2002 71),Z2742⟩,⟨⟨(R u70 Z664 70),Z3902,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1405 91),(R Z2301 u61 61),(R u120 Z2890 120)⟩,⟨⟨Z854,Z3993,Z854,Z854⟩,(R u32 Z1538 32),(R u107 Z2414 107),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3560,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4146,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1869,Z2633⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3786,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2074 57),(R Z2777 u56 56)⟩,⟨⟨Z709,Z3926,Z709,Z709⟩,(R Z1451 u61 61),Z2334,(R u57 Z2926 57)⟩,⟨⟨Z889,Z4013,Z889,Z889⟩,(R (R u32 Z1610 32) u64 64),(R u44 Z2448 44),Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3413,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z4042,Z951,Z951⟩,Z1699,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z373 1),Z3629,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,(R u6 Z1925 6),Z2682⟩,⟨⟨Z596,Z3854,Z596,Z596⟩,(R Z1320 u122 122),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2817⟩,⟨⟨Z769,Z3951,Z769,Z769⟩,Z1486,Z2362,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3470,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z991,Z4081,Z991,Z991⟩,Z1758,Z2553⟩,⟨⟨Z431,Z3697,Z431,Z431⟩,(R u71 Z1150 71),(R u7 Z1973 7),Z2707⟩,⟨⟨Z633,Z3879,Z633,Z633⟩,(R u32 Z1386 32),Z2278,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z824 65),Z3975,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,Z2385,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3524,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z4132,Z1034,Z1034⟩,(R u100 Z1835 100),(R Z2591 u122 122)⟩,⟨⟨Z466,Z3756,Z466,Z466⟩,(R u57 Z1223 57),Z2011,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3906,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,Z2311,(R u120 Z2896 120)⟩,⟨⟨Z863,Z3999,Z863,Z863⟩,Z1550,(R u107 Z2419 107),(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3568,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4151,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1886,(R Z2644 u123 123)⟩,⟨⟨Z527,Z3801,Z527,Z527⟩,Z1272,Z2117,(R u120 Z2782 120)⟩,⟨⟨(R u71 Z721 71),Z3930,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,Z2339,(R u121 Z2943 121)⟩,⟨⟨Z896,Z4018,Z896,Z896⟩,Z1640,Z2469,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2451234 ok2451234)
