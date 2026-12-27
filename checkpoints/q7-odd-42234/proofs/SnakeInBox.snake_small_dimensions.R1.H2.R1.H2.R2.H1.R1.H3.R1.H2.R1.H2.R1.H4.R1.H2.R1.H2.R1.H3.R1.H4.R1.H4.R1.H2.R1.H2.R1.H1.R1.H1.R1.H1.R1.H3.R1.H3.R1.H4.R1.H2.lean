import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2453779 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249067261) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 15436144742) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 9298154428528259072156)) (node (node (lf 1433745) (lf 3522845) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 116560312827956) (lf 129204361715875) (lf 129204361715875)) (lf 55531042086981) (lf 59930430971941)) (node (node (lf 12282175639) (lf 3227987) (lf 12282175639) (lf 12282175639)) (lf 12282405043) (lf 14027432133) (lf 131407411765419)) (node (node (lf 12684861589) (lf 3359103) (lf 12684861589) (lf 12684861589)) (lf 136901614297257) (lf 120960574849172) (lf 15906513073))) (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 12215001142) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 140202833862863)) (node (node (lf 1450129) (lf 3522857) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 136351656640566) (lf 11611234469) (lf 11611234469)) (lf 1630403) (lf 1062977070777794724)) (node (node (lf 88520954929301) (lf 3408225) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608782356) (lf 14027448523) (lf 15906726061)) (node (node (lf 14966595743) (lf 10201636888) (lf 14966595743) (lf 14966595743)) (lf 94905178115550791936065562) (lf 104576584825608357357961290) (lf 1666398938913718322))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 16644186232) (lf 127005875298467) (lf 127005875298467)) (lf 17248542881) (lf 123710025113761)) (node (node (lf 12013756563) (lf 3359031) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 15705210964) (lf 4228243495) (lf 4228243495)) (lf 114362498449544) (lf 1044962122311188646)) (node (node (lf 10404224882845128286226) (lf 3457383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835947558) (lf 14027448525) (lf 69826438291503)) (node (node (lf 15100813471) (lf 15301910628) (lf 15100813471) (lf 15100813471)) (lf 855786745484361882) (lf 53332555817037) (lf 8523833403))) (node (node (node (lf 1286277) (lf 3326223) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 138548666662936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 15504023779)) (node (node (lf 117108525703317) (lf 3309887) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702701) (lf 139653010145376) (lf 11879702701) (lf 11879702701)) (lf 981897982156300482) (lf 136904835915945)) (node (node (lf 1946378261) (lf 3375481) (lf 1946378261) (lf 1946378261)) (lf 31339772715033) (lf 5704933445) (lf 140203773485231)) (node (node (lf 12013854883) (lf 11274616839) (lf 12013854883) (lf 12013854883)) (lf 103916399665309) (lf 121510733455565) (lf 2089087)))) (node (node (node (node (lf 286739) (lf 17249067233) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 16644104312) (lf 125906229436579) (lf 125906229436579)) (lf 11732412989545260630046) (lf 69825498701903)) (node (node (lf 1695879) (lf 3359011) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 126455917625396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15369543875) (lf 13134568226422340206628)) (node (node (lf 12282224791) (lf 3424597) (lf 12282224791) (lf 12282224791)) (lf 12550856883) (lf 15906480325) (lf 8781713157805590528170)) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (lf 16711622837) (lf 1622166) (lf 1153052362330144976))) (node (node (node (lf 172037) (lf 3227907) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 14228267092) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833775) (lf 14967070879)) (node (node (lf 1812111379) (lf 3260715) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 119859250413626) (lf 12685025453) (lf 12685025453)) (lf 1892551) (lf 61029808365607)) (node (node (lf 88520954912905) (lf 3195235) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447589) (lf 13893198023) (lf 139104127639757)) (node (node (lf 12819095703) (lf 12080685108) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 104576584825607806998102042) (lf 8121032761))) (node (node (node (lf 9739988966106397196292) (lf 3293449) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322021408760414342) (lf 17046839422) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 17248526513) (lf 1013431976714698912)) (node (node (lf 46732801122323) (lf 3522871) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 123159932829786) (lf 11879702695) (lf 11879702695)) (lf 127557309071496) (lf 66527500755045)) (node (node (lf 120407194837147) (lf 3342701) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579116744491030) (lf 15101206733) (lf 17114718443)) (node (node (lf 8264866511433774596240) (lf 1917061) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860085) (lf 68725718605901) (lf 1711436586065690716))) (node (node (node (lf 1679533) (lf 3195157) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 102265856147496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570650179) (lf 15772475619)) (node (node (lf 7822122132367603810436) (lf 3195205) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686313) (lf 138553766936676) (lf 11879686313) (lf 11879686313)) (lf 5436448843) (lf 15638241449)) (node (node (lf 4093911069) (lf 3473785) (lf 4093911069) (lf 4093911069)) (lf 66524279119913) (lf 46734814781461) (lf 16040960233)) (node (node (lf 8338730055520019054755) (lf 12214255623) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685058221) (lf 139103053766813) (lf 1720444884831944766)))) (node (node (node (node (lf 1204357) (lf 17249050873) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 17046757502) (lf 125906229502117) (lf 125906229502117)) (lf 12819325087) (lf 12913153249393756454942)) (node (node (lf 927837191354318982) (lf 3227941) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 139650057355316) (lf 7315234859) (lf 7315234859)) (lf 14295867589) (lf 128108474425541)) (node (node (lf 1677910037) (lf 3359067) (lf 1677910037) (lf 1677910037)) (lf 12550824083) (lf 5436465227) (lf 1941613)) (node (node (lf 4228112411) (lf 1105925) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 6510256153) (lf 1153052362061512880))) (node (node (node (lf 1220741) (lf 3293443) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 15033573472) (lf 96218610196643) (lf 96218610196643)) (lf 12819341489) (lf 17114587295)) (node (node (lf 3422773267) (lf 3244337) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 15704997946) (lf 15906349229) (lf 15906349229)) (lf 15503843527) (lf 13208364209916567142438)) (node (node (lf 828746454143238280) (lf 3391845) (lf 828746454143238280) (lf 828746454143238280)) (lf 846777897163571348) (lf 16040714439) (lf 15906676909)) (node (node (lf 1318945) (lf 12483338298) (lf 1318945) (lf 1318945)) (lf 105015911276715) (lf 122610245001371) (lf 17181909176))) (node (node (node (lf 368657) (lf 3260685) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 102264782405656) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 855787295642878112) (lf 1153045214430625952)) (node (node (lf 83417800140907063963435012) (lf 3391803) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 136354072559706) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 15638257893)) (node (node (lf 102815008776339) (lf 3342703) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552530070) (lf 6107603027) (lf 16040911055)) (node (node (lf 3422871587) (lf 16912523388) (lf 3422871587) (lf 3422871587)) (lf 68723570810909) (lf 68725987057693) (lf 1711436585126035516))) (node (node (node (lf 647185) (lf 3227927) (lf 647185) (lf 647185)) (node (lf 1342104577880981547) (lf 125355600674856) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15235326147) (lf 15772442787)) (node (node (lf 30238650343447) (lf 3211591) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 138553901154406) (lf 1466419) (lf 1466419)) (lf 7315529805) (lf 1908905)) (node (node (lf 85837127663781805736280084) (lf 3219847) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11511308765289616048152) (lf 51132995510293) (lf 17248936169)) (node (node (lf 55528894275619) (lf 14228185172) (lf 55528894275619) (lf 55528894275619)) (lf 16980091037) (lf 139103322218701) (lf 141304358756543)))) (node (node (node (node (lf 1335431) (lf 17249018081) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 11275477032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325175) (lf 123710025195679)) (node (node (lf 401425) (lf 3326247) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 123157516910646) (lf 4094009381) (lf 4094009381)) (lf 8412670172895966150788) (lf 1062977070778040516)) (node (node (lf 2214797333) (lf 3277149) (lf 2214797333) (lf 2214797333)) (lf 33538661834773) (lf 7449731147) (lf 1639378441399271468)) (node (node (lf 6375858207) (lf 1187845) (lf 6375858207) (lf 6375858207)) (lf 34638576115739) (lf 189124053827608) (lf 1007667))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 15436226662) (lf 127005338443943) (lf 127005338443943)) (lf 12819308705) (lf 6510321697)) (node (node (lf 10403094675) (lf 3424565) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 119860995244116) (lf 4228259887) (lf 4228259887)) (lf 15637995657) (lf 131407143297191)) (node (node (lf 50029859676187) (lf 3539301) (lf 50029859676187) (lf 50029859676187)) (lf 1499191) (lf 53331750412365) (lf 139104127590573)) (node (node (lf 10625473221738958618640) (lf 14630821978) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844221098) (lf 120960977551514) (lf 8523849851))) (node (node (node (lf 9887797121271134814212) (lf 3211535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678565896) (lf 125354526933016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1153025970560958624) (lf 6778806307)) (node (node (lf 117108257235091) (lf 3277117) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 126458870415456) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 16712016103)) (node (node (lf 837756402579759250) (lf 3424627) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 6107586579) (lf 140203773485287)) (node (node (lf 11208532131) (lf 1187847) (lf 11208532131) (lf 11208532131)) (lf 12685107373) (lf 123709890978005) (lf 140754468700348))) (node (node (node (lf 647199) (lf 3195163) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 138549740404776) (lf 102815948431523) (lf 102815948431523)) (lf 1017924579749298371) (lf 57731139264549)) (node (node (lf 100615582834835) (lf 3195211) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187603) (lf 17047568510) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 130307900334283)) (node (node (lf 14832345243) (lf 3441021) (lf 14832345243) (lf 14832345243)) (lf 12416639145) (lf 120960574849172) (lf 17248919785)) (node (node (lf 55528894341157) (lf 15033491552) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 9298167940976811344076) (lf 140754602934462))))) (node (node (node (node (node (lf 286725) (lf 17249067261) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 1916935) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 9298167940976408625308)) (node (node (lf 1695889) (lf 3178785) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 119858847760436) (lf 129205167055019) (lf 129205167055019)) (lf 11953868503918561476612) (lf 57731139018789)) (node (node (lf 100615985488019) (lf 3277139) (lf 100615985488019) (lf 100615985488019)) (lf 12550840499) (lf 14832771277) (lf 129207851638955)) (node (node (lf 14832345237) (lf 3383707) (lf 14832345237) (lf 14832345237)) (lf 136901614297241) (lf 14966907031) (lf 17248886993))) (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 12482723857) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 140202833862815)) (node (node (lf 1712273) (lf 3162411) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 138550679928886) (lf 12684992683) (lf 12684992683)) (lf 15503777987) (lf 1892455)) (node (node (lf 84122774184073) (lf 3440993) (lf 84122774184073) (lf 84122774184073)) (lf 11363446580124630417428) (lf 14027448519) (lf 139104127639781)) (node (node (lf 10671579287) (lf 11274616837) (lf 10671579287) (lf 10671579287)) (lf 94905178124557991190806554) (lf 104576584825608357357961242) (lf 1859763))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 16912449553) (lf 127005875364007) (lf 127005875364007)) (lf 12685090993) (lf 141302345490593)) (node (node (lf 801725406134829203) (lf 3408183) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (lf 1044949476048404616) (lf 1071984270166769830)) (node (node (lf 10404368998033204142098) (lf 3539303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835947542) (lf 15101206735) (lf 1648378493358686254)) (node (node (lf 10805813401) (lf 15435874309) (lf 10805813401) (lf 10805813401)) (lf 1548349) (lf 68725987057755) (lf 8255135803))) (node (node (node (lf 1679493) (lf 3391763) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 139648178307096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570601027) (lf 15772459235)) (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702697) (lf 126459138850916) (lf 11879702697) (lf 11879702697)) (lf 1053955576194228418) (lf 15638257833)) (node (node (lf 4093878299) (lf 3408249) (lf 4093878299) (lf 4093878299)) (lf 66524279136297) (lf 5704933397) (lf 140203773452495)) (node (node (lf 15235080355) (lf 11275395112) (lf 15235080355) (lf 15235080355)) (lf 139100906021045) (lf 139103053766869) (lf 69826438225983)))) (node (node (node (node (lf 548883) (lf 2105599) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 16912449543) (lf 99517413531813) (lf 99517413531813)) (lf 11732696719070832476190) (lf 69825498701855)) (node (node (lf 1433759) (lf 3391779) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 15704948788) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 13134550210374361710628)) (node (node (lf 6715326495144419672198) (lf 3473749) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388643) (lf 15906611405) (lf 1071986469458493610)) (node (node (lf 4228128799) (lf 3506559) (lf 4228128799) (lf 4228128799)) (lf 12416524441) (lf 14899789974) (lf 1153052362330144944))) (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 14630469649) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551833759) (lf 140202699612367)) (node (node (lf 5570207763) (lf 3309867) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 123157785346106) (lf 15906250925) (lf 15906250925)) (lf 13893165251) (lf 13208364209916567371846)) (node (node (lf 6789122479188201341064) (lf 3309923) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447573) (lf 14966972619) (lf 139104127639725)) (node (node (lf 14966579351) (lf 12214255621) (lf 14966579351) (lf 14966579351)) (lf 103916399648939) (lf 122610379350219) (lf 206716307046456))) (node (node (node (lf 11342651529) (lf 3178765) (lf 11342651529) (lf 11342651529)) (node (lf 8486322024707362447494) (lf 92369177608216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 17248526497) (lf 1153045214564941984)) (node (node (lf 29139004497941) (lf 3211577) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 125358956118106) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 57731273498665)) (node (node (lf 102814874558611) (lf 3211631) (lf 102814874558611) (lf 102814874558611)) (lf 101717107957911) (lf 1712333) (lf 16040943823)) (node (node (lf 1335331) (lf 16643981317) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 68725718605853) (lf 1711436586065690684))) (node (node (node (lf 918828892453732484) (lf 3227925) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 116559507521576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644392003) (lf 15504007363)) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686313) (lf 139653278580836) (lf 11879686313) (lf 11879686313)) (lf 5167996997) (lf 16712016101)) (node (node (lf 4093878293) (lf 3506553) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 6241820741) (lf 17248936173)) (node (node (lf 1351717) (lf 12214919222) (lf 1351717) (lf 1351717)) (lf 12685058205) (lf 123709890928845) (lf 14093884496544365527102)))) (node (node (node (node (lf 1335429) (lf 17249050849) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 10200743953) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325179) (lf 15101321435)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 102266795671606) (lf 3288703013) (lf 3288703013)) (lf 15369609413) (lf 130307497681093)) (node (node (lf 2214797335) (lf 3391835) (lf 2214797335) (lf 2214797335)) (lf 6863008549520194945170) (lf 6376005711) (lf 68726792429645)) (node (node (lf 6375596059) (lf 1089543) (lf 6375596059) (lf 6375596059)) (lf 34638710399019) (lf 8120868889) (lf 1153051262549885104))) (node (node (node (lf 1351813) (lf 3326211) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 15301640209) (lf 100616656707747) (lf 100616656707747)) (lf 12819341473) (lf 9371954918371161129118)) (node (node (lf 5570256915) (lf 3309873) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 136351925076026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027382981) (lf 128108608643271)) (node (node (lf 828750302635278472) (lf 3424613) (lf 828750302635278472) (lf 828750302635278472)) (lf 828761849185206420) (lf 16040845519) (lf 16980484301)) (node (node (lf 53328528793629) (lf 14227767301) (lf 53328528793629) (lf 53328528793629)) (lf 105015911276699) (lf 122060556427466) (lf 16712007864))) (node (node (node (lf 630801) (lf 3293453) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582308) (lf 116558433779736) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1153025970829459632) (lf 1859683)) (node (node (lf 83418980732527781374738436) (lf 3440955) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 138553095848026) (lf 16040452267) (lf 16040452267)) (lf 129206509478091) (lf 136904835916005)) (node (node (lf 120407194820755) (lf 3482023) (lf 120407194820755) (lf 120407194820755)) (lf 828762948696850582) (lf 5704933443) (lf 16040911023)) (node (node (lf 6644097059) (lf 17046683653) (lf 6644097059) (lf 6644097059)) (lf 11658617006051033448476) (lf 68725718556749) (lf 139104127525053))) (node (node (node (lf 253959) (lf 3277079) (lf 253959) (lf 253959)) (node (lf 96218878664867) (lf 126455112319016) (lf 96218878664867) (lf 96218878664867)) (lf 13624729795) (lf 8634112179769926238370)) (node (node (lf 10256524826167014998022) (lf 3227975) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3691421747) (lf 139653412798566) (lf 3691421747) (lf 3691421747)) (lf 6241755205) (lf 16712016041)) (node (node (lf 10805813403) (lf 3375485) (lf 10805813403) (lf 10805813403)) (lf 12416639157) (lf 12544200348022960848916) (lf 16040927409)) (node (node (lf 29140078370853) (lf 14630469639) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 139103322218653) (lf 140203773386943)))) (node (node (node (node (lf 1597575) (lf 2105593) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 12080021521) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17114325167) (lf 15101321423)) (node (node (lf 663569) (lf 3375401) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 125356540198966) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 1062977070778040484)) (node (node (lf 3825410069) (lf 3318163) (lf 3825410069) (lf 3825410069)) (lf 29140480991253) (lf 6375989319) (lf 15906726117)) (node (node (lf 10805829787) (lf 1089553) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550665770) (lf 1794139) (lf 811091))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 1916945) (lf 127005875314855) (lf 127005875314855)) (lf 17248542905) (lf 12986944728738600452128)) (node (node (lf 12013707411) (lf 3473717) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 123159530176596) (lf 7449485359) (lf 7449485359)) (lf 15638077637) (lf 1071984270166999238)) (node (node (lf 50031738724379) (lf 3359079) (lf 50031738724379) (lf 50031738724379)) (lf 34638307680295) (lf 1513254010252525584) (lf 9298226494919463764140)) (node (node (lf 10805829789) (lf 15033171973) (lf 10805829789) (lf 10805829789)) (lf 855787295844221082) (lf 122060489179290) (lf 8389615707))) (node (node (node (lf 1286289) (lf 3244303) (lf 1286289) (lf 1286289)) (node (lf 101716168335525) (lf 126454038577176) (lf 101716168335525) (lf 101716168335525)) (lf 1153024871049330848) (lf 6913024067)) (node (node (lf 117108525670547) (lf 3211583) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 15705309280) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461699) (lf 1908967)) (node (node (lf 981871590655615122) (lf 3473779) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 12470404363979179180050) (lf 131407411994831)) (node (node (lf 11476967587) (lf 1187975) (lf 11476967587) (lf 11476967587)) (lf 12685107357) (lf 123709890977997) (lf 1153060608667254972))) (node (node (node (lf 647215) (lf 3244315) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 139649252048936) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 59930162520101)) (node (node (lf 10268893331) (lf 3342667) (lf 10268893331) (lf 10268893331)) (node (lf 3959873587) (lf 138555109113976) (lf 3959873587) (lf 3959873587)) (lf 13758980293) (lf 130307900334251)) (node (node (lf 10805813397) (lf 3473789) (lf 10805813397) (lf 10805813397)) (lf 12416639129) (lf 14765695124) (lf 15906709713)) (node (node (lf 88253503491431971867082756) (lf 15301640199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576148527) (lf 8265136760400524181660) (lf 1153061708313116862))))) (node (node (node (node (node (lf 155655) (lf 17249067257) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 1917063) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672815) (lf 1826911)) (node (node (lf 1302663) (lf 3211553) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 123157382692916) (lf 129205167022243) (lf 129205167022243)) (lf 13758931139) (lf 59930162274341)) (node (node (lf 10671546515) (lf 3342675) (lf 10671546515) (lf 10671546515)) (lf 12148170915) (lf 15906513101) (lf 1071986469458690250)) (node (node (lf 14832607389) (lf 3408255) (lf 14832607389) (lf 14832607389)) (lf 12416622761) (lf 1818822) (lf 17248886961))) (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 12483436602) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 14967070927)) (node (node (lf 1204243) (lf 3195179) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 139650191573046) (lf 15906218155) (lf 15906218155)) (lf 1695943) (lf 61029942616163)) (node (node (lf 101715094462613) (lf 3490145) (lf 101715094462613) (lf 101715094462613)) (lf 11363464594523139899412) (lf 14966989007) (lf 130307900350669)) (node (node (lf 12819095707) (lf 11275378728) (lf 12819095707) (lf 12819095707)) (lf 105016045559987) (lf 104576584825608357357895706) (lf 1851570))) (node (node (node (lf 1630343) (lf 3211529) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 16912621692) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 17248526521) (lf 123709890896033)) (node (node (lf 1220629) (lf 3424567) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 138552693194836) (lf 7449600047) (lf 7449600047)) (lf 127556637982856) (lf 1071983720075411622)) (node (node (lf 10404369013426501156891) (lf 3178861) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11437233557518980268054) (lf 1712335) (lf 1648386740299874350)) (node (node (lf 15100813469) (lf 15436128358) (lf 15100813469) (lf 15100813469)) (lf 33539064504365) (lf 53332555816989) (lf 2072701))) (node (node (node (lf 1417373) (lf 3522835) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 98967321215016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033746499) (lf 15369789635)) (node (node (lf 117110136348821) (lf 3547567) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702697) (lf 15705342052) (lf 11879702697) (lf 11879702697)) (lf 1053962173398212802) (lf 16712016101)) (node (node (lf 6241361947) (lf 3424633) (lf 6241361947) (lf 6241361947)) (lf 66524279136281) (lf 51132995625029) (lf 140203773452463)) (node (node (lf 12013887651) (lf 12080021511) (lf 12013887651) (lf 12013887651)) (lf 139100906021037) (lf 121510733455517) (lf 1720444884832075870)))) (node (node (node (node (lf 548899) (lf 17249067233) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 16912539772) (lf 125905692598437) (lf 125905692598437)) (lf 12819325111) (lf 69825364451407)) (node (node (lf 1695903) (lf 3424547) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 136351522422836) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 13134568224772871192612)) (node (node (lf 1253401) (lf 3490133) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 8707854109071898132676) (lf 1062978719843958954)) (node (node (lf 6375612447) (lf 3539327) (lf 6375612447) (lf 6375612447)) (lf 16711622825) (lf 14899789974) (lf 1071986469257216176))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 14630920282) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371806279240076607646) (lf 140202699612319)) (node (node (lf 1812127763) (lf 3178801) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 125356808634426) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 13208364209916567371814)) (node (node (lf 720660063086346376) (lf 3342691) (lf 720660063086346376) (lf 720660063086346376)) (lf 103915996881045) (lf 16040714443) (lf 16980484325)) (node (node (lf 14966841503) (lf 12214902838) (lf 14966841503) (lf 14966841503)) (lf 103916399648923) (lf 122610379350171) (lf 17181909224))) (node (node (node (lf 6198790635083801870468) (lf 3195149) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 98966247473176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12416589985) (lf 9445746397716005126304)) (node (node (lf 46732801155093) (lf 3277113) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (lf 1486230763086635074) (lf 66527500754985)) (node (node (lf 120407060603027) (lf 3285391) (lf 120407060603027) (lf 120407060603027)) (lf 105015642742935) (lf 15101206733) (lf 16040943791)) (node (node (lf 2885984291) (lf 16644087928) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 68725987057749) (lf 1711436586065559612))) (node (node (node (lf 253969) (lf 3277077) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 119858042454056) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 15504007331)) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 1450157) (lf 15705358438) (lf 1450157) (lf 1450157)) (lf 6241755211) (lf 15638241449)) (node (node (lf 6241361941) (lf 3539321) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 6241820693) (lf 16040960209)) (node (node (lf 29139809902627) (lf 12482723847) (lf 29139809902627) (lf 29139809902627)) (lf 16980091061) (lf 139103322218709) (lf 141304358887647)))) (node (node (node (node (lf 1597573) (lf 2105597) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 10201735192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819292335) (lf 123710025195727)) (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 116560447045686) (lf 4094042157) (lf 4094042157)) (lf 15369674949) (lf 128108474179749)) (node (node (lf 1677910025) (lf 3440987) (lf 1677910025) (lf 1677910025)) (lf 1482805) (lf 7449747535) (lf 68726792429613)) (node (node (lf 4228112407) (lf 1106053) (lf 4228112407) (lf 4228112407)) (lf 34638710399003) (lf 8120967193) (lf 1007715))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 15302008932) (lf 127004935774371) (lf 127004935774371)) (lf 17248542909) (lf 1843297)) (node (node (lf 82814444134824463330082835) (lf 3375413) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (lf 15637995717) (lf 131407143526599)) (node (node (lf 828750302635262088) (lf 3457381) (lf 828750302635262088) (lf 828750302635262088)) (lf 846776247694688404) (lf 8781650092566125297862) (lf 16980484269)) (node (node (lf 53328528793625) (lf 14228168788) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 122060556427418) (lf 140754200363192))) (node (node (node (lf 630813) (lf 3326221) (lf 630813) (lf 630813)) (node (lf 89464347826474012186542088) (lf 119856968712216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1153025970829459616) (lf 6913040483)) (node (node (lf 86321931657363) (lf 3522875) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 139652607492186) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 15638257893)) (node (node (lf 120409073901723) (lf 3359091) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552431766) (lf 5704933395) (lf 17114718415)) (node (node (lf 6644129827) (lf 17046741118) (lf 6644129827) (lf 6644129827)) (lf 11658900734477227884572) (lf 68725718556701) (lf 140754468831452))) (node (node (node (lf 647175) (lf 3490073) (lf 647175) (lf 647175)) (node (lf 102816082665643) (lf 15704850472) (lf 102816082665643) (lf 102816082665643)) (lf 15235342531) (lf 1876069)) (node (node (lf 10256632915856606773254) (lf 3342663) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959857203) (lf 16644915320) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 131407546245323)) (node (node (lf 10537361557) (lf 3391869) (lf 10537361557) (lf 10537361557)) (lf 101717107974313) (lf 121510330671253) (lf 17248936145)) (node (node (lf 55528357437477) (lf 14630838362) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 139103053717709) (lf 140754603065566)))) (node (node (node (node (lf 1335443) (lf 17249018081) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 12080783412) (lf 1368103) (lf 1368103)) (lf 17114325151) (lf 17114603743)) (node (node (lf 1187977) (lf 3408169) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 126456051843126) (lf 7315365933) (lf 7315365933)) (lf 56630151012419) (lf 1044961022799544484)) (node (node (lf 2214797321) (lf 3342687) (lf 2214797321) (lf 2214797321)) (lf 33538930286629) (lf 7449731143) (lf 16980484331)) (node (node (lf 10805829783) (lf 1187973) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550665754) (lf 52233044189211) (lf 811059))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 1917073) (lf 100617059360931) (lf 100617059360931)) (lf 12819243169) (lf 141302345490653)) (node (node (lf 10403111059) (lf 3506485) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 125358553464916) (lf 4228243499) (lf 4228243499)) (lf 15637979273) (lf 1071984270166999206)) (node (node (lf 50031738740763) (lf 3408231) (lf 50031738740763) (lf 50031738740763)) (lf 34638307680279) (lf 14027448525) (lf 1957999)) (node (node (lf 10805829785) (lf 15033475168) (lf 10805829785) (lf 10805829785)) (lf 855787295844155546) (lf 1810525) (lf 8389615675))) (node (node (node (lf 1417361) (lf 3260687) (lf 1417361) (lf 1417361)) (node (lf 92919941079177) (lf 15704719384) (lf 92919941079177) (lf 92919941079177)) (lf 1597507) (lf 6913024035)) (node (node (lf 117110136283283) (lf 3244351) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 15638257833)) (node (node (lf 981886983952629915) (lf 3539315) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772813337) (lf 1744981) (lf 131407411994799)) (node (node (lf 15235063971) (lf 10200743943) (lf 15235063971) (lf 15235063971)) (lf 16980091067) (lf 139103322218715) (lf 139104060407996))) (node (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 100067638165556) (lf 129205167038635) (lf 129205167038635)) (lf 55530505150531) (lf 55531981545509)) (node (node (lf 100615985504407) (lf 3178833) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840803) (lf 139654620758136) (lf 3959840803) (lf 3959840803)) (lf 14832738507) (lf 130307900137643)) (node (node (lf 12684894365) (lf 3506557) (lf 12684894365) (lf 12684894365)) (lf 16711622839) (lf 14295793812) (lf 15906709681)) (node (node (lf 88255274378863047984037892) (lf 15301927012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148511) (lf 9298167940976811344028) (lf 140203706269886))))) (node (node (node (node (node (lf 286727) (lf 17249067257) (lf 286727) (lf 286727)) (node (lf 125905692565667) (lf 16643981319) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672799) (lf 69825498701915)) (node (node (lf 1433735) (lf 3277089) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 125356405981236) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295802051) (lf 13134568226422340206660)) (node (node (lf 12282159251) (lf 3375445) (lf 12282159251) (lf 12282159251)) (lf 12148170899) (lf 14832738501) (lf 1071986469458690218)) (node (node (lf 8117414157133615939732) (lf 3441023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622745) (lf 1818774) (lf 15638077617))) (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 14227767313) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866527) (lf 17114587355)) (node (node (lf 1543675923) (lf 3244331) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 116560715481146) (lf 11879686309) (lf 11879686309)) (lf 15503843527) (lf 61029942616103)) (node (node (lf 88520954929289) (lf 3514795) (lf 88520954929289) (lf 88520954929289)) (lf 11363464596172608667668) (lf 16040730831) (lf 130307900350637)) (node (node (lf 14966579355) (lf 12080021509) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 104576584816600607743361050) (lf 2039929))) (node (node (node (lf 1122313) (lf 3227913) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 17046683665) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12685025441) (lf 1153045214564942032)) (node (node (lf 29138736029715) (lf 3473719) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 139652204838996) (lf 11879702699) (lf 11879702699)) (lf 127557309087880) (lf 1908841)) (node (node (lf 102815008792731) (lf 3309933) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835849238) (lf 15101206735) (lf 16040943847)) (node (node (lf 15100813465) (lf 1916933) (lf 15100813465) (lf 15100813465)) (lf 33539064504349) (lf 68725718605909) (lf 68726792364093))) (node (node (node (lf 1679517) (lf 3178773) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 100066832859176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570617411) (lf 15369789603)) (node (node (lf 6641530511650192507012) (lf 3178821) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450159) (lf 136354743648356) (lf 1450159) (lf 1450159)) (lf 1679437) (lf 1908965)) (node (node (lf 2214830101) (lf 3449251) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 51132995624981) (lf 9372022478413690945710)) (node (node (lf 15235113123) (lf 12080701492) (lf 15235113123) (lf 15235113123)) (lf 139100906021021) (lf 139103053766861) (lf 1720444884832075838)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050873) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 17046683655) (lf 125906229469349) (lf 125906229469349)) (lf 12819325103) (lf 69825364451359)) (node (node (lf 1695919) (lf 3195173) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 138550545711156) (lf 4094009387) (lf 4094009387)) (lf 125908377182403) (lf 13134568226422339960868)) (node (node (lf 13745439023113) (lf 3178841) (lf 13745439023113) (lf 13745439023113)) (lf 12550824099) (lf 1695823) (lf 1071985919098699946)) (node (node (lf 2080595991) (lf 57349) (lf 2080595991) (lf 2080595991)) (lf 16711622809) (lf 8120967253) (lf 1153052362329948336))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 15033171985) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819341497) (lf 17114587343)) (node (node (lf 5570224147) (lf 3211569) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 126456320278586) (lf 15906218149) (lf 15906218149)) (lf 15503777987) (lf 13208337187768711561254)) (node (node (lf 828750302635278484) (lf 3375461) (lf 828750302635278484) (lf 828750302635278484)) (lf 846777897163571364) (lf 14966972615) (lf 15906676941)) (node (node (lf 8191210140627843104918) (lf 12482723845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 121510733373595) (lf 140754200363192))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 100065759117336) (lf 1384489) (lf 1384489)) (lf 17248428193) (lf 1153045214564843680)) (node (node (lf 46732801187861) (lf 3359035) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 15705260122) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 66527500738601)) (node (node (lf 120409073885339) (lf 3309935) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552530086) (lf 1843409) (lf 17114718439)) (node (node (lf 6644080675) (lf 16912449541) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 68725987057741) (lf 14020088513050138345532))) (node (node (node (lf 385041) (lf 3211543) (lf 385041) (lf 385041)) (node (lf 1342097980676988962) (lf 123156577386536) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13624713411) (lf 15772442819)) (node (node (lf 30238247673875) (lf 3162439) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450153) (lf 136354877866086) (lf 1450153) (lf 1450153)) (lf 7315497035) (lf 2040041)) (node (node (lf 6241624093) (lf 3187075) (lf 6241624093) (lf 6241624093)) (lf 11511308765289750265880) (lf 5704818709) (lf 16040960177)) (node (node (lf 55528088969251) (lf 14227767303) (lf 55528088969251) (lf 55528088969251)) (lf 16980091053) (lf 123709890928797) (lf 141304358887615)))) (node (node (node (node (lf 1204359) (lf 17249050849) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 11274616849) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819292319) (lf 140202833862875)) (node (node (lf 270353) (lf 3309863) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 119858981978166) (lf 7315267629) (lf 7315267629)) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 3825410071) (lf 3490139) (lf 3825410071) (lf 3825410071)) (lf 33538661834789) (lf 5302214727) (lf 1639370194458083372)) (node (node (lf 6375596055) (lf 139269) (lf 6375596055) (lf 6375596055)) (lf 33539064487963) (lf 189124053729304) (lf 1007699))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 15435874321) (lf 100617059377319) (lf 100617059377319)) (lf 12819308721) (lf 6510338141)) (node (node (lf 10134659219) (lf 3391797) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 139650460008506) (lf 3288719399) (lf 3288719399)) (lf 14027382921) (lf 131407143526567)) (node (node (lf 1269787) (lf 3506533) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 1712209) (lf 139104127590605)) (node (node (lf 53328528777241) (lf 14630469637) (lf 53328528777241) (lf 53328528777241)) (lf 102816351084699) (lf 999920078253801626) (lf 140754200363192))) (node (node (node (lf 630829) (lf 3162383) (lf 630829) (lf 630829)) (node (lf 89464347826477860678582280) (lf 123155503644696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1153025970829394080) (lf 6778806339)) (node (node (lf 99516071190675) (lf 3178813) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 125359358771296) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 128108608659625)) (node (node (lf 120409073868947) (lf 3391859) (lf 120409073868947) (lf 120409073868947)) (lf 855784546461073558) (lf 6107586627) (lf 17114718383)) (node (node (lf 87650737709102135901454371) (lf 139271) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12685107381) (lf 105180088500219139439820828) (lf 140754468831420))) (node (node (node (lf 385055) (lf 3162395) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 136350717116456) (lf 129204361732267) (lf 129204361732267)) (lf 15235375299) (lf 59930430972003)) (node (node (lf 87421443301523) (lf 3162443) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187619) (lf 16913350780) (lf 3557187619) (lf 3557187619)) (lf 7315628109) (lf 131407546245291)) (node (node (lf 12684861595) (lf 3416479) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 14765695172) (lf 16040730801)) (node (node (lf 55528894308389) (lf 15033171975) (lf 55528894308389) (lf 55528894308389)) (lf 9298010295745849426076) (lf 139103053717661) (lf 140754603065534)))) (node (node (node (node (lf 1597587) (lf 2105569) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 12214255633) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309487) (lf 15101321375)) (node (node (lf 1319057) (lf 3457321) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 15704965174) (lf 11879686315) (lf 11879686315)) (lf 1468216364241534982) (lf 1062975421309026468)) (node (node (lf 84626873552489231146975240) (lf 3375457) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608782372) (lf 7449862223) (lf 15906726093)) (node (node (lf 12819112095) (lf 10200743941) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550600218) (lf 51133398278171) (lf 679987))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 16643981329) (lf 127005338427555) (lf 127005338427555)) (lf 17248542897) (lf 141302345490641)) (node (node (lf 12013723795) (lf 3522869) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 126458065109076) (lf 7449468971) (lf 7449468971)) (lf 127557309087940) (lf 8781695141208057757862)) (node (node (lf 50031738707987) (lf 3424615) (lf 50031738707987) (lf 50031738707987)) (lf 34638307581975) (lf 123709085573325) (lf 69826438291535)) (node (node (lf 123705863954585) (lf 15301640197) (lf 123705863954585) (lf 123705863954585)) (lf 846779546229620890) (lf 53332555817045) (lf 8523833435))) (node (node (node (lf 1679505) (lf 3293455) (lf 1679505) (lf 1679505)) (node (lf 101716168335497) (lf 136349643374616) (lf 101716168335497) (lf 101716168335497)) (lf 4765294659) (lf 13060754226330580041762)) (node (node (lf 99516339658901) (lf 3277119) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369121227842879504) (lf 138553498501216) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 129207314768067) (lf 16712016103)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 66524279136309) (lf 6241820755) (lf 140203773485263)) (node (node (lf 11476983971) (lf 10201653272) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 123709890977949) (lf 1153060608667254972))) (node (node (node (lf 1302673) (lf 3440925) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 102266661453876) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 59930430971973)) (node (node (lf 10671562903) (lf 3211601) (lf 10671562903) (lf 10671562903)) (node (lf 3959840787) (lf 139654889193596) (lf 3959840787) (lf 3959840787)) (lf 15906480331) (lf 131407411962059)) (node (node (lf 14832378013) (lf 3539325) (lf 14832378013) (lf 14832378013)) (lf 101717107875993) (lf 120960574849172) (lf 17248919761)) (node (node (lf 95119098552483) (lf 15435874311) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 9298167940976811278492) (lf 141304359002361))))))
set_option maxRecDepth 524288 in
private def p2453779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71c5e0483f917e20fc3d54c0582fe142c6024c5785de114a62ac4890d39314e16b826898a308c41334c4f83b20cba626c23306a5312e30d8c49894a162a623c7510d7531160258132988712542c04c41855a01aa61fc6690d7530f61ac87b098732fe43e44bfb86b21eca5fccbb112e52fa64cf8bdf871e1ec25dcc983125d2e8e5bb892e93132e8c4e14935926a1f9c41d8988974730c44df48df80fa102442e894d11bd2e6610e86b0971f198c3d24991841e1ba428ac6630e361a6a289c5130a29263e1c28bec91bb12a4263489b870a2f0241fc83f12d9218618183d7065d20d61c282ef08a120ae03e883510c10f8e1e4839c867f1e8c383433d85e60c8a000c10d01da26640128001067a272c2c9859517f226cc4dd89d317be1f043dc87bf135e273c4db89c70bc6055c0a7857b01ce1ca41f187dc867b00043cc811701da2e8c5ca8b8f135622dc5fd8837113a2fa2000c11701da226c4e5859517f226ec4e98c3900022ee207ac72f00d500064cc899101da161c2c4852f0c3e024415a84a913861814250849b032a0fe4000898f0a9e0cf44d580f517922e841ab8871134e08dc41589a311ba1b3420487ab16b22e6219ec2e707f22644012833f067a0ffc4d78b3b187a210449d89810fca1cf43c886c70dce1abc32a89be987b0b9c0158029116a258419187ab134e1b1c1eb879105a60ee25dccc3901da2fe44e985951376045c5dc4c3b87da1f625dcc9991322161c2c4852f0c3e024425489c30c0a00943f489810a9e0b9c42089610f561b1c3648793137e1cbc3988bb9038a01aa61cc595103e26ea450c83f1141302638d878c9137045c40d8c0f134e2e544d582f311360cfc5f4889d106e22dc5c7489b81da045c40d8c0f134e0bcc604889a986f1cfc3f24381870230d637987b29867309c3e64c31805a00ac5d34c2f892a1a62616c72f0f2530ae3998c04985310645e44c27961a22e2612c6550d55308e32a86ae97d710345f54c2184761af260fcc07113930763b187f4983712a435d4c198a22133260bc2d50121305637287ac98271b643d645158a2a1f92608c8d707a92fa63d6802b004e1b1c3798be8981f0e243d84c0d92ee22da605c6130b0d2e3e0158029171e1ec2604cc0913a62fe45fd89ca98132fec4e58595137608744cc89910b12161c29784a90c0a187c4e18091044a268c17187e91302210445a8961005600a43d583230d8e1b244d38bb5137d301e4bb8930980b1cd4035489b8056009c3d887ad07120e3436389a713460bcc12a83411646226a601c38d0f6521d6493887498031bbc3d64bff8bd62ff6248857697f71eb45bf8bfa907320e44b2487792de21da5fdc9c30de608944d14bf98b2a2f144dd4bf78b2a272a5fac7e90a3e1f9a5f9c07d0286216443cc97110f12fbe5f788b497e31f94162840897df21044c087e897db0bbc22c4beb86120d425f4c25513452f9e24b806a97cb20ec44f4be38f4222d44c1895497c3189426e85ba97bf1ee43df89cf136e177430985b497bb122c2bb4bdb8e7201aa5ecc6050fc92f5e3a787f697ab17d43ea4bd38f9a258c5e8c97712e92f3e2098b1c979b181c3f44bcb8c0a161a5e4c30106e60d425e3c54f0c9d2f1630e8586974b2e9444f4bc38c5216325e0c2ef08b52efe26f85ba977b20fc45f4bbb87de01aa5dcc999132200942a7881f0f22193c32887930c36187c3978731012201ac16c818508ad24364b18977116e0c8a41ec83d12192e8e403881117452ede5a488ba976b0e141078262976725845d8c98313012ebe5bb8960975b189c2c64bab905e050a5d4c5c30f992e9e32a868a974b254c4b44ba393a61ee44e74ba1932200945cfc30d0616008a44ac95f11291ebe1be87ae973b0e6c467c841119d2e6e40187d497330bd45cbc02b00520c8a5cac37d0f612e4e3738b91892a13225c7c3890646269a5c6c7230fad2e2e1c4881b0f5d2e2630f864e970f12a436048f392be23ca5c2c07d10b2209c452826e96b32d6445b48a987da116a417c87d105e22a41374b8390321eb25c0c3ed0fad2dfe254858896fb25344544b7b85ea0f2418f4b7985e60d6c11283230d5e22d45bbc98312752dd632a868896e70fa40354b6589fa2d925b8c69d0d361424398806a96d314c45b44b6f850a1c3a5b6c75101212dae3a3870e96d30b640484b67900a1fd25b2c4ff0fa92d8e1d685b496c3109c212809096bf199c3d24b5d8eaa20043fa4b5b92622d664bb896296af0d0435688c716ab254c4a04b5383d61a7a5a8c0c506452d3e1dd81ad0b692d360ab85b4969710441dd4b49907624d25a3c22506812d1633487a4968720940074b418de61eb259fc6c70f592ca600781f916512cf62f3806a96770c3c188802296731c1c38782b109fe01aa59bc47b0af92cd63b0875f01212cce42c8b3180b2209c42648219042003a597c66f09be1c32596c66f0ce2008a595c00f16530164410896f10952c9e1a08b2592c22c8e4c188c08e571cac42b4b2191ee1cae4b788fc8e531cac394806a963f137431585b2963b0c0c1eb83ba96371e8c5824b1987fe1f9a58bc4a90b092c5611382291627003c03e882512e22162588c85900f92c3e3e48b0d907225e2585c47108de1c12584c37f02652c1e0808588960b08ec3604b0381c615f2580c031017205d40ac807f00d5) (ReplayFast.packedGroup 6 0x18f458b8cab0ffd2ece5d987e49957205468a493f9a161fa23ffc7ff148228e46838a350caa1b2468a85ed146228b431e893f195e292249fc7bf0c0e332c3f2898712ce24fc355849b0b091ffe68a8d070c7a34646558a490fea1fe467b8a390f5a1b1c3d88a350de628641c487ff143932ae68a85ed1462346431e8d1c993f028404f83f9193e32ac22c4ccb814602846654d1d945a181c3df88a9143a1ec41ac837d14420bcc64f87e9130e259c4628d1b868603b42c34c9f8142027c64f4d199022345268bc2350d79341e6838d1580b6017c2ff863d0146027c40f864e998b33746628a209a2710d41974d11903a193a687c6eb1081343636388409a172ecc3d54d0996760a1a683c63d0146027c02d805f0e5a28f43318d030bf634163738c2e9a07204c3274d018cc2083c36b869c99ff1c8c51e48a98142027c1c488a891ef1b9c3c9485b90b601f2425c059109625bc47b84cc99971cf4665878e99ef1d6451e4925924e2492677c01f02ae328a671cb3b076f137c59783b70b75333e3ca86ae99671c4434d4b91942a038c1c3813493031ef41e487cc9083028c04e8b90906f1d2451e463d8c7a210441b87b1148120de31e8ccf1442338c6778a45149232cc30285bd19ba20da420c63d19c633bc5228a490c0a16f41ac8c01148220de3dc80a3014233dc36387ab12c2258c4208837130225d43f287c90e7a1c443c74cf78f72028c0508cf69933195464c4cfd80fe276c09280b7021518f631e881b14812ee618183ba8c7b338c041807f0c7a18cc2d685ab1462333c5108cef148a292465986050b7a33745dc843b088a33fc3d58595142a0e2c67e8a1899ff1ee4040805d12c2258c4208837130225d43f287e90f921cf41ff8711144a0eec1de87a3061e1c141444cfd8146027436386cf0992125451a4cfb87f20f0c2284cdd813e02741ac835f06ca287450a80e30269333e6718a4919de291430285bd19ba0d6466787b90142027c22c845b07f20f0c3f48cf997f21f3266eccdd19c633bc5228cf3148229243dc86050b7a028c05087ab0d8e333c67bc7930f221c4439e8cf58f922fe43f24ccf99e6290431e8a31199e2dba66ecce319de291452487b90c0a16f405180a1013e020c03f896112c6210441b898112ea1f943f487cd0f921cf41fc83c30e221e3c31e863308a216b41b98a1d079233745124b0f961e1eaa679c37d19e31bbc3d94cef9966020c03f85e30bda18ca5dccb6f1966028c04f809d026604d42c1857509812dbe2ca8a14927719c45b747ff8caa0d643ff837d085e28843eb822505e61c4449d8bb919bd33b618483b899d71c443eb4ce987f21fda656c49b1959339e0628b3699cb1f5c388868e9277230449d83410d5a0fe439e87f699c7016c02f861d0c4e17fc4008cae99bf07dc5ba4cc197722302659c05f00b632cc30e86270bf532ce6608a29196628c466f8a3c99c307dc3454cdf99be163c3778a4099bf1c7405180a10f26203c66c4cdd86120eea66dc7110d0d33662c78a4099af164450a4cd5844a1ab2659c63d196630045204cd3868233464c38cc992ce2312663c9871987259c49f4cb3949228a46648a1d198628841af82f319a2258442089810c2628b43df863d198228a430285bd0142027c66387d31966115a668ca29199228746618a2106be164c50a87ab0146027436384c70952160c51c8c5f0d9a2862661ccc3199f027c04e8ccd82020dec0994cc78aa218146668983198d331604f809d06b20dac6624ccd8f7e24444aa89810b421e843f284cb0ca61cf43828a3c9993184c5168a290c7a33042de8a490f7e15446644ccb8e3a28f2664ccc90c0a028404f8cc7108226043f483f907da115a663ccc719853326050809f06b222a2663c961120e028c04f809d0f561b1c26384c90b0611ec09680c50ae5331650a81010265330e2c98a149983017c02d86030c26180265fc663147932f61128a18997711d423884c2995f32bc51e4cb9965a28f265bc301196b19843d24cb387f21fa25d3c1f7174d32c60f387a4995f028c05087490e3a1e3a656c73d0d5532ae1be8a2099532d6c3444ca784821b02652c5dd0fb1328e27185ba9943028404e86c70d9e09ac50c46738ce61e92586cb0d1265327e1fc83ff08ae0f745124c9d86e6116a64dc73d0d59326611286ae96870c141838022904b25c44124827904e11fc5a14b33966601f264bc2f30685325630285b49927212c02c4b0f961e2592411c2f91043208c4104c9187f20f0c22b4c8f819a0c82646c07d0e86217c48d894e991711bc27d849897ab20546448bbb0e662f52644c7d90fae17dc6154c878f721f344b9884113022c62616c54d185902fe05f810a97770fc45dd4c8586f20d3a63fcc7f190717c439b87d498ff2f6c63f4c81838a17cc3254c7f8faa1f5c2f98bba98fb1fd43fc841d16d1311e2588c4698f7142c03585f30e7531e62578c770d7616343a987510212024263bc021095e1aec3608753048931d6283849898e71d4c3c84c6d98d21cdc39c8c6c98e3198434e4c6f98d21cd43998c6d967a01ac635c3f10fb131a63ea87d707de2cf2633c60715a131960ce81a908ad2cf62f48b3c98c71d542a2879098c310643fc4c5f8716071c0994c5d87da0cc262dc4a70d752db630d8646913f1d4c5b6483b913e20ec4b487aa98b3)) (q (ReplayFast.packedGroup 6 0x35b618183b8926319543d58d3712c6126c4bb84c5126211ec345470987022a5407687090dda340c54082f30f662b0c6b6835f0f56258c4b08977130622dc4608345043a0bbc2298263078607ac18f4d6d8dda1ecc5618381152a03b46b38d0315021bb402587b315860d7c3d582f312c625844bb8983116e23041a2821d04d2099c22781eb16a204d26b5cb3b1abb122434c4d03841e2182384c0ed07022a544f88a29157a195461a8ac31aba2b1c3848d6b14a60d943d5896312ee25d46b68ac50f720bbc3788d0308a606741e183db0f9607243888d6f8a9e1e4a6b6c3dd08aa32bc0ce810a9ad71c244da804b1ad30bbc378845304d609a41eb83d903b20862384cc3515861c246b3ca53103e35962ca8aba9a071bc41778381152a1eac4b08983118225944b3898712d2254c4a0896312ee22dc4ba8d5308a21cf41e183d70d5a340c540821d06760c7c0f58262997306742258cb8995f0c446574d638fca358630285848e130e0435189f1136a012c07d82ef0de209ac13481d90046093425082cf05ae13142638c8b08e21dfc3848ac09abf12842c24d5d93e228a44058b358fee1fe43188b349ab7153c0e28d509ab3066c0b981c898bf012c62f43819ab20e0456147b58de61ed26acc37906120d3c119823717d627c451489b5020204240838a530122008c2ca84ab1576186c2c24d5789b611e259acb351581355640f854f0f21354e51489b508b2114440a83c307b60f6456287cb00d61c442a5878c9aa303d43c94d4f82960eea6a6c4930d31352e1e083b902ee2ce207ac73101e935261af840d152923be4b788ee9a8f08ec1a74d4585f60ffc1ce4d4384820d5a6a0c5e30fb234fe2da85b3056205dc5b2806a994f19b46534d3d96b20c7a69dc5f70bea01aa69cc5f10be601aa69bc6c90f562ebc3574d3586660cbc0c080e89a67105c07e83509a5b00d434e4d2592ae1e8268cc2030d352d5e1128b569a2b06a42c34c178086305a688c757084a1fda686c2e50eae1e42644cc891a1300c401a857c99fb1b943504ce385ea0bcc5494b6181222d84670c6310ff12e8e0fb8ba319bd32ae5048090983f19545764c09983e095242bc96f10ad2e8e5db831e973f11bc27149d98d562e8c3434999806206046154933806200d42bf490985ea0c7a464c7b90f91231605180a10e8e3022454c967121120de4b38932875b1ffc31e85850b0e26744ed83ad020e32ac69288c5173d0eb631e87ff106e29041d685850936161c2f188a91451231623985ba9153288403f89db0106017c40888a90f621eb450e838f071a1b1c50a810b017e28640668d330f4a194c3318669146a28e40fb8b78875b26645108a45106e290431e805d00b616f42c380ed13b2338450e88c9075a28941fb898112f2259c4628ce3149233f41fc88070ff133f6179834306b233de40387b099c728944c0897912ce231451082f30142027c040807f0fc20ffc216834306b211421d6c7ff0c7a161c2c280a1013e26744ed8b3b08e611b42dd857d075a0ecc67e8450919316f43ff8837148229144cc863d0b0e33844ce89db119203ec6554b2d9036304a464ca21143a0bcc2c380ed010201fc02e899d13b6020c02f8a1502160d7405e8ce314921ee45968343118623244bb88e512ea26344c087c90f9a1f9c512871107861cf46778d2d1a112cb6041805f1659338e2c380bd19c5338641b8ce11481338e3d28d330b761bfc5b34b2d87f20ffc5968a2499c3206c6074b2d99de0f043d287030b75276631e88371482028c04f805b00be34443014999906e33cc52048598caa1b2c670484d9a1e28d241bcd15106e1ffc31e8587020228542ca8593146217645144837906e2924522863d0146027c02d805f0b7a21344ec899914722cb43d58d0d10b12cb63dc80a30142027c4b1896512ee259c4ba89870f921f3438883c30f1e1cf43f383f908ad27664268a210c7a028c04f805b00be337442c49998c7a2c5a42cc64f0c05213631e8b171442346441b8a49148a1ee43ff863d00b626744ed805f0b7a28e459683f907fe289440f8a310c0634343d5896312d225944bb895312ce25d44a089230f921f3438883c3109a28d442c8cf70ca61e946718a3c90b3020402e899d13b61cf451e86631a11213614e83c314420ffc5128405080e0fe44ec8093133219543898cf70e7e1f8c03e885910ae25c44b7884d11fa01640b4853b0c7533de050809f08a2288435686ab044a126c50c858d071633da68cc05b00be337440f8602965b2cb40768d18965b28e45108837149229143dc87ff0102017402d899d13b6017c2de881f0c06337468687ab12c625944b0897712ce260c4ba898711821f243e687e7068e0d0c38883c30e7a089417882f3147a286450e83851a120cc406e8b2c9a6323944644d098f4a1c1438384df03ca342241bc8371a6134ce00f80bd194534c631e8d2e9a1b1b246868a349a5f202c3fa4d2d8b7634ae38183be9a531c0c1e04d2780fe016c0608158973f26744ed8b9e9a4b01fc02d8309061a0562691c3010f49348618487a49a3f1cf43834b43933a276c5a187a49a3b0e2c2284d198c7a161a68ac7ff0bba178c5188d078b1e28a2681c3430f321f9a67bc07f13b632e608580bf195f02f41dd4cab99721e923ffc63d0146027c02d805f0ffe17ec68186008fff) (q (ReplayFast.packedGroup 6 0x1b24177854b1aa22af235fc38d0d8e1eda290c381157e066c22486c713e228a44da852115861b241778abd08ae356c229838b1ae61e8c229838b08ae35646b983bd061e0b4c35f86f71b1114861c68c5687030e0454a8abf0336354c22486c7145226d46018ac30d92202c40a881f0ed62af45638ac5157614843dc88c107860f5c1ed83d9150201ac17984930d4207ac18f88bf11ca25fc4c687cd0c6e1f92460c44918062b0c4058abf0d922af40cd876b0d8e27c451489b50d7e1e8c33386630cca0ee401182d3195e1d9c29985310b191afe34c869b0d7e124c106806a83370bbc46083d9145226d41ed806b03361124363850491830bbc0cd84490d8e27c451489b508a60e341c58ac31ad223046ce419b85de066a35fc6990d3612241018b3b1a9e008a290c35906be25020cdcc03158611243638a29136a066c1ed83d900d61afc29048b992ce22e235fc54b0f1a14246b345218d8e28a44da8abf0d92152c55e80f50f19066e6018ac30a42207c55d84490d8e27c451489b51b4223041dc83bb08a21afc0cd8173047208d43c68d8f1b1114866018ac3103e2aec6d08449157e1b2455e84510d8e27c451489b515821c6c331833f0e0a1e34141827d0a42152c04881bb00d5354e17784491aa61cf43638d9b07b628a44da83d90a0a01aa6d1c71b1581366e4da89f108921b1c39e8d5308a60e34561838b1b3623045148d9d9aaa35ca460c7a31181366e39e8d698d8e2afc364878b15821c6c55e4d5388921b1c51489b505de354c1ed83d900d61cf451489b50a9636443c64d67895212fa6a9cd6715811afe134804b1ad21e8c35e419b85de151422886bf0f460eec6b4819b0096024411c82688d7f354c11c86bf096e09a26b3c81b1586207c55d82ef0e7a112436389f1145226d46b38abf1b3a363c6cd8da18716367e2ca8a529b3719a422881731b360ef26cec669067e366e1418d529acf206c56182ef08921b1c3648d671579366624484789aa71af435d81e1094e128c6a94d9789261a826cac66118351c263848962980711243638c029b27069c1dd4d919b1e2b02602c7d7180a1f626c7c71f0e4201aa6c6c7290fad215e42b807c9b17134c3824d89854a0a226c3c61d0ff136162e88d8387a21f326c0c2c505860d026bfc4071af3182c3f44d7781960f441904d6582da0c826a9c0911676354c1dd485380b2246c4294d6390721eaa6a9c1510045340e388869e966b170c55c45058f1614143c849419a062a02224c44906b20e34561838b1aa62cd456387ab12ca259c4c38941157e12a46bb8d631aca294a4a0cd7708920d641c68ac30716354c17786f1128125d623386aa9283294c59a8ac70b2a2aec2a789410f25254e0e2845692831c443d5896312d225944bb895312ce25d44a089871af20f0c1ee8ac51afb1ee43e54d79945226d422b8d79038a1aac07a8d7b8caa2af26bcc49b1ac7358c3df8ab90c2616126bbc449071a2b0c1c58a530e7a0bbc3788d551ac92096412800e9ae735e422b4b3593e228a459a4d6b81da126c2c54d678e7a27c451489b51582198c38d870704fa1e34141854b0a8a01ac04881471ad60eea6a9c449071a2b0c1c58d6692af25a44a9894112c625dc4ab86550d561e84233849e867f0cfc1dc48eb92be23aa474c97111d132e61ee87d698a7076c10c4c3f809604aa0f0c1e103be0ee2498c7bb0b861f22460cb3b09461aea384c97712ea1f2a227c2a1077111261c08a95089e2afc25486e30892198468187b30d822a04561821d05e60d7c3d58961130623041a280ed0b1111262278abf095216242248a2913e2113c55f8381136a0bbc25486e308a6116438483d707b60f640ce810b0392007410c858504c6186c11c80908893113c55f84a90892162245bcc3f15811126498844905c6113c55f86e309520e0454a89f101da22dc5618c5314a60d943d5896113062304657810b03460eec3d182f10d8208741a24c5393e228a402580ff098e024429285849263113c55f86e307022a544f88a2910162b1c3848a5312621ecc561836519721eac56289630f7225dc4ba881f1aa6112c6294d538dc612a42288d690f461b04623858d047206840484cb99ae6294a498ca2913e2113c55f870914a60e0454a8ac70dc622dc561836512621eac56289630f7225dc4ba8cb918a7354c5b0c747158124c61ee8cb908a122de37187b28e131b8c254804b04d2131c11c85890b0a03fc2928090889f0e0454a89f114521c2449886ed1a061ecc5408ac305e60d7c2278b61158e1eac4b1897712ea22dc6298c569aeb089c32e86ac98a728a44da83c307ba0f6c1ec831f158a01ac0f587b909261f2c38886a096c31fdc3fc8d770c5e012c5b082e318a5113e3768d0315020e0454a82f30f662b0c1af87ab12c625dc45b8d67009604c409980c5089e0c8c0f5826a92630e0454a89f1145226d44988a531aea1ed456183651aee2b1c3d5896305de1bc44bb845312ea0f0c1ee83db07b22b1403587b90a961f2c38887929af335641dd4d778fee1fe429986310c3a2d84171845308b20f6c0e44d75926230d46b38ac28e5714ec395807c9ae7205c6b24d71850a0ee26b4c3bb1ab21142498cabd0e1226d40258d69009604cc1c08a950d4627c4227844b186a2b0c378826904d608740ec824d03d60b3c498835f1502) (ReplayFast.packedGroup 6 0x21ac4274de993aa29242fb8af89bcf2b6c2fbcddd0bee17d46f2c72917761f5a6f1ca2d0036005c00c89129bc30bd44884dd19ba205026efc7c10f862b526eec7d50fb20fc4394487190e2216a6edc30b048d37666b389111309375e0dc8833110d375632a89109ba722140dc4dd190f22c426e7cdcf06c60da453e4dcf94ca0d7c5334dcd85f60d026e5c2770e1537262be846d0b11371e56e85c315a1371631786310035370e292852f098d37066d084750b1136fe1428d4a9b7b03941f583309b3f367c5314dbb9b76299c1b68a4e9b770d941b18a4a9b7311bc2dc4db795c2170c56a4db5810601fc3194db395d61b3c53d423f847e1b126d8caa11566359c57e4daf850a363c3834dad9b1e1c126d5c08f0a5636a6387899d050d369e36d86ba9b4b1ef45584da1808a01042c44d9f94a2359c5274d9d9ae62ac26cdc7bb159d364656d85c3159d35ce6b38a9e9ad3069c0ac4d2d806634b26b3c3ff0fd132665758a7b15e632645524d5b8ce20c143d24d598f7a1ee455b4d538cde1e926a8c4910981353e33586ba9a930c143d281dd065d350e1988337060a0852692c1590b7131fe56b859514b131e656b85c31595283654d89f114f9260e5048983141a1f2263bc035091e2812629c57d030615da5d1c3070f4927ae31e85e113d528460838350941b1f2c1e48a850b862a0a504c7bb0f7a2aa24f3c01d060e279a502c3130082010c1aa4a0180ce05624fec03300620cda4fcc04500861b124cac1db132927d633187070d3607944ca49f183ee2dea4f5c5ab0bca267403549e781ba278e1998331055a08524c1c98315521eec3e449df8dbe1eca4edc663091e137c23c499d8e0a0a9438749958542084a4c1caab0b862aa20fac1f516e925de3658ba292e319ac63c496f902e31fa4b3c66b18ed008e4da802292bb26b44ae495b93a2256a4acc9bd12b125564e68954929b27544a6492d939224b2495c9a9125524a64d08928924f2714493491b9382246a48bc9a5122d244e4dc89128123267404848e3933a238a01fc02f007d257e0198c52809b00bc0264049812a00dc0244091932a024200dc01b0121006600c8090802f005c048402393e2008a4aec9eb0045256e506802292b327e401149559412008a4a6ca11004524b650280229257279c011492993be008a493ca010045246e4fe8022922f278c011491393ea008a471c9db0045021e0438022810b02140114045808a008a021c043004500fe01f80228113022401140418082008a02cc8e300b1003e471800e9133238c44c407d923601f2418c91b1061212648d884890a325344284833929a20ca416c94d105921964af88649053257c414489192be2242438c95f10e121ae4af886a908f257c423465f92e2197a47cc97111f122964b888a4911f25c4447486992e221a2451c96f114524064b3890090c7259c431491192ee34920ebc97703ad02d64bb80b4920b25dc48948d192ee2342446c9831119217e4c1885e91cb260c488417191ca05c242ac8e510a9235647288d49207249c48b47a192ba1e82480c9590f4122364aa87a09117256c3d0465f9252197a444c92d0cbd2206495865e8ab7240c2ad487f920a156a432c9010ab5075e44581d690c722340eb485f9112075a0b8c88102e1217643f8170816b218c05a485590ca02d203ec85f00f9214642e807c80b3215402c484f909e0162419c85100b1003e419800e906320c4007482d905a003a414c829001d276632a89d898f3006c63c4c77803631da58ac03b1629301604f8c0498fb011463e4c6f902a31ba69bc6551a6d34ce1858d4299bf0dec6994caf8d96337a640c817190103ce01c80f285bf026416f4b6b8cd22daa0dcc0970371034e01480d296331f0458c41fb805607ea0fec02b03f908b601d822c845700ec115422f807608ba24fc03d093d120e01684828093009c024453b813614ea068c02901a132963dc87e699171bac3d94c538542314a462c6d1118931d601a8c74817f010405f40e78062039a074c03101d103ae01880ea809b00fc02641c9813e07225b4c04516d1042e020810a8497010c12542458086091210dc033043509260218248849b010c12642478086091a24cc035093108660198218842b00cc10a42178066085a109c03304252e7e04f8d58968313ec5cf48c1806a322a45bc4dd0b65227e26e870c8f6b18942d9419b833627c4514840f0822024446087b505de227c36e87910a4622da4c6c4b10d8925960e386508f6b2afc460819b13e228a4207841101221ed455d854716822b0c4b284390c36193a4b2cd4913e228a40cd840f082202442a382ef08262b1c1fc8ca5195e353c3d5896512ce261c3f387b9158a0f744c64d4f945226d436386c9167603d455e4d498336103454a8d4906ca2a0452983d7038e226a657ca29136a1cf46c8878e994b0f6c62bc1c508b51ed63da838d0716367c56148bf8e3a1f5a3dac19b13e228a4207841101221ed445f4c038386116a3dac8c10f692d8629985250f212cee3c585270f2526363f387bf194a2ae24a0c4dd0cd21d6c38248c18336206c4f88a29081e1044048881f157622fe56186f10a8a16542528a530d7f012c263452189ba14d21c0c4a50b09066e1c08b61033511260258134870311243638a29136a2afc1c0852107b60f6403586bf1586)))) (q (q (ReplayFast.packedGroup 6 0x2ba45788e2714c1392e3d586cd1bdb2c5c5784c959bda3252721c1f70caa32bc3a08e4a9beb005c63280c29bdb37b46fc83691be937e66f685e30fb20f0c3ea89331bea20fc6fc8cff18d937e62f189331bf120fe0fb86cf107e242271fc1f70d1d38f671e89869bdb178c4998a191bd938f645c8e0f86423836062857a908300fc4208ac514f22bfc70686050f5a161c0768e0f0dca2ba2707c6c70f62383c17a81f706fa2a8c1ff83431186339c32a86d915e1383e1ad8e3e9c1b29e456287a71c7a390a420c391108229246f2cbef158d21064208c949bbf0afc5f94d4186fa114a69fc7d91a7e1f5264ac9b514522b04580cddd0bce17a46f2484185ea0e442f187d90faa0ac45f7805f0af621045808c9499cb14ac5a04bef8bc61f643ea82b1126635045ec818100d62d942dc80b91ad12f662f1857a90830ac41e189330af615dc3d880c5030214241ac806b0642327c5f7403f908200fc5408a8517b2163c5464bd9950a2a0409ec5910f620e3c526403f9082377c17a813d15762b8456f8a6f159215447268add06d2394c56b803f116a2ef45d8888d12da194c3d586c70d9a164c56c8a571836395439e8bd8807f377c55d8a6f1592394c56b836915c20bd401f8ce51592183c3068605157629bc7298ad706d2154451789bb13ee0bd406480cd14ae395c4c38e550f56258c4888adb1c1a383c39e86d50fce2b64200865b0cba2c4a72aca6f0d8e1b3456c86611ca9395e537883912021eac32986c70d9a2b6472ac4a918361cb43a986c10b161a6c0ec8101048900fe6ef8abb159229bc7298ad706d20bd46728ddf15762b245378e5315ae2b8406280cd14ae39543f48d6707f22a641bd810106aa0d44098830b061a390401f4e5586d2261c41c87ab0d8e383c56d4e5386d2154417a86cf0f56258c48886530caa2b6456d84a90db639463a386ba9c9b210409e8abb159215446ef8e4d1c9f305456b4e4d94de0bd472688b5111a19546098ad89c9b07dc61e82f5064639260668e3397be295a672c32107862e3456d413d908204f45638ce50b1e2bf2672cac70b22132e5ef8a62827b21046ef8ce5027a132c3038e178b1e2ae26cfc36919d70bd470b44cb8b1e132a60cc3230ad31e6c2b4868a899733941b48ab9158a04fc4b18961180e30344828bb10fd21f9460c84cb15791f6e3828e330fb5306639e8e0d1581132e4da8a2906d207dc367890907860e545608ddd0fae16f438885a30f361a2209fc7ab0d8e1b3c3668abd157e19842548c1b0e5a1d4c36086990d3612240ec8023048a0c343d2413d9bbe132c5628ad315f6181c09e8d671c7d04f630385bf0aa2273c50582f5130e26144c58901120a24942c885a10b4604ec09f813d183238c2265cddf0996367c3038ab919d62b426cfcddf0fd20fe41c88d9f158627346d8859114be04041bd835106aa0c2c18680431c8316242c384af095618cc04582469b3f377c1c88e410f6216445ca838f1b3d39066b38b3f972a2a52265c98b124a2614482898705ea0e4459f8ac31396281c56885510b7e181c48085910b461684329813b027e04f42658c1915ce2bd470687230fae1f54386818505460b4c2fd82870a0e076c34f4c1988d61964412800f110a23ec0dc863b09d2306259fcb3f0c0e33ac55c4e3b8aa615544104ceb8b222f7c52a4b3f967e33ac2c88e318f5a1ec45ca838f14b2293c3698e0914b533ae55e8ac11c1e1ec455e86d306fa2afc7048a94967f30f40fb8987117224241e18e31167e33aa718c655130e22e417a83230f6238c4066838f1826296a718cc13157d33ae4c3883719d61a22672ca6b19ca37ce2c78a769bcf04040974ce594d61ec41c78591149521064208adf146226f46f34841908226a450e8a8f0bee2a2a516c5591051210671888411bbe38ec6f98e41145a07dc1b482f50d9e1eac4b18c0d063e25845d887e9072a33947248ad29c67132c7194e4b8d162c4427a8b309c93303419180c5120a15ec67385bd0f36168a672c1f706d2303418f83c30d9e303419180c5180e15f423d8ce49c8f07dc32a8ce69c8b1c6402c89489c8337ec5744df39c8228b630389b9145a37cc5694e419bbe38f47208afb1c87304c5784e419bea304c7004e3d9c1238f457d8e3f972a2a8a71ecc011be938ee53c8a19134a37b271cc10116fd38de51b89ff166538d616f82589c6716f42d24e319bd22bfa673cc07181a1a2c67383229c5f04042c34e2d8aae2442715c22304422c4a5d9cbb30f5521064208af71c53198c38d8d049c4f12545bf84a90afa048c26248418dce342424a88410aee34ec39c86a1055a1f5a712c6611c472c5c5bf8c1b0a6606ac3194e218d3a1a6415782129c3f1cb43c44e1d86d21eaa70dc37b1c3304041a84e17878a07cc18f4e158ab2155c09e8b128a2324042d085a30cb613a4288813b1095384e3308a950e5a1e2c35e869b05da09041094e0d8cc61c8c38287d50fae2d947064e119ace1ebc53e4e0f8cc61c8c3ea87d70d32141c706c1850bf538266b383ff06b608947044e0b99923732704ccd11b99381e1c787b69c0b0ffc1a14e038e7a1e22700c9c5147217dc5764dff81c216026fec48f08f137ee4e08df9946a17dc5724df7880610045994df5939a29042fb8af49be717dc5674df187061ec26f7c13f165537b62fb8a749bd7) (q (ReplayFast.packedGroup 6 0x166c6b989bb145e2a6456e83691bea1eac2c98e098d9a295c71c8ad89beb0da417a83c912c62f4460688d113021f2c6cf890912ae0c8427b81ed0192324c43b88a3028609bc1d04d7387fe0fe41c88bef06b20da41b38aa11ae6297a5f7c5cd130225e445c83ff07f20bd41e48391064203342c78aa10e53297c1bd8d72807f0e4401f8729143a2a3c09e8bef150104f65428bcb027a2a325e5c58f15092c0636d8c1a91f323e458848279082223434582fd104d210632c865710491ca601f872910822b7a48ec66315b51846415891d0c21210651889bd16022b6a394c8410e522f2c2c88a60992b154c2aa882498db198c34d4c6983be0a1a5e5c58f17be2bea524c8c3130a0d0c3f487d381da2f2a394c841007e1f4c3e087288fa71f4c394ca4913aa39b4634872915f11f4e64a8c6d0fa60da46fa4dfd9bfa09042c68625166d37f612084b1166d37d652089cd1cda31a43948af49ae7273464f4c6d8fa632542c78c6c9a83025404c825898db0e444e68c6d07f20ffc550859114be33f61bd8c9f82020d442c4830b061a12845024c6d98da33f417a859b0b22297c6b987e90fce181430586090b0e1614080849b09522a845778c9f0d9619541e383c516f228fc50389cb0b0a350425488c315de301c3658e429ae7261c4c288b919920c8c2b189110caa2bbc254858901da04041a18aa09a8328fc50380c9019a297c4388cca85770aec161825299ff0afc5994cfd83ee163c636c9cd148231b45734c9f85ea281c51f8c9f116a2c8c467834310e202b41ce4c9f85ea255c19080c9140e28fc4388c9f118521c61a18d8110e203ca665ce2f1541327e468839d1bbe0e6a4e2c3c30fb11f4e3e98c9506b627145ca8a20938b32541b3835b1cc639b4730872917be29723e9cc951c1233f43e986050c1618243f189c519960bd41c88c9f0fb20f0c48488b5119e37f264fcc9f17be16444d04c9f9cda164439e85e7167a1ca46fa8a5c938b0bd43eb87d51cd60f0c1f783ad116a2cf459188cf1326266c1ce839b057e21444398e63068602b42c880f28fa7391c67f87d3075a327c3ec87e90786261c45c89088fa73254723871105ea39646b387d30fb20f0c484897711762d246a089c51bb935066b987af0d8e1a2436f8c1e8fa732547238e591ace395c3e987e907f239b459e8729055635046b94e598e220bd44c3883711723962723c7d70faa0f0c1f783ad12122cf445a8bb11ace395a6fec39d026e16d267ec1eb03ee33fc3eb87d507de0eb459e803519fa270267fcdfd1c8e33fc51a4e479cda31b47334e09992a38243028e6f1c8e1f9c58c83f9193e399473187111cba22ec5a48caf1ce227164d689c50dbe1eba738ce631a7e1f4c59e82ab08a616447384e5d85ea242419183c3019a1f64738845305563972738c38f06fa293a723c987117224241e187d90fae0eb42f48e47130e22e448483c30fae1c443ec83ad106e0bd472cce59064539be64a81f71cde1f9c58c8c9f1cc939be64a81f71c12181417a8987130a22e44688e6b1bfa39b461583ad0fb20f0c2da8137193e0e72736c5e918d539ae3eb87d507860fbc1d68321167a39a60668e6197be268272cce611cb1399e3948ae49ccb398c73287d907e2391a732c5e91c8d398e3eb87d507de397659e8e57972a26b2704cc950fca261c45c82f51c120f0c484832103ee03347184e09992a1f944c388b905ea1f643eb83ad0bd2395c19180cd1cba1b1c3d78e611cc600cc01a89c1135a31c470489c49cc71b1c6368e0714b139863658c6f1cbf304c4e24e5d8e22261c41b8e471cb315bc3474e5783ee391e6158dfd8e5a27026fac5870b0a03fc07d81590b7614a423984e31b421ca46f2c67104f61c1a64ac9a514322c0453a495785ea0f1c0678320908300fc1c888410f8229246f28afe908300fc4208c9512ae2bfa68dc1a108ad2cde00d80170085255e59b8ac514f22bec4ab860506d2389c4b08b2305ea37d43f18d1a9bdb0c840b0839c9a372b1453c8afb06d237b468d4df594f22bec56283691c4e25845d88ac516322a8c6f6caf70cc61e94185830d12b6137c2508dfc92af1824305860514f22bec1b48e2712c630346cf8c07139e290c50582f515d21b3c41f83c712ae390c6f64d1b9a362a8a4abc6cf12c22ec45218a0b0fce100441588f512ae37b259bcac514f22bec59b8ae9158a29e41b48e2712c22ec43f4840108061f944b18c0d1b3e25ac49288d10b36290c50582f51cae37d418f832103da396457b86631cb62c4461b8e4715e1396e43c88a504de0e8405481429cb31fa420084031486282c0b6816102ce0e8431d826f0a2622945884df59ace2a8c3f4840108060f0c1e38df49caf1cf452289d103d60c8c0628af70cc62654387870709ae1c9c34b806b0bca15fa72ac21d04a537d63f28df5186e2bc457b8e538cc2391e38d8e469beb2b144e78a4314162c4459884e71bea394c2bb84951589394e52289d10bca15d40358af70cc61c9c34f4df589ce2b142bd873d148a27442f2806b15ee198c3938707053e09dc13d899d148a16bc26e84df12b60c346fa4e4d8cc2391e368869a966f2bec1b48e2712c22ec46b38aa30fca1cf44b18c0d180e0bd40fb86cf0646031457b8e4715e219a43d2830b061a256c26f87050e222cdc3474e278f561b1c36786cd0b2a) (ReplayFast.packedGroup 6 0x251c72e87e7130e261445c88d11cb20e7272ec2f507920afc1cd871711a622e44f84b9d85ea2e726f5cdeb01a530f651389b3136a28a42cd83c915860da441f8abd1cb61eac2ca86c70d9a294c61e8abe9cb70bd41e4896312c22f4460688d1176226046c2839d0fd2173c3058e5880030ffc0008a6713d633f65ca8a7697d30734146826e93d70ffc53383f9110316544d2839119fa292a000c82f072200fc6ac800106b21ec444047af8dca1eba440c03f07223564417800106ce0da41ac83ff07f22b0c5508a5f052e22044b98bb10fca22164428aa1139a18e245ec2ed0f25221639e89cd1c5e04041a887a313d62bd2440cac307fe2a8452f89cd07f226042de86388d531f9461b873d15de1b6c334878b0d7a1c1c16482ed04820a1a31cc10106a216241aa830b061a15dc2368042852f1814717400187fe074c0008b95143d00060e9840107fe100c2cd82f50792000445c890919d60c844f881ed018a39746bb81191cce15ec2de898112e625f44678bb1124a009c6b9863b0a262202013c9e91cb627ea000c59b11a625e44c38885130222ec45a88bd0b7a18dc31c8be510ea1aa40008297007200dc4f78e0d023d000601480270002047a14bc7e507fe0a5a354cbe907fe1aa43f282978b360a5c61b8e6b972a304c54e4e67952a2af472dc37d19150a5e200840310a22c4443e82968d532f7c4ee42979302173c1e487cb1b0a100c17a8b3103e60a4438a82970742050c05980090016223432f86a50d52094a5d0ca95170b38bc529488592f20bd45cb8ba083a70ffc0e989791072221451f8a1f0f5616543668a131c7228da442c3c905ea074c4bc88b90642031448481ed13e233ac4be892512e62ec4467883908020ffc201859b1cb61eac2ca85390d9a01542e8816702c20e84442872b970a18ec289872a970b18245c24e65892a1a8272dcac31ba72b9c44cc4950af914e64bc883907fe1eac2ca86cd0a7222164ee89e91c7227fa29cc3c912f222e448481ed05ea0c846758b9712fa24944b98bb1119e100420185390b9e226229cc5950802100c29c8b31110a2c440dc86090a2618ea29cc5950802100c17a83c91ae6220429c863b1cb6374a6b9c40108060bd41e486091103396c58841d385ea0f244c08d850b7a173c5fb81d3117220e45cb890919d60c844f881ed10a620cc062886d18ee1654069800b015622044804c778af62b0a440c7ab0d9a22025fbc3c9147e289c41f88891465074e0e98bf703a631dc2ca8a069133396444c4c7783a6261c1e489811b0a100420185cf0b7a1f2c2ca863715861f94444873d15ce2bd438a8b31162230dc5778be38cd22c025d0c8d31302173c6c2840108060bd41e4890919d639640f6889990a6399c1d041d3930216f41e481d314be294c41f8a59111312542bb486583da2caa0e9c9810b7a0ffc1fc83c9072221940e98a0713de27a441f837b020227ec1a8830b061a31dc2bb4865939626cc4d5883f06f604044df835117422126247857683a7261c46989810b9e0f243e58d850802166c17a88650c6e074c1d0829110a622ac4a3826f0e2e07545f189f083a71f9420083ff08060bd41e48e59117622d45f2888d1cca07cc38a829703a6050c004800b1cd630dc4408889109222641178d729cd701f442d8881108e1aa46b941d390f621f4423889510a230dc6b981d3045d399659888531066224c4578b11128e21f461b814305be1c5c00481f70cee08bc1294e5985ea33ac1908833015221f40a14865930e234c4c085cf07921f2c6c2840105ea18dc43283a10522214c41988ab04de3926004800d0ab5219620083ff080602cc0a1887b10fa211c44a886510a220cc0068c3703e633ac14b822f11762f946b9c04904a120be01f882f15c229ec659ccb309970da41b384cb15f932ce2e6898112f222e417a83c90b1e0c8457e80cd099520be01f83911ab235cc4178a6f1cae32cc73582f5079239243f48987130a22e45e883210ada2602724c2f50792064c1ce88d3117239241904cb39cae29bc2cd8e651cd628bc4dd82f50792235472c87e691ab0bd41e48741057e2b6c56c839b0cd21b6446988d5117225fc48489f10f9607ac6598ad69ccb395c5378a2f137627dc2cd8e651cd70d9c7194e67915609ba732c2f50792398c5fa8e59930e261445c8bd111a2255c6758981073a174c72c88771925398e17a83c910a2215c43e8e6313021f2c2e985d519262e766758291173a22d2731c2f512f225cc45c88cf1cb20e7272bca6f05ea0f2456e8369107e2b5c623896312c22f444688bb10f960e6c3f3871104da1cf448e870715b5311e56e8a6f146226f43d586c70d9a164c56c8a57187b19845bf8c471c72306c07f80fb12ce1d4c00c8040905f166c17a83c90b9a26044bc89731172233c5d8839d07361f9c3f482bf0c1618246f98591105e285c4f0885110fa30f472c482f92f2166c1e4882f06b6395a417c2bf117224246758e5903da20ba6f9c6090c1618146f98ccb8b9a26044bc88b90b360f242c78591140e28fc52f8b1110f239641ad8cca9cb30bd44ab83210192050a6b9c391007e35641ff8d731cb22e5454c4e5987fe39645ca8a669cb339641b38e5d87fe395a72cc5cd130225e445c83ff05ea0f2419080cd1caf2f7c723cb95149d35ce6b98df314dd35ce20083ff0806))) (q (ReplayFast.packedGroup 6 0xc347208a048b3b173459a44e98802100c17a8ac315a2371c5038a3f0aa2181c4c0897912e625f448088e5176224942d085a30fca1464235813b1056214447d8887099a06e4274863a804f000401f83911ab2009c5378a6d18ce0fe41ff8a670b3a33f238bc551019224042d081cf105d16764408a6e804f000417a803f07920e446ac802715921c5c5f988b5177a233c5d8897f073a1fa42ce898097e71c5c48e89f11c9d247656482f507920e446ac8add107e2b5c675891d13022fcc45a88cf1c1124764bc897310722ec43d587e70d8e1b3439e891d17ed2fce1e482f517e538964b1896111a238265d8839d0b3a1fa2675cadd05ea2aec2e38551130225e44b9883912022ec43d586530fce1b1c366873d17ef306c56c471787fe2a645ca811995920f241c88add107e2b5c08c8717177a25fc4b689830f561c4436386cd15b21cae3308c2e8e2f0f2456e883f15ae2b2408c890903d61c5c4bc88390f561b1c3668ad9092a31c238bc3c919d62b7441f8ac9145e26ec1c88983130213dc2e5851190a60e0e4a3871682332b741ff8a9905ea0f2455d85c7130225e445c883906421eac0668e08804f00041c8803f1ab2009c6f68c67136e27cc5158e5b01362b4408c88b5177a2ec44bf8e5d0fd104666338a2b13e626dc6f682f507920e444848ceb03da2f7c52a8e670fd226145e888d1130626041ce839b09ee2fda04dc3c9107e1eac56586c70d9a3894566402787fe0e0c0138bbd12fe26042e1872a804f0e0c20083ff08060bd41e48b97121233ac19089f103da391c2e18607130225e44b9897d11ca2ec44928e31018e0464013863b0136144c5888e6b104a155c2884e3193e238c2723c3ff0e572e5454b438387fe0e0c17a83c902ce170c4c08979117220e419089f1018a374c29cc7ab0b2a1b3444c8a59153638e457141678802100c17a83c913e628ac5688e4712f225cc4be88b9119e2ec4492890919d60c840f6853900aa17440b381610e560e82723c3ff152e26e41fc89810b7a165452a8d7386f618e21c1c2f507920e0c63389b713e628ac55c85cd130225cc4678bb107361f9c3f48bf5057e182c7314c678b86181c4c08bf90fd1255e2e6898112e62ec42c78c670fd10e0e1ff8d9507062ae454a85c3130225e445c89f10f5e2af21c1c40107fe100c17a83c90b9a26044bc897312fa22e44728bb1124a2e5c484895719d60c844f881ed019203346b986070aa21f942d089010a3211ac73b83831c8d39de26688fb00b2275c007438380a613a431d81b91106215c4f489fb0706322a6b9c0cd0b9a26044b988cf13e628ac6b98e309b2b0f2473b8ab91586170c303883f13022af44bc897310722ec43d587e50d8e1b3439e8d95157d39de200840305ea0f242e689810b1e25e44b98ad11396281c51f88b911ca2ec4303855112120c843f285a1120207b4064882f8a3211ac5894001800229ec265882e9c67063c056814297e70c840628b9d930223562de857a905f20bc0008a7b05ea00fc1e488d512f222e419089f115d6031444c8ac691ab2b1c53d828d15fa0f244c088d511762d2456385bd0aee11ec4448c1315d6216457949198caa1b2c34548d58b7a2352146cac705ea0f2441f8aeb1cee0f2441f8aeb051a2b1a46ac2f51c1d0af615e826e800320bc2cd8391007e35640008a6f123238cc51789bb13ee0bd41e48b3f15ba2e744bc89731172233c5d88321073a1f9c3f48bf502c202a446a819317e52e7617a83c913021f2c27b8b9d0bae05940b6839d064222e44694919923238ce1b483671c662b7248cc3ff15322cfc5ca8adc8baf175c4198918967f2aec17a83c9107e2b5c59f8e7792f222e473ac3211cb3031444c4b3f95760f2441f8ad7051b26042de8888800320bc2cd803f072235640008b3f051a0d6472c87e9130a2f444c085bd1bbe39be1ac8a6b134a28646e7836b149638bc31c86290c4a105400d80171cdb006448b4e5986b233fc6efc7b114ed33fe6e7836b052e292a146c9a3142e0bd41e48ded19fe1fa44c3898511722f444688909064226041ce839b051a073405485cf10a620cc455887d1cde050a67fcded13c2285c17a83c90c161824736897912e622e44678bb106420e741cd87e70152377a5d5c2f512c6258460688d1176224241cd87e7053633fa59fc3911ab22cfc5d5835906b60da41b38e590fd226145e889810b7a1ec4739424b83d2022c1254e739542297c52089cd1c5e18e43148625082a32aa738c01912a939663d88e3d95420a5c52f4bab967e166c17a83c91bda2eac17a83c9130216f47368e3d0fd12fde4298bf69bdb0bd41e48dec97ef39644558e6e9147166c17a83c911462eae4bc89731172233c5d8890919d60c841ce839b0fce1fa40f680a9057e182c5d548a38b360bd41e489810f9616f42e78b9d17ee39b43f48987130a22e44688b9712120e741cd8c9303da39644518e6f80ee09ba736c63713012cfe61e8e6d06b62cfa736c2f507922e5454a8e6d1bdb36144bc89731172233c6f64e6d944e26cc2cd82f5079239b43f48987130a22e46648bd111a20d0c4c0839d031e173c72c4e6d93de289c4d9859b05ea39745e88a489ccf182430582f5079239744bc89731172233c5d88321073a0e6c3f380c71bbd3976304860b05ea0f244c087cb0b9e2e7459888531622) (q (ReplayFast.packedGroup 6 0x4641b3835b1542059c561802715a213a4633402795ba17344c089731762233c1e487c105ea009c3f487e7073a0e6c5fa86050c160afc6654027804e2b720b3c09b14ee04f408c835b15420d9c52f8359139a2b743e0839102ce14e456841d38e361a620b3c09b14ee04f408c835b06ce0d640b3898517a226042de8e7282cf026c53b813d02320d6c1b38e3d1542297c1ac87c10fd21f941fc888482332b7453b83c90f820bd408c81d31586255c2e6898112e6233c5d8839d07361f9c31b87e882332b7453b83c905ea228c6e3898112f222e419089f1018a374a04dc13d07921f0404d89bb145e29bc1b4883f15ae04642cd81671576311c72b8403080237d208cc1191239059e2ae8369167d026e04d836902ce1ca231bc2bf1be5059e04d836b06d2292c4d28dcf06b204f43e0839102ce29b429ccc6707f220ba0b3c55d06d2059c4c28bd1130216f4737416786d233fc1b58a4b134a28646e783590f821fa43f283f90e7a0404717863906a217942d587a31b5a29d204dc13d07921f042c78167130e261445c883917a22dec3d587cb03d61a043638711013629ac7328a70813704f40b3898517a226042c787c10136074c61e859c813704f40b3898517a226042e189871072228c04d4167827a059c4f089a3142e1f044f587e70fd22fd4302860b0a7216543d58637149638bc58b898114ce29cc4bc86a71c1514e63e08ded0792258c5e889810f96173c5d54167827a163c3e0816703a6319c61e8ab883a71f046ca8bef03a5059e09e87c10a72181c4518167013626dc5158e5a914715743e081d31bda15743e081d3114514e62ae83c9107e1f0417a8d670fd2074c0b385c3130225e445c88390642031429c413d800204f46b9413f8d3e2654386413d827a389c0008a49027e163c562413f930e20e439483690b1e04fa713c13d130e20e46b28a7915f60da47134ba78aee222423d8ba715cd04f609e8d6515bd38461858e098ce21e926dbc30b16bd13b62d184ed0b5104f60008a490f8236dc6b3813d1aca2a8c2ca8a6106f638bc53087c11ace2a8c4e887e907f20e444178a610f82359c5518a4513a21f9439e87e907f2040431c83510bca16ac3d18dad15ed38160d385b8910f06e442888869bfb2a747178a5a9be308f41a74ddf82ea02e40734db7800229242ca86051aca29e453083691c5e2c5c5518af107fe1b3411287ab164a37326d8cb171599197e17a865e827b000409e8d73902a2b7a6b2c81500012e1636a8c1a930738bc54c465f878e359209ec7c100020e4409e865f1ace36c43d7c58f1529197e3d789830c12182c3e082f5170a2b1451389ef15862a541b483ff163204fc4b18961181a2c8c43883431b9a3604004800b014e02bc1128b11064624440fb865e99fb163c51f4b858b1e292640a8afa827b260c09e4a0583da0c8a4c1c5910b2a2b0a3d7ca770e53163c535413d800204f4394881515891ca63e087e9004f0fe41c88026899704041a883551a660c341218a051bfa12bc5e1413d8c0a2e14302803f8b1e38bc52f40278b1e1ca2000c391007e35640008a9114ca009c09e87af150a2a0c3038a48827b2a1409e8a8114ca0e4454684cb130e261441c8bd113061c445f987ab0b2a0d646e78cb3949a2cd471781010b12105420b852f13e9132e5428a830c0e1fa41fc8d6714fa2a341c8859519662932013c0011522299401384cb0f5f261c66487ae99d70f2c3e582910735304e201840116211ebe3d8835906fa29f41ff8dcd044a304c54444cb800200fc1c88d591522009c54284cb0c6e2922265c4cb12f233243d78a499ace29220fac71503e91ebe30285870f6203b41ac837d14fa1b6617d8e048997286c4f289a70f9a1f241e583cd0f5e359c3f48e1114fa100c20084cb16622c4436c8c3715111ebe3d78b1914932e5453e4027800200fc1c88d59027a2a045428a8d004e261c4c2883917a233ac2de8a49193f16545264a49951a29941c88c9f0f560d645248dce993f1b3c64f4ceb951a2a1453283910f921c445f987ab0b2a0d646e78a4d14932cd47178415082e18944fa402780022a3401f83911ab22a445428595151a0e44526802717a229246b387e914fa0fe4659c37b1669327e4448a86966b26a464f4a498c0a38bc53e8dcf05f60ffc5244027949a04f454089a9150a009c2de86371ace1fa453e83f91ae5009e5268a8d143a26a43e683c3166a359c3f48a7d07f20dec080802706160d425f9c6c70d9e1b34543872b15112cd65268a650c0a38bc53e8dcf05f60ffc58b8a89164f1b341128b270f551ebe3e687c907960f343d749f5943a005c00d801912551ebe54286090c161c4450d89e5134e1cf43d78b1116621c4c5438a8b0dca198c440c9f50f491ebe39e874115122a2c33486d91835132e38987af150d009e080837b08aa114c1aa81bd059237f41234001807e00040138a7b099629ec4408db7130225e445c89f115d60a3460a8afc910332cc570402780020e4401f8d59004e0d644408a6f14da319c1fc83ff14ce377c4d2835906d620bc5254881804e000401f835b06d20d9c4408b3517e52fde5e88980966b0e446ac8c67166a2b425f9ca9915ba37c452b4881804e0d643d88880966b2a5c6f88a549103009c1ac835b06d20d9c00083f9072227345508a5f105f04041aa83510616) (ReplayFast.packedGroup 6 0xffc1fc8391078a164c4b78aa314c2207c4e2c1c706f6116415483f7030a153c328496f86d20f0c2c9883f07fe25bc409863d138229641f789c5038e34e44e8c54d0ca125be409863d0b260ffc4b785f1138b2eec0178031135a26840e3837b026925be39688130fa922062238650878b0da41ff83f9078a20fc2c98b9310262544413ca9b188e29621e2c3ff07f20f142c98b928ad3207c41380f4878b1f041ff8401078a15a44b74827838a22022b4c36905ea19d40fb86cf0f56258c4b48961180e30345f28b9706462f6c0648569104e244444988af0cb21954710496f902618f46b2895190261cb43eb47db8aa2168a049c093139a290457d8bd515850e4e05b80e6812700040498393158a204c4da8a2919022b021c9c60506d20e4c41f8c7115d2392c1b482f512c6303473a439386d20ffc1fc82f5078627145f9839303ee1b3c3d5896312d230345f283231a8225445c980c705ea303419180c51ae62b4c3068c131082339a1c9c3c312a2291457487db1725024e1c9899b0126290c5ea8a268fff258c3d5439386d20fe43e08001072620fc3ff8ac5145226d455e872d12de204c3ef8d3905da115c322878f0f261cf43638bb28fff0ffc1fc800107221ffc63889d11546207c6478a61038e0dec22c82a907ee17bc31c4c8f86d220fc5748a450fb704343ed4c71902632cc31e8bd48fff0ffc1fc87ff12a22e4e5518a61103e311a3ffc10d06d220fc4a88a4515d21f6e02684ec8e570bb43c744ed8a9e2e4a1c9c36907fe0fe417a83c3138a2fcc1c988390f561b1c36686cf0e5628a42768abf021a153c02688dc8e5731c42cd87db191e17b42f787ff13a22bc457480f50e55323e7028e0c8fb71f6c578874715ed1f6e2f687da98e337d47028e2697e70da44e789b3172e204c2f68bbd0fbe25b439687ab0d9e26fa4e2ca0b13de25464098c709103115c3c086508fb7204c3ef872d1bf513b65628a53152a204c62343938f82261c3f2873d06d20ffc1c987ab0d8e1b3436787db0e7a13b23edcac5157e2af44098e1289db38344098e0117e637ea1c9c7c1130e1f9448a8393072a0f141e3840108060bd44b18961181a323c3ed8c131bee20ac4a884ed0f3615642ab882503da217c71587428fb71f044c387e50e7a24541ca83c30e7e14642d285bd110203142bd8ac5157e2b04409871d0cd21f6a440c36905ea0c8c0fb89c5158a2afc560888115792716706836910262712647c3c3191e382c6478df512c630341e1836905ea0c8c0fb8e2710261f7c6fc872d1595389e569828d15d1382e0628e0a991f2b1451489b51572204c3098c8e9c4308bc16f82529c1b2bc45f98ae89c1737d46b98ad31c0b204c3ec4df58bda17645694b5996b20c826f9c6131c5d073e0e781fc9be303244144ded8cb624025cac81d1729379e2b683209bbb13dc2884dd392e623942d04da786f6379a6cac1c70c9535ce2ec857a9acb27046408ae4987b207461e8723075a1f52640cddd0be6320269fc61f0c362cda445cb4911152f6e01b803b13f607dc12a47378e6e2f6a67fcd4103ee28ca665ca53188f071c1bd8454987b30f43318723006600d434f463d8c7a311a659c031006a26d42f685808c7b027c051863d0ca1323e2ee8d3e990337746c683ef1a71311e04f80a30c9d26e664080111372177462385b503820562638c5ed0fb10ade12c8255056e0b7a623c5dd0c26192a61ecb8d12df0fc44b749c58bda38045f98dfb138a20fa5f9c4950cc21b546388e2103b21af25c2c66117092eae0e38ccc966b17b4444428d8bb22222000c00110360a324c1c5d112e30f343e644cb861637c2146c28d1522000426589830c0a2a343e08a6507222eac4b8896116462ec43f38bf314fa373c6e6822516692fce39e8a8b0b0a161c25084a5020e042449589f5047a0b9c20a828105b52eae53286cd166b2c5c544498389961f041c887e9130e20e45d58971951a260c53244cb951a2a14532839107f20ffc53e8bf30c0a181c5418971166a25a45aa84cb193d25c650e8a650d8e1b3454484a912e2329c2c6810712552fce1ff8a7d07f21f04532839117562cd44b08bb117e61f9259aca8d166a1eaa5f9c3ff14fa0fe4546839117e62cd61ac836d166a29325f9c3ff14fa100420183f9151a286c4f28a850f5625a45f28595149a0dec5f9873f10ae210c4568049187a0a4e12b825505260b7a61eca4d14fa0874080835497e729341ff8a7d143627945448bf30db61cf450e89a90a1e2a2c33486bd1b4e090412184a313f22cdc1868cde97e710042018c8c97df25443a14bab951a2a145328bab0ed62fcc5cc4bab94ca2a343668a890d9e2a1c33086c718352e662c78a808997181450e89a907220fe41ff87e314fa0dec08084cb0b1a0d54544849b17312cfe1128dcc9493197411086ac910319a439186d51101260e3d583591b9e0db4659472b8daa1caa146c001004e260c53d828d10362bf24f5c1b113bf249431d428d95c20da42c7828c934b163c5634983804e359457f4957814e03ca48ec1f71c1a0c8a013c0011036009a0eac1d504dd228e4c18a56910b309c4c0482f86ce323a369cc27064118de014802b064914e606288d48707214c0fb838289d31e6c34541678da61eca09ec38f13bd0466477849e813738142d940278f8204f404d8a7715ba))))) (q (q (q (ReplayFast.packedGroup 6 0x3982697c3210686058471949c980c200c400a8013002200cc720833312aa0e1c2ca8928812334bc04889c8885f0ccc21783349393202c4e487f69a5f27246974e4b802a004c0088e4a9cb720cc46c83d29c83018401880331cb527264e48631083a202c3fc49c993923902731c061006200cc1f683349cbb32cc4de4e5b87120cca72bc3d7077135e63e084031af134b611b841506a918de31b89a080c334b4030881f1379391e2a78e469ca310146c087e680c30054009801100c131f64cd801500260094008873d0e8e1f9c3f28927080a31f43648c249c9f0a0c3834e4d802a004c00885bd0b9a24ce499802280c301844aa8e4b8b1e0d2a723c035005e13222b8c571064534b600a8013002201844aa8035006200bc2be89b50b26163c4d089bd0a9e13040e3812d19ef160c3274313805e00cc1894ca9937a153c2644c718d9e07dc65487aa981f06b40d383bc97f718845ae49fd8b2624a21a5cd0900450c4e177826a80c71d5c20d87f680c30d2c0308cf713a9018618989a9060626c40088013002a0d2c4fe83ed12b61ef41e18d09136a303c4de85cd0f9a25cc4678bb100c601843018301135a359c6a286050c0e04dc2da891286970c4c1c489a88627005400980110696256c408831296f3195c32c882092df07dc4b743138f5a004400980150696256c37586f30dbe1ec44e08917124e07dc5bc8939195e1c443eb837d06252de61ac8d09136a0bc45de8e6906450d2e377834a8f67187463840918c6218bc20d80908c7f0d64678434b97f61e8c69689c11a1226d401a802f002a004c00884c509921eb43d9849b0952249c1a580cd071e26821a5c6551a1226d41788015002600441c6891703ee1b2c1918b79117225744bc8309069626c42c389810c7e17344de4ccf844a333a607c81d181d27263b089c89c8302443af89c89657120423f8b2a9c6322344b94e278a5616e2189c01300220fb41ee83129c431c9c392806a9c27038c1984e0f80ce019439d43f587e60fd40354c418fae1f5434d818518811e8669887a09c1b1c6c3c44e0b82f20efa701c1f714f50a8e1dd82a3078138063298b930d0d37ee3d280bb061e01126fcc837117237d63448de78f3a0c7a6d4c4230771368e27584829117222c343484b9462006400b895888d7241448885a30b4e11ac30684ef10952ca60f88b289acb19a47284ce7879e1c543e54c8f8cb20bdc4884c7d807a31f222fc45f093d31f65988ba698e331f42c24c47900e2f7a609c1a302152f9e335866d12592e9e28d819916212e5e1a182c106892dce06382f9064127162bd857d030a2f9a46ecdbd16e5206602584c48e2f1e8c6d446a98d9e1eaa2b4c5bd0c0a191a276c01900360102049c0010722024c3e28569103e0f241ff83f909da1c5c41f86a915411c5e27680010722024c3e28569103e0f241ff83f915361aa635489c5191d1aa6276809300021aa45d344ed80020e4404987c50ad2207c1ff83f909da1c5c55089c514bd1c5e27680930ad20da400083910f8a207c31e87c10a9e1b9c40c897912e620e45d887ab0d9a1c5c0e386510c9e061430283f70fca1cc47014717809a237452d4637838e04d2276c0010126207c31e83c905ea043402684ed105e2ef44bf863689db000440f863d021a013438b84ed1585209e3068c368e2f024c000881f0c7a043402683670a9e1b9c27684c70c6e25e441c87ab0d9a12a455f463787921f0460980008ad32e5c04983c907fe0fe400085690d521c5c41f86368e2f207c41346a987920ffc3e082f50722164c41789cb140e28fc5508ae7116a2ef440f8bb112fe153c4c087cb15ea16f42e985d50e221c543238df70c0a1aa22b4cb9707fe0fe40008c710ad218de40f8c468ad30da404983c908020ffc20183f90f820bd4000881912f225cc45c88e5176218dc5bd83211bce158c480865303d6207c31e86e70a9e1a6c696856901ea05fc2ef84550c9e18143f28ce706f627a450f8717152d339e4ee8a130e2e295240cc001103e18f42a783c90f8226043e585bd0e2219440e3804d103131c65cb809307921f0417a8001021a164c4178a41177a01346384c8f94be296441fc369107d2f6e3a386bc972f000440f809307920ffc1fc8b97174e209c673883f188d2e9e000881f0c7a024c1e4810d06ce0134647854f174e2f6c2de89791301323e561883f15792f6e1b388b9107227c457387ab0d8e1b3426384a915c52e9e2a78367103e0f243e086470c0a2f6c45d88b5177a2d245d8897f12da1f943e5873d0e221e2436386db0f562e9c5774bdb86ce332a5cbc001103e0ffc1fc8b9717b6323a623caa1188e297a673c35906d211540e38a5e99970bd41e48e0e991f332c54a4bdb8dce153c40f863d09da00bc0268bdb038e1e4c32882ed0bde17ac0354b978002207c31e810d009a024c1e487c1172e2ef4638c97f182726043e585bd0e2220625b6c54716d92fce36687aa9033207c31e854f0dce131c32887930f12206429881c105ce0bb400c8212972f000440f863d021a01341b3809316f607ac5cb4bdb903e18f407a85ef0ad12e5e40f854f0dce13b42638da3103339343c987890d360b9c29886630ecd024e000881901252e4e23d857690332064600496f86462edc48c43c58e3a2bd2049c00101260f1457d8813148227346408af4878b) (ReplayFast.packedGroup 6 0x23164628a3c9d13038c2bd4e878d161e7419147258e4a1234382853108f13a162068e8302ea2c72741c37306613a06177878a9cff0d4c4cd83509cfb0a143864e7786660cbc0c08e769cf70f7c1f0806a9cf30c143338333065e1a6c34e81810a1239de158806a9ceb0c3c188895c9207240c4c54e738cce1a7a737c50b030a01aa516c557145939ae2548b7f16021b0c6a780fb0cda010a733ce670be634e46158e6987ca1f5a6e8c5a90b4206440b28dd09ccf1f643ea83e71855379e41b88b91bce1a2a731c54f0c8d398611c86bc9cbf10743fc4e5d9442006400b801b12b9393640a8e4b85de1e4a723c305060e2682720c54f103e1942347c02d00561a3a713c99f1426214a710c67b1bcd37ee71385b491bb285400c801b002e24a2008c01111b90fd600883f49a7f004469f44ed802213b239bc0110e6d37060088e209b1b00446c645f7802217da620c0111881271600889c49b7f00446fd4639802218e259bc011166d36be0088dae9b5b00446df40878022021a6d0c0111b590216008808480830044020408980220222021c01100850116008804493f300444fc4d8f80223702602c011180934ee0088d3a81eb004407a4d39802234e26a5c0111a9534f60088d8e9a6b004469a4c7b802231ea615c01118552f560088bd4977700445dd4c6f802231ba59ec01116792dc60088b7080d700440354b3980222ce2697c18502f20ef2684c4fb09c133de0bb815899030a841434bab82fe0722594c35f05e634f43d549bd8046163c4ac49a180223682017c011005d1ec6240847f165100d611182bb0d5900be40b8c80804b07c417b8322802b0de41aa401382120d42008c0150026004401a89550f62164c4d08025005e163c5d589bc806b00d43d84885910a2dea678c6690eba393a659c8010fed32a63b6864c98fb183c3f44c3d82120d5a4fec3d101960c9a4eac4550f0a11424e6c5470f11272640087f8938316cc2998704831b062c0c687e893731ff43b887f8935b0dec4d4c10117d5266e16a82468e131c243d54993843a0d5a4b6c2f91221239e40588e6922716f446448e788321fda432c5c70f761f32408c3c30775203e2e689808697203c600431385060f020c7c51b0d5504b614184250781029e0f98864812325e43e640618fd22fd430840258026004400a834b004a273401ac0150022004c01989290b2226f43778e4680670e3c67840318da61f2a012c18f00c200c4019802513520f5c19a4025831e26b404889d5002a004c0088313122e009401a89c080af0f0c2de87cc806b00d400a8013002200cc49686630e361a7a012c391002a004c008812d12b60f7401288d703ee1b3c1af82f30f56258c4b48c07181a2f94191831f02d60f5402b8295053a09646388e3f0cae239c4218049019a120a012c35f004a1e544b68c70804b0044009801512b607dc367835f05e6266c4c980250f56258c4b08c0d120a2ec4591832310f225b4638879b0cb2195c41080a90192029c0118cb3172e20444de88571226181c3f289b58a3216a24b6c011002600544ad871110ab20543eb412d83ee1b3c1af82f30722266c01287b90f56258c4b0896d180e2f446068bb11646339c191831f07a211ac649884f10ee23ac43c812d019a031c0a088550f3626c63458463090521e62038343032e1fa2235c7131c7e13cc3e4412d86be07dc17986cf0f56258c606831f07a20c8c1c8887710f204b40548140825b1ee41af87ab12c62f44673802505e6303418f83d113361f24389884f10d625845d8896916aa00540098011125a31f438883c306462c8c0308035006204b44de858f0046034c05580a7122211ac1a1865312260fe438283bb0b5e15e2096c9a1038e207c096487986be07dc17986cf0f56258c6068879064521561798993004a24446478657104203bc06388549267101c07883428627005400980110de20c4c1c58929006a00bc2ca8ca8902300d401885e30afd18de30387bf0fd2168c1fc813707750afe1ea883311b1063e0c782bf0c6e268400a8013002225544ad87b10b1e26f40e38817025b00c4017812d006a00bc2a78cf709811ec60098011002a0d2a31bc015002600444aa895b0c6e165472e46378022004c00a859312a90afe0088013002a063c4ad809113aa26b415f89bd0c6e16441a546378022004c00a818f12b6204473042bf93621f041ff82fb057e004c00880151cc624ac31b8811126624444618343068203b43d8838d122e2dfc11289269267004c0088015102224b461e89c10caa397a15fccb31022005400980110aa2244c30989b8831f26c404889ad057e063c4d489331c822732499c9ad0122063c4d4806100620054009801100660ccc684838713fa26d23e9c7c107fe0bec5d88b231ace1f4c1a1418f93aa1f041ff82fb1336264c01283c90c6e063c19088b511722ec459188cf12f232946b38bf5068636041ce8ceb13021f2c0cb885709ee0594649418f87921f041ff82fb1336264c43c8981190e25e44b98cc91762233c1a18bf5073a029c088818f10e121e600a8013002216f42b689328c6f00c4017835906ba18da15fc09113aa26c43e089ad07fe0bec4cd8993002a004c00889bd139224ac63383c91c9a2604643897912e622e46648bb1119e35fc5fa839d07360afc58888791c962734697835d1036)) (q (ReplayFast.packedGroup 6 0x19040e28d3d0f1d39f611b8c84816302c40a04e37846a099a718c3ff0fd724444c287ea9c5714bc02f4e25855a0ee26f1cbb111ca1fa43f285a1058a14646464dab94fe0bec53e4da989fa138a6d1ce310f91359e55681f714d128365068a669a8b01943014d2d817a0562693c05b002e13b2687c59d1576171c5644d07918216ec2d981790a0e180a675c0ff0b0d336611b834e99af10a46454ccf8c5e1d7e3af87f499171d843fb4c8180b6006400d801712b531c626284c70a021262634c1a916d1319e025826a98b7012c1344c1785ae0172609c1090b0d017602d805c97cf016c3188dc50032005c72e804300820d5a049c3150125009e18a8026899f19bc2674a11861a28422fec05b02ea01aa2fcc5f900ce17f2049c24f01252e9e3e08e248f6300ac3d84b6f8f7a33aa5a1c7bd18cd009e3f08026807f164401f4725807638aa267c4cf0e492cde1b48c70910f025c4434a45938638da4c1c7bd130529062998daa8e131ef438441f58d9607d2413c7bf104d28f601e8ba6847f19b411f4a398f82359a51ac7c11a8928c63388e7c94530de46964a2588c2368a510c3091b51075614881d4943b0b3c63441db83b6320250cc0bd182527e63348be68a47131429184c893eb016c00c80170036249a4edcc5b0c7b016c00b801b003227e202fc05b182d017600c8b3680b7017451a805b1482343c514863d14623a8c02d8a4100ba322c51a405b93b6016c02e8a350c7a28c402f8699092a341a4edc05d0dce28d2471c37308320d3a462c3ff1b99213618787a48dff031c191405b947a017451a87110e46016a092c30908460d3a073c30102020ddc1a940a182020dec66e409f803a039a041c3011a6a1bfc00e8e7e80b7016c522407f803e056202dc07f145218f4518805b19b100c63de83c90061016e02e8a350dd62e2c31e8a3100fe28a466b805b00ff017451a80830c7a28c403f8b6e813b182461b407f80fe0e2c02e8a35024a01fc04e820311c6036404f409d80fe017451a80a1013a0e2c376826a824b017451a848f02491c261e487ca80ff017451a8a1900fe1c244628a388e13017451a86cd0107343c520408185320a54129407f909a29047578a390c7a28c450c870914420d8c3d5896916aa258c5e8808100fe020c4ed87cb0f9216f42e18de3147a017c3d28a1d00ba28d4188830f1092238a4edc05d146a017c040807f01061eec3de8ccf0f4a28f46f18a2509360c4418789db11c51c2602f8b430f4a020403f808306120c0451289f506d20f243844b4380ba28d43de8a3d144a0c245c74a1d944a349c1e485b916862872757c05d118a28d2426c05d1099016e1c7805a9d5b076c10a4eab9086012412b4ea9905212743554c29820230a274ac2850e0d37d6119834e9b6b0074075409f813e027409a4cfb980e30346fa4b4380be137c5a14cc58e92328640584130fed2e4600e81d91a6928560108498923b0bcc1a244758832321202ecc01148218f4518805d16dd0eb63a08ca505823a6a02ec05d12c22c8c4b18c0d0106020403f847513ea3004520863d1462027c04e858f075a28a46668cc514420bcc50a838b123a286250ac0a1013e0274099813501da36d467d834280bb020c040807f08ea27d46008a410c7a28c42ca8a1500ba163c3d58cc51451017623a8c01148219d402e86c70d9e28641c58e95194111d66008a4108ea28a431e8a31013e02742ca8b9088eb300423a4ea7980e1a1a752c01f01cd3a8e1c78cd69d4333e43f34e9f8b9a232274ace9504313a6e32a86ac9d33076410a4e978e3a1f7274ac0a1013a09ac0ec82689c0309ac13481d90431376e38e87d488eb290431e847496a71c445a94db5818a0c840718a1c8c7b207c31e4d2b8baa1f3202dc09f013a016c09a8133016e03aa66ec3511bb60d5265fc3791a8d32f63a08ca4960b258c3dc8e948fa3137c2d942658dae2c1202fc05f148a099451888130c791bfe19980b71a6909966008a4104ca341a23ac58f146109961d6812508e215ec51e867111c602dc2c48cbf146a020c040807f075a15ec0928471147a19c447180dd13ea194c6008a410cd228e4364847b01b228541b587ab12c6301c34581f71432017410c80a1013a126c25a8d37043a0992092c3ad0aed017e1d6805e8147055c1df405f9802290405180a1013e027402f864914621bfc2c78595145228544448b170b0a161c2bb8e2f01b228d451c849b08ea12d40928a2111c633740ee8d3704d632f237fc05f013e028c3248a31180229042bd8d068d271e8c1bc835080bf28f404f8e4100be19bc33888e3014602845188db50d2615dc2bd80b9016e16e42c486f90dfe12d43c646939802341c520405f980229043e2805d00be3a5c3888e9b14721a4c51a873b0d923a645188d2b0fa225e441b8e011a0d1a4e051809d0dce1a4c2644e9b80ba017c33486610e753a5e74b8e9a9d3b23fc29d4e9b980229042bb8a290b1e18745184d2b810201fc04186270c3a378c2e18a308fa319bc33888e30f46020403f80830f921f443dd87bd0786378c51281571a5616e274bc47100be3a5c3488e91096a15ec2c480b711c619c451e4e99901218f274bc0a301421e343f687929d2b2f442e387c89d270f0c1934c0190363002748c47109313a3e0ab85b89d1b331c3f34e8b86b625da502c2f71409) (q (ReplayFast.packedGroup 6 0x35643e08ab49f330b6416887069a4b008424c88c11f26019c6924f779eee2bfa7cbc81f0f1d3cde79b8ac69f2b2ec43f48af89f2706b40d285b69a4b00746924f919f1a15ea7c7c30b1f0a0394102806a9f1b05d40ac4f8b80022ad21f1c2f507c53bd677a8a6e9f1300045584f878c4a3e027c2cf271f070dcc1974f81896a16127bfcadf0b2a29827bec7dd086a1f527bdcae5183e1a2c54581f714e93de66e787aa9eef1ee457b4437887610dc3c74f75870e384a7b9cafd1ee33ce4563419585e6065260fcc1f15c93dbe3dc8af89edb0f743ee4f6b85e62c9a7b4c68715c93d9e03584d71b413d560d481a307813d4e033806907ed3b0640f8ec0975f1b2474d8baf0f553ce62c78ae09e6f163c3098ae09e670fec1fe8b109df300647aa49d1903e2742766c41508b139ae17786dd04d10fce1f987350fad38de6fd8b410b7137be79983349b8b1d2c3a68d269b1f121426184f908f134ce0358f271e592f9e1008e369737141c79342ff85fe22323f8c7a306651fbe1058336827704ec6f747ed85aa09123b1c6db1cd50f9e33083e68d670c3418589a08c7b198436a8ed289db1acc318862f09da1fc43f6876317ce1e8c31e47638c6218bc3b182430fde1e8c1858f5f0d891fbe1218357187a160c11f4763861a005c1218ecc89db1acc317863109da041c186801708523be2276c6b30c5e18c43f787f708521d8c2768d8f0c791fbe35986310eca1d646e2876312591ace3f786b317351fbe00e8f530fde10a42158f028fdf3d4c18687fd0d723b32359c6b30ffa3ce46998f5f0b191ace214842b0fde1d8c78186b3011219ac79b834d0d891ace27686b297371fe43fa842b1e722da42c5473797361f641f887369ecb04041bd835499671d5c6594f63846e0d5a7b0c2e304c13cde00d84ab1e6d3d7e25780449e73042479c4c3d987a0d5c7668f391e823d740204c3d885630f2132c66104c93d3e084841706ad12c62588417082a3d3a7aec4af0d893d6e20683ba9eb31d1c57c4f57820e3d0278dc2cb0f1d38163ea8f1b1c093d5600b801b12993d4e083858c9ea3105c02f830106e6105469383529e9f00647814f4d8ea21d4c6934f4b9122213a7a4c4df1db53d1e18083751a8d3c0e25784b1002e01123b1c2410cda00643b1898c8d673c0c31e86b30b193d16180837519b13d0e03584970aed3d06336866b008134d669a80e900ca085279fcbd112613cf6773857a9e7708241994f398ec61d946934e77842239dc34f4f379b8a163279ac4230ff93cce183830512993cc6385870503ce0a1a797cd110fee1d546934f2d81be0cc2795c23b06a5337e18080e70202386466f8c4b00bd3ca63d5858f06be0dac56b8a9b1be629623c2c7850ef20aca793c3eb07d201aa792c5b50b66053c26b806a9e47322478d87d70faa17d41fa4f2184061a7278fc5ef1a793c76100832e9e371ccc1fa4f198502006278bc6490f06192a4edc3db07b201aa1f3c6d513b50f961f383e500d53c563ec87d507ce1cda733c8131ccd3c4e206834e991b1f9c5fa8c8c9daf0ed476b4f118e961d3400b4e6d9cda19bc33889169cdb1c1438682d30e9639b25d4c59b14122ea2787c0d90af53c367868a710d9a2b8a786c6c90d9e29ca737cae90d9e29e202dc05b1cdd39de02d8e769ccf016c7334e7980b639e2017c05b005d004602d801087eb016c1fa4d3f80b634fa276c05b09d91cde02d87369b83016c6e04d8d80b636322fbc05b0bed1ece02d87b29883016c62049c580b627126d7c05b1b5d36b602d8dac9b43016c6d0401980b6006200bc05b002d006e02d801a9b8b016c6e24d3b80b634ea07ac05b01e934e602d8d389a97016c6a54d3d80b634f24ccc05b1331322602d8c8898f7016c63d4c2b80b630aa5eac05b17a92eee02d8bba98df016c6374b3d80b62cf25b8c05b16e1013602d804c96d3016c5b4406b80b601aa59cc05b16713c2e14e8e5a9e13154c2aa8b149e0f0c7c191868b02d613d44274f058d9207e45ba829d063d3c0e02d805d002e006c00c80450d853c0632a86c90d0d3bfe02d85e50bc201aa77ec2ad04313bee1bf8e189ce3016c00d8e709957016c315862d19553be63fb8c1706ad3bde3ce83449deb2a641128ad89cf7016c73d4ef380b600447094ef185620abc19b4eef81be0e1c6a14ca98ed632a2736c05b003639b2634c05b06a61b0463486bc9ddb14b42dd8bad0b663bae0bc8d2c9b27161c608c0b7021530260d68d92852b302448c419586b60894365865503ee1a2c497893916ee2c8c4508bbd1d361abc1a08345006a094c18f83230a3a065414a816b10ae3042774c2d704893b9e02d85eb0bde01aa772ccc71d353b8e2f085b89dc33b7c57f87bb15a93b7e3dc87bf15a53b7602d80170036268276dc70d0e0a0b4c1434ed98e0a1c2c3388ed785a20a1a76ac05b0e5a35346204ed380b6125444486990d3a314c28582af00d530d61c68c349da314a423984e09d9f008426d8288970f1b8c5c34ecd820e0d5a696c1a31a593b2e2e388c89d931b245444ec78c360e0262dc6f118b53b161b28a7c9d87207c7404ec1838e193a75fc7550fe93af637887929d770bb422d4eb980b61e2c3c482ed0a9a34e45dd87de9d6f04140424eb5930a2c62759c3ff05f60d22758c1c10c9533d63dc8cf49d5f000453f4ea380b6) (ReplayFast.packedGroup 6 0x39026b1c0670c0a3ebc6968159103e0b9c3c7873d182e1f941aa898706b2358a25ecf810c0a3ed47d780890d8e12f425a86f11f121ed4808849115f22bd46ce8f9d0f56038c1ac8ef313ce04c41828040a02318143da8faf18ea12644608af900ce16e457a8d9d1ad234b43d580b906b204c27c4cf890c4a18a42c48a111a4e132c4d0500f893223042dc80671a5a1622806ca9f06c629d2805cadd14be16445614f8986e63e22804cf3915f936764b08bb11b391ed657c9009156629dc5508a5f07fe0d843da50099b76401680287b4a00f2ad41ff8aa2a00b2a7c1ff8ab09ff716cc7fd88c0a00707dc54750018bc631d27ffc2e70f1d056600b81589ffb176463a4ffb8b663edc0468b409feb163c56d43a59ef60e92044c6ef01113dee1818ff481133dec24480889ff30b4416582b29fef2b0476cc59314b902267bd84870111341e54d835f150d11b613e870c811331bc04440c18b1e29ba044c0c11ef611bc23684bb0112341c2dd840d1d823fda044c0c11ef611bc23684bb1ff2022428384bd08e206b476c8f9916161d2c00d4ed9835a189476c801a9ff31094213801b0c561d5429a4f7b8de23dea500c1ad14013fb6188830f13413dee7f6849501123fb477f85750182141c23d86c7096a1b6c2078411081a0f641768ff91ef609f444f8fb89ef72bd47bd8f789ff33bfc1ec830318223dd415083bf0b5a3fde50c858a9feb0c3c10b4ff38b0a18947e2c0191f893fc63138fef16d21fd27f7c6270b0930461818c109fdb02243738c749fd709e44964fe98352349a7f3caf51fcb2b6c1d8c58f15810e961d883a505653f8e559898115193f861b18b269fbf1e946ad830701093f562ef806a81831b9c0604fd3811a3f4a7e7c3751f9d10ee16c87f4887310e421d864e9f0b0c047c24b3f86ee3f3a44fc27b003219c444f46f386023f22186c1a9034a021418680c28753332441c87ab156629dc5778b3f154103060608089096a3e040d685ab0c4a0ea4693858881833f540448fb5018215d42ec8507090e1bcc7c48e4707123f7679383309fab3e0404480c10bb2178c7da86051dfe15d428383f90d8e1ed41ac84870de23e2479389e7066e08144d04f1b85b23c6a7e9c08f08593ed63138f809a4b006c00c8fb4940302340d28b410b75030604488c1097631d400f80c1140216ec0d68d251f7d3df61768fb29a4b0b641658fb29403022428384bd18ea23045008d25035a3df47dfc62500353df63778ed98c0a0fe436386130c06060c0bf8af50f6a0d643788135082a36ea692c089118231d400f80c10b75280600f80c10c4e16ea060c179034a0562044c0c101121a447cc8a011a4a3efc0d684891db13c3e0228bac982339ec19a408981123e945008fbf182234942438ed99efa2682608c0891f4a28040608d25083e3b6425a8f0f0af630442c44fbf9402030469287d1169a212e02080450b15022650080c11a4a23047c98e8f0b663b647d185330036008c04486ef1ce2184c2c7884a9f471c2c1da85b89db30b6458580869403030450086911f32349476c81ad1f893b660608a010d223e6469287d1096a3e8c45b80410b1522de45b8016940334940608a011f4a3edc76c8d251f4a3f127dbcfbf0b693b6669280c114020b645858087096a3eda748ca9b06ca2962500c8c11f260ea41d985b3148214cc74880691db10ece4608a010b710ea616c8dcb1db1030669283b301820ea424786eb9c6e055c49643a987661bac69283b30d2a03041d48fd31faa184c312801b002e26f64de89549fab2d347e885b28753023c16882cb16823a3c2dc80870752053c2468fd49efb005c2958e8e81833df40604fb78af602dc2c44da595fa3f2c3d5401186020dcc008832e81830ecc3728fb71fba0ecc69283f9018218147ef8da50d8e2a2c57c87e9130e20e457a8fc70f553f7e69283b30d2a12d424489a10b120c1c05b842e81831a440604fdd9fa634947ee84151f893f761d986911a4a03027edcd2d0b6d3ede1d98d2508361a447db4fd99e4e0cd27dbcfd3018218ac7db4fd795662a3417a839c9fab0acc0354fd3811a2d047c9443780022ada060c7a50b6a16cc0608fd0876710dc6928e3702ae0ecc3d2847113413f465a0846f01113f3e18083329f9b359c53f4fcb954a0d7c5484fc986e6278a7e3c35f153d3f163128edc9f87161c2c28d27020e12ac0224fc19c6e3eb46b94437886e38dc0d28fbf9f5a15ea7dcc217056510de692843711823e4c7dc85b2886f10dc4608d250b72055c1d9808708e21e923dacf7715f21fa44c388390f562bd221bc4370f6931761808c5c8f6b23047c98fbf0f6a28027dfc8c10b713ef60008fbb954e163c5554a018036005c50084989f7318947dbc01b1f6b005c4964fb3902a1e3a7d8ccf70fb93ebe57c87c1156110de46084370b713eb605c8f8c9b4b369457b4437811612f416582d9097612d43c78415086e11042c480bd14323e3409a4fab958a3ea62c78ade9ef7258c6038f7a9f3f2af47c3c58f15ad34966928f871f4a3e7a7d3c20505653e567ca89609a4b3e1c7d28d2500313e960d68fa3834a16d27c8c59514c5349669286711f3134960458d25003a3e4471b4d258dce34927d0c27f03d134966928f87118216cc0d68f9f881e00627bbcf6f1eed34963738d249f3b00047bc8ab29f37)))) (q (q (ReplayFast.packedGroup 6 0x6a5dcc0691a8925765dc83bf05a20a22495c72b00d5249e7b687a4922f24ac4ae892712aa245c1b18f6a9edb19943338040925b16ec0aa8d2490b3006c0aa85ba8dd72bbc53b8ae710b22a32044c0891f011a4632284568b5729ac1128a94842f276c13e8d71042e0ece17689db0565079e4ed83bc81131bbc04481e70dd50226243808883cf022423881e70b5640347b6408983ce02241d986910a0e24b43738498925b16b477f8fa105460c444964fa1861e09e41e0469183ce02241d985b1075616b41e0869104fa3bfc63a4f6d8c4a18a400d4d698c2a186400d4cf79532173454a4b5b87720b1c229448d85ce115a0f3c6ef03ce11bc24685b28f6b0bbc1bc8450891b079c237801f091a1ed42dc809b1f611ed6313808903ce12342378471096a12242dc801f1ad205cc04d8cf708f618143638f6d13aa1b6c3788b5b06e60e1c3da4f6d903e185422b82e7003512ee54081f714d512360f3846f013616e425d814f091a12144ed4d29846e0b6a246c089091a0c0c1dc84851a5201aa246c6f10919246e7e38a8a891b12340108217090a246a694c2751f7d1a560fb8a76891b1a54246891b8c4a01ac00d82750f0912ee0f3846f0b72026c0a7808909760c0c242806b1cf60ee413a829f16c6006a25dc1e708de16e404d8471096a246c0a784bb090a1bc403589db0042085c694801b04ea4072694c5330e552d8e29285330f1d246e24786eb8c263f9a25ac09b1382403400d444f9d1e26821d5c3111341079e37786f1096a02241d981e70dd616c4373844f0d8e0eaa2d8ca310b6226f21d5c3c307561e8c5b18e8f12aa24ac0218041122e246c1ab81f7165225725b1c7a30b6234a21d5cb6309f60f941d587491eda1c1a1d5cb630b6218141d583c11edb09f41ed806a896b079c1d980891ae21bc425a4d71861e35c225ac3b3011212d43d183bb1183055c4d044b58dce12d437581e70766113c04486c70fba23043a48ce590161fda460c60519ca23047fd857a9cdb07147204ce59d1e026c3828e6d12aa24ac4a6895b0e7a400a1d5c31106120eac4aa894d12b6373c38387b91fd52d8e2dc83af0e1926f618789bc8dd71bc437581e707663c9413e808907b20ee419f8f7b0ee60aca375c3b303ce3c9413e8b4d01121bac1dc830f10951bae0f383b316c62e3a0f3c1e71eda0eca0f3c6f11f6a113c1d9903d19ca026c375830f01121b1c81f83b903c226540f38fa0a07f33942dc83af15f23ddc04d830f0c0a00743d281e30c4a006417382db0e7a2bd43f2898710723de45d983591de540f61d986eb061e022481c827907b20ee281dc75710163ffa7d0c6251f4140e62d985b509f6053c03546eb8dd60eca801c7b906d22eca7e8c605176530468018a78937b0a141e0444f8766022418189bd1fa2141c2ba8eff1cf6113c60846918d221e92807c30307ae3dd27f5c73d17653f4604483b3137a15ec06e80e50606124473d806b1fd60ee24dec3b3011226f42838c751cf62ee40ab9038937b1bbc1d980891fa23a3c80789bd14623f9a807c3b301123f448074fa19f42006281cc6950606124c73d8c1107722ee42fe8feb84fa3faa7e8c30309f6230473d869507722ee460881570bfa09f413c8fd087671bbc1d9503784860d3a81aca6519aa29f2819c1a71c6e2d040468fac9fb73f6c2c350319c8e1e92817ce471fb140b6723832ea05703f46935029998e2c621d9c6e707650d5602e8d2706a9409e3848a88a04b0d7c5455023818a0cd205ec0bd008140860008aaa938313744e0501f84ee407617082b2802b01040218014a0370aa41fb4f3d80d6039479e501989ba18542d9501787420e6c80ac19102850af61d082bd073937163de8dc4a0272d0425e862b0ff5404617d8aa096b32d643d5500f8c2616ca806c70505a61c32802c35f06d6293a800caad16322a6a7fecaaf14722a727dbc70915193c461c581309cbb082c1974dcb952a1c5e2c78a98897b14b45a043b398de0eca1d4c3a9130d0ece25e808908f61b1c7da83b30a0e31d42ba8eff1ffa12d437882ed0db62d6c79387171b961dc422b8c650342162a6e5cb5b02a637940428307020a030a38bc5071e4e31d477f82ed1ffa12f404487170ee2115c229838717551c5e2838c751dfe15d46f287170b563e0238bcdcb0e161c5c0ed8fd887673ed425e847b0d8e0ecc04d84d711821bc436d8e5d0ee61c047c48b5b1e2215ea7c4c1c11c813c4607280dd1e4e01ac7d380849cbb12f41d9809b0db6135c37888c11f6a11ec36381530b6a15ec30c8b5b01ca03747c44b5b80022acc5568a691f9a29fc557836916b50ece37883b29b8b0f241d043b39f6a12f404486c720021cf43a68f110e96305c6e280191df2245c4aa83b31f363edc3028bb306b20d8c1aa8e5ca00312f425a900f0af6069c26e8f191ff716247e0c0b713413c663388f190e0d3ebe338827b0e19054e0a481531f133e240354b5b8f562d6c48c4f9d8b121e9408386710081069e2d981a70b713e266f280849b57338c6d54ef386a20d3c020823d1a4d2f661ff8a94897b12f48008ffb096a2f626b1cf3715f92f668008d631c6e2f640d3c1a71f59358e800900e897b3ed404486c71f02181425e84bb0de2358c57a8af9201a40126b1caf51ffa18647e08ffd0c32185457c8b410932358c2dc4d9d838e) (q (ReplayFast.packedGroup 6 0x18141d88abb0c12182c42b8843115a0b7c2ca804914a6095c71785aa87631ee4363896916aa41cc32a896d12c22c8c5d886050b36163c1d88bf51bfa184454c88f103122a142c28ef386e60c0425284a11ea22844779505d944e163c51749478c0a0964363854f128e1eac1b6881f11ba176c32348dd8a9e207c80e8ec10c9e1d2c3a681c111b9251e373854f06aa1954302825912c625a46038be516aa336c4a38ead20d2417483ac6c7103e3c9c80e873d0ee61d2c3a68cd519022a8c0e08c9ca0e7088c3a08e9aa0e313dc343506f8b26298282ec54f1d5a4172834c54f20c60db47608a12a0c7026404a86c71a82095c0f582251f0a287a82ec96117621b1c3dc86350c0a166c1d887e720af1cf480ec54f103e3e047fac7210e553e0603581c520393ca67938301081a3a141dc8f2384fa01aa756c71f09ae176c2864df197a2301c3898f0109e623224a3c6c70caa25a45aa896d12c6301c6188be50c0a234c4a38a8f158a37c439249478d8e251a4b6c03d00761aba4a3c7b912c22ec42cd863507621f9c39e8605128d23c632a8963180e12040fa8c3112d22d545e881f71a561a2c5988c93109e11fc4788e051c7625b44144d6b8b2629321d8c65512c22ec44b48b55075a1f8c0cc8e9b0d5600ec1d848d394360da467f43558dce09645718a7118de0d522eec5dd1026376a1aac6c70c0a2af4489896117622ba41aa88d292271eac2c9836314b238bc54d4355957a1b1c4b48b5512263e1c3dc865306aa166c7568f231ad50d5615a87410fce0fe42008405155a2a6c18183d7163a3a141b981551a7a3efc1aa4f238a3e146c35882251a462a6a756c7b90c0a06647564d6b8c6a27ec519861092272af47c386050a9e244c1b68ec114b1244e2cd86c7146627ec55e8635122618146b58a9b1be63c1e2c98a58922725a45aa891291a72ba455e86c7150e3c1c7c386c71e521e74329896916aa27ec51986050b3618d446987e301262ab47c08f23080a348454d4d2b87a234aa7c0c51b0d6234841128a9a91a70da43dc87e711a62c9c39e8aad1536207c184840d1a9609f480e81c51ecd3c8e0cc86109e0f2af47c38f2912d22d543dc89fb146618142cd863512263ab63f38df18e7a251e40f854f20ca191c3908e2492271f8c0cc86ad0d56088c1d8c51b0c21096637386c7183e096457283b1122637c453a86c70f560d641b1836d153e29741808b03128e384a6f8c963180e336c5818a5d10be165456d4cdb8d8e11ec66d8088922729d45768c1f1582244c6f88ff49d270a8475649139d2625845d88ac11eee244c57b4e9395821eac82e859306c63c1a489c7e907f2258c2c78adb103e244c1ac836d14ba071c72084550bb63c9a489ca3b14061f943a0861312250ec657686e715ca096460f8e931be22b6c1d885e31e4615dc3bc80889d271b1c7c0896312c22ec47bb8e929f03181453a90570f553a4e57b860514ea1b1c74990570c0a25a45aa906314ea1b1c6b58a9f0b0a3e042c384a10aee15f408380410bc23e3a6b5c961164625a45aa82250d5e35ac1a350638d8e1f8c8344e938c0a3a4c82bc36306da3c1e54f8e2f14b93a4e560896916aa0eb43028a0314763fd4489c81f0a9e2f4483187111226191a702c00d0442127c357448189021c4c3434dfd844a0d1c0cb90569be317744098e04967b18143d5836306da37f251ec51b140b119c24f49479e4e14240444945903e208e0e38bc684b31b9c60f86c704b21f1451d8a03138e2b945458a75166e07dc1b487110f5602244b18c07181a1a2c74984f5158211fc40a88230516367c59e8ab107ba1f7a411c3690e3225144a38853019e281441183228e4b07dc1b487ab12c6301c345847f12d22d545f28035181a2cdc52487250f323c147838df106451c961b487ab12d22d5452486ab0d5a25845d8896317661f9c28d8199147a1c9464a896c9d27178c2bf87dd018a3a4a836c8130fbd096657b8f770dce307c3638ae515da2a2c12c8a74a0d723b4241425983ee0da43d5896916aa2f9401a896317a22cdc38987150e22271c51d90690e7a419456d8d8510a6213c459884705be09642ca8048a0d32ecc833c6ab09363582831c59b20ca1cf48315065903e153c309872b1c4a191a831c7ab12c22ec44b48b5517661aac652851b0332415a721c73f1c854186083905f8942011282ecac10c263fd282dcf5106a139de0348e76a0b303742bf40f981f2010282bc58f0c212d4e6068bd10e122d4c5bd48d392c62f4441c83c90e121c44469505595020d7c54a50539d82298a820c2fb1fc1377607290409a3f05b46ee48d391a6261c1cd87e704da347a828c3c905ea0e6a827c36906da2932826c5d91d11245e4ed8f5a8dfb276c2dc86fd09be079c1df80a307f20c3c48b504b87b20a941dc4f5b86123d6a824ceff0b69411e17382da8c5718ac75f50458eaa1e3a821c5410f1d028e18880a29f333e640d68fd4987330e43f350419dfe15fa81fc4a108f140f60ab8b4d05460eec2dd8eff1c4a061427e8602a03b389432546498c8e112c3245003870e34ca7f5c31112a93f5600b8e709f8f38947924e4f8e9a393a712c5db1fa9084e71282129f7f13743a58704891b103c2464fb586da29827d8c3cf0f993e8642b88ad05bd3dae044885f8bb215da0f6c1ed05ee088442f4d4589b2) (ReplayFast.packedGroup 6 0x20e47bc840d06123ab21aac7e50e7a0d52423cb030ee7165452540118d8e1b9c12c80230fba0cec0448f6b002200043b987ab1ef20da48278811935a29fa3b9c0010fba258c4b48961181a2f945d888d30fca1fa439e83f9108e0d547e68a7f1f160da44b48b5520e619544b68963180e30c45f28bd11be207d44088d85021a214c3b9884e86ab1f741aa8576908f2a1455581f706d2276c756835505e22d442bf40118d8e022458180110f560d646dd857d13ce0c047c78d531341004632a86c712c625a46038b55186225b47bf896117621fa41fc8f23186e258c6038df103ea0044489881190221e0a008c3f91e4628bc5558a391bee2a640af8373002201ac4f382a1040a2cbc4ac47739166211c0248e34876f1e0c555433b84b2008c3ee8605076e1b1c373825900461f7419d8a73167a25845918bb112d22f944b18bd10c0a1c9456c860b0c122bc43dc89c313fe28dc0448773155e00044c18b0318a615dc52d806b0b7a0db414587c90e2629146fb82b90fce07ac16180111b9a2a723b9c0890c0a1f741d289db0ee21dcc3a5874d13ea31942c347dd8e3e135c2a584910bc2143219dc2590046181419d83b78e423bfc82485fd0af50cee373825900461814044833b1f361ee41d2874b0e9a320420881551e46085c824433b81121b9c12c80230c0a1c9436383b714de0cec3d58595149623747178f78867729e4537860b0c12285c4f089a312c625a44b08bd11be22d545d883ad162201f442d88e111e60cec53489831662314c145806a86772ec432a8391074a1cf474d87e70d56102451e833b11190ede04486e70046181436383b7130e20e43d5836d11ba3de4717904e876f022437382590046181439286c7076e1eac1ac836906da1f7475788dd86b22c0c4f3857d1b763e3c2c284a112511f7604489db074a1cf43b887730fce0fe422943b78112195437382590046181439286c712d22d541db87dd0caa25a45aa896d12c6301c6188be517a21f9c46e80011f16234c53f8aab03ea36143058e4291bb1f9c39e860511ba3bfc6f288fc9227165450948fd8afa358406e905e8f07165452843b78c0a276c1d2873d0fce33541fc8ead06120edc73a43a593b618143c183551e4a0bb413e8de51f710d564ed8eff06aa085c17683a491bb16d43e890590afe054c7c647dd8fc6419a3c1ce7b060615dc1aaceff04fa0d5438547258bb2139e40f8e62804709640118abf09ce152c1d88ba089cf2afc5d084e7157d008e637802287cb0f9474b43f580022ab21aac5af077d03061fa87dc80470d54373825900462af45748f870f7229c436380c112c2184c48940c1903e153c1d88bb11255008e12c802314d60304535854f0762139e2c9861311b9008e392905d0e4a0d5412c84e7158a008c1ac836306d20db454a8a8114a60c0470c87831c5d20463dc896312c2301c5e88df1176207d44c18c371bee1fa2011c7b9157626cc4f786550d8e1eac5d9896312c21cf439f8c0717a237c45d88cdb03ea1fa41fc88f1154e23f403380690e3e135c2a58f670a1a28c43d1866f0b7a008c3e68157102123f64f789b315761ee45d9873f0f56258c5e88df1180e07d44b08bb10fd223c455383f90e7a276c7918a81195e36143888e43067e101c2ca8283152a028452948f1930637da273c72509ce1ee47d548a39e463ca41fc8b271545139e39284e706b20d8c1b4836d0b1e2a1454c8a5711460c0470c87838c4a3d422d6c8fd0a75139e392865506aa096436387ab1766258c39e873f180e336c478878300ce01a4273871f09ae152c7b3850d0f4616f42d68fa912c22ec43f483f90caa25a45aa896d12c6301c6188bd103ea1f342c783c307762aac1e68df68f0725845d887e907f219544b18c0719b61b1c82b86250c5232043c18a8f1f1632bc4ed82830e220cfa3c1c6290c4a320417383f91e4e3c8c803837306023bcc70c8453009a1e0c26048f18d8e1b9c1aa87250f5625845d887e907f219544b18c0719b62ecc39e825920c6019c034871f09ae152c7b3850d0f4619c433785bd0b760854478895b207a02e47c58fc9200d23c632a87ab12c625a45aa896d17661cfc5e888f10f9a163c1e18a8512b202e419a50638d8e0d5439287ab17661cfc12c8fa920af25845d887e907f219544b48b5512da258c6038c3117a237c40fa88f10b1e2a147918aab1bee17544b8472584b21c941b6861320ad24ae3f2873d1256177c73650578a9e0ec446e47258c261c92495cd3d125537f63a682e7081e3a8c22b47258dce1b1c3d5896917ca09642a783b106aa37f43928ac50f72415a392c6c70caa1eac4b48b5512da258c6038c310a9e0ec483187b920ea4074547873d0e49418e363854f0762415e82b8bb29e4739ec1818ead87760ee40a78f229bfb153c1d886c720c6234a1aacc6f06a9251e5d08abe86ab0964363835514e62afc5788b3d128e2e862c78ad885730aec65282b90582094a4a3c60512c22ec44b18bd10a9e0ec43dc881f203a1cf43b9874b0e9a32944fa83f90382115c02bc0570c990ec638f80891d590d561aa8a6b018229ac302854f0b263b0452543558c0a1b1c4a383550f560d8c1b688a30b1e2e821aac94706aa0ec41b1836d1bfa2e863028ba09bfb18142c788a287633eac82e8963180e07d4363896916aa41cc32a896d17ca))) (q (ReplayFast.packedGroup 6 0x564aa8a110029256634584f50e3125561858df48af3137c2bc814f0bca16e2495c309081a24a64ed8eac91fb07c415e48f191a623c2175c2eb11f923fe1778385103e3c9c22948fd870a0fa440f845291db173c38988c885833a6c16087e680471c8401148dd87be082c181832e91a71c541e58d7c90b3339c64946eb8ce23efc37580188dfb00843378f488dd71d3478c45b1903e226a2bcc66f09be11e46568da087eb07fc13d82b287cb0e2c0e3845a878b19bc26f899c80231bc400843b189ae28c21d4c4d7030601aa1d2c66f09be3efc7278858873f060c19b42178e7a3292011c3df05d609f410582b28023004401183c500222bd400883a515662bec37380230ed21df43bc871114ee2b9c5778a3f13961b1c3908d3d0e3e057c1cf83b115ba00041d481b1042e234c56142178f72195474f85cd042e03044b9897d16622ec449288ff0c7630dc29d43b19c4a39b21d4cab307d6327422d845715420d641fc83a914710e7e0af8ab314ee18141cf88d30e4a00021cfc60515662bec32a8a3f140e272c3638ac307622b74304860b042e03046fb839e8763181480e43a580222bd400880230e4234f438f83a51dfe234c37e43a58dce2bbc5738a7715f60e940af87b90e22195451f8a0713961b1c56183b115ba3a7c2e68217018225e44b9897d1662330c5d8892511fe41cc61b85b08317062c31d43b18c263f1a1d2c14f02be1c4432a8a3f140e272c363860520922b0c7e38add0c12182c74f8217018225e45988cc320e62c42011cc6f00450d5660680d18ade0c8a011c01115ea004457d87b90dce022453b8ae700462a340fb80d1074a0d54559800107920bd42ec83b10af2261c06288b906490d563738011004629dc5738a8d01a20e943ee855d15f61ee40448aef0caa28fc4e586c71ed6276c56e8355130e261441b8bd10dd607d46c2846b00b223b4241846312020bc41798ead081a2a821d2c7dd01121814392800115660e944ed83e51ae22372068c01100460224068800115660fd429088dd867625540ab8311207a2f841e086290506005a454c671061e36b22d8cb110a76063431d40d1802203421d8c7e90762024c55943b18a9e0ec44ed87e50fd21cf41fc8f97203a16c475682e71ad23faa068c81f0a9e184c83283a501a114865188d7104b3135c4ed40d18e9a3f5401fc1c10c9d008e008808900461f74793833b0aee15f477f80dd05da1dec4aa402380222bec373808915ce2bbc32a8a770d8e2b0c0118add04b22acc290803f0182195410b85cd062a1ee451f8a0713960cec31486251faa1d3478c8955014a23744c389851152330c5e8898300b220cc4278c9311ea21b4068873f14923aa2068c6551c0a20a471d847f0b2203442b948dd8fd228e41fc8aa106e6284201fcadd0182195410b87b9074a237401f873f186e261c6618cd51d362a8410e85dd86020dcc1a7403f95ba030432a82170f7228fc4e5803f130e26145e8898300b2324c47a85dc807f2b7451c803f1541237656e87b9147e272c1fc87e9130e26146618bd11306016464988f50bba1cfc66a8f51154117766618add140e272c7028e3b120200fc808452180222bbc3738ae714ee2bec561865500462b74060825915661b1c10b8a3f140e272c30286090c1614841cf806709ae16ec69685868a43182451f8a0713960fe43f188f107fe25e45508cc306020dcc74d821d069d0e7e3dc8655073e1d047469072873f2c4442d88f3073d03060fa871501810e7e4528b3102be260c1e6860312f225cc2da8cc3119e04dc702826f073d096618183d707ea3c8c58e83b909ae09640aa82830cde3efc00d43f587ca13743a58a311f461c2c5dc8ed717c10f9620784111fa90e963a58545094a1482011c54f0046207c55983a50c3218547ea874d1ffd0e962a783b11e4e207c3638f81203a0bb439e874b0e9a3f540e08c9d154240a466a40238a9e0ec473d8f230046186430a8fd51f320a0c338866f0146255212cca3102ae255210bc713090203065868e9e804739ec1818023169a1f442d9895509ba19c41428e4f077e055473840239c4a09f459780a3077e25542d78a3080231b9c363825900461f740088a7101821c4438e87211a7a2ba477f88d3150e0da43d5896317a21c2437e8aac81830044373825900461f7410b85e30bba03041f283f4842f0224373801114e2008c12c86c715d23dac3dc88dd150e00041b48aad0f5625845d883550dce1b1c0088a7111ba2a1c1b487ab12c22ec412c80231ed600045568ae901121f7430283a50e7a32941fc82171dfe3c9246ec0110dce008c7b58089160631fa3bdc27b1f4d0cee33784df207d004612c80230022178c38e80890aed004612c80230fba004439087790ef634f477f833b11a6000446e86fd155d237646980011dfe1c4432a86fd14fe2cdc53446fd829e0f6c7ad86fc91a73bfc451c0e50af50cee328817b1ae5004619d86e704b2008c36380891ed600445398af10f72228c0008a89155e0da43d5896117620d52451cad901122c0c423c59514b5004612c802301121f74363865500221e647cd87c10f72273c5218a79108e2a3c6088369166e1eac4b18c07181a24647828323063e13d40b582be908f2c0c7da88a280231b1c373825900461f7419d80891ed600445378847000229a44ed8355130e) (q (ReplayFast.packedGroup 6 0x36a2622c38b188939ce1048e72921b24343d54479894611e283ac2c703b541ce20d87610ff5406e1ad8aa082a71f442d985b509ae052469e8152a02f09b480b5015a02a0e8214fc70b053e1e32103c667040e1a6a7f9c45520361162775cae9151e2cdc53c425b85d2114412d82b28bc720042f14d1d837a3472271ceeb09c636a40338d2c9cc308e436149f981ba27e2402c7a308f118ae3318ed2808b18b4403862b100a006400d8017008a3fca316c8070c5a397a3aec75d1cc1418e831847320c934d669a89e28623022c0428311054533e63dc8cf90fc941c629785330d750a8e15183c0859b0b3416486bc9d1b0b3c16986bc99df09f43908706969b055c6778b4c8d731ae43c64cef9d1a33ba021c043008a1b02834c01b0032212a6a2c08f011a35142d95067950e0bcc54d50658d82305c35d50638a5a14a435d4ea18e7a3a82051c529097d021e16880a3061e021a82cc9790f95415e4a980f4a0a707143284ea18f723a82828c2af043105ee0bd845a9b83198c13e8dc10e1941263dc8c38a07b016c1df50338d3a0abc34c502988261fe280ec9c7140628ec5995001937e27ec5198b329fff0b9411b8268909b199c42642d185a20efa7b6c58501f612847b6884d13413fae4d080fb0b113f560848d269c130c3c7044fcd81ea1a626d4c5bb1b5216d27e4c4c508e231c27e2c6250c523f1266cc309083e3362626c1011899334e66987e68da71b4c3e64fc78a961e4a6a6c72f1a993a3e032821116e1257673d806b029e25724a6ce8f1299022634f80890d350a8e15182889f4318b4212c4270ff104b6212831102ae04b2212c7610506109433784df0e1d3dae24d84be9e231fa43f283f90e7a22a276acd3d1f2d37663de87c115fd32ae3e082fb1bb11fde4058ed50c5632ac7b587f69dab202c3fc862b1ed5074e33181d29917106c6454805883620143fbc7570fed3a16174820d18cd1afe2a786be9907012c7884c3b8c6a009a4ccc6e71da9204e1f5899887c30f8474243f390260fcc69c8c3a92a3205c4a88c831775378e3df8de2852b1b2c14a40938fc2024a777c0991f412d6e2078b5a92bb0c0c4ae499980ca3bba1d6c6c90759190e32189989f7f1b2c8394fb58aea40ca5e6c7bf1799337e1bb8cde9d73207c75c403185ea00c2212c76108493c963118f2483db19740f64f7d8e6a3df26e2c2f51b890f8e3de83e29d0b0c0474247b3901a1eca6d7c6711b5d3a5e4058e9698bb0dcc62e4f3b860a3cea767c08f1d9d3e6e3f08f9a9a1311bc684405b8562016a633c38b18cd3ebe3918c6c9f5302a415e4927820e249a7d3c6ef10361eb240ece79041e09ac13382e304991ede40e87b69cf3082473c4fa3a01a076c3864e07903a381a50cca190b0d03a63c982cd0ecd02e605c817501d13bc628585030f2502ee1578ef1065e02ec0744f9985aa09327c6d00115d53e060ec80428ddf1bbc0084f7b92f235f25eccbd9154d3de61ad8a8c9dd716cc77585ba9ee708341594f6b883610747ea4f6184221a7a7a4c20f1f9d13ce27990709e4b203472f4eed8a623bb2791cbb90b692cbe1508b2e9e3312947f74ed7833e06a40994ea9870a080419b4ea39a4e161a74dc2e908a13a5e3ab841b0ff53a3627e85ba9d172a9c2d58dcd152939d63de905084f30f7c13c49b985f60f2474540118022202c4dc4e7186d227c24dcc627137139b62bf89e30666081477f4ca382b2006c6514d1588521fda4dcc9b91fe2189c68a4e43838a193271bc38b08b1109621288a9010d38d62da8fad0afd12d633784df096937760328ddc9c0b107431687fa9beb03ec0204c9784fa325c597894c9bc3164c5634dad8caa2dd43d886869a37346c52d4d699abe294c2c78a569ac7164c5604d5f8b2a164c55d4d1b8b262afa5cccb991509327e64f8a8499b729fc1b58a50992f09f40514c89859e077c1264c818f823782618c0e11ae52e865818b51090e391a5cdc84715b12d465818e8917363dd259ecf07157928462c98a5a92bf08c47b0426192be0982392c35f192d15e60bd817d06610e966af8e4680231bc400841ff8156034a008c01103fe2bf41d28ab70c262b840008a111ee50e96373801114f607fc5758af30caa2bf436383a50e4a2d445488af906d22cdc3ee87ab0e22276c4b4808916aa15e4312862916792d46570900f1f211c960ff80111ac50e9630981ff8de200443928ae1074a07fc55b8afd000228465088e891f21284600880011dfe2b8457e859514c62c0c07183871de20222392c72507491e1656383b38b26298a1d2c011158e2bf41d28f3885ff38ec17f8820874b00445638afd0a9e1e120ffc01103fe0e9457c43b186d6298a1d2cb4d16a21f444ed894d0e3e0ec20ffc0110dce28445638eff0bc22be41ec872104fa0e9405183b3174225340ff8f7b077d28460088afd14220f6460cce251e7128460088afd1e72284457c47858b26414a13cc279040a1e125d0c5af02ae3ebc4a64b51969a1f444a68285061e35c41df81a5029e34f43754b3d8dd63be44a68283014528462ef8e251a7a284413e83a50e961d340518ef9129a0554593c30f077d284613e83a51bca028c4a649f5835a346a168c2d107752666173874d1d45178e2f18c891bb61f54615899902ee38dc2bf49e7980e303460c891093470074074495b86f2) (ReplayFast.packedGroup 6 0x2dc7a086db1cd509766b4900a816f12a42c285890356007c05b8ed10db638147358c710d86013412f825d0fe13b4633086d51cd53a6e15782149cd741c483246b98d723a6a27fc66909fe3b447354ee98c0e28e2402c805065d3b7620883b89daf104400c4ea394c60d945524e9b860a3d7c2c44043808611e4730c5091d45189e7a88f4688f30e146de8f270c4d010e3d18305060e1b8c02184870dc60c1c18287a3008639845ea86e305de0c1c18287a300860e1479384a308f21aec831876b1d353a8e28585769d37116c0cf81049cd71bd435d4e6189fe11e272fc7470cd21c7c3c684f90e092f8e3a38be29cbb276c20884569c6f08ec71ac6dd17b538163a98751003137ae53e8a651b9e37961128d369b53205c5dd845497b719a45ed4d8d86ee3862639c04b18e5361e2a88da2804b07c40048025063e05ac6f5463181fe2dfa317c6310c5e0062620c039007624744f442c58fca0b143f44bed87162fb2391c6630e461f5434c8507188110ae21580189a6b1f642f98d8c9a4f14242bb46379762239431b4ce19916333c00c841d19c10afe191831f02d60a7415f4d2586c60894462451b986e1cfc28d86b08fc71e7c3cd86cd19aa1f8c7f04d159792000209fc7230cc604fa687c1f1145a244267bc5a709de1f22651c3a3146a0a3c1374c738a9e1bc42634c6385de1bc46aa4c518c0a28e261fc54f098130863888f008033006476e48bf902a22fa60ec57d0a0e15ea60dcac70b9a2bfa5f3c5830356419235cc301060a02fc7af86b897a71c6c5674bad9dd21b025c9c04b0eda1dbc264869718cd2da65bf8b0101fe3d3242ac3ed0e5a21525b3cbd30f552d36247857f00b61a7a46ec38511b9253625a894c965f28ac00b8a46963f1eec5528017152d257e6fc8f7a925b278c05b8d34916f33dc55148a1930e332436c484b8b8e2b02166c2cd18e511d611b8474900f1ee446487cd09de058c78546b983561612313ce5d00d5138e108806a84ab08ec5c3410f85e624bc49c8b2311422ef448e8255021e0c8a132cb931e01096e6878ad315be16fc56242198cc23084132812b882e2da202ec04b07162c7c1778e6b18ce01740de812b055e0a841568ed704b504ae025808505de0e2c7358c67046a138c0de806b04321ae47c084a30912130c403862708b606a40c0812a900f1dfc40346b98716035445b44e380ce01a42a58219092603d435c84c281af035c4d044498716012c2718268810b02141c5804b0262311406b81bd125a257c224858b0942212a4afc92d010a3122496c04b125a1bc46e1492d810a31140de804b071604c406b844920be02142c444498402257c00c434d8a1617ea07bc1c30891021637880ff010a24b407b84a51a4d03de49682e318ce080407d84a10b06212a042c0850716012c07180df02420d347e080f7094213121a6c021040239e46288019094a31c207bcfc1090a3c9c03582e9069902161c5804b0dc62f9c58f80851a4e129c49684c7098a038c7e0852709123f2460d40858dc60e2c0258be701ee06a40de80850892128c06f84c7098a14047938e9b00d52c7e11c82e304d10d36500826908a20d341264a01811e022c171826900be1142496c38b0096112426384c5038614043f7cf270fde01aa45bc0f7037a30fa37fc36b05f21bfa403c6610daa1a623fec5270a66193a3afc55115a91bf63318af88c5b2aa43848a828c2f2acc0188a8c88772cbc37e41579e6e005e0ab80170c2e18b43af862d08751fde108869a8877005c30b8d8708763a8c0d48c0a8fa3050c15e47599c660e8a0abc0170c2e18b43ac81571dda1fd20abc62d20fa005c30b8d8702ae3a8a3bac20d16e11d6631680171f423fc46c3443b8876361a316c80d002d189e0de8e36825b1d5c68a40178c4e005c7d3812d0eb22d9a096c0170c5a005c40380171f4e04b43138c1d1a49005e00b87f68ecb198436886ba802f3c64313812d1d46005c6758d6882af06a40d2815717591d860ef82448bc7089412b44e398ce0764126429f82860e82096c627025a3e9c3b28b66825b189c096841b0ffa1d8457a412d8c4e3d8c096808f0c4e3fbc2c384a109c504b614f858f025a2b6a25ec6c915c9109e5b8820d00d50a7e00b812d15810416229845913b63c9c158817d07ed028e3718e60802f109c77f80a30e92179469e8de5078a189c00b8045810a04142c34017814601147ff862720fa109c3a48eff0bca34f414f8de5078a005c425429f8a8a137414f442781462c7c83e86270e92054c45b87d11e1d056678687aa8147189c0228fff0bc6028c24a84911d2e202c21384bd0b6616ec2f28eff05da318c0ac8a010ff112f640584bd16821514631878905da1cea213c80b1d2e104c3fd90130eaa24b2051c627008a3ffc83e80a31016109c3aa85770bca178472f8ca2884f202c7028e350bca3bfc2f082ed18c6328a0abcda90b75028e31380451ffe028c8348155084e41fc2dd87f91b521dd425f40a3969a055c05185baa0d3189c83e838120d141fe21387fc81471514051507d8c4e3a5a7ffc6db002108f6214823d06160d5a694c37f00963ffa67fca1b19fe285a172c2e51a513c3e69380191e1d41ee574891914f141e65748c2515e13d8e3b0841b0ff93c863768f209d8b10a47b14a4da00a3b145265077849a098a6d4c52908e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc57a4f2b882a105c00c4f198602416a78acf5102a133ce78a8a9f14ba29d41b68cf315e93c5653a836114b93c3e40f8f2708aa114c0e28ecd85da01aa75dc1e50ff53a8636d85450f11068e75081a300393a8605e81a302b510760e0841c9cd33b0461bd03b03c9063e61b873f031d31a6634834e9bb31b5c0084dad83e21a2a6d4c35f0f6f0bcc43c467d838e207c5f645718cfa15c21bec37d0f6d2e0e0e28d2c8dcb1b945c14d8d8cca037240ec6ed10391e5e0f88797191d359e0e3837b08b1353e55a8be1002e28226a6c2ef0a9e1bc463187930e3a1cb439a8c2b18f62d5e72181c50a6627d64fa8b5708ad32fe6f883ad1665075e13881d684331b5c10c8cbe90830be406483228f2f1e5c3cd879f13cd069642086890d0e07c40d24d47890e15da6a1c66b0cda3f02698c19303323f5a685cba3040e03624a6c0171299325e00b8c96989b1acc7ce49a18f823c3a185c30b18990c46083831084130c14104431386120c4a0a8c3011b19037606e89a08297052c4d0410782a22682075c1071341035606a89a081b303644d040a5814a268200fc01f01d5056e00f815a803b00740ad410b803a042a67aca5314aa219453045438a86129425f4c43892a314a2f7c0e10bde310a584c04b161105f67f68b8e82e705f40b98b26998f0a0c16d4425884a0062104c20903d1306e60d8ae0829b05344d04be19bb2356455a456597c20062155c79b0f2e1f242b2868682ff142c22a845302fe0aac0354cc18f460d4c0f18e7e967f038c59f4cb38b8633d2657c6cb044a2274461893d130a094c43c8fbf0a363bba61cc07700f21d0a07dc0fb1e8130ce619831e8d87381436143078f460c141834bab88b6114c0cf8baa895f12bc6a74bfb9b362bda5ecc3bf05a20a225d6cf151a761ce47344b8787fe2d0a5abc2d900311aee11a8b86860f0c041838f5f0d75283600c80fd082e33724dcc1ab1e5d25de5ec8ac69287111c0de838d1f65240e5fd8903025a10aa49aca6905ea2992061c0c31341240e65981e51391107620e845682072adc17a8a908083040c020475f8ebe2b1a276c1c7103e116a0c2c6e71a9902860c28a6506d6292c1af8dcf120629a4000880b083204b427680a0920729941b58a4b1b9e0d644d447d98a16016c78c418594ca0dac6e78359103e292c0e38d9d030a0aa64818d38830b292c0e387ad0fb200642a38d9d0b7a299453c818508aa0fe420c840d14f629a47cd898112e62ec43f486051d81061653c8a4b038e1eb43ec80190a8e36742de83c300b606141fc8419086229ec7508f96830b061452581c7055211623ecca4b1b3a071c20b87d908aa11640c282a985520fdc1848e1892070fbc75d47d9838e105c6d485f10e661f523d6c2e71d991df62f6906c8d772eb435d434d8fb20d343eb476b998e3352311c9030b4505ee1f68c2b0e6a1df40bd8d428c4316f42d141e58c4207921d5c0b9066104fe5b28507027d07963118018810f021c16881e507551da611d86dd1a8e3cac7ab8c688def1e243c585471a1241d4385438d8e961d3400c438989422c1a0d2c82508fa2cc2087c71b0e3e34f438e87110e7a1d3437b874b0e8e1da43b5876f0eda1bd43a48019034a067c3d68417021e2bfc5748af107122a3c5518af115d2067c1fc841108b63e6c1ac894314f224d41c68afa926b0fe45748af115462a3c1ac894314f20e2c53089770e4a03bc49a86c91416290c0af8f011b5a11ec6298ac492ef2bc457486c91186231c6038b551e0241e423d8f6a92870bcc6578cc1168d0e2632a8aa315fe0e3c55a889b14f21b2c66a8b5508b60e244638d2515f50e3e18183be821f1d243a3871d0e361bd43a6874b00321c7c3d68417033e1dbc3b5873d0e220fe40878aeb15e62a9432a845b06b20e3c55b82fb1286226c53d86cb16ad250e55b8aa515e62bac1fc8a91137229ec1c68d591e861c221c7c74d0e963b5a087c7490e8e1c7469e871b0dea1d343a580190e3e1eb420b8f47033e1dbc3b5873d0e220fe4208845b187236ac0878f370e220e3c3848a86871f0d6439e87111a160e3c1c68fb6871f1cf438889430d960e3a4a1c7110e1229921c7c655071e40d41e48976871f24f44a18c0d1a622d1c506410f86b22ab45498a7f1a162acc1c6838f1ace29a452886cb195e08940874d0b8d92342a61cc7b90e7a1c441fc8f4d18711e8617d87a11b993d360cf81ad034a16f40c38f931952039412d4f47833e1dbc3b5873d07f22b8c208845b06b23cdc7a3889b071229cc57786cf1a17342c6524f47955e1c448134f3792e62ec465247ad833e06b43b587690e7a1c4402d8f931952105c3d68ee107860fe479389db1e861f2c57f8ad315f62b7c5748af115462a3c303835f1e6d3d0e4bc897310722ec43f38f8d15fa2bcc3648da49e6f1b245d9498d8e0e14b4386475b8eb6263260ec37917d50cae73d832b18390c4e20f831296372c6c7954f218e3a2b3a67ac60719e93c661dd904b02f201aa06dc0db134115e64ed83ba839315e40e44b27850a2c9a787c74108021f9a6e9c5c31ba624c2721c81f1c8538b632d8e2c9ddb107420d80189da3125479044a3894635a624384be98e319ac25785850c3616245f3858497473b9c7a147f181ca17bc2bd46b98cc232d45d186b884bf292c2c98a6a816f12a42c485850356) (ReplayFast.packedGroup 6 0x2d9a37ec2e7103e071c276845900b63c6a377c30101ce266c70c46d786b2116a21bc4871d4a15f2103c20d1cc904f609e86ef002e1bf400b8c0115fa081c5488e8f1c4a3bfc7b84207802e300457e8315002e306436b8ac70eea081c21b46d7802e306479c413d827a300400b8afd0dae2b8433086d11d1e3bfc4d246d78cc2005c71282111ef504f63688d6f002e300457e813d14c6357c36886611dfe17945b8820d0dad35be00b8e25103e0bb43988f590f1504f609e8c010daa1b5c60cce25103e0bb43988d6e8daf005c60086d515fa19845708437134a081e77f85e520661cc41ec8b71091e081c15088c11fda0efa09ec6610dae04f43baceff0bca1dd209ec017027a2bf456386d71d0a30627d8cc0114f60da457e4fa998022bf27bdcf7b011135165dc8d44969705545a54fa18dba00427cec3c705793e6e26084c9095200427c9c3011f05392e58185770afa314c02680dd00d612847254f3b9e7637d27c0c40f201a135c4944c09981206ba7bdc71b15f11b5636a80109ec7196417ec2fd11193d7e81b902b06a13d0e2ec81550c3216d27a0c0d90af93cde01086710a593bb61bc8a2906a23f147958f5f0b193afe3a6870704ee3d9a586c713161a12025fccbf91d953af62a484930991392e28184c09bbf25342368efe8667038c1994d8d81b215ea42fc1c11cb91c3623d885e86570c0c338832b01ba0cd2296c7070e1a14b42704d698772108420f80189ac703741984b0d961a23226a8cfc502a60062679c7470e0d2d3e3648be315e52d365a682d10b6a16e42958018969b05545a749c5820218c47178a290c360062199c333042227142be8331091e391a199c333169a0cda666c0d300123ea25a6c7a3169a391a61bc6671b19304e247869e97b3170c7d84bc1868e08743ad442583ca109234ec69d0d42199c33280f50e620f6c0a58bd8813f3a9404f8ffa9097212c56749eb8b96213a280c06b1dce191c2808576939b0b647f449c7838200624b8cf2b1c3120663348d208ff319ac07546ad9bbe15f231fc4a11ad118c630f8c128a6314c43b342c38d5e0b0c355453780ae12f66008af480af18fc25e80568963036409844698942121c40c4199809611a202bc05715b606643d5858f0962165456086f114ba2e840258a8b06be2a7c234ce2f199a34a46e181a10031066631f8631183e258c4b4896116aa2ec44b68ae500ae2b6c0cc8af90c7e3dbc04e8bd10c62271c2ca858f14ba2b045d08a8b1b0a3cdc6bc8d7f156226b454f4199901606641f2cebf10163bb43fc419980ae2b6c3e28017159e170c5fd880b0c621c4430281990a6e1494776862f05ce1d5c3c586c70de212c472587ab078625ac4f5845683331c4481d862e80af1c4402b854f186e1c44318881f0a9e33cc11184b10f5625845d883e5009a015c30287a715f23dbc3f2873d1f2e1e2439582e700222b3c2348ac11dce19447c481c5003201ac2978d5080af1f140cc801717f60f9452e881f0c621c442a78cf3044612c43d5896317a2015c1768d6280af3a5c40f89cd0032070402b841c8447207c1778bc08333207c3d3863f0c62307c3888af91ede149c53a84b11e1a1eac4b1896912c22f445aa8bb112da063c2a78f4105da1cac3c9873d00222ecc3f386ad19aa2b3c0cc82231d7a013c2e5897111bd3d061f28a5d103e358e6c18d6283331e9c38881990c1e1f9c567873d00221e2275ec631183e18fc4b689c71e81360e7738e629783153c75e45278a9e149a411c5cb1b0518fe3188aec8a4f0bbc40f87111d790f9640f88230e220f947a181e487cb1c44318881f038e149c302863f15822be47b783e509622ecc39e854f0ca21fce3958ee687cb3dbc57c87110c62207c0e385270c0a0bbc5f68b6307ca0fe479581ad0fd22a7c00c89871e3620e42a687ab1e4e409231fc1c7103e18c438889450c7e149e3638f0d19e62fb4740852705b21fcc3b3463f928a18140e3881f0e221f143098bfb159e153c7348af908d225cc4b088650f560f0c1ac8bc1096111a62a885c71ec62ec447287e50fd20b143ed85a10e7a064428c8c630c7e12c42344f438a9e40ea596c019139b151c7a146318c622cb457a48f990121fd668881e50fe91d3e30d8b168c6327343a78adb0b2a18c452e474f8db61c4440f874f05de35ba3a7cf2f153e273447c874f15f23dbc7bd8a7509621aa45724f7b8382207c39e896117622c643f28ab10c0a193c3bbc1c1103e1ddc2a68e5c91f31b6c38888f915b6207c7b5c54f0f11273670287110db6273456d88f98b2a1d8c52e4469809e172c5b381630b4a168c2348519099a280c47c4f638e262b927afc52f0a5216ca7abc61b0c3e00627a6c0eb0b113d1e2a284c69e5f1b6c2548ca716fe04247974f4390164112725c4b11e1a2d9a679c6c71c963c324e6c81f1c0a27346794f2f9c0a12bc0754d13903e186c30f8cf39c0a0064173878a81f716242c280ff01f639aa624ce050f1918fe5728715203912c66798a750c7e3cbc57a8363153e12c40a844319e4e10c482144b199e629d47978af506c62a7c624810109621622624c63f14ea3cbc57a8363153e0c0467983590e220544073899b03b2344c07381511336076478a810106023124218832e98932d8c6244f4195ca3cde38a8a3b197e2bb2797c03319e518fe53a8a8b06d2)) (q (ReplayFast.packedGroup 6 0x1f3427b86c7005630040b38c0d05ea0dac6bb87ab0bae25a45d38b550806024c6fb8401039e25b44f086dd148920b60208bd10e120a6c3de83c90f9a13dc0158167181a1f1417a8cf506d6164c6bb87ab13de2ae46fb8ba68dcb1c4436a8011128214da2c6c547103e2f443de83c90e121f3438885bd0f1214cc3234291817a1632064c1c7019213b208dc2ef1e561b9411140c98a8e2cec3c88b6100b632a2020cc0d05ea0f24192802902ce2f443de87090f9a13dc0b680c90cea144460682f507920c945e887bd0f9a15b402040d3862a0da4050835f1095010660682f507920c943de88d117a21c2414883a1015204dc5b7819107f2046c06487cd02da1c4406289090f8a0c541c8882d06d20d7c1b589110142034c329886710ee050c2cd8ba90082212e54c867d200901060208a5304b620c617786f7903e359a020c6e907221a6c34c8203091e1acc06180f90082295c52e838d103e1bda416cc0115862f4438487110192300457a81d58cc6341208dc0c9181a0bd41e4832517a21ef43e6816d0b7a1c2406289091802059c46885670156046c1488b6f074206442cf814310f621ac069836b18ed046e33a816d09ee00a428840c9981a0bd41e4832517a21ef43e6816d0052242406485670156075408d80d28dbf20cc43e85bd026e167c0a18ad1031212d46fd86eb003203ac51441d597a21ef41e487cd0e1213dc136816711a20bd4433886d10ee20cc673829116de2bac1d084030b3e050a064cc0d05ea0f241928bd10f7a1f340b6870909ee00a44848c0102ce2444064836b018e281c5738b7910b103263de82f512222f443848537181a0f2419287cd02da13dc014890904da30040b388d1062a032457389fb15d614441b48d0705222dbc0508e3707422b8c054865d0cb620b4418887d10da22ac0ea886501a503265e887bd07921f340b6870909ee00a40b388d105ea339c647883310a621f443688ab199a0af42e380c8853f198c04440c997a21ef469583c90f9a1c2446882f50ace0324488814303221b7a0eac4010806075414f46df9cea0f8c36f81d48a5b2f443de83c90f9a172c38484f702ce234417a852d109522865f48e749097073c488480d8c3a2034425426d98020b8c136880d0c3a2bd4425d07310950b8e13688a105c6212e4068ccf1e4a0062171c26d181a0f2417a87bd17a20b8c19080c5002e212a450cc0d07920bd43de8bd104da0b8c19080c5002e2284425c7cd0b7a15ec42548a184da203464542e3901a0c541ac836906d602843e688a103ca106c1718459038e297466b9004914316f44068c611b2a4012372c4531ea6041233dca0713962c4a2cec6e91cc914b62cf8a2d039a3712136c3c917a21ef43e6852d0f8a005c12d826d18f23644331849516a514b61e4839117a214b45d487bd0f9a005c6008dc70f8a096c2de835906be0dac54c859d14ad14b63e2801717a21ef41e487cd04b630046e385bd0a5a0d641af836b152e29542cec4190c7114b65e887bd002e2b246c289b70f8a0f243e6825b04da31e42ae870909ee1c440b388d1181a0bd45bd83210536214c4278c93115621ac43b8acf199a198c5b98b53092e123c80b852c84db202c00b867517a21b9456487090a6e1d243de83c90f9a16742de871111a20bd41368ccf0cf509b6385826d19d20e6a372c0170cea30040b38c0d17a21ef41e482f507221c243e68ce7175214dc27b8dc70b9626ec3a48e71109e29bc40589bb13ee1c4460688e71d022a64363835f1652388468741cf85363d2c0e746e186ba228451c46df80ee050a33dcd090aed08663348cf282cf059c51f8c0d103608645bd8c35142e07dc60a8a3284330864523867b186a009a33dc81b172a287c5ef835d142508666238c3514260d9c50b4167981a0f2417a86df018a0c841b58a1306be287c029804f00de01c4028806d0432400419281f103d60d647388a170f4e059c51389d7132e23445e887bd0e121f3438885370cf616f448882ef0dc228ac2cf8a2d114e0af2370c4b51f42036411982628dbf2f440b38b9d144d08663d38167144e30345e887bd07920bd41c886df14562cbc38487cd0e2216f410c80271bb215ec062832503d6022435086631f6908665e887bd07921b7c3e685bd0e121c440b38a2714561e9c10c836906d6285c5098dd9109230c46858d7284332f443de83c90f9a16f410c46df97ee16f42e18a2f04320da41af836b142e287c1bec9c5142508660b38a27181a332a0b3cbd1130230342e685c7145e28ac10c8a3f1f4e059c0668a1306fa1b94519437d981a1b8450b89f106b6287c36f837c82cf3e9c038806f00da014c027805107920bd4190832506b2059c80081f711211b863708e06912330d450b42198b8e28ac2e68a2f181a0f2417a8593142608642b388908433266c17a83c90b8e164c5098a2b0b9a28bc2de8c0d04320324448c32106be37cc50f42198f7a0bd44888bd10e1228ac037806d009e234410c887b114e050c0ea8dc484331ef417a8911142e1c444eb899700a230341e48891039e24241af8a1f134a20a432e8c8f147628dc51984b50d6608624d2c45d0cae196c3598a33043228da0e7c67b039d266e5e885c7165e1c243d3806f00da013c4688c0d0f7a0f2417a836901260c8473a83e30192159c0a1891110fa2df40ea47758b96) (q (ReplayFast.packedGroup 6 0x3dbc6ac80a7008234f20e7c27d077d010677085df029e0f6c02041cd87b2325a0b2c66f09be12d42368e24814f029c5638c012011050e26b811b13b601ac7c08b4b113e325a064c38510c1029e6ac8f6f0f8a3b8406987110f2a300457e80a714f603245758db3166e2a448078a6306da1eac4b18c070d0e11ec6ee8d3c81a7034c33786711182046c0398ee31dfe276c64b411b8cde19c446087a30e06135c4ed83be81a7034c7c0811b09ae13744ed8b4b0031046e5188dde81a73fb418784df1bbd0326331871b0daa30ba053cf6f014e2bac059c6ed0c55029e3e28ee11ede35646008afd014e2b8437882ef0fba2f8c4ed892b0166103c2248f9081671f747568fed090e0cea053c7c51dc23dbc6ac8c0115fa17647a1852720323be405380b315e619a4371875c81671b243d58963180e1c3478040a798022bf41ac8cd9154a3f2c1b2904d14c501de03580759dce2ff2039ca31129901062dc8b4d09be3fb2003cc0104da001457e8007181a0f2417a8fb10642010453d8d9f1ce200ac0b38bd10f7a1c2468f87cc800f01dc03a824f04da0014020802b02ce23445e887bd07920bd41c88ae117521c243e6829b09ee20cc0e7887d122201cc0038009039a405203bc26d000a0bbc6008afd062a207c03b835906d63f2c53188311e561bc4064407784da00146008afd008207ac6068bd1180e1ef41e482f50642031417782230de2318c3888c670f9e298c2de80cd158e226457585811f1211ec7028f0115e501d6136800518022bf44688c0d17a21ef41e482f5062a1f344c181650cbe2b841ce836b1f960fe44188a6280e72f443de83c90f9a01044688e7507c607342cf8006800b001403a80410056059c4688bd10f7a0f2438487cd053613dc03980771cea07341c18bd10e121ef41e487cd09ee010414d802b02ce213c6008a0705ea073c2968007122101de020802b17a21c243de83c90f9a13dc14d816700ea00140398833119a21b4600810d181a0bd41ff8093039e0dbc19089110ace07fa039cc0111a230343de83c90f8a0bd418a839102be17440b2865f15ba0e741ac881f038e0fe47f9400580ea23446068bd10f7a0f2417a83150f9a16f400285d11a56059432f86e5073a0d6405083f905de034c37b8639157500165e887090f7a0f243e684f700820a6c015816711a20bd4419885310fa22ac0538027049e073c48880050802001c00481cd07360e842018142800f01045e8870905361ef41e487cd09ee059c0158853115620cc43e88d105ea0af4059814300ee064445040058f7a0e440028073000e27dc5d487d0814f01040158bd10e121ef41e487cd09ee0a6c0b3883310fa324c03a88d105ea0c5431a881f038e1b940e7882d122202845f683f91cea0f8c0e680b30b3e175c0a180731c7501d65e883c9072201d40538027049e163408d8ba913ee100208dcbd10f7a0f243e287cd04b6157408d8a548b1b01d4053802717a21ef41e487cd0e121c4402081eb0b36163436f859d0d2916362cd80a717a21ef41e480750f9a163434a86df8b9a164c52b46958236294a2c6cbd10e12166c05387bd07921f3427b8041053600ac0b388d1181a0bd42ae858d200a0c8432f883310a621b4455811b199916365e88c0100ea1c2438887bd07921f342de8537096a009c7d082ef008207ac1bc86b304c608cc0758eec82372f4438487bd07921f3427b8041053600ac0b38c0d05ea0dac6bb85950bad029e5e88c0100ea1c243de83c90f9a13dc2de804105361c4401581eb04da059c46882f514be371c56e859b0d2a203c6c28ac310a622ac0538a77039e0bbc488811b15420de413182331cca2b9c57a81f1096a0af405286de823701040158bd10e121ef41e487cd09ee0a6c0b3883310fa30044688315072228d405981431c6634c437040a7862a093c0004075808230040b387bd07920bd403a884b0236297c5e881eb03ee2b9c606882f06ce2dcc6bb80a70b1a1f3c2e48ad115ea1c6c14f458d8e222162053c1f715ce07cc5038635005607ac5e880a70b1a175c28887ce8b1b38b45778e5315e9046e600884b14be16343e28315072229dc08d8aa106ba219a08dc81f06f2046a433cbd107921ef417a8c011096303452f8321019a2b0c43385390f9d219e2938a7690b331b457a484b8b1a30345e887bd07921f141c887cd0dca212c32f882c9097207c18a8359200a046c050482d8f7a0bd40b3804100562f441e487cd0e1213dc0e789110536214c455863511a2303419085670bae10042cf800705791b960208bd10e120a6c3de83c90f9a13dc0158167181a20b203ac635008200ac0b38c0d17a21ef41e486e50e121f3427b829b00ea20b673883690cbe144203acc0100ea277452584011f422952200c04117a21c2414d87bd07921f3427b802b02ce14b44f5407580822f44384829b0f7a0f243e684f70056059c60682f506d6164c6bb84010bae213c03a852c8dcb300437286f114ed1b96600804103ee1b9c57346958daa3e8434a8ae68b1b207c2a3858d0c6a20b4600808d008200ac0b38bd10f7a0f2438487cd0e2213dc14d86e515a2172c57a8511071a07dc3c782ef14ed20b6363850f008200ac600816717a21ef41e487090f9a13dc14d86e5105a157420089dd14aa172c288884f03ee14b2200c04117a21c2414d87bd0792) (ReplayFast.packedGroup 6 0x26c3f0803302021cb42a786e71896387c7d780e8850f164c59a8a2684ef300451f806d00de0144038804f00a600cc5f98a448137026c5218bd5144e09dc5178c0119f909de04d8a43148e2f54513880100da01bc0288071009e014c0198a45180228fc366824f012a0fcc48189511436287c6e7900119fe089417981f7113a0d5414a409b980228fc523806d00de0144038804f00a600cc52286cd04ee1eac1ac836906c60db450d8a1f1426202c04d8c61145e07940e387ac84ef291c6008a3f04ee286c143836306da287c6148a12850f09dc50d896917ca291c036806f00a201c40278053006629146008a3f0d9a026404a8257043a089450f830111c509de4b48be5148e01b4037805100e2013c0298033148a300451f86cd013202541b4819904b2095c5118a1f043a108c1848357101626e4814426d865e0ddc489425980da01bc0288071009e014c0198a45013202541ad85e284a30764073403380e201bc0368053009e0144019901c843716542c98a2f0bda289a10cce05170904f604d8cdf145d00ce36d8033171628fc069866918e212a458b8fdf1cd5034e517809b8b1e16545138ba1142500ce09e80331ca628ca019c09b14361b6c334824f17b63a340ef824501a6290c36d8bdb043a00cc44e81671032288a101c3690d51026e3a38a1b01a6290c36d866900e201bc0368053009e0144101900104360864128809b0065094644e816714460f6c59c421b80a2014c036806f00e2013c36d82032002034c5218d6517b62dac239821d1fda00cc511800711390866028805300da01bc038804f0db6080c80087471436034c521866904320874019889d02ce288c1df8b6b0e0e34f40a784fe806707dc04c809504a20da41b38a3f0066284a10cc6db17b504f6334824f132a04f410d82af19e5080e38d8218827b093c4ca86db03a61a5c10c40db8f562e946a040d38db62054044409b843a2f6a044c6690e8e1c74382878909f22eec45f4073890e15f2020cc0115fa034c02084b500e619c40448a6301361654570857b1f82302a04dc08914c630046f08afc8113300457e80730ce2026c0698041096a36345638df518be3ce2039c09b01a6010425a8073156e300457e813d1522001c4b180db01122bac5a787ab1b4a0d641b586b314c627044b840898406022206dc073156e04f4548800712c6034c6008afd01b609b4531836b04b21eaa136c04101a627040398ab7027a2a440038963013612d46008afd04da2bac5a78da50d663cac77d426d81a6036c0444259969e0a7c57540db81a601cc7d184d70082270455b813d1522001c4b1809b18022bf417780db00ca08341568ebf15d600645a78fa51a3a0ec43d540db81a6010425a806b01b615ec08140db98022bf406d80d50f0905267c88ae0827b034c02084b52061026e53d80d300e62adc6008afd013619a43a38707027a2a444ca81990d8e1a6c6d9413d813619a406987470e0e2504020813d04ee354209ec09b0cd21d1c0208f671146040a04dca7b0082034c0398ab718022bf457980110d9a0664548813d0206052426b81a70135052625a806b1e4e37740728def02921bac24a8214813712d4723809b0dd60e3476d870b0cc60a1c1638e9313c61e2c2228dee829301ac79381490376061a09ecc0115fa01cc55b8a7b15e61b340cc8a9101a60104176813d0205073633187f68333001c1b487fe827b01a425a8f270ef6046e06e857a8083034c0398ab70082300457e85bd027a2bac5a781030bb23bfc2f0828b17c62bcc00881cd033215d453d800102363c9c552822186023a0a0e6c1031dfe0a2c2f085d9027a2bac6008afd00822d3c2de80d300e62adc5798011033229ec000811b154a0c041b98f851cda081421d80dc8237300457e89d3141e291c17d8363044a3f8408d8b67175e34dc1fd83fd0e260f3428e8b3283330bb46008afd169e0664793838504163e4c1fa901f20ed06660208c0115fa2a441e48b671f960dac0cc8a6282cb391c23c415794920884611851d093d054e0e08645071a3e5a0a1c38709d9040e5638c0115fa055c2c7859315c2251453140d381a6300457e8d3d0bbe17947b840d38e362bac3888073156e01046008afd1a7a2d3c0698a910206001c384896312f225cc3d5883717c60dac5798a630caa3c04446847b0ac237fc56340d39a7a1c6c5758c0115fa2d3c3888073156e166c06981430dea13740b28ef902ae054a0b2cac707d6300457e82e702ca163c3d58ae106b2207c62b416585ce0ad456383eb02be01043e289d3148e258c4b08c0717a2234459182ab0f921f2c7b185d318360f2c4298833103e0714455887d193a115c36b826f154a0fe417d87590685050e0698c0115fa055c2d940d3914634f2039c04118022bf403987110e362bac069830906063fb47e584df023616f42dc814f1a79046e6008afd169e2c3a069c07301a619bc33886f90df6230481e85b881a7034c141840f0e9a352a069c07301a61c7c49440d398022bf42088ef909ba034c4ce870f074e0ed45a685bb021f3bfc0ab40d3821e01ce039830f0ce214845188f810822137477c407381a62b1c6008afd00e63ce2053c4dd0236393c00c4073839a05947128fed118201cc12c8b4c80831f146ac8f6f1dc2029c020826d02ca3fb40a18a3100e60734712426d8f8a)))) (q (q (ReplayFast.packedGroup 6 0x222019c34b15a100c60188a3f00662242018c05100a601b40378071009e059c80080310d9228dc04d8a2f09521b1c07d891281370144029806d00de01c40278167200200c43648a370066285c2a7881f18c638140e08b8880630144029806d00de01c4027901d01360144029806d00de01c4027816720021eac4b08b230062087409e8a1f029629145d7873d014e288c4628dcd148e0fe467240a780a2014c036806f00e2013c0b39001013600c410e814b148a2ebc39e813d19121eac4b08b23143e00cc50b80a707f23e641a08daf05e60f6c50d838f02ea3aa2053ccc5148e08d452187b9014d08d61ee88be814f0144029806d00de01c402781672002026c018821d029629145d7873d027a22a4126808b011e32243d5896317a208d41e189db16ce1c7c2de870b014e3424515857710ca289a11ac05100a601b40378071009e059c800809b006208740a58a45175e1cf409e865519121eac4b18bd1180e0ef41dc833f0f460bc47f687110e3e34f4390870f122211bc2fe8d2f055615fc513414b81361eac4b08b230062087409e8a1f0136052c51188c51b9a291c1fc880b17ad052e0198a170dba0bbc72f8d650e8e19a40188235047233bc4ed806b095e3c0c7f6814b082206ec75b8c0882cf00cc50b830b103e059c1408a4682cf0c2c1878a270066285c374881f05de30b419d8a430f72059c1aa436f92c625845e88bb11afa3244652435b8eda19421aac81f0066285c1778031043a04f450f809b1d022cec3c9873d182e1ddc51182fb07fe334a19dc72d17761df2187c30b0066285c3748031027a164c50986bf09520bbc63182d708910c2e5178033142e1ba4038806f00da014c02780510b1e289c315901c855b151c5b08646853f151c00c42958bd62742018c07100de01b4029804f00a240740198a17006238d451b42818de2153c68681e518c6088c17787550032070420e805b0c9909de2348ed3092a199c7a040d3901223e46888755084900c60188a230066285c02b8a1301a6290c1ee881517aa35346af40d38066285c02b8a130136034c3d582810b261b245178a271466088c0b3c73102233b9c44440d38066285c4b1896117a22ec41408a2f103e318c111854f0f661cf43888a470f7223242b487e480af0bbc13b40318066285c14a8a430de200c44b18057000e207c0698a1a806300cc50b829514860bbc378813d143e026c3d582810d9228bc5198c6304462ed45c987111436284c01881670f66044446186d9148d015e0198a1705de04f450f807100de01b4029804f00a2258c4b08c07000e2ec450d8385176a098c80081eb0d922dd438880571d021cf43a48b19148d0a5640a829517760fc40198a170de20bbc6158fc6852b00cc50b82ef17aa20546028a2708b6164c1c58a1285171bb4107832f0f4631547234287844635343998bba850300cc50b82ef0b2a284c13bc38b18b5086e0a5806a827b086c517813d04ed086e0198a1706f2086c09e82808437086c0198a171e561ba4177881f16761c6c51d421b843604f6359813d0712284c2c98a27090e314c21b421b8066285c1bc8277145e086c140c033142e0d441a78955021208dc69f8fc284370144029806d00de01c4027900104ee28bc09e8a1b013610347958a230502291436487ff0a8e001c521861b103e3b04323821b14250a060198a1706f21da213bc033142e244c0f4c1011df6162471781998a5e3caa09ec033142e04f45098595145e18c476380191e563d1204dc09b145e0d640198a170332286c1b5835f1426287c2c78a2702020c2c583804b094212c20ccc09b01a5047e3a8862681d31ee440f82ef12c625845e88bb10fce0fe44c78f0f08a607041e1838d1afa14dc06dc6e91859026e0198a170136287c1af836514360214509409b8066285c04d837d0066285c1b585931436289c5ff8164813700cc50b84a10c622c1c2c28a130c360dac00c8f2b1e8a286a04ccd470d65025e1548e40812b18144a24033980228fc019836d14260d8c50f8369027a286a019c06d00de0144038804f00a600cc522809b14761cf404c8095180228fc36680e914861eac4b48be504ae089450f821d049e025c1b98a1b19fe066438d866314460c2420688a91a961c147a7835701d60a0c26d8018812f07a4509806d00de0144038804f00a600cc5228099012a300451f86cd01d2290c3d5896917ca095c1128a1f043a25ac43a80db03d6025c1368a230332286c180834f06a603b408f80c5085d09b61848f1283d301b4037805100e2013c0298033148a026404a8c01147e1b340748a430f5625a45f28257044a287c10e837b01ce26a450d81991445026e036806f00a201c402780530066291404c8095180228fc366809b01d2290c3d5896917ca095c1128a1f0f722ecc302821d16aa036c0f585850b0e126c25084a502121aac35980eb0032194c51d828103d103a60748a1b04da0fcc517426d80da01bc0288071009e014c0198a45180228fc366883b01d2286c1f6806d00de0144038804f00a600cc5228099012a300451f86cd04ae089450f83011a8207ac136425986020fb47c140e980da01bc0288071009e014c0198a45180228fc366824f062a09dc4b48be51a8233fc12c81eb143e205404d8c01147e093c0748a2f1876288c5d6905c81d3300451f82871426) (q (ReplayFast.packedGroup 6 0x39e40b38b4b0519059e5f08166834f049c10b81a6852f035c6fa812e834f01a41c387a71ffe152c0d383d706062d2c04b828d1f8a12fc2839038834f02143d38fff03ba005c5f081a683bb2da425489670b1219b46fa41a78a961e9c7ff801700de07a40428387021a069c09781dd097e126c2508f3b02cd07760338d2d09f6141c2dc41a78a961e9c7ff8017021a07740b3849b097e13ec28381a683bb01a403380f5030a124c0ee86a082cf00c401b8f0d0f56258c4b4896116aa2ec45918c9902ce0bec58c8a3907fe04a443c851f001221c20b3caaf155a37945344129806200dc46882fb163228e41ff86d91ca221e428f887100fa02b44558ca2824f085c3d3801700de07a40428387038606f47ff8297060e126c25484a1094a391c00c82e7024e04a406b8e791e1a1eac4b4896116aa2ec464c830f0a963e6c28486eb0f1a059c558430f9e4e01ac102832e824f128472383871fba06f4252801905ce128472384a90f4e3ffc14b81c3174207a404283870a960c3c3028587024e3e6c27d85071fb50c3e00b8be10662005c22587930a0a03d439e8f0d1766040a183cfff052e0c1c2a584c70617049c2c4430783862e841c38f270c0601ac1638337040a16240938d2d1bea36e426242c78242162214ec3a50b1604841984297837a0a3414b8fc50b090a5e18183d7070e103c1688d6d04ea0a0c13f895d066223042a581291976363a146c30307ae12842528019081e0b446b6827f1181085e63783ed1742021410b41dd83ba035c332821484ef1e9c3d18303060a391c1d284a10b1203fc3198a411fcd09be06b8330846b28243e64217902a2154409834c81f709bc1cd83a302c638ca04bc40f1ada0b1c228406f842e01bc309828c80df2a5c1468031042e025c551827701f607a411a8b6707860a0454a85510f5625845d88963120a2f444d583150c0a18742d085a3154a01bc403428d928a085a140c0731ee908d610b81c70b7a390210bc097042e16f474488b6842f2a6404b8aa304ee07a407d8b67078608d410b42778f722c7a07dc08514ce1b1c36686cf01f5085e10b8a98812f0fb413b8f75152a163c04b8a9884ef01cc54a83f30e2d08d603987ae842f3dd43d741e9974207a41b1821681f72a6c07d8a9c842f2a54107871683d302140f4820f14de01cc394420f870e06fe0e381bf1c8101ce72380e300e507a60428b5114d6163c53781c71c8202145a88a6b0b1e29bc1c381bf8a9e3b0437e8f56812f071c1c38817012d05d633684a9189e1b020b3c73d163104f674b8018825b12a4371837904aa2c6c65387f8806f00dc4ff8be3140503ee3308307030a3a3c801409b8dc600e625480fa806f3004503809b006e00e4507403d98c200ee096862e80733384501403782ce27a401b89dd06ca00e44f086cd027900e61b2820f03d100de0b389e9006e27dc01c835f06c6279404289e0807300ec01e8d3713f6163c4f786e702e900de0b389e901361a8c01d80390a9e00dc36386cd0d9227844fd804b037e08d41a38cc9130e280c38d87230f12085c505423587f219f20dfc9e906b20d7c40e89e4806f026c01d8039006e231c4b48eb313da1eac1ac835f06c627944f083d718b100de04d803b006e00f45f28b5518461ac450189fb0e7a1c6c3c7878905ba1ba44f0836304ad059e0b38235037e27dc2c789ef160e12542508db71e8106fe0b38101189606fc3188018837f059c6f989f30f7e08d40df8281052e09da140c6c70d9a34a44f0427781362ecc501873d0a9e1b9c706423593f6059c1078359160e128425286b312e106fe1ac81010136312c11a81bf0c3e04cc32784b70b1508d604d80191e563d941648d66841f00f401d8d3682cf00ec01e89dd02ce2784366836d041e27942ca859313ee27bc11a8d3713f508d63f8828d166a12544448ba31dbe282c2be85bd042230dc6818b0e841f27741b686cd13ba164c4f7859513ee0c5401d803d1a6e1eac4fd896312d22cd424a888917a22d54505857d18a616f44c0896d013e3a944f686531b7d059e4ee803b007a059c4f2836b1a6e07a64fd859313de1bb40bac62b1405059e0b3859513ee3b1c7a8416786ea0c041a88f4512aa042400c80eb095616542c2861b13ed026e04d89e51036281c40f89f70b1e16544f78ba113b9052e1c2828b0dd2083c793872f1b2d051e3328d22827b00ec01c87ab12d225845aa8b231dee25b204dc09b1016283a04dc81b140e026c1b5835f06d227744f489e1014f2c1c0f484a10d65026e40d8a07007600f469b89fb103e20544fb8a0b0136258c4b08005164627b46208309171e280a04dc03d0076206c5038d3713f616543d5858f13ba1b1c36689ef04ee2782044c0310f76170c49887cd0b42168c14e84ef02c61442038c6670cca3d02037c3950fd101b65538ab510ca2aa2029ca090f862b4a027c28504fa041c0a384d500d500ce38e834b102a2e0454687d71776205438e834b0a96013c573803314ee1bc4726404f8cc62662019c34b1776152c027803315f9013e1f78bbb07ba205438e874920762d94798403383ee013c1a588150bee2b0c63780330aa20f7455982f507861f0444688b5063e406c5dd854b06960f7455982f5078620542fb8ac30e3a20bc1928a5f018a250c6d340518de23a02027c815069619545778af50db6) (ReplayFast.packedGroup 6 0x7e00f8df4828f051c21743958c0e2ec447287e9058a02742d1819107290a2e1458d0109263c9a2c0cbe315ed041e08383ba8acf144c2b34569861e1a2a2b3c1dd0b5914f6241868a8a5b38642978353035a017a291c0f509f514867a48e7e8a3f0b3c3b0451183b2091a286c177034514162558d56826303646fa813081ef038407b4503962e12a43148e6a89ff1e7417b82f90d16003c83544fb892a01c4682426786d2099a27cc6f10a96132207bc38b01ed12c639e8c24894f0934644874d0e0d0dfe2538f4684cf1b3c0fb890c8467012c1bf8233003208dc133806b09221324281857684d303f4584423380960dfc27c806b0a46121c133823301f212c2133c267054e09a227cc4910a7a1322277c58f1591139669a8ace89c71fd477044c5805e2b3a25ccf970a8e153442f8018896f01a4176827d1e6e3ee21cdc6cb13ce0e6a24ccee50fcd084e4ca821288ef0c0c72b447383d22254115446f86c22d1a225cbbb20d911165808b1716fe1b6c3a88be6888314bc6c9443b835a38aa217c6b301d639fa215c2011f9d10a661587df1a760bb45d5442589c63e1220ec4290855106e0728c371ec201aa200c6e71cc906ae0d580be81af199433380d683e707cc1e78b2887f7080406443f59cf60b42146c16f05190fbe48d8af487d73c3458743e38a6e1f221eecafd15d62ebc57943118d9e29d20bec84d02fa0c421dac5a90b4a0b6c2e281668763373c53b8f7915410e9e6bd8abe874717d469d8bbb0e721f5a1bec91512f2261c2d185a114720df21d0c1dd024500c6018867a873b00c428840618062375a01bc037006201820d2c031006e06921cdc037195d0e5601b803111bd0e260188037197d00960188024870700dc0188b2a86fb00c440342bf80620afa1aac0311c890bfe01b82fe869b00c401b88f0869700c472d4343806e3bba19dc031006e184219bc031006e3232192c031006e3cca09dc037006204ea187c03716f10656018803703290c2e0188f0a860f00c47844305806e00c46f142e1806e00c46e842db806e28b2163c03700621ec2150c03719290a7601b8e3a852f00c401b8df6851b00c42eb4279806e221a13bc037006221c2007c037001d09d601b882484df00dc0188e14849300dc4144235806e208210bc03700622c420f4c0370062216a0eec031006e215a0e5c037006220aa0d3c0370062214203ec037006201f20c3c031106505d6018885280b300c402c41678062213a09ec0311661048e0188c92824300c458a410387ae3b7206fd0111565025e7fe8af280ff1bc425f406f95fa2acc5778ae715421954655406d8cd619b475b4011870e06fc5d081e9042e004403f83c307ae014c04b807f1e4e02140f4806f1742085c00883d707d601b424985f90d8e152c07a81d3030a12fc2868665094a1392029c0531a9d01b61e1806c812f096c5b38faa80db01b436d81dc80db096c78687ab12c62f4411a806d15a62b145788ae905f615443e18dd480ff0e1c04b807f094240b203fc387012e0cdc03f8589024640b424284c109f2201204bc07f00d202141c38097042a037c332818481bf391c1374097870e352203fc01100fe025c06f8103024206f4319830b1b85048606f85890206037c008807f012e085c5d085f9010a0e1c07f86331b86149409184bf066e04840358127030e39e424480bc82430e1c19b80111742019415382a10346114413b83bf1fa5040e2c280df802201fc04b821700de07a40428387093612a425084a501be040c0e1806b0b0e04846fa8205066d040e1c3810d052e39e40b3858701fe006420782e708a1037e1c386330b0606f40d6812f08a2037c7664097870e025c317841b027a070c03582e1020504f6317841b070e202c22a4127942a085204bc58519d604f203fc07f038606f40358097024e161409ec4a50279049e0e1806b070e18bc170841b0207202c2294097842e06f4008806f03d202141c3810d0db61b9c176809708a6040c3198019053a103c24d81668207129414e8103055e2d8a04bc2ed0dce1b6c0f48ba10d8e085c3d589611762258c0088ee1037a01bc0428387021a1de42208771012e0a7430286330a56040c150870b183e049c6b68ab0824f0bec51c875f1221040e1638336812f1dc437386db093612940b3801904f209d412482da80ff0e1c03f84a1094a12e414b8133026a03fc06f801900d60b84102845108b61de47fc407f8d8e004410b8ba103d21eac4b08bb10b0a0e1c302807f0c5e106c4ea407f9dc227541fc87e91ee100463d38fff042e005c09381a71e4e00441928ba100de07a41c38175052e072c00c809717c201fc17883a50b12181407682e708a20fe41a18cc9130e1fa4081407f870e049c0d38f27042e00441928175052e072c00c8097174207a4042828d0c0a0774173845107f20b6403f8f2d00d501fe00b8be100ca2ee41e2807f0b722d0423b8e771e1a3e543d5428d864a3c9c1c3833120063eb479141cb974218941d28d45200505d610b8017024e069c7938011064a2e8403781e9010a0e1c086802103960c1473c8175093212fc14683070a8a0c3a192c0ff17850c3e00c86eb05ce1dfc22d430797c23c343d5896116462ec44b18ab102522be2146cb4b012e151400c4011802e01bc0f48085070e04343d3849b095212840088e47052e))) (q (ReplayFast.packedGroup 6 0xeec7f68b0b0d3d086e2a786e70f1105be05e881f0da23daa05ecacb02de03dc0768ad309c6094440f8037007e2a0c31a89b70a9e318c53681f70436258c4b48961180e2f44606800717ca2ec45918aa9159e35c41658ad5057211ac67382cd05c6115c16e8253017a1c4467d86891c7e1f243ce8571051902f610e8d710f120cfc36d8acd044a2a5c1848f5b009e1c1433780bd06ad0b8e6008ad101da2b4c631854f09c6094440f8037007e2a0c4db81c7038a070452a8d3d003227f43c7872b1d42143c09e844d00d6091c10b84d31b52368454b87a3069d0b3640f82e7091a1b547cb42cb903e1fec6fe8eba843700fc5418c0104062b420b7cc0115a21b3c0b7411f84a230043d58ad081ef153c1e1881f01ee1c4402d811f1596414c07a411f823e05be6318a6c823f03b456984e304a23004568803f15061b3c0fb8df920b103de1e180ed15a6138c128881f18022b443c4878f0d8e111c5b385bd0ca103b601b80ed103e05bc08f80f70c821e0422b411f82de207c08f416f903e2eec2f8854d0e6622043c740ed903e03b45dd85f10a9a1ccc32684470f1d03b640f80ed01ee30ac3c0895281ef153440f8eb908961e1c34840ed903e162c3ef8e431855013e141827d009e00642698ecf043502d62f68a54806f00fc07b83f9007e2a0c31a8c0115a203b456a816f15a63b8405a85471e56065c54b8aa919c6001c46189851b52394401b40b5903e300456880ed15aa05bc5698ee1016a0fe401f8a830c6a3e5c3c887110d8e1eac4b1896117a22ec4591862d194a103454b82f310f2360401b416f859605bc40b8bbb086617c432842cb82de15245dd4197881e3b5a0b7c81709c903b61fc841908262aa42628a9718022b4401f8a8315a60b8c461872501da2f1205ac54f016a0b2c7ab411f8b163c843ef40b5887a10fc327403f959e00fc4068ad4807f1714271825118022b4401f8a970b3a047c3d5896317a205bc17780b51f2e1b942d881c50dad05be01f8221152d047e2ce8373103e300456886c7023e29b436686cf159a2b2c3308185059a0f9c20b8f0e823f300456882ef032e047c566814b0c8900fe1288c0115a20ce401f898710721eac3138ab901e229b43f8822301ea010c0a2cacb0d922b32078cc0115a21b343678acd0c7a2b2a074c2ef070a114a05ac38501d100fe2e284e3016a1cf43f28605103e153c01f838d159d02d607885350a9e300456885c504a20d1c3d5896109c618d44b18bd10dca050c19983030722295440f87911f2e1c445878d7d016a2f4c56540b582de301c18a89b70dd607ac14c834b07a613cc46b879b0f3a196432b8877046a0514077902301691bae5ba86db15991b961e18f270f9615343888f968dc31c4c09e453585ce0bb440f854f1eae193c0e281c100d6006456784d3094a14d236bcd3d159d0d1e19c8c0115a2065c1778a6d0d9a1b3c5668acb00221ae2078c5c509c630045688407194a1fa439e860501e2065c1778a6d0d9a36c20cbc6c71aa903c66008ad10b8a138c20387e9032e329439e818904a21eac4b08b230db20d1c554821d159e03c400c840f0506411a078c5c509c6101c3f486050a8e3b0452a808f032e094436c8aa907ae0d1c652873d103e03c4566822514da0bbc2d884b90dab071469e40f18cd203c45e0428b870a0a2a2e2c4c515a50d8e0a58a6c86672aa45918bb118022b442e282fb1ca109a65e483e103462c72110c07501c72ae46008ad10b1e0d8c564407586e601d452a833301c506761348ac880eb300456880750b2a2b22095c37306023cac22881c9033a3c6203ac373060236f403a8e1304420cbc0268bff1f1e109403580dd1d360a9c243859d1f2e30fc0958f0e80eb0fa403a8f2684a303dc12886d515720d646008ad1050229541b2836d152e29b418084790bd6167440f89d10c8e1b5c21989550dbf2f7408d432d865a15ea36bc30108f20bbc2298f2b1a4e2d8a140c1c7052a3c9c14046d584a203dc1b1cc0115a2164c34a8a5481d31cf4074425181ee30045688ac90daa29b41b68363152e1b5c70b80e394aa038c59f82510de51b5e6008ad10daa29b41b68a55159203dc1ac858f06662ae236ac0f718022b2456880850cbd1b065cf87b48d6319540c7838884d330042ca8ad081ef30045688a8306d20d7c1b58a6d14aa1ac454b80f704d21b02119c0f704d208ca360c6f1046509a60de8268863b1a2418e87ca8d633004568836b14aa0d7c54b836914da2ae40808a290d621afe7ab8e2e8d633004277c4ef15a113b617784ec8d37034c56a469599be004233dcc0115a2163c2ca8ab90502295232fc59514a9107628683b880771074400803a883b27245ae841c89c7138c50446458d922b2a313cc0115a2164c308c01114a9180e565801715d517f654a8593149d0f9e70283e688e7199c768419f85de114c44d8e81033e3812161c65518460b0c23945f58b9217d22fcc9f90f4917de72c86d28beb1eec48a897919ed138e3e28ee11b3620243a484e28bdb300456885e38b262ae22ebc4a90db6329c6388f4c8b8b2954554836507fe0bec49980368b5b0bcc5cb45a98a9e40ec0f28d830c9e0bb40e08b2c841b1b9c24a854f02221324106804c8b3f0e2c601459d86e615342a38f2b1e1d16362a78e410b173df469c4583903e1ba417790571d01) (q (ReplayFast.packedGroup 6 0xd5c11e82cf04860ee41e0867302ee056a078c01d011e041c2118309002e006c07882cf05a609fc0928f3506b203ac61e81011a42187423884bd04b63dfc29b847507d5007618480170846068c0878cb10039043e151810f0839068e60e830908460d5c3d281e3048e1adc13b410788460c2408383570346078451082cf035232d412341a9820e30720d1c3090846041c1ab81a303be0b3c1d782a283470c2421183c1020e068c08381a902ee03d4184842306a20d5c11e82d705920974373878d0d4212cc2c4425d8652084a0d4c3091d8a068e3178586820f041c07586651a41043e151828900ca068a00ecf550039041e1848b5e81ef300412e401d877200741e0401b80362fec00b8f76810f135481f405388f63a9a020cfed020d006e00d8ee10e920102027c707009e1c12020c01b00a63284770401b802e2f8400d80411fda23041428671010e1c3c6a584dd032d021e1a9801a8083005c5f0801b029e0d1c69e84b48037005c5f0804109be2efc1b185b90f723ea40878bbf09be006a020c01717c23fb4020808707760efc593827d169a15940d681a90b760ea4061404181ee1ee400b804081ef03dc00b8be107b2276c26b893b06b6113a07bc01717c23fb41c784dd0e020f044e680f70b0d0e3e2dd801717c23fb407b83c105063f121b1c01717c2137c5df85b906b6006e00d83c486b7300457d8e251dfe3eaa00dc5330cde09f423682b1077a303c16c801a868f005c5f0814f0b5e0d1c460866f1b420d4e00b8be102aa0e321a3c5af002e2f840aa838d12750b96141841f05c90cd600b80368357391c1d284a103550cce1da85c10b4906ae0d5858885c7147c3f683bc85bb142c27e870a859b0c246a98e0901d50b2e5e8893115b50a466c5806a84ef18bc79a426998022aca128c30106a62e4473f4221827a3a72094c6711d2900265fa82fb0252002413b40d78cce198406b80f906ee14820f2c6651825003e007887e83ab0be4124411f8c1630e43f2407583ee0ae201bcacf006e2f8c566403798022b4401b8ac91c2e01d45ea8ad2816b200c1d188030e6d01d603a8a83006e2b246008ad10f8a094405a8aa900a60bd400383c90b1e258c55c811f03aa1b242de85f7159502d660080370f8a2b4403a8a83159226dc1108ab900c62b5477080b503aa258c4b4896117a22d545d88d85013a09a45658ce7071235fc0f2426984422ae405a888883ab3004568811f0d92222456540b5980200dc5648ad10b7a02d430281d50b2a047c52a86c90b0e3db456541d580c62b5401b8ac90b7a02d4304860b0f8a3b841108ab918022b4403a8a83136e258c4b4896117a22d545d88d850f921f3438883cf07122b2c0ea8ace816b018c1108ab900ea2a0c05a81e5952e00dc5648c0115a216544d68a54816b1f147708ad5180200dc1288ac915a20bcc13484071afe02d44c386c9199220e4565893303ca12540388a5484d3300401b8ac915a2165452a8269023e07943648acb092a01c2134cc01006e2b4456489b712c625a44b08bd116aa2ec46c287c90f9a027438883cf09f60e245654221980200dc277407580ea0b32103c405197906761eb8303066a0cc41c2821481c719c433787030a5614a4148838e80eb081c071807504760672103cc0115a200dc564820715aa10640a8865e840f2b3416e8ad3040e0fe420682211551081e16e8ad30596047c4b08bb1159a00dc5648edf013a25a45aa896317a2300456889b704d22aa44c18d79040e2b2c0a580751c2d0b7601b8ac907da19ea031c80b05ba018c31742dd90160f92166c0371592300456885950c21096e2de857704b50726180837302a22f24228810903910b2e6008ad1159a1b243668363159508861658acb06c6093c110419d81ce295401b819c83cb09446008ad10f561b1c36481e48597300456886c9006e2b244db87c504a202d43d5860b0c12258c4b4896117a22d545d88983040f2f44469838883cb3b4c565401d82ee00720b7c6ed040d046e6a3811a828b072c5f740f1861235a428683c0816b30045688edf127d00fe1bd83091ebd00de01b803f0eda048456980f10b7a02d472186d6816b00dc30280b515aa1d5c0f240b5806e00fc0908ad301e216f42718251103e1cf46008ad106b602d45d941218eda1dbc40f873318562eec2f98b5681ef0b640d68533003103c62718251006e00fc3b6876f0e22207c6008ad1161e02d432887fd0c9e016c4fa40b5807e00dc6008ad1038a070407a8e05028900fe40f803718022b441118a6d007e1b345668e0503822f1c6008ad1044629b401f86cd159a1b1c689403f81e216f42628ad30446153c40f803f150603dc4b18bd1000e2aa409080b50b523b9c56a82ed07b223243c986e7096e14da090c4c515a6138c6008ad1007e2a0c1118a6d06d2153c01b873d128a39a43028bb315a903de6008ad1007e2a0c1118e1d14d903c66008ad1007e2a0c1118a6d06d203c43d584c515a600fc5418963000e2aa407884c515a6138c6008ad1007e2a0c1118a6d06d2153c40f80370e7a1a6c7e8864681e3153c40f896514aa088c5368c0115a203c42f140db85de036a076c6d9126603bc09040bd85e6394201bc03f15063004568803701da2b4c07b80bd0b0629b4567871b0cc605bc56686cd023e258c0038aa91ae20cfc3828995009e) (ReplayFast.packedGroup 6 0xb611381d680572c8429d4029805a00a40158e87134d16be4e28a5a8b433b24543441f86123bec20f86be8a2f1efc30685170b41168e271858483a3074411540a38952028c7ab8b168a5707dc72a452986260062282c4ef003105360a6853289630a1402041d585ee075209dc2f505b604ec4538f9d02cd119624d84b08017002c23282e089ab19bc26a8704885712cc01b82cf859e05541c640f181e20d8a186c9f90889057636f806a8187019c180842b0afe122c075801501860c340ae44e18f7e181c5d94441811a1102059c0b309790e663cf83990b4512be121826901be38c211fc4a90ea61b6c2a784af014608fc2638feb00990666717863903322c1a267c4d10a6905ce2a380211fda36bc49d828502e60f6c2958e0b0c9912660108daf1276019c270445b8042023c2678288887b071421e8ed487cb13742ef8f2705da1c840a9845a84c71bc413143a99c8e3c7406e435f8f4619c43378d62867f171c6c3431d809e2c72167c14f059236bc29442c9896a19bc38240ff880a1d04114849880bb19b468b405185920bbc1af81e1059e0c742d78359037e017437882d700ae014407f825b0892319c3c68c8904623e6440588150bc2152c1d4823d003e06f677e81bd0979070e0038eb4837b1c2c19f8269170e12d40038df5130a31442c3401f8de20f941a7806b0386007a07fc1bd01fd0986644826088db09f423681970a0a079a1ecc2db1bda0922174c2e907b209f47b945e789a2162c2f3459f99e219a4094870509a212d425981970032276c02043f19fda15e202ec05d011a17821d7c70519de12cc035435f86be0b24177831d0de2015c06cc46918ce07646fa80d919050da616b805086bf0ebc2d7835f06d22f2a167c31d05920d6416782ef04d50d761778c2b102a0fc2135c04b0de23804157826a863b16bc526835d03c104d66038bd10639007e0258c4501fe04d400c801f0302280207fc0ff18890fc61f8859e859f1c6c16745e78bbe179626884e50a69178e259853484f3063413c401f9b6a007a2d7c2c9048629341ac85af0de2015c02582ef04d607642f142d780ae1bc417782d708921d4402e45e39532012c121858f152a11a409845e18de20bbc0478545189211222d7c24306d3293416485af128a31cc21d805686a30c541b480a084e7065c1dd420981ba1fc4104827317450bfe81b8fd506a10bf617e82fe80cb01a403285648bbf137426f806a8bb7070470240db903e036a2ecc2e705ae1e3a2e2c81f09de3ac22e0c54709ca19322ddc15509de14ca2dcc54f11ed16de793854d1d810d761ae81a88b6b06147478d3286ef0ddc73c843e8427065c10945b38cce3462247c665091e1a62286c40d0f69140e2868502828f32dc0a345498f3e1e6430386230fc9140e281806a8a471b6c01c44fb89f6131400c4215902a0fb412c8c5d0802067c3ef81830a9201a410a8e9901ce268a200c7d70faa140c5dd420d86ce06a2088c1110bde148a088c20d02221cc420045af949a19f416445a9862a0dac1da800714c1169e336824118d108e611c86c28b373d5c1c0801885ab039c16a8150804b1b2c012400385ee000a058c79f0161067e36e819e865719bc19540bb80ca02ea027c129009d035e33280d68b1701946e045838b3617fa2b8c59b0c6515962cd86008a93166c2fd415b8b36056a270c59b09c105762cd815c806f16e401b45358b6600da299c5b5006d14a64608036829b053401b44d989b200da290c5e1006d147e2f280368a1b17a401b45058b5e00da0a7c14f006d05560aa80368a07179c01b44fb8c5200da277c619006d139630a803689c7184c01b44df8bbe00da26ec5db006d135e2ec803689a3137401b44c58c4a00da25bc4d1006d12d626f80368967135c01b44758f8a006c6c241578f8a006c3e64025801a055a001c003004905ee3bc817a81631e6405840bd86be02f20cfc385033d11c60e9869c834b1a3c0d2434d8f76374a0d5c8ed069901ce03981aa886b140c7114431886a10c2228c7bb17b1113e1bd8a0c856337ac0f040bb856202ea225ceeb04790e3e1c78c98884f1ba4213443f86ee1bba154c81705510176371805c870700b41c144339f5608f2211cf571f85107620a8e7c81af391c06b403f9e5600fa20cc66f0a090dfe36d837e882719ac7ae403d901600f2081c30302050fbe1b98f1882ff016c0bf4287902e0a1a1f3c6690eb50f963768e8487bb0e143f743d38cd21d721e2cf7f0479073639381cc8413199c10443c18cda1aea1dfcfbb04d10ed666d82688763327c0f043afa0aa078a1d4cfcb1f510e8e737823c871f36cc7d4436398fe064a050c0a104b90d6e2db803686a716ec01b434f89f6125462980f4868f199433380ea86531f043f442d3869e0dcc1bc8000800b28e40028984859f30041f742c998020ec2151cc0107b9037e60080de80633004018406f980201ba13fcc010c2d09de6008fe2812730040494265980238f212ecc0114ed096e6008adc848f30044e5424398022a8211ecc0115f5078e6008ac283c3300454641a99802297a0d1cc0115dd064e6008ae682ef301c13241419452105468a40b18b42169c0c980b0824b2a3c2e18a84821f089c6ba8d370a3a1d12070c0e11b91041e3d580f18d922e6a00ec1410b49005e08384230612005c00e808b01e2))))) (q (q (q (ReplayFast.packedGroup 6 0x784048810d04ba04761358222821b006c32a81f7123225bc497856311190246023809504aa064c0d181e303c206a4066896f04ba006c32a822318c61c4439e888b13b2154424d85a2808f025412a81a30326011c365825d0d8e0784179824305ea09a4178881f081a088c63182ef06f232140bf8459055a305a023c1e105f20bdc0f182470c6a024423f8235121e011c0868598808f00bc0d18fa9008e078c2b7823d0352047417c82f716ea24e45de832713fa0f3c1c1411d85e6090c23d82f905e207dc163825d02be1bc41118c63083a150c69e8766808f00bc17b82f9048e078c23f823510860754458856b0ade11ec179824305ea09a4178854f047a1c4425e87150d0a0e0c1e88327117622e45f28b55044609747df82b705be011c02482530982047410e885d1e9e129409b8528812300bc0f0879f034619540f1823d01220a1c3438937107a08ec2b9428783c2078c0d18655012200bc17982430f3e078c11e823b0ae6242c5a482870d15024600d802f047a15b418d83191bce0242143c4bd0e2207ac0fb828704b90b3e206826884d70bbc1c5826a858300bc0f1823d0036207c1118711067e368c27185bd1cc50a862e98b0c819f006c1e885d5019e1b4a11dc5bd0b8e075a0b6c01b0e820b0204ac095150209541d3816d157a2afc11d829d80c62b1a11dc02f0036153c3648ac513661eac4b1896912c22f440038b5517622c8c6738aa71582063c11d879f029e0e240c48da9152a0c246908e090cde03ac40f829f081a312c1ab87d90bb2006211dc02f00361b2456287ab12c22ec44b48b55031e258c5608007154e24441798a95047600bc00d8ac513662b045e88ce7120a208c1c4860f053a1fa211dc5a304763824830429d903e0a7c0c8862082db2a041b785ee829f006c1e88b6702da2d6204ac063012904d60a78d3d059d025609a8255012a153c14e86c71e1a164c1508a58853b00bc574859314b20dbc3d5896317a2001c556881f128a071c2718f5710ca0f0c24641d789c6139a09ac255026a075c36486cf07d9075e12a8095026a075c1b783f315e6195400d89d30f56258c6038bd1000e1e5c2408ce71a562adc091829d12220bcc17c8aa50706107c701868a87e7006c1b782550f56258c4b48961180e2f443cb8b5517622c8c4c48ce71a56080c1f686551be20eb40c7817502460e2444b829d1b5208ac4888d37093631cc49a89ad14cd0fb62a78a730de20a860258c730992128463a8d9c83af00bc57f8af1005e006c32a86c9139e0dbc08687ab12c625a44b0879716aa2ec4591818f07da24442a885550542138c7178aa31b52075a1f6c02f05ea0bcc55a89ad15450dbe1a8835d928a31cc02b843b0cf904d604a8255026a01441b782a90766006c1ae87ab12c625a44b08c0717a22d545d88b231312339c6958da90b261ac452d413587660aa409a836f8d92284209ac01b0672153c1ae83590bc20dac40f822305de318c2d787110e7a195409a8985194a1f941fc860508a605fc324435d80361eac4b1896912c2301c5e8879716aa2ec44c48ce71a56080c2c98a5b149619546f883ad1c4e225c1158c9b18c50aa6017906e853f153c73186510c863d5a143c81f05de0de422c8263071a08dc14f8f96812b00bc54882550b422a3c143805114fa1eac41c8d6b0552171c2a8802f0036269c547809506f90aa627189448377207c11182ef18c61c4469e873d071a06ec1b74287810235aa068c01b111a24bc45a80d10d1909660038ab08407006c36781f70406258c6038bd1181a1e5c6738d2b08d6210409183830ad101d600d80bd00ea299a12ac523042908ee2718586842b2f8c25e819517c63b620bdc3db08ad04860178af680671b6c40f82ef047609541bc8c6308b21ad4361401b803600be0178951006500be01983f317aa00cc01784bd080204840318af8827f065c00c81c108a904860198e67006604fc7fb81c706721efc6d58ac1156215441ff89450b1a0484302873d183e1faa090c1c7102e36742a786db0b1a34e409088bc827f00cc7fb81c7153e0dec1548d9c81030dec0df403397aa00ca01dc1ef04a500ce01d8033097a00ee01d8081016b004407b4081810200cc25e8081850e020409f88150e5a32e410a80b515b605ec7574215810204fc7f2408197aa02020bdc35d1bd102060bd80810b1e06565f18ac0810305ec031803b00a20a1c3e28f0d0b1e372c4d98a81157a29ac1d38abf05e600040ac8b37097608940ca826712d22ca427a8be5010205ac1aa417b80c620541438a8515b61c7465c852c807700ec1808373042a21540bd421587da20547ba8dbd085105ee01d8259050e0da41b9825906020a1c10a817b0b4d04fe40a8287171a376c09f8bba807700ec4d68bd501ed0d7661d8ab080772f5401d835d050e3ef2296cf71204230ec1df450381ee38bc583810106f614b21b4c2d501ed0d7601984bc850f2f5440a828706ba029c1b44287850e03da22cc1c1082e1162200c81508021cd4615850318d5115e0cb84568be7307c2c5cb3714e911b6331846d09a2162a2f8c1e905b60cea288c1eb06790b5616a851101cd17be529836b1501055627d81548b7f15442df863682ab133c2998155003117b603984788bd30e0479545e1a09e02822d3c5a71d3514ee6a1857a83af21bc10b80f30b59) (ReplayFast.packedGroup 6 0x195436489cf039607a44a481d512223c1416d81f112b22dd2122c095008e048411dc81f053e3c7c111409584a608ec04a8029008e09140ac8963000e095455b4245812a08ec1298029008e006c0ac89631e1a301c4c48961176225a45aa881f04c219540c7824500362f4467381890382187c1c4864b1046135a09bc81f071a1e243c58547026d098640f815912c6001c11c8aae84a708ec1298a7f008e095640f823884a72a440148f0d15121eac4b08a65164608ec6928a7d008e18c4122c38d045f207c117423b812a00a454585370be508e614f8ee70bd61c8417681bd02a639741c6422f853e3c7c0dec54f0fe60a7a04ac02f00522bc432a804702b2112c4b18c07181a04840178a8f14f22bc4608891909ea025455a847b0e22273c15f82f3154626b4318838d0252108c3568312812b00bc4e780951b3e0d5202dc6db00b500a60318028812b0f1c41f40399eae1612014c03900520172036cefd05a1017636e8445162e12a45bf806d047213ea01cc0470052017401c852306c5017602e8047012a06f43678a6f0a461dca0dec7ab12c62f4410f4095805e0004023802904c20e8c53c8ab50f56258c60381bd089638fc3ce8af708f6099c04a80c51a7a147c2bf41bd805e2ad4388809515ed017602380290073135c0de402980721eac3638029008e01741778203805e2f8c21a8b1716fe01b46a1857b0afa38142b885070a8a160c707878c80bb028c02340458dba31c43a38d6507a601747818f57008900e601c82030051087e00d8be3088a2dfc1f18d4311a9080e101896317c614dc165420392c62f4400d821f0f9216f4101421f8dba1c4429b87471d8500e60178029008e1b740518039078906be020801881471b742a784a3078208ec0514075888a14ec5bf4029808e00a45758075005e2ba410f86c7035e2b5c659873d0ec60d8a10fc02f00362ba458785bd0b8606f456b4075805e0954574402980522f8c57c402984c2011c014806100ea1b1c36781af14de32cc39e85950ec6292a0d7c81f00b706f41358ee700b60bb46aa8e0518ca2dfa03ac01b0d46157458785bd0b8601d40de8a6e8153207c6fe8f5680eb006c58785cb0f56258c603868f0b922f44673816711d605d44598897024604f44b08b23176225a45f28905181a07dc59b800d05721e6c1878da9067a085c054860d136a2eca030c02f0b0100a600d871104c21a8c023855d054a1eac117896312d225844b58c0717a230345f28bb11646249401482870a6e1c543898007104601d4334813d043e299c53487471b5233c4094804f066e085c12283f90a1e144c3068019035e29bc2e1863b0b2a01820d7c4131eae070475b81ae843f006c38a87ab12c62f44411871302ea22cc16f816711d6225c09e896116462ec44b48be5180e07dc0068253165236a410f87c7042e0b6c3068304850f006c01787ab12c6301c606802912c22c8c5d886a318222a8c1798da9050e000456f82bf0c0e13d427b84e906090a960178255074508be00d83390e22098435180470aba1eac4b1896912c2301c5e88c0d17ca2ec401482a5104614dc38a8713000e05d40b38897116623844a788eb001a0ab45378607179a047c5f8400d83ee0ae416f8253045e003432c853c855b207c3a3866914d20c24206804f19e21c147ad89170972134c22182fe854b00bc1438001156a0a764d683c4850f1c44135c81f0db606f42a788bd1dcd09865f18a8a84ab2f8c29b423b96fe3adc70242039c82176c631417b838a05ea0dec6db1b3a3e240268e0506fe355409bc2e7003103061e781f91bf1026e00d86b0808f018c04d80471f520304028813703c106564d681a88183018c017809b03c2011c0f180f7012208f412d81931f52042c0d181370486030412e86f105de0b5c135804b00ae0e2c2248c6704c208c47cc81bc8183006c32a80c103ee0e6a09bc0f7019a26b40138268823b1b047ad410b97c612f2068ca57135a2aaa04dc0470136014408580d11501042e023809b00a22f2c068c351019b029c07b409b808e026c5408abd053a00bc00d80f7158a2aec4d98195157e1b243d5896312d225845e8800716aa2ec45918ce708ea0efc04e83891b5226b454a409b808e3e1c0238bcb0136163c56c8063005e006c32a86c90b1e26ec56f80f71ee21eac101896312d225845378bd116aa2ec459180a719ce34ac0c78dcb0f6e0e2204dc02f008e2f2c07b858f01362b7c4dd820314dd02563a3859e808f011c04a81e101a2033412e40d1903e011c02883590de2088c63182ef021a116482882af071a255463d82ad1e5503361ac8367017f06fc0d4404780c6011a048c2f505e609a44d68242808f095404a8193034619540f181e1008e0244365825d044602fc38885610d06034205fc02f012a09540d181930d9609742a7865503c6078411e881f04460bbc08e87110352033409b81eb021a08ec2a8855f09c6191c327805b0bbe07041528287079209a405f8439032e103c1318c4b0216093205fc3b9017e161a143c01b0642309c3e7423b8d96097432a82c0821b0bbc631881f06f211640868262826f0c8c5db868c821b08dc60b8f570701024600d80470a9e025412a8193034619540f181e1012211ec2b0856f1222223449e88b5064607dc12e8c6308ca01fa048c04704aa02540c981a303c6)) (q (ReplayFast.packedGroup 6 0x1640c381230c1635fc435889511e622ac47d87e904e2064408f80bd026239241158a051a6d04c600d85570b8613342d240bd8f3e099c05e81fe823f006c02380950d921eac0148963180e262432a8bd104d6001c6f88961176225a45aa818f075a02ac23a809b0c1635fc3f483f902ce23cc44a891105e2075422e8125023e093c0e88d370936117c780853703da31346d5411f80360bc402387e907f2047c09881ed826a15e40a7c5210e3e10aa098c5370b15049600d85c30729047e1788dab1c361e0a055c01b0d921eac4b48b5512c22ec41d689631be2001c32a8c0717a209ac5918c0d15562b6c055814f1222026c0ba8123031236a4455838d153209c4068840d017a29bc083c37905ca005414c8018817b07dc0f689190dfe118c11a40ab80361b243d58963000e2aac32a8c0717a209ac4b08bb112d22d545f282f3153202ac1e8882316ce04d42de831302a902ae1798a99000e2aac20682f1075a37c4364809b02ce05d40c481d511660e3422e82df115203ac60e83570a5629ba006c01b00aa000c3648655012a1eac4b18c0717a209ac014898912d624944b08b23176225a45aa8905008e15745488a851be2063c1d680ab0f3e00344c185d114fe0f8c3e683c302c605a401581351eb629f443c8217034e02f444788e91c92093c0fd89b081b312d43028352817b29f43cf8a65056208941a28467015e156a015c01b0ba2181c2ab85a50c7600ac26640ab803602545428a9100061b2401487ab12c6301c4c4896117a2195402a891105e200344c185d114fe0f8c3e683c30c6e01b609a83bb05a2065c27d801d89a20d4a006ca8515221b2432a87ab12c6301c5e8826b12c22ec44b48b55013635e453f8a8b003600bc6f88a850d92026c1a58d7f16ce29f42de812502aa04d4189400380aa0254014804715e6000c4b181070f5605641c586c705de036462d400380360034023855d0052025454489c315b22f4460688ed08ea339c0b3886b003a1b1c78682ef0006261c41c81070b2a029c63381ff0a222a72001c01b008e1574014809515122b64006801d1e1a0bbc3638007155e1e7c00182b5058a01b454e84491ca22c94083406d86f210346b084a10029000e00d80470aba00a404a8a8917a2339c4e18ad911da11d40c3800d181a059c00e86c71e1a0bbc0018e49000e2abc367813d1296236c449822d15da047c09a833701560fe42048107137a0ce42348c6708923fb403640ab8036258459189c3027a04c2001c2db0b2a000a00ec01b000e2abc3d5896117622c8c00e80bd153a26b4423401d80362f4467389c311da11d409e894b0f5625845d8811f00362f4467389c311da11d40c38905000e04f44a5812310ee0074724889302ce21ac055822d0f5625845918bb10263236c437879f066e10241a280af0b2a03ca00ec01b0f5625845d8860709c215642e182c50e86146461c801c81571e7c1528266801b011c2ae8029012a2a2456c800d0d8e3c3417780ab12c6041c07dc0a70716015c234804b089208c409840ab803615740068f0d13862f44606800711da11d46738aaf02ce03ec48886770cf21f2429c8322801b006c4e187ab12c625845e8800717622c8c476847519ce2abc09e812302ce252c0068a73015603ec4888653183e0c3c09a811f04a618143048353148a12cc05e89171539094e00d8bb31e221cf405284b50e1e0d4c14184fa81f7270c17981d5153a11741bc840d002902ae00d8bb10c0e170c08f8304801b006c3d5896317a223b4673847502ce23ac09e88af112621140918961176225a45f28c0d180e07dc00682b7067a0bcc488830f018e012202ac02f0036025401480470aba2a3c5788adf15fe1b2432a87ab12c625a44b08c0716aa2ec4591818f02da0a1c136879f01f60e44129829d154621e40d38121026a015478084630ab602ac0578b590e4a0f0c1fc8b27077a029414184b509f60d4a02ac01b0d921eac4b08bb10caa25a45aa818f02da2c8c3cf8879039625240d388d910da258c6038c0d1e0a1c6402a83d506420a962ca81fe853b00bc1bc8beb059a2bda129c01b005e1b243d5896312d22d544b08bb102da19540c78adf04a635fc14e8aa281f700bc00d8af10d921eac4b18c07181a09b43cf8f0512d22d544b08bb102da19540c78b2311a22b7c55a8d79034e01f443e88ab054a2a8c80388c50db22f3411380fa854b00bc00d8af10d921eac4b08bb10caa25a45aa818f02da2b7c6bc81a712c609b4127855d0672094c72482c309362c1c1e242538aae094a136c01b005e2bc436487ab12c6301c32a8c8112222ad41798aa306f2103400a8cd904da2fac10e8109175e006439e8af70533106423d8c2116150a1e00d802f15fe00a457886c9012a1eac4b48b5512c22ec40b68655031e258c4828c0d180e2b7c54789cf008e1574608844b00023e2c83d871109ea0afc1798aa302420a1c09a89170a4210aa143c02f0036273c27a82bf05f21e7c3038bcd05c2118427f409580c60252135c01b0e2a1f2c14c868884c3006c36487ab12c22ec44b48b5512c605dc1e6877482ef006c5e888d30d9219540c78df107120a5c63e409582ee025411d804680730c2420e8038848b153c6318cad00fd05de00d82450a6e011c13086c9161e1eac2de817712c509860148aec84a700bc00d8c0d180e) (q (ReplayFast.packedGroup 6 0x78408a824704d209fc17a80070e12031c4c28979013a35e445c819116f607ac0f8807b04860de41318237001e181c2ab822d0061003e2ae800f09f6117402c407b800e230c0e186a7118901662f4895a805304540038985065200141fc895b04850036365825d022a091c340802904d20074006897912e622e45d889fd00b1003630381150b86091c01482690e261c5432a847502ae00b41e1818d199201644c2898b124a03fc287807b0226090c179800d0321044e1848c1d083a3f5207fc247022a170c30380790442085c31d81b1022616b4286824280f301e40da82210c75016601686070b861c4c38a809d045a088402c8217123e03fa0c6c923130e02741168221042e03fe0c6863a80531c4c38a800700522614016809d1af20a5c10b87410271015600184bd0006011c0c9805517c6068a020c6691eb60b8c36283e708263c0c0cb80408037006c07f42b580360e62005c01b001504ee00d813a8563006c17e42ad803612ba032c01b07b100be0178064854b00bc2c142a3805e159214ec02f0b510a6e01783c4802f00bc00b40098036002214cc01b0acd0a1e00d837c84fb006c1f5427980360f8a13ac01b161d09b600d8e5084cf006c6d4418f8036063a04ec01b0139095e00d8c3284a7006c716423d80361e8211cc01b0a3508c600d8b66845b006c1624105805e0412115c01b0da508a600d8cd283ff006c78841fd805e2ee20fdc02f086507b6017900683cf006c15e41d5805e3d4a0e8c01b1b4506e600d8878831b006c0c641b38036339a0d2c01b0fb5065600d8bf48323006c480418b803622320c3c01b122105c600d8d7e82c300bc4e7414f80361f9209cc01b0fcd04c600d87e8824b00bc5514115805e08f2083c02f14c103ee0178ac481d700bc57840d9805e2b7a065c02f15fd030601783f6817b00bc39d40b1805e2ba2055c01b0f91029600d87ca812b00bc53c407d805e2ad202ac4bd003600bc7d4865504b6078411e855d00fa0e4400e860700aa3cfc4988cb3124226144bc897312fe1cfc3a087e9106e0304344868703e202ac04a80a4815700bc00d823d126225cc472824709d611f41a683330ab2064401840a5805e006c11e824702ce04f416d82171afe049202ac01b005e096c7d483910caa08f4123871300aa25e44b9897d12fe330c5d88925031e05b402c8095812a0774487802f0036181c11e85c30ace18ec0db8596812b00bc00d823d07a2170c0d981391afe05c412180cb0329016600d860717621fa447287130e2a170c02c802d11f6085c6bf819102620e5202ac01b005e08f4389871504b6170c1c88fa9048e11d43e6802d0036061c43e81670c0e195402a8921127a26140c7816d0fd208840c5821680ab006c4758655180e01547168911090636b416d4055920a303460380b106320c5c5128e86803b015409a8197098a007203ec02f003619540f0823d048e09a417a8007079224f44c2818f02da35e40f4807d042e21ac4558095014a1f2c13f895f12f225cc5f48901119e37140b081fe814b006c1e482f50e2a00b423a85d112e61b4c61988cf02c223f204ac02f003608f40f082690792091c014802d0f9609fc4af8979018e07e441b81a4805b1c54370402980360f2417a85d101961b4a001c06300062b940168029008e025411d8f0c812b00bc016881f00062ba454380470f56258c0038239155901560a7813513b6079c1dd827d1fda01ac25a851f006d00b60018ad70052011c01686c71e1a0d8c01ac2ef01f500b6017801b00062ba4575802915c62a1c4df87ab12c625844b58bd11762249423a809d005a138430385c3126211443a0839d09e218ec2ca8278805b00bc00d800315d62ba40148ae30f5625845d8809d150e258c0038aad1646011c4df8ae5029e04d401a89db164e2a6c833802d040e21e4329865b0cba085c13a80a501b2094a01ac14f026a245a016c02f00062ba43d5896317a200a45718a87008e157454d9067005a0f3c6be829b165100b600d802f15d21eac4b1891112c22ec404e8207164621e40d38e4903ba220c10b888f10d22f4423a896b124a25a45aa8be5181a40041a185cf119213c401681fd054a0cf2016c7e3044a095c31d8345022a06e2006c2f30caa059c0ba82db115607c4016400380c60254014804700aa000c00680ab15c21b2408f87ab12c62f4423a8007156e1954603826b13122584591896916aa2f9407580bd006a29ec0c48aa5020e2be20c4cd8104520a8a01ac65503ee00d205ec6550d921eac4b18c0717a209ac23a811f02ea253c47088ab02ce048c0038af90036195436487ab12c624444358ab712c22c8c4b48b55181a301c2ae8271017a29ec0838aa503120fe40cb83410e4a143c11380af0e8a25d412441898d92062420583410e4a089c05782db049204d40a7845d07e10626479865500f21d1450286aa820f103460e8109071a041a08fc01b0e26173c58740eb85e62a9420682f10d921eac4b18c07131225a45aa8be50caa059c0ba813d03aa253c22e895b14f62be40fb803508ba1b243d5896916aa047c10b849d1a6e309410e873d06ae22a4075411f831201e41c6874511520a8c07589928157006c36487ab12c6001c32a8c0717a209ac014898912c22ec44b48b55120a303404a80470aba37c40c783ad015611d404d816702ea) (ReplayFast.packedGroup 6 0x2d0c1fc895b14ba128424384190b12161404dc1090ae100c602380c10062327a02acbd1130635e404d4031808e0304001836b14b2298c52b8a5b000617842ae80510de20154206803080ab1b2432a836b133e041c827805106720ed414e82f5127a26141d6809d1af207a410b81a711e601544bc81911c92281416140c1800601441ac81011c5e26b40cc8b070a5e3cac70c86b301c2030427d844f00320a9417781d51a3903060288a2902820d4453f408d8b862aea01fc04d0dce226424a8889030613242a582a48007018c001400d89423662003c81f038e0dec3d68007011a105c07e845908aa04bc1768181007e0302003c6d10cc2381400c86bd0eca151c12084ad0f1203e407a80d5025d000e003800d0006187c58b40138842004a001c2190005031e5fc814e80af164c02b40c58e2209d202bc6cd1495001e0068003000e015c03dc0410dce207c056807b018a01340df80b313b6110c77840c5815a0444373854f103e131c75e84a505460064173817a8167207c4a281c7091a3d5a03dc0ad0222207c06d82ef18c60a8c0e287fd02f5001e003800d0083070440f854f1711001e0038003001a1b9c00f84bc800f000c05985bd000e032c5488ab7110a07ac03d8af8800f003400180070dce007c0904007801a02cc2de800700061b9c00f8a8a800f01041e48885046207ac003407b8dce1452003c007130a000c088807b1a36251404086051ff901ee366807b018a17f4086825e818b02040df838b14cd01060018111154e2abc373801f00821eac2c986cd14a20d7453440b3801a000c056c54f103e390432381c51eae03d417385b88127198c38d85e7032e02cc1c685bb09ba11b42ef4091903e1ba41778459003d022640f86e70a9e1c6c00f85b9038213bc17685df0c99015e001800d0093207c2718e630092137c07a4049903e138c73185b905da177a00fc71b026d003600f800d0a4603da00fc003001a007c00080c503c23ea413481e304b6091c08a859101ee02444d686e70092261404484bc8093090c373811504ba068c12384bd02e2027411280cf0b9a022444e88c3168e247420281dd034e210c4568873009203cc4ab82930aaa02b411583c3079e015c09186070bea053c35281908113173433a8bd1120a055c1e180570aa2181c044405780ae024c17384fa818b00347b8801f0002003406380ef15b22a1453786cd0f5625a44b08be516aa2ec45918ad914de1b3406c859301a22a6477a820704ce07cc11c80c481df003400f80010b1e031e5408abf154e29ac36687ab12d225845f28bb116462aec04e8a6b0d9a03ec07b8595135a2a542d5820704ce07cc062c1dd06863aaa00fc00d003e000a02bc71b0cc6015c1e189db04ae10ac0f585070d41015e09a8093164e131427d84a7032e1d34663401f85de1ba407b838b00ae319c02580cd03b20934047801f092613e2059c135137a1c1c38283af05920a0c26883db035d028e38d82e90cc61034089809f12b6263422d89da813f10344d6811c812704d41a984b509a23fb413940718b1e03ea006c00d000602cc000809304d1005637486630e36074c2d9848f092e00a421386050c0e147c0a6400d801a0004001801500e1024e0018015892a1b9c44c80151da6314c426809f0f461294109847080e338a4558400d801a000c1a783b080b31ba424a82331886226402c809f094a3caa006c00d00061ba424a81d3024100560388c531f990036001800d002a11cc1a786e91da6222462188990cca03d41c98ffb02de161c220806b032e14840be8570802b338c00a404184b2258a00ac34f00820f241db400d8006005400640598dd215f462980f507261a4c34c4015861210341bc86e9135a005466c8955171e123c6c480f507b61ed45cf83bc801b003417a83c90083226444480c50b7a08aa006c6e90c562ac2001c063000600340238059103e016a001c0030082068c006804703261b2c12e823b09790176677829080b3011c051800c807300e420681130956256a027c08f0e9612e2022c40d19d9010600184bd00063ea40208047001a000c0f0805d032603bc08a82470792013c4af81a303ee011412e404f8caa0bd400383c90e1224f44c2895f12f225cc0c7816d03f207c441b8191119e016427980fe8083011c006800303c2064c08a82470e22207c02e80c70e9e0114334874704ba024c1348cf10932013c6778f570972010477384470c95024e0fb8007110a024c44e89850b960ca409c8195005a183c15d8216818f011c0068003022a064c02e87130e2a07840d18655018e09540f08115048e09a413b82f5110a25e44b981f10322233c07fc5570275031e0c981a3022a1c4c38a82470b9600b406380ef84aa09a2063c655000e24f44c2818f02da0a5c10b80658c1e0ca202ec81f09ae138c00e864b0a662e0c2c3405985ea074416d826f114e079a006c063001901560d988ed08ea04f2002cfa903c204540028001025a090a006c003008e064c02a800d0216068a007c20300b900363638fa904b61a8c365825d006a12f40d486cb04ba195436381e1022a091c006800f07220074303893119663cfc4bc873f0e821a9c4618985117204c41fc803104860bcc0dc834503d2085c0778065114a07c4431831f051e09c2018c11312b6151431f400f83521b2c12e82ef0caa)))) (q (q (ReplayFast.packedGroup 6 0x3c343d5896312d225846038be516aa2c8c4c4803500122bcc5528ab715d629ec1c782fb0caa08940fa8b4703120d1466a818707fa147423380af068607a401d8248801300d40258f0d0f56258c603898912c22c8c5d8802b007a01dc0138009153a025c17d8b190c1a09b40a240778082026a01ec00112c6301c78684d709c615ec2bb847b007a178c2998f3d02360e947d6820504f619c41254035805600d400086310fe2207c0458af8806b000401580350c62012c3f8809b00ee207c0458aec80ef000478687ab12c22ec44b18c0713121fc4130881f0b3a01dc1fc8f2b194a186c39e8ae5087a193a03bc00106e63c3c0348076813700043f8881f1562022e69e838d037900d626b80350af5012e015808b01d6032c05886550d9201f40b086350f56258c4b4896116aa2ec459189a1031e012c09282fb147223140dc8187044e17c2025c00106021fc404c841d01363e1402581208133000410582011dce0572048c00105de0e1447f80e9131e15342f58e61065a07045b68f97182e098a045c00100561fc404586c700ee153c034863f02c9022e015808b15e62bac048800081171eac4b18c07131225845918bb1014200ac04c808b014600260138261104e2a6c7c682fb07fe2314004825301d9028e3e98a9c814300ac045809b80020dd43188301083a11e47ab80190bd6030c2c2853f095619241d4409980022abc55686c901231eac177896317a202442bb85bd1dce09d413c83e90e22054c2d840918d921eac4b18c0708f6149c780408b8056011e26b81d6807b14dc60f8f68806b138c3188fad0a6500ae018803d00b200d40ac8f0d12c625a44b0896b1072301c5e8890516aa2ec449289890116011c5578a93156e29a45558aad104e37c40fa81711752170c303838902d2058c015408b9e1a05644b18c0713122584591896916aa2f44045809115e62a94570860314f60e3c32a82fb023e260c0fa8cd5168e04f428e832481233c340ac8963180e26244b08b23176225a45aa809115c629c46928a9a81232f44469809115b22a7404b811f130635e417d826d0c120e82048cbd111a601545378d251531022e0008f0d02b2258c603898912c22ec44b48b55155e2a4c55b8a6915562ab4558822503ea05c404e8baf07121cf40af85d11a7a08c416483c31c8e3dd43c1405981d601f406580b101b204940f686c90f56258c4b08bb1164604e46bc8595001100d601e80590116011c363803501e1011e3d589611762011c5758ad71dd22a6a023c7ab12c6301c4c4896116462ec44b48b55008e0f2c1e6809115e62a94570865505f6047c0c4818702ce05d416d894f021d02461308ad90c0e025a045c001007a17b403fc52117f901660188aaf135e2a4c55b8aab155a195436487ab023e258c4b4896112d620e46038bd1120a2d545d8892504d6063c0b8838902be17441188279078605a40b18d3d00b2181c015c02b050d0166000838506be0bbc3d28d5b1c8e129c25a8fa304c500f601e80eb01620364364805900ca1654083407180021b243d5896117620c045d78139043a0fe41694059824200041ba87ab12c22ec4065830108f236f420e804b09c22f3439e83f91a7a13544ad404b8a4213ec2f1403d807a05644b18961176225a45aa804b00b1019600082d5167d012e7868c071312012c028c0010602014202cc00106022ac4028ce111aa60374379404b983e2b945e88c0715da2be456d826b00a9011e3d5823112c625a44b085c30b962d545d88ad913762b840bb8ad6807b00041808479019e00cc24885890b0a04242b8852500fd00ce0008301083a033c27d858480630c54000402980e20362013c40300c9005649880ab0b8e2aea003c59301f5001606785a2800716ec2f280188003000400a800300a200cc0508005209e08340f040058006014400a80010066207c003805b008d0006031800100060054028812d014207841b381a90672099400289ad04d100060318003002a014409683510bc200044084015802a000c01e8050802b005401381e1000601441ac81bf03520d9c12e8029012212f2014c00300a20d640df81e103520d9c014825c804f0054001805106b206fc2f0802700620244545403180060d6402881bf0bc200a6023854f0476088c067810d00fe142415780bc804f000c1ac801500a206fc2f080270a9e088c067810d0d2e01fa013c003002a01441ac81bf06d6296c2f0804714b200e432a86c9053a24f4177881f0476318c1118ec7048a1d9c16c850902090056001805100620784014802703520d9c12e8015014612f200ac0311f52096c014802703c2000c0d4836704ba0ed425e8591002a078a013c03103c2000c0288fa9135a09a40538026805300c412d8fa903c2000c0288047009606a41b3825d00b2181c01486f1019e18fc2c485850a8a026a014c95b00520b3a02cc1e1000606a41b3825d00a2033c2c284fb083a1acc04c851f086d012e1ac81011c5e2c1c29780590ae2022c0d081ad0266012c66e40599c5e13ec08089ad028209a2018c0310182016407b40cf89421294795895a80b3000c2f0805900a103060608b990006014405383508063011c06083b10062000c02380c10bc201441ac836b019e0c24009840d0226256c52e866f071a136c6d083db013d033e1b5810714ae298c2f08051076a) (q (ReplayFast.packedGroup 6 0x13461f881f1cc62db47ab8f2b09963c3c242842e8013000400a800506b2052c047800901363a8c010805f0123171c177881f0a9e318c020822300761cf406390490c0a0fe40bf8e6280bf2a541b28a5280430004177881f0fe2026404882631fa63e6402f802103820a540b2409b8002071c33e84ed013606b42168f270a9a1bf44e84009811e0054023881f0011026e00085b709d9023e00082ef002a207c00283590602023622c841d0b3501ce50e826280c32a641b28a5680b7023c26284d106a6133c0fe81791a7a3cc2025c6e71ab900a60008fd507dd0056000804b000a0054014803f802236ea014c001016a001400082ef06b200443788ea3004e11e403f854b0922398431f878d0aee15f439e85bd07520f0c643803f19f1009e0398000802b012c02d80270dce005401440278002001404b835900c20c043d4808d06c603dc6de8a5b14c6267c52b8a4b0caa170c3038027125e25cc0fa827913062ea44768123027a059c1e188ef031a3e4c66181eb1d26009434582db08f606442bb83970a920a9439e82dc804f181c2e1865517622ddc47283ad104e009c5e681cb03d20ad447a818b004a0b6a04bc36d0b2a29ba046c00106020194281406180020c042818ba100fe36f47938f8500d60a9c09584c50701016e00083010de2033c06684790a96124425f404b80960efa002c05b00c20012044c28b000101f62e3808c80eb204c000405b8002001403a807d0022207c02d80b681072c5c11f8f5680b7000402d8043044501f603a85d7000901d6000800500ea02d40008e39016d01d60028f2f0002004431e844517c60c3403a821f00e6194c29b857d0a0e25e423d8fd9106e07ac346836280ef3a240004067810a0002014c05901ed00560008015002100160318004801b1b1c02c4005801a00140338029003e0482033c005012e000400680050296025403380cb00fa03ac06c860700ee04946928cd1147101de041800480cf0034002806703f6022409040679c520482006c00d000a019c7b8801f15f1019e0068005069e025c0a440498002207c1b98067038a137c78785c11e55005600083730dce0c0406b85b4801b000400680150d8e00140a5805900ee00440268049015a153c00f8ebd0992028c15184890d2e060c817407780020054363800502960164038837701ed012605a8000801b000400a86c7000a012400680b500b300047698c37113100360008049029601dc006403f8c0e2a6200ac00100b200fc3d589611646258c5e8800502960054038809b009a0284765801f0e22028e40f86e70a9e16e410d84c705ce14c2050cabf12ee3a2a00fc6e70082007a04dc20f000101c6000814b06020dcc0df892704a10056000896317a202d4000814b06020dcc00a8ac110ca0f0c1b4832e802b000400a8711029603dc00083730602054478a82d50e9610c4197405980b201240024059800200fc00280b5001b00041b9814b0dce0ddc73c804d04a210bc1a38489094200340c28699098613647938781025500fe000800500e200fc3f88ba300d2000424a888900b2226204bc0010fe22e8c034842507d2084440f80f505da07941598e4719123f641048c3708363d5c5b8857516da271c78b403f800200141a7814b007d020e000814b06020dcc6de842501ea125c739814680e301c4002407780020c041b98dbd1cf210942178521109101c600084951112226403f8059883616f4062404b80022aac2ca8ba114a100f608d8000805717541e68156801300041c284e30022398c11180bb0bbd001601e8005001203ac03e80cb0162016407d81250caa1b2431a82fb0f56258c4b081870aa200aa01ec005001200f455e80010b26004452c402b87fe0bec5d88b23005628e201ec0710c6a0014004803d15e62b1c4e98ab7154a1954364804b05f61eac4b181870aa2020a01ec005001200f40008abf0b26004452d402b84da0654015403d80e201dc31a86c90f56258c60389891be20984041803c80ef0014004807681170004271881f038e0e1c1f2864a810700042718537103e153c020829f0c9e00ec22683e480ef0004553859300222942038c001000a002405a402b83720cea002c005001203ec015800106e606fc1544005805600240028abd00020dcc0df8f06800b00240158005157e00041b981bf142100160008373005600240028ac7037e0eca025c6550d921eac4b18c07090209d42e3803c80771c4429b838d0f1d001636487ab12c6301c4c4802b0c6a00246f8800500760984025803c80ab00043188ef30b45012e000853706e6207c1f2829e807700041b98a69037e0944041804d021207ac48c847b1de630fa002c6c90f56258c6038989005600ec1308004807b1b243d58963180e19545e8826b12c209d40528f01079a0a3423f812305560ac201dc1bb156100ae004802900123e7c0048f7100563c340ac8963180e26244b0896916aa00241df894717a2234c5d88c071be21954038805504c21cf456d8abb00761c4469e8f010556057c23f82b1024500ee000837306020b2421786710e0a1c1c26881df1e560b4a015c0cd001300ac025800901d601f40658095006a04940f69040806b207c00087f10c6200d479584150c362db47e185010bd608147c24035800216741b987f10bba3c3c0348e610a0217647ab40098096) (ReplayFast.packedGroup 6 0x3e00280070016064c01588d302450026002800d01be090c134825b1f52068c007825d004a00240d44025800a001c00581930d96006c11283ff06c211bc11488c319921cfc6038bd1130e07d447689831af20e82007c00d004e01fc077400d800a009400684bd017a02dc00780fb00523cac07c84cb01cd0096002800d097a02dc20e8029001f1d2c02d400d8066001402884bc801700141234007822a0016002800f01e2002c003803717c60012005c005001e08540218005801a00140038083001e015c01d4005800a04bc0058005025e0034560401d8cca012a006c005001a001a002c005000e00e4364803a800b00140038f0d014e03b408880ef0a961b1c095863f01b9001e01280070017164c00e40078016001a012c00700162b043738058803b003c52e400b801e001471480f700f6024a001c0030146002a008c81f01c2028404c804e8017029c09a81cf0005001e008800f020e001c008800b0241005e0f782db0315002e00280a7168a0044043809501d6001401e8125044a003c047801700c6032c058816107221aa44b1896912c2006c4828b55176234dc11c813303d223cc12a80d90c0e2f34012849f05b6002a00bc01d00090046008800f042a014c00b85370022003c00280a7007a36ec13a85bd027a15ea029c01100870014050800f014e1b7407782ef008602240938197103e030c1dd4017800a00440538b44802733bc09c8129032e04ac05d805c8023004c008800500a6005c19a8537001e36ec13e85c301a62b6a029c05300aa004429b8013001e03dc03e8ac1160a0182029c011183e14dc009800f00a600d46dd80c880a7004460f85370026003c029809714b9015600980110a6e01c400780f703ae16f413e80551b7501f6007878480e300140088c1f0a6e004c007803d1b76011c029c00f00a60d8a036c02d042d00ee0078d1a8073003c59e4011800a00fc01c8013002200ec030c00f02b20d6402f8dba80770014050801300720044054881f00c2038400780a712c62f4405580410a9e0e3400c803b0c9e05cc625844d01cd0186002803f0b7a01f440f829e808b02840818411096100e6002803f0026003c01e8dbb02b2258c6038989072200e42de827d04621c4412a8363008a1c4c0af80c6808b0014152806909fa141c518810c807b02840228e93020900e6002857b017600f46d7828502060e32009c0390026001400780a70142026407a80b90159004e002803903360264007801301ee164c0488a628027001401c819b002602940028c1f0a6e00e4007809f1d2201c403080ab12f220dc661868708f6091407b4061800a066c04c80a1001e029c2de85cd00c2207c06d84e300da17145ad81c50a66006405c84b701d1029660f8537000a0e443d5827512c617542e98c0717a22624052803104d62b9204fc09901421034022809f19b225540728288809f0304177813f038a34f40274013800a004c01c819b0132028400780a7018a043c2e38551015609d44b98ea30c6e0244030410f807e0012070c40f0506043a062c039001e1c4411180f68027026405080a700260384089840d018a256c7ad8cd90832056c283815481932b94029c2750f5616f44b180530aed00e60a0800f000a029c177811101de03240f58087183e00e408f8e910d122d24096897b0b7a02aa08fc2750b7a04b201cc0a1081a00e408f4141810e14da061cb9f018504ce30784070261021e00280238046029c0508099022203bc09581370266122c043400185aa000209ec5f9000104ee1f2800082730c74000413786be0002099c3a9000104be4c8800081c7038c000412d8dbe0002095c19d0001049e0cf8000823f0724000411d8b3a000208dc281000104461fd8000821f11dc000410d9c960002084c43f000103260648000820b3e4c00041038206000207fc1cd000103f6195800081f73c5400040f987de000207acbcf0001037606e800081e7391c000404380860002078c6b9000103be23c800081db237400040e987ba0002073c92d000100c6018834a81cb0bac000402380460002070cf290001036e2d8800081af403c00040d596060002068d0030001033e0738000818f00c418540c587c20002061c8350001030644d8000817b0dcc00040bb81ca000205bc301000102d61978000815f00c41b840ad86620002053c3030001028e1ef800081430f5c0004099870a0002041ca6b0d9a2afa001c5df000500de1888ae4800700041818135006e000c25983f480db138c29a403f80020f5c181806c800b018c002401181ee003e00080111e2a1294583400997420002002c0010132001401f80090106003a044c7510a821e32007c0010132002404482ef0dba003c05a40999e5e0022047c09506da041a042c38d1a7a1e3a004c009000a0214083836d012a0d9409282ef06b2023c40f845918c60e34090408f80120a6c042c00900021a540fd8001010a019400840818002023c0248301103e0b9c17680810bbe01ac32585c5088e006425b83ab06b5023e000859d103e071c3d680810c9a13742ef8f2705da050a040c4e50a0901c652d8365153900560008f2711fe16c47e982d9138d00260008005001200fc0048015000a0d6401a805500e2017e0008081009a00d40208ef3187e017c01785071e4e0a8c093839e80bf00040208ef30102))) (q (ReplayFast.packedGroup 5 0x141c61f400b8002001c00282550979002600280110979001e002800904ba000c00381e30aa209a400081a3032619547d4800b04860ffc112823d06b20d8405f400b817a017a004c0050006001c00081a3000a078c40f8fa90012002c3028c630446398c2858014801700142a881930caa0ab439e8c6280130bbc04c881f016e0232003c0050002046c0d482690346064c32a8fa9006a090c06f83ff000e0974365846f118e2d5466a84bd0e7a08ba003c03501320082000c0070016001400181931f52068c12d85c30c0e003c0008391014e028400481e30aa216fc4838973123e3a7c47688650e2a00c40b4816b02c603dc31d8573034a26b433f89050486006c4c2817105310026002825b0c0e064c32a800d0486008c12e86cb002e1cf40098008802f1dac0a74013800e181c3888d3d0e423cfc05d898503fe04aa004c02301420384009866f026e03f40228e930032038c3854001800a000c12d8fa90c0e003c00481e30aa201bc06680f7017a02dc067810101f600040848cc10e9602d40ef80751671002600282691f52000c12d81a30012097400b824301be00940d480d500ee01d428382a4802f001412e8fa904b6068c00b80650351005e00280070016064c36582690c0e170c32a80171966053c67c87150e26261c4c283cd198624140b38fbf14921aac16d8517004d005e002800704d2181c2e1873f0e82009c002800700161d0439f81930d96181c2e1865512623cfc4bc8973130a20dc4728d7902622dd415a801703d1009e00280070016064c38a8713004e26144c58bd1124a260c03c806c804f001c00587130e2a35e4098829903560a5c4be81b713bd0026003800b000a09a40c9800304b63ea4303800f0346093c004824301be01bc1ff8a390ab2155c4c3898519922f4479f88ed1306234c0168123119608d41138dcd0692045c0574009816e03bc38f806901320bbc20e80290e96134c38581db00e5000e0028009000600140048fa904d2009c12180df0056097400281a3097a00140c986cb07fe195404581a908de231c5aa8cd50e7a207c2a7829f1fea177a015c005097a009c004881f013204ec04d84e3143214ca013c005004e002425e80bd023a012440f813b0b8a02040424003800612f2013c0470013002401f800f800a12f2006c0d7014210347ad80c300790026002825b0346064c32a8fa904d2003412180df0012078c015825d0d9608940138987130a330c0c88bd119aa1abc2a9800f0e7e0462015c06701ed003e0028007032623b40074027800e001400581930caa0a8400d83ff1af2027419481dd039623d40078979198606441838a3d1845) (q (ReplayFast.packedGroup 1 0x3cc06880f6800700140008e2909790006001800b0002001c0048005014202cc02684bd0082153c050881f01c202a414f80190c9e00bc25281c500d6) (ReplayFast.packedGroup 0 0x2810b00c6001425e8001003e0004001871b0cc61b9c0c2801d01fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453779 : (runProg 6 (evenMask 217) (s2453779,get4 s2453779 0) p2453779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h96 h100 h105 h107 h120 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2453779 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3292 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z3968,Z873,Z873⟩,Z1549,Z2380⟩,⟨⟨(R u71 Z302 71),Z3458,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z4052,Z1043,Z1043⟩,Z1710,Z2554⟩,⟨⟨(R u107 Z510 107),Z3701,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1246 121),(R u70 Z1944 70),Z2742⟩,⟨⟨(R u70 Z676 70),Z3880,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1410,(R (R Z2169 u108 108) u122 122),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z3986,Z902,Z902⟩,Z1572,Z2416⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3515,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4074,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 (R u100 Z1774 100) 107),(R Z2593 u122 122)⟩,⟨⟨Z554,Z3759,Z554,Z554⟩,(R Z1292 u58 58),(R u71 Z1988 71),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z721 71),Z3904,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1453,Z2297,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3341,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,Z4010,Z939,Z939⟩,(R u96 Z1623 96),Z2470⟩,⟨⟨(R u65 Z411 65),Z3572,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1127 7),(R Z4118 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R u100 Z1847 100) u108 108),(R Z2644 u123 123)⟩,⟨⟨(R Z601 u5 5),Z3789,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1344 u59 59),(R u120 Z2040 120),Z2824⟩,⟨⟨(R u96 Z775 96),Z3926,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1480 u125 125),Z2331,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3390,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z4030,Z998,Z998⟩,(R u1 Z1647 1),(R u121 Z2516 121)⟩,⟨⟨Z460,Z3611,Z460,Z460⟩,⟨(R u96 Z1191 96),Z4146,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1900 u69 69),Z2682⟩,⟨⟨(R u6 Z638 6),Z3858,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1383,(R u44 Z2119 44),Z2847⟩,⟨⟨(R u65 Z832 65),Z3945,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1513,Z2360,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3298 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z3974,Z880,Z880⟩,(R Z1555 u32 32),Z2390⟩,⟨⟨(R u71 Z310 71),Z3477,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z4057,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1722 100),(R Z2563 u58 58)⟩,⟨⟨(R u107 Z519 107),Z3710,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u121 Z1255 121),(R u70 Z1950 70),Z2749⟩,⟨⟨Z686,Z3884,Z686,Z686⟩,(R u96 Z1414 96),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3321,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z3994,Z916,Z916⟩,Z1578,(R u107 Z2421 107)⟩,⟨⟨(R u1 Z373 1),Z3522,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4081,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u107 (R u100 Z1780 100) 107),Z2607⟩,⟨⟨Z564,Z3767,Z564,Z564⟩,Z1306,(R u71 Z1997 71),Z2787⟩,⟨⟨(R u71 Z729 71),Z3908,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,Z2302,(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3357,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z948,Z4014,Z948,Z948⟩,(R u96 Z1628 96),(R Z2483 u108 108)⟩,⟨⟨Z431,Z3579,Z431,Z431⟩,⟨(R u71 Z1142 71),Z4132,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R u100 Z1851 100) u108 108),Z2649⟩,⟨⟨Z610,Z3817,Z610,Z610⟩,(R Z1348 u59 59),(R u100 Z2048 100),(R u120 Z2834 120)⟩,⟨⟨Z787,(R Z3930 u53 53),Z787,Z787⟩,Z1488,Z2337,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3413,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4034,Z1002,Z1002⟩,(R u1 Z1658 1),(R u121 Z2525 121)⟩,⟨⟨Z469,Z3633,Z469,Z469⟩,⟨(R u96 Z1200 96),Z4151,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1909 6),(R u120 Z2686 120)⟩,⟨⟨(R u6 Z647 6),Z3862,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1390,Z2126,(R u120 Z2886 120)⟩,⟨⟨Z840,Z3949,Z840,Z840⟩,(R u96 Z1518 96),Z2365,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z3303 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z3978,Z889,Z889⟩,(R u96 Z1563 96),(R Z2404 u43 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3491,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z4062,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1730 100),Z2570⟩,⟨⟨(R u44 Z531 44),Z3733,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u121 Z1261 121),(R u7 Z1962 7),Z2753⟩,⟨⟨(R u7 Z700 7),Z3896,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,(R u44 Z2236 44),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3325,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z4000,Z925,Z925⟩,(R u96 Z1615 96),(R u107 Z2427 107)⟩,⟨⟨(R u1 Z385 1),Z3547,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),(R Z4085 u53 53),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u107 Z1789 107),(R Z2619 u59 59)⟩,⟨⟨(R Z577 u108 108),Z3776,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1318 u122 122),(R u71 Z2003 71),(R u120 Z2792 120)⟩,⟨⟨Z739,Z3912,Z739,Z739⟩,Z1465,Z2317,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3376,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z4018,Z972,Z972⟩,(R u96 Z1634 96),(R Z2487 u108 108)⟩,⟨⟨Z442,Z3591,Z442,Z442⟩,⟨(R u71 Z1150 71),Z4137,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,(R u120 Z2674 120)⟩,⟨⟨Z618,Z3825,Z618,Z618⟩,(R Z1371 u123 123),(R u57 Z2070 57),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z806 1),Z3936,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1500,Z2345,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3425,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4041,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u65 Z1676 65),(R u121 Z2532 121)⟩,⟨⟨Z480,Z3644,Z480,Z480⟩,⟨Z1216,Z4156,Z1216,Z1216⟩,(R u6 Z1921 6),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z656,Z3868,Z656,Z656⟩,(R Z1401 u32 32),Z2135,(R u120 Z2890 120)⟩,⟨⟨Z854,Z3958,Z854,Z854⟩,(R u96 Z1523 96),Z2369,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z3307 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z3982,Z896,Z896⟩,(R u96 Z1567 96),Z2412⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3506,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z4069,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1744,(R Z2588 u122 122)⟩,⟨⟨(R u44 Z540 44),Z3746,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1275,(R u7 Z1974 7),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u7 Z706 7),Z3900,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1440,(R u44 (R (R Z2248 u36 36) u43 43) 44),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3333,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4004,Z931,Z931⟩,(R u96 Z1619 96),(R u44 Z2448 44)⟩,⟨⟨(R u65 Z399 65),Z3566,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),Z4114,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1835 100),Z2639⟩,⟨⟨Z584,Z3783,Z584,Z584⟩,Z1322,Z2013,Z2797⟩,⟨⟨(R Z760 u32 32),Z3922,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1476 u125 125),(R (R Z2327 u105 105) u125 125),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3384,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z977,Z4025,Z977,Z977⟩,(R u96 Z1638 96),(R u57 Z2497 57)⟩,⟨⟨Z451,Z3602,Z451,Z451⟩,⟨(R u71 Z1156 71),Z4141,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,(R u120 Z2678 120)⟩,⟨⟨(R Z627 u69 69),Z3837,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,(R u57 Z2083 57),Z2843⟩,⟨⟨(R u65 Z821 65),Z3940,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1509 96),Z2356,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3443,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z4046,Z1035,Z1035⟩,(R Z1687 u105 105),Z2545⟩,⟨⟨Z503,Z3663,Z503,Z503⟩,⟨(R u57 Z1226 57),(R Z4161 u53 53),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),Z2732⟩,⟨⟨(R u70 Z668 70),Z3876,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1406 96),(R (R Z2165 u105 105) u108 108),(R u120 Z2896 120)⟩,⟨⟨Z863,Z3964,Z863,Z863⟩,Z1534,Z2376,(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u96 Z3294 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,(R Z3969 u53 53),Z875,Z875⟩,Z1550,Z2381⟩,⟨⟨(R u71 Z303 71),Z3469,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z4054,Z1045,Z1045⟩,(R Z1715 u36 36),Z2557⟩,⟨⟨Z512,Z3703,Z512,Z512⟩,(R u121 Z1249 121),(R u70 Z1946 70),Z2745⟩,⟨⟨(R u70 Z677 70),Z3881,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1411,(R u107 Z2214 107),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z3987,Z905,Z905⟩,Z1573,Z2418⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3517,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4075,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1775 100),Z2594⟩,⟨⟨Z555,Z3760,Z555,Z555⟩,(R Z1293 u58 58),(R u71 Z1991 71),Z2784⟩,⟨⟨(R u71 Z723 71),Z3905,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1454,Z2299,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z4011,Z942,Z942⟩,(R u96 Z1624 96),Z2471⟩,⟨⟨(R Z417 u105 105),Z3574,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1129 7),Z4120,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1848 100),(R Z2645 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3792,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1345 u59 59),(R u100 Z2042 100),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u96 Z777 96),Z3927,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1481,Z2332,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3403,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z4031,Z999,Z999⟩,(R u1 Z1649 1),(R u121 Z2519 121)⟩,⟨⟨Z463,Z3613,Z463,Z463⟩,⟨(R u96 Z1194 96),Z4147,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1901 u69 69),(R u100 Z2683 100)⟩,⟨⟨(R u6 Z641 6),Z3859,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1384,(R u44 Z2121 44),Z2849⟩,⟨⟨(R u65 Z834 65),Z3946,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1514,Z2361,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 (R u96 Z3299 96) 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z3975,Z882,Z882⟩,(R Z1558 u32 32),Z2392⟩,⟨⟨(R u71 Z311 71),Z3479,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,(R Z4058 u53 53),Z1057,Z1057⟩,Z1724,(R Z2565 u58 58)⟩,⟨⟨Z521,Z3712,Z521,Z521⟩,(R u121 Z1257 121),(R u70 Z1951 70),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3885,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1418 96),(R (R (R u107 Z2221 107) u108 108) u123 123),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3322,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z3997,Z919,Z919⟩,Z1579,Z2422⟩,⟨⟨(R u1 Z377 1),Z3524,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4082,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u107 Z1783 107),(R Z2615 u59 59)⟩,⟨⟨Z574,Z3773,Z574,Z574⟩,Z1307,(R u71 Z1999 71),Z2788⟩,⟨⟨(R u71 Z730 71),Z3909,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1459,Z2304,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3372,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z949,Z4015,Z949,Z949⟩,(R u96 Z1629 96),(R Z2484 u108 108)⟩,⟨⟨Z433,Z3582,Z433,Z433⟩,⟨(R u71 Z1144 71),Z4133,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2651⟩,⟨⟨Z612,Z3820,Z612,Z612⟩,Z1351,(R u120 (R u100 Z2049 100) 120),(R u120 Z2835 120)⟩,⟨⟨Z792,Z3933,Z792,Z792⟩,Z1490,Z2339,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3415,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4037,Z1003,Z1003⟩,(R u1 Z1659 1),(R u121 Z2528 121)⟩,⟨⟨Z472,Z3635,Z472,Z472⟩,⟨(R u120 Z1202 120),Z4152,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1912 6),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z650 6),Z3863,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,(R u44 Z2128 44),(R u120 Z2887 120)⟩,⟨⟨Z845,Z3950,Z845,Z845⟩,(R u96 Z1519 96),Z2366,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3304 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z3979,Z892,Z892⟩,(R u96 Z1564 96),(R u107 Z2409 107)⟩,⟨⟨Z315,Z3500,Z315,Z315⟩,⟨(R u6 Z1069 6),Z4063,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1731 100),Z2573⟩,⟨⟨(R u44 Z534 44),Z3735,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1263,(R u7 Z1967 7),Z2770⟩,⟨⟨(R u7 Z701 7),Z3897,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1430,(R u44 Z2239 44),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3327,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z4001,Z926,Z926⟩,(R u96 Z1616 96),Z2432⟩,⟨⟨(R u1 Z386 1),Z3550,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z4087,Z1105,Z1105⟩,(R u100 Z1826 100),Z2623⟩,⟨⟨(R Z578 u108 108),Z3778,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1319 u122 122),(R u71 Z2004 71),(R u120 Z2793 120)⟩,⟨⟨Z743,Z3917,Z743,Z743⟩,Z1466,(R (R Z2323 u105 105) u125 125),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3378,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z973,Z4021,Z973,Z973⟩,(R u96 Z1635 96),Z2488⟩,⟨⟨Z443,Z3593,Z443,Z443⟩,⟨(R u71 Z1152 71),Z4138,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1881,Z2675⟩,⟨⟨Z619,Z3830,Z619,Z619⟩,(R Z1372 u123 123),(R u57 Z2072 57),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z808 1),Z3937,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1502 u32 32),Z2346,Z3204⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3427,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1031,Z4042,Z1031,Z1031⟩,(R u65 Z1679 65),Z2537⟩,⟨⟨(R Z496 u43 43),Z3645,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u57 Z1220 57),Z4157,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1923 6),(R u100 Z2693 100)⟩,⟨⟨(R u70 Z661 70),Z3873,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1402 96),(R Z2142 u58 58),(R u120 Z2892 120)⟩,⟨⟨Z856,Z3961,Z856,Z856⟩,Z1525,Z2371,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 (R u96 Z3308 96) 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z3983,Z897,Z897⟩,(R u96 Z1569 96),(R u107 Z2413 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3508,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z4070,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,(R Z2589 u122 122)⟩,⟨⟨(R u44 Z543 44),Z3756,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1277,(R u7 Z1976 7),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z714 71),Z3901,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1450,Z2276,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3335,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z933,(R Z4005 u53 53),Z933,Z933⟩,(R u96 Z1620 96),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z402 65),Z3568,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1120 7),Z4115,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1837 100),(R Z2641 u123 123)⟩,⟨⟨Z590,Z3784,Z590,Z590⟩,Z1333,(R (R Z2034 u36 36) u56 56),Z2804⟩,⟨⟨(R u96 Z768 96),Z3923,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1477 u125 125),(R (R Z2328 u105 105) u125 125),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3385,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z979,Z4026,Z979,Z979⟩,(R u96 Z1639 96),(R u57 Z2502 57)⟩,⟨⟨Z454,Z3608,Z454,Z454⟩,⟨Z1158,(R Z4142 u53 53),Z1158,Z1158⟩,Z1890,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R Z628 u69 69),Z3839,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1377,(R Z2086 u43 43),Z2844⟩,⟨⟨(R u65 Z824 65),Z3942,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1510 96),Z2357,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3445,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,Z4047,Z1037,Z1037⟩,Z1693,Z2548⟩,⟨⟨(R u107 Z504 107),Z3670,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u57 Z1229 57),Z4165,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1938 70),Z2733⟩,⟨⟨(R u70 Z670 70),Z3877,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1407 96),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u120 Z2897 120)⟩,⟨⟨Z866,Z3965,Z866,Z866⟩,Z1545,Z2377,(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3295 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z876,(R Z3970 u53 53),Z876,Z876⟩,Z1552,Z2382⟩,⟨⟨(R u71 Z308 71),Z3470,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z4055,Z1048,Z1048⟩,(R u100 Z1720 100),Z2560⟩,⟨⟨(R u107 Z513 107),Z3706,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1251 121),(R u70 Z1947 70),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3882,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1412 96),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u120 Z2903 120)⟩⟩,⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨Z907,Z3988,Z907,Z907⟩,Z1575,(R u107 Z2419 107)⟩,⟨⟨Z368,Z3519,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4076,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u107 (R u100 Z1777 100) 107),Z2595⟩,⟨⟨Z556,Z3762,Z556,Z556⟩,(R Z1294 u58 58),(R u71 Z1993 71),Z2785⟩,⟨⟨(R u71 Z726 71),Z3906,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1455,Z2300,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z4012,Z945,Z945⟩,(R u96 Z1626 96),Z2476⟩,⟨⟨Z421,Z3575,Z421,Z421⟩,⟨(R u7 Z1130 7),Z4121,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R u100 Z1849 100) u108 108),(R Z2646 u123 123)⟩,⟨⟨(R Z604 u5 5),Z3810,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1346 u59 59),(R u120 (R u100 Z2043 100) 120),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u96 Z781 96),Z3928,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1486,Z2333,Z3158⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3410,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4032,Z1000,Z1000⟩,(R u1 Z1653 1),(R u121 Z2522 121)⟩,⟨⟨Z466,Z3620,Z466,Z466⟩,⟨(R u120 Z1196 120),(R Z4148 u53 53),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1904 u69 69),(R u120 Z2684 120)⟩,⟨⟨(R u6 Z642 6),Z3860,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1385,Z2122,Z2850⟩,⟨⟨(R u65 Z835 65),Z3947,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1516,Z2362,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u96 Z3300 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z3976,Z884,Z884⟩,(R u96 Z1561 96),Z2396⟩,⟨⟨(R u71 Z312 71),Z3481,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4060,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,(R Z2566 u58 58)⟩,⟨⟨Z527,Z3713,Z527,Z527⟩,(R u121 Z1258 121),Z1952,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3886,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1419 96),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z3998,Z921,Z921⟩,Z1586,Z2424⟩,⟨⟨(R u1 Z379 1),Z3545,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4083,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,(R Z2616 u59 59)⟩,⟨⟨(R Z575 u108 108),Z3774,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1312,(R u71 Z2000 71),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z732 71),Z3910,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1460,Z2306,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨Z188,Z3373,Z188,Z188⟩,⟨Z950,Z4016,Z950,Z950⟩,(R u96 Z1630 96),Z2485⟩,⟨⟨Z437,Z3585,Z437,Z437⟩,⟨(R u71 Z1146 71),Z4134,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1875 u5 5) u53 53),Z2656⟩,⟨⟨Z613,Z3823,Z613,Z613⟩,Z1365,(R u120 Z2051 120),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z798 1),Z3934,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,Z2341,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3417,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4039,Z1004,Z1004⟩,(R u65 Z1670 65),(R u121 Z2529 121)⟩,⟨⟨Z474,Z3641,Z474,Z474⟩,⟨(R u120 (R u96 Z1204 96) 120),(R Z4153 u53 53),(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u6 Z1914 6),(R u100 Z2689 100)⟩,⟨⟨(R u6 Z651 6),Z3864,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,(R u44 Z2130 44),(R u120 Z2888 120)⟩,⟨⟨Z847,Z3951,Z847,Z847⟩,(R u96 Z1520 96),Z2367,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 (R u96 Z3305 96) 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z3980,Z894,Z894⟩,(R u96 Z1565 96),Z2410⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z4066,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1733 100),Z2583⟩,⟨⟨(R u44 Z536 44),Z3737,(R u44 Z536 44),(R u44 Z536 44)⟩,Z1269,(R u7 Z1968 7),Z2771⟩,⟨⟨(R u7 Z703 7),Z3898,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1431,(R u44 Z2242 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3328,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,Z4002,Z928,Z928⟩,(R u96 Z1617 96),Z2435⟩,⟨⟨Z391,Z3563,Z391,Z391⟩,⟨Z1110,Z4088,Z1110,Z1110⟩,(R u100 Z1828 100),Z2632⟩,⟨⟨(R Z579 u108 108),Z3780,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1320 u122 122),Z2005,(R u120 Z2794 120)⟩,⟨⟨Z746,Z3918,Z746,Z746⟩,Z1468,(R (R Z2325 u105 105) u125 125),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3380,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z975,Z4023,Z975,Z975⟩,(R u96 Z1636 96),(R u57 Z2490 57)⟩,⟨⟨Z448,Z3596,Z448,Z448⟩,⟨(R u71 Z1153 71),Z4139,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,(R u100 Z2676 100)⟩,⟨⟨Z622,Z3833,Z622,Z622⟩,(R Z1373 u123 123),(R u57 Z2074 57),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z811 1),Z3938,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1505 u32 32),Z2348,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3437,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1032,(R Z4043 u53 53),Z1032,Z1032⟩,(R u65 Z1682 65),Z2541⟩,⟨⟨(R Z500 u43 43),Z3651,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u57 Z1223 57),(R Z4159 u53 53),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),Z2729⟩,⟨⟨(R u70 Z664 70),Z3874,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1403,Z2161,(R u120 Z2893 120)⟩,⟨⟨Z858,Z3962,Z858,Z858⟩,Z1526,Z2372,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u96 Z3309 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3984,Z898,Z898⟩,(R u96 Z1570 96),(R u107 Z2414 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3509,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4071,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1758,(R Z2591 u122 122)⟩,⟨⟨(R u44 Z545 44),Z3757,(R u44 Z545 44),(R u44 Z545 44)⟩,Z1280,(R u7 Z1977 7),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z717 71),Z3902,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1451,Z2280,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3337,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,(R Z4006 u53 53),Z935,Z935⟩,(R u96 Z1621 96),Z2464⟩,⟨⟨(R u65 Z405 65),Z3569,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z4116,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1841 100),(R Z2642 u123 123)⟩,⟨⟨Z596,Z3786,Z596,Z596⟩,Z1334,(R u100 Z2038 100),Z2806⟩,⟨⟨(R u96 Z771 96),Z3924,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1478 u125 125),Z2329,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3386,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z980,(R Z4027 u53 53),Z980,Z980⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨Z457,Z3609,Z457,Z457⟩,⟨Z1163,Z4144,Z1163,Z1163⟩,Z1892,(R u120 Z2680 120)⟩,⟨⟨(R Z630 u69 69),Z3841,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1378,Z2117,Z2845⟩,⟨⟨(R u65 Z828 65),Z3943,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1511 96),Z2358,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z4048,Z1039,Z1039⟩,Z1699,Z2551⟩,⟨⟨Z506,Z3689,Z506,Z506⟩,⟨(R u57 Z1234 57),Z4166,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1940 70),Z2736⟩,⟨⟨(R u70 Z673 70),Z3878,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1408 96),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u120 Z2898 120)⟩,⟨⟨Z868,Z3966,Z868,Z868⟩,Z1546,Z2378,(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u96 Z3297 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z878,Z3973,Z878,Z878⟩,Z1553,Z2385⟩,⟨⟨(R u71 Z309 71),Z3472,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z4056,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1721 100),(R Z2562 u58 58)⟩,⟨⟨(R u107 Z516 107),Z3707,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u121 Z1252 121),(R u70 Z1949 70),(R Z2748 u125 125)⟩,⟨⟨Z682,Z3883,Z682,Z682⟩,(R u96 Z1413 96),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3320,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z3993,Z913,Z913⟩,Z1576,(R u107 Z2420 107)⟩,⟨⟨(R u1 Z370 1),Z3521,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4079,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1778 100),Z2601⟩,⟨⟨Z558,Z3763,Z558,Z558⟩,(R Z1295 u58 58),(R u71 Z1994 71),Z2786⟩,⟨⟨(R u71 Z727 71),Z3907,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,Z2301,Z3052⟩⟩,⟨⟨⟨Z141,Z3353,Z141,Z141⟩,⟨Z947,Z4013,Z947,Z947⟩,(R u96 Z1627 96),(R Z2482 u108 108)⟩,⟨⟨Z424,Z3577,Z424,Z424⟩,⟨(R u71 Z1139 71),Z4122,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R u100 Z1850 100) u108 108),Z2647⟩,⟨⟨Z609,Z3816,Z609,Z609⟩,(R Z1347 u59 59),(R u120 Z2045 120),(R u120 Z2833 120)⟩,⟨⟨(R u96 Z784 96),(R Z3929 u53 53),(R u96 Z784 96),(R u96 Z784 96)⟩,Z1487,Z2335,Z3178⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3412,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4033,Z1001,Z1001⟩,(R u1 Z1655 1),(R u121 Z2523 121)⟩,⟨⟨Z468,Z3632,Z468,Z468⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4150,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1905,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u6 Z644 6),Z3861,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,Z2124,Z2858⟩,⟨⟨(R u65 Z837 65),Z3948,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1517,Z2363,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z3301 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3977,Z886,Z886⟩,(R u96 Z1562 96),Z2398⟩,⟨⟨(R u71 Z313 71),Z3489,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4061,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1727,(R Z2567 u58 58)⟩,⟨⟨Z529,Z3725,Z529,Z529⟩,(R u121 Z1260 121),Z1958,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3895,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1420 96),(R u44 Z2235 44),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3324,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z924,Z3999,Z924,Z924⟩,(R u96 Z1614 96),(R u107 Z2425 107)⟩,⟨⟨(R u1 Z383 1),Z3546,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z4084,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u107 Z1786 107),(R Z2618 u59 59)⟩,⟨⟨(R Z576 u108 108),Z3775,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1317 u122 122),(R u71 Z2002 71),(R u120 Z2791 120)⟩,⟨⟨Z735,Z3911,Z735,Z735⟩,Z1462,Z2311,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z4017,Z951,Z951⟩,(R u96 Z1633 96),(R Z2486 u108 108)⟩,⟨⟨Z440,Z3589,Z440,Z440⟩,⟨(R u71 Z1148 71),(R Z4135 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,Z2662⟩,⟨⟨Z616,Z3824,Z616,Z616⟩,(R Z1370 u123 123),(R u120 (R u100 Z2054 100) 120),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z802 1),Z3935,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,Z2343,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3424,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4040,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1673 65),(R u121 Z2531 121)⟩,⟨⟨Z477,Z3642,Z477,Z477⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4155,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u6 Z1915 6),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u6 Z653 6),Z3866,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1400 u32 32),(R u44 Z2132 44),(R u120 Z2889 120)⟩,⟨⟨Z849,Z3957,Z849,Z849⟩,(R u96 Z1522 96),Z2368,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z3306 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z3981,Z895,Z895⟩,(R u96 Z1566 96),Z2411⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3505,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z4068,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1736,Z2586⟩,⟨⟨(R u44 Z537 44),Z3739,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1274,(R u7 Z1971 7),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u7 Z704 7),Z3899,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1434,(R u44 (R (R Z2247 u36 36) u43 43) 44),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3331,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z4003,Z929,Z929⟩,(R u96 Z1618 96),(R u44 Z2436 44)⟩,⟨⟨(R u65 Z396 65),Z3564,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z4089,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1832 100),Z2633⟩,⟨⟨Z580,Z3782,Z580,Z580⟩,(R Z1321 u122 122),Z2011,Z2796⟩,⟨⟨Z752,Z3921,Z752,Z752⟩,Z1471,(R Z2326 u125 125),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3382,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z976,Z4024,Z976,Z976⟩,(R u96 Z1637 96),(R u57 Z2496 57)⟩,⟨⟨Z450,Z3598,Z450,Z450⟩,⟨(R u71 Z1155 71),Z4140,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,Z2677⟩,⟨⟨Z625,Z3835,Z625,Z625⟩,(R Z1374 u123 123),(R u57 Z2081 57),(R u120 Z2841 120)⟩,⟨⟨Z814,Z3939,Z814,Z814⟩,(R u96 Z1508 96),Z2351,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3441,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,Z4045,Z1034,Z1034⟩,(R u65 Z1685 65),Z2542⟩,⟨⟨Z501,Z3661,Z501,Z501⟩,⟨(R u57 Z1225 57),(R Z4160 u53 53),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1925 6),Z2730⟩,⟨⟨(R u70 Z667 70),Z3875,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u120 Z2895 120)⟩,⟨⟨Z860,Z3963,Z860,Z860⟩,Z1532,Z2374,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 (R u96 Z3310 96) 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,Z3985,Z900,Z900⟩,Z1571,(R u107 Z2415 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3512,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4072 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1768 u36 36) u43 43),(R Z2592 u122 122)⟩,⟨⟨Z548,Z3758,Z548,Z548⟩,(R Z1291 u58 58),(R u7 Z1978 7),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z720 71),Z3903,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1452,Z2283,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3339,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4009,Z937,Z937⟩,(R u96 Z1622 96),Z2469⟩,⟨⟨(R u65 Z408 65),Z3570,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1126 7),Z4117,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R u100 Z1846 100) u108 108),Z2643⟩,⟨⟨Z599,Z3787,Z599,Z599⟩,Z1339,Z2039,Z2823⟩,⟨⟨Z772,Z3925,Z772,Z772⟩,(R Z1479 u125 125),Z2330,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3388,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z985,Z4029,Z985,Z985⟩,(R u1 Z1644 1),(R Z2511 u53 53)⟩,⟨⟨Z459,Z3610,Z459,Z459⟩,⟨(R (R Z1187 u32 32) u56 56),Z4145,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1895,(R u100 Z2681 100)⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,Z1379,(R u44 Z2118 44),Z2846⟩,⟨⟨(R u65 Z830 65),Z3944,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,Z2359,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3454,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z4049,Z1041,Z1041⟩,Z1701,Z2553⟩,⟨⟨(R u107 Z507 107),Z3690,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u57 Z1235 57),Z4167,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1941 70),Z2738⟩,⟨⟨(R u70 Z674 70),Z3879,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1409,(R (R Z2168 u105 105) u122 122),(R u120 Z2899 120)⟩,⟨⟨Z872,Z3967,Z872,Z872⟩,Z1547,Z2379,Z3291⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453779 ok2453779)
