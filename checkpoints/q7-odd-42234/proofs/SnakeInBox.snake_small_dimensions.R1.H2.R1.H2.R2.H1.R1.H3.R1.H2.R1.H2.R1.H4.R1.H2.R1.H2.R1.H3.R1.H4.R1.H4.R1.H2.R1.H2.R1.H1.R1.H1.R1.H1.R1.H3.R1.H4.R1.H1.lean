import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2466075 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (lf 837765199746654370) (lf 5436416071) (lf 15973843114)) (node (lf 954848893111279762) (lf 1080961229026328744) (lf 1712209) (lf 9445818464107209818288)) (node (lf 14832345243) (lf 104466222637210) (lf 122610379350219) (lf 3195149)) (node (lf 11476983971) (lf 11806208975238779568160) (lf 6510338081) (lf 3350935))) (node (node (node (lf 368669) (lf 3506559) (lf 368669) (lf 368669)) (lf 11879686309) (lf 13893214411) (lf 16175177901)) (node (lf 2214797333) (lf 11363464596172608782372) (lf 132506252353741) (lf 2072701)) (node (lf 4228112407) (lf 68723839311917) (lf 51133398294557) (lf 3211543)) (node (lf 125906229436579) (lf 9445602264933595480224) (lf 811043) (lf 3244363))) (node (node (node (lf 1812111379) (lf 1966192) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 14027432139) (lf 7584210991)) (node (lf 50031738740763) (lf 1396149973103722518) (lf 46734814781461) (lf 7449862207)) (node (lf 53328528793625) (lf 106115557138589) (lf 139103053766861) (lf 3375401)) (node (lf 385063) (lf 55530505150531) (lf 127558718357668) (lf 3277149))) (node (node (lf 46731190542357) (lf 62125695672361) (lf 6375989323) (lf 141303419363565)) (node (lf 981886983818403986) (lf 101716973658265) (lf 6510256201) (lf 3195139)) (node (lf 123708011454617) (lf 4362592303) (lf 6510338079) (lf 3424565)) (node (lf 8560081976655523119240) (lf 125908377247941) (lf 7584161865) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 128107132035269) (lf 1941613)) (node (lf 2080579607) (lf 3557187603) (lf 62128917192781) (lf 1007699)) (node (lf 12684861589) (lf 1548349) (lf 122060556427466) (lf 3326221)) (node (lf 55528894275619) (lf 106115691389105) (lf 141302345490593) (lf 3522881))) (node (node (node (lf 1679517) (lf 102266661453876) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 14698537163) (lf 16980484301)) (node (lf 84122774184073) (lf 11363464596172608667668) (lf 1080987069898670284) (lf 1711436586065559612)) (node (lf 10805829783) (lf 95507501207548606221221916) (lf 68725987057741) (lf 3162395)) (node (lf 125906229502117) (lf 4765294659) (lf 59930430971941) (lf 3211601))) (node (node (lf 3422773267) (lf 12819243183) (lf 14027432133) (lf 909359)) (node (lf 102815008792731) (lf 3825639465) (lf 12544200348022960848916) (lf 210014103650366)) (node (lf 53330676293661) (lf 139100905971885) (lf 123709890928797) (lf 3522857)) (node (lf 11678318759) (lf 55531042086981) (lf 7449944103) (lf 3375457))) (node (node (lf 10182981046451145187346) (lf 11216124826914795126824) (lf 100949364644900102929465414) (lf 132507192074417)) (node (lf 4093878299) (lf 101716906541208) (lf 189121637711896) (lf 3285391)) (node (lf 1335331) (lf 516155) (lf 15101321435) (lf 3408183)) (node (lf 1400875) (lf 1026937276964839618) (lf 62129454227497) (lf 3285391)))) (node (node (node (node (lf 40134926082057) (lf 3473789) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 8560226109437932765320) (lf 68727060930637)) (node (lf 10671562903) (lf 3959840803) (lf 12396716473473078771788) (lf 679987)) (node (lf 1302559) (lf 33539064504365) (lf 122060489179290) (lf 3260687)) (node (lf 55528894341157) (lf 141300197744801) (lf 1153045214564941984) (lf 3227973))) (node (node (node (lf 647199) (lf 138550948364346) (lf 647199) (lf 647199)) (lf 3288719403) (lf 5436448843) (lf 132507057823917)) (node (lf 828750302635278484) (lf 101167217803412) (lf 6107586627) (lf 141304224653501)) (node (lf 12819095707) (lf 106115557187741) (lf 105180088500219139439820828) (lf 3522845)) (node (lf 1026919682631049378) (lf 6644392003) (lf 13134550210374361710628) (lf 3424597))) (node (node (lf 10403094675) (lf 16040452267) (lf 15906480325) (lf 1974385)) (node (lf 120409073885339) (lf 3825541145) (lf 14765695124) (lf 141304224555201)) (node (lf 10625756967207516225564) (lf 9298023808194401697948) (lf 139103053717661) (lf 3260715)) (node (lf 89464347826477860678582308) (lf 117111478853827) (lf 1612349146718289958) (lf 3514795))) (node (node (lf 99516339626131) (lf 106114751783081) (lf 16040730831) (lf 132507057856721)) (node (lf 6241394717) (lf 33539064487963) (lf 52233044189211) (lf 3449251)) (node (lf 2886000675) (lf 516127) (lf 15101321375) (lf 3211577)) (node (lf 11745468587) (lf 1468216364308684866) (lf 132506789159081) (lf 3457393)))) (node (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 1663051) (lf 13429734148748914294828)) (node (lf 18143619768341) (lf 33538661834773) (lf 132505178595529) (lf 8389615675)) (node (lf 6375612447) (lf 68723570860061) (lf 68725987057755) (lf 3178773)) (node (lf 99517145063587) (lf 141300197728417) (lf 827491) (lf 3342663))) (node (node (node (lf 1695903) (lf 1736788) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 7315529805) (lf 139104127590573)) (node (lf 1269787) (lf 4228325399) (lf 6241820755) (lf 140754468700348)) (node (lf 14966841503) (lf 139100906021045) (lf 123709890977949) (lf 3424547)) (node (lf 3154452519) (lf 13624729795) (lf 130307766132901) (lf 3359067))) (node (node (lf 29138736029715) (lf 8781505959783715651750) (lf 5436465227) (lf 13577312605488510795824)) (node (lf 120409073868947) (lf 35737953443865) (lf 14966907031) (lf 141304157438144)) (node (lf 123708011454623) (lf 1564735) (lf 9298167940976408625308) (lf 3244337)) (node (lf 128104984289445) (lf 125908377182403) (lf 1908841) (lf 3457381))) (node (node (lf 117108525703317) (lf 132503030833321) (lf 14966972615) (lf 141303419314353)) (node (lf 85837127663781805736280084) (lf 94905178115550791936065562) (lf 104576584825608357357961242) (lf 3178761)) (node (lf 6644129827) (lf 105015844126878) (lf 1843297) (lf 3506491)) (node (lf 102816082649251) (lf 113263121064130) (lf 131957033337000) (lf 3391859))))) (node (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (lf 1417261) (lf 5436416069) (lf 130857723052202)) (node (lf 954862087519248530) (lf 434227) (lf 62127843434569) (lf 9445818464106941382832)) (node (lf 10805813397) (lf 855787295844155546) (lf 122610379350171) (lf 3244301)) (node (lf 93469629776035) (lf 11806208975238779502624) (lf 6510321697) (lf 3375425))) (node (node (node (lf 630829) (lf 3539327) (lf 630829) (lf 630829)) (lf 12685025453) (lf 13758980291) (lf 16980484325)) (node (lf 3825410069) (lf 11363464596172608782356) (lf 132506252353737) (lf 68726792364093)) (node (lf 6375596055) (lf 68723839311901) (lf 68725718605901) (lf 3227927)) (node (lf 99517413531813) (lf 9445602264933327044768) (lf 1876069) (lf 3342667))) (node (node (node (lf 3422724115) (lf 2064508) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 13758980293) (lf 7584211023)) (node (lf 50031738707987) (lf 1396149972701069334) (lf 6241820741) (lf 210014909087838)) (node (lf 53330676293663) (lf 139101174472885) (lf 139103053766813) (lf 3408169)) (node (lf 96218610196643) (lf 55531042021443) (lf 129757741613220) (lf 3211615))) (node (node (lf 46732801155093) (lf 62126769446957) (lf 6375989319) (lf 132507192107217)) (node (lf 1286173) (lf 106115288604825) (lf 6510256153) (lf 3219847)) (node (lf 864779649745649816) (lf 532543) (lf 6376087631) (lf 3473717)) (node (lf 8560118005452542083208) (lf 954875284611965122) (lf 7584161833) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 128106595131529) (lf 68727060930661)) (node (lf 1252017190694215698) (lf 483379) (lf 62128917192777) (lf 1007667)) (node (lf 14832345237) (lf 35738222026805) (lf 122060556427418) (lf 3162383)) (node (lf 29140078370853) (lf 106115691389089) (lf 123709890896033) (lf 3547567))) (node (node (node (lf 1679533) (lf 1474612) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 14698504387) (lf 16980484269)) (node (lf 101715631349909) (lf 103915996881045) (lf 6107603027) (lf 14020088513050138345532)) (node (lf 12819112095) (lf 95509714830349899919622172) (lf 68725987057693) (lf 3195163)) (node (lf 810742502202319010) (lf 5033730115) (lf 57731139018789) (lf 3342673))) (node (node (lf 5570256915) (lf 16040468655) (lf 14832771277) (lf 16175194319)) (node (lf 120407194837147) (lf 3825639449) (lf 121510330671253) (lf 1720442135247568958)) (node (lf 53330676293657) (lf 139100905971869) (lf 139103322218701) (lf 3162411)) (node (lf 11678310562) (lf 11953868503918762827842) (lf 7449894951) (lf 3408225))) (node (node (lf 86321931657363) (lf 11216124835161333678124) (lf 14027448523) (lf 141303419363537)) (node (lf 6241361947) (lf 105565532782744) (lf 189122443018264) (lf 3293443)) (node (lf 2617548835) (lf 4228341807) (lf 123710025195727) (lf 3424567)) (node (lf 1342097980676988962) (lf 1630279) (lf 132506789388489) (lf 3375473)))) (node (node (node (node (lf 145138219417609) (lf 3506557) (lf 145138219417609) (lf 145138219417609)) (lf 4094009381) (lf 1044945627757707400) (lf 68727060930605)) (node (lf 10671546515) (lf 3959840787) (lf 114912858317001) (lf 1666398938913718322)) (node (lf 2214846491) (lf 33539064504349) (lf 1810525) (lf 3293455)) (node (lf 10773132750418941878306) (lf 106115557171377) (lf 9445746397716005126304) (lf 3162439))) (node (node (node (lf 647215) (lf 1572928) (lf 647215) (lf 647215)) (lf 3288719399) (lf 5167996997) (lf 139104396091597)) (node (lf 828746454143238280) (lf 103366241058964) (lf 6107586579) (lf 141304224522429)) (node (lf 14966579355) (lf 139101174472891) (lf 123709890978005) (lf 3277089)) (node (lf 1368103) (lf 97322144410151951708749891) (lf 13134568224772871192612) (lf 3178841))) (node (node (lf 10403111059) (lf 12819226791) (lf 15906611405) (lf 62129722695761)) (node (lf 102815008776339) (lf 35737953542185) (lf 14295793812) (lf 141303419248833)) (node (lf 123705863954589) (lf 9298023808194401632412) (lf 8265136760400524181660) (lf 3309867)) (node (lf 89464347826474012186542088) (lf 125907571876035) (lf 1612345847780524070) (lf 3375461))) (node (node (lf 117108525670547) (lf 132503030849705) (lf 13893198023) (lf 132507057856689)) (node (lf 4093878293) (lf 94905178124558541550665770) (lf 51133398278171) (lf 3482023)) (node (lf 3422871587) (lf 106115691405487) (lf 14967070927) (lf 3359035)) (node (lf 102815948431523) (lf 13490512067) (lf 131957033566408) (lf 3482023)))) (node (node (node (node (lf 11275534473) (lf 3408255) (lf 11275534473) (lf 11275534473)) (lf 11611234469) (lf 1486230763086635074) (lf 16175177957)) (node (lf 1677910037) (lf 29140480991253) (lf 132506252353743) (lf 1007707)) (node (lf 2080595991) (lf 35738221977645) (lf 53332555816989) (lf 3195157)) (node (lf 125905424130211) (lf 7121298999747529801888) (lf 6778806339) (lf 3375433))) (node (node (node (lf 1695919) (lf 1785946) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 6241755205) (lf 1957999)) (node (lf 32437673631771) (lf 1396149973103820838) (lf 5704933445) (lf 139104060407996)) (node (lf 8191210140627843104918) (lf 139100906021037) (lf 121510733455565) (lf 3178789)) (node (lf 335911) (lf 111063963566275) (lf 128108474179749) (lf 3391835))) (node (node (lf 29139004465171) (lf 1450033) (lf 6376005711) (lf 13577312605488242360368)) (node (lf 837756402579759250) (lf 11511056563710483300376) (lf 1826967) (lf 141303352131776)) (node (lf 106113677893785) (lf 4362592315) (lf 1826911) (lf 3309873)) (node (lf 128105521225897) (lf 117111747322053) (lf 7584161893) (lf 3539301))) (node (node (lf 117110136316053) (lf 132504104607917) (lf 16040714439) (lf 9445818464107210014928)) (node (lf 10805813403) (lf 103916399583387) (lf 104576584825608357357895706) (lf 3211529)) (node (lf 87650737709102135901454371) (lf 1581121) (lf 6510338141) (lf 3522875)) (node (lf 11745452195) (lf 1646665) (lf 15906463915) (lf 3424627))))) (node (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (lf 3288703019) (lf 99135754491495030974873608) (lf 15839346858)) (node (lf 1237015) (lf 3959857203) (lf 62128917192783) (lf 9445818463007429755056)) (node (lf 12684894365) (lf 103366643761306) (lf 121510733373595) (lf 3260685)) (node (lf 1351717) (lf 11806208975238511067168) (lf 12986944728738600452128) (lf 3408193))) (node (node (node (lf 147339658756124) (lf 1245208) (lf 147339658756124) (lf 147339658756124)) (lf 15906250925) (lf 14698520779) (lf 15906676941)) (node (lf 84626873552489231146975240) (lf 11363446580124630417428) (lf 1008921229322191048) (lf 1711436586065690716)) (node (lf 6375858207) (lf 68723570810925) (lf 68725718605853) (lf 3277079)) (node (lf 125905692598437) (lf 9445602263833815416992) (lf 59930162520101) (lf 3359055))) (node (node (lf 5570207763) (lf 11879702699) (lf 14832738507) (lf 7584210991)) (node (lf 10404224882845128286226) (lf 1515577) (lf 6241820693) (lf 210014909087806)) (node (lf 35736342732825) (lf 139101174472877) (lf 123709890928845) (lf 3424553)) (node (lf 95668787273890) (lf 55530505183301) (lf 1062977070777794724) (lf 3318163))) (node (node (lf 46732801187861) (lf 62126769446953) (lf 7449731143) (lf 141303419363561)) (node (lf 2214830107) (lf 105565532881064) (lf 5704851481) (lf 3227907)) (node (lf 1008894837821505688) (lf 4362592303) (lf 6376087583) (lf 3522869)) (node (lf 8560118009301034123400) (lf 1026932878649893058) (lf 7047028777) (lf 3539303)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 1044949476249747652) (lf 62129722662989)) (node (lf 87421443301523) (lf 417827) (lf 12396644407632502292552) (lf 811091)) (node (lf 14832607389) (lf 35738222026781) (lf 999920078253801626) (lf 3211535)) (node (lf 55528357437477) (lf 141300197744825) (lf 1153045214564942032) (lf 3391811))) (node (node (node (lf 13691617436) (lf 105565599039546) (lf 13691617436) (lf 13691617436)) (lf 8707709976289488486564) (lf 981897982156300482) (lf 139104396091621)) (node (lf 6789122479188201341064) (lf 103366442524836) (lf 5704933443) (lf 14020088513050138345532)) (node (lf 14966595743) (lf 106115557187765) (lf 68725718556749) (lf 3244315)) (node (lf 1026915284316102818) (lf 5033746499) (lf 13134568226422340206660) (lf 3277139))) (node (node (lf 82814444134824463330082835) (lf 11745452199) (lf 15906513101) (lf 16175194287)) (node (lf 102814874558611) (lf 4362543145) (lf 14765695172) (lf 141304224686305)) (node (lf 10625612834976808796184) (lf 7084401006900703232156) (lf 139103322218653) (lf 3195179)) (node (lf 1384489) (lf 11953940561512800755778) (lf 6644359207) (lf 3440993))) (node (node (lf 99516071190675) (lf 11216124835161333661736) (lf 14027448519) (lf 132507191877809)) (node (lf 2214830101) (lf 1531963) (lf 1794139) (lf 3350935)) (node (lf 2885984291) (lf 4228341791) (lf 123710025195679) (lf 3473719)) (node (lf 1342104577880981547) (lf 4899528771) (lf 132506789388457) (lf 3408241)))) (node (node (node (node (lf 145140366901257) (lf 3539325) (lf 145140366901257) (lf 145140366901257)) (lf 7315234853) (lf 1044949476249747592) (lf 68726792429645)) (node (lf 86871620378770) (lf 1482805) (lf 132505178595533) (lf 1024123)) (node (lf 2214846487) (lf 68723570860085) (lf 53332555817045) (lf 3326223)) (node (lf 10773348923201055662114) (lf 106115557105825) (lf 1153045214564843680) (lf 3211591))) (node (node (node (lf 148439304618014) (lf 131954818023496) (lf 148439304618014) (lf 148439304618014)) (lf 4228259887) (lf 7315497035) (lf 139104396091565)) (node (lf 828750302635278472) (lf 846777897163456660) (lf 12470404363979179180050) (lf 140754468831452)) (node (lf 12819095703) (lf 103916399665325) (lf 123709890977997) (lf 3359011)) (node (lf 2751782947) (lf 13356277955) (lf 13134568226422339960868) (lf 3227993))) (node (node (lf 84672462880915) (lf 16040452263) (lf 8707854109071898132676) (lf 13577312605488510992464)) (node (lf 120407194820755) (lf 35737953542169) (lf 120960574849172) (lf 141304157569248)) (node (lf 106113677910169) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 3178801)) (node (lf 89464347826477860678582280) (lf 117111747289283) (lf 1612349146718060582) (lf 3391845))) (node (node (lf 117110136283283) (lf 132504104607919) (lf 14966972619) (lf 141303419347153)) (node (lf 6241361941) (lf 94905178124558541550665754) (lf 52232909905947) (lf 3547567)) (node (lf 6644097059) (lf 106115691405471) (lf 14967070879) (lf 3391803)) (node (lf 11611234467) (lf 13893181639) (lf 131957033566376) (lf 3539313)))) (node (node (node (node (lf 13423018121) (lf 3441023) (lf 13423018121) (lf 13423018121)) (lf 12684992683) (lf 1486237360290627659) (lf 16980517101)) (node (lf 2214797335) (lf 33538930286629) (lf 123709085556937) (lf 1007675)) (node (lf 4228112411) (lf 35738221977629) (lf 51133398294605) (lf 3227925)) (node (lf 99517413499043) (lf 9445602264933595545776) (lf 6778806307) (lf 3424585))) (node (node (node (lf 13825851550) (lf 1835104) (lf 13825851550) (lf 13825851550)) (lf 7449468971) (lf 7315497029) (lf 925807)) (node (lf 50029859676187) (lf 1396149973103820822) (lf 5704933397) (lf 1153060608667254972)) (node (lf 1318945) (lf 139100906021021) (lf 139103053766869) (lf 3227941)) (node (lf 3154436131) (lf 1613893) (lf 129757943210180) (lf 3440987))) (node (node (lf 46732801122323) (lf 62125695688745) (lf 7449747535) (lf 13577312604388730732592)) (node (lf 981871590655615122) (lf 106115288703145) (lf 1630359) (lf 3162371)) (node (lf 123705863938201) (lf 35738356244511) (lf 6510338139) (lf 3375413)) (node (lf 6789194545579406164104) (lf 125907840344261) (lf 7047258185) (lf 3359079))) (node (node (lf 117110136348821) (lf 132504104607913) (lf 16040845519) (lf 9445818464107210014896)) (node (lf 10537361557) (lf 105015911211163) (lf 104576584816600607743361050) (lf 3227913)) (node (lf 11208532131) (lf 35738356260913) (lf 53332690051153) (lf 3178813)) (node (lf 12550791339) (lf 44535120453701) (lf 16040681643) (lf 3473779))))) (node (node (node (node (node (lf 141841429446674) (lf 3219847) (lf 141841429446674) (lf 141841429446674)) (lf 3020251173) (lf 128106595147973) (lf 15973564586)) (node (lf 1677910035) (lf 3557187619) (lf 62127843418185) (lf 1007715)) (node (lf 14832378013) (lf 104466155389082) (lf 122610245001371) (lf 3293453)) (node (lf 29139809902627) (lf 11806208974138999439392) (lf 123710025113761) (lf 3440961))) (node (node (node (lf 1417373) (lf 1376296) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 13893198019) (lf 15906676909)) (node (lf 88520954929301) (lf 11363464594523139899412) (lf 1080978823360118984) (lf 1711436586065690684)) (node (lf 10805829787) (lf 68723570810909) (lf 68725987057749) (lf 3424537)) (node (lf 125906229469349) (lf 1597507) (lf 59930430971973) (lf 3178833))) (node (node (lf 1812127763) (lf 11879702695) (lf 15906480331) (lf 909391)) (node (lf 10404368998033204142098) (lf 4362543157) (lf 5704818709) (lf 210014908956734)) (node (lf 53328528777241) (lf 139101174472861) (lf 139103322218709) (lf 3457321)) (node (lf 11275657378) (lf 55531042054213) (lf 7449944163) (lf 3342687))) (node (node (lf 10182836931263069331474) (lf 11215908654132681343016) (lf 7449862223) (lf 132507192074449)) (node (lf 1946378261) (lf 105565532881048) (lf 6510157849) (lf 3260675)) (node (lf 1008911880453079196) (lf 4362592287) (lf 12913153249393756454942) (lf 3359031)) (node (lf 8560118009301034107016) (lf 1026937276696404162) (lf 62129454227529) (lf 3309933)))) (node (node (node (node (lf 13020446866) (lf 3441021) (lf 13020446866) (lf 13020446866)) (lf 4094042157) (lf 936859236700815496) (lf 62129722662957)) (node (lf 10268893331) (lf 417811) (lf 12396716465226540220488) (lf 811059)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 120960977551514) (lf 3244303)) (node (lf 55528894308389) (lf 106115691323553) (lf 1013431976714698912) (lf 3195205))) (node (node (node (lf 385055) (lf 1523770) (lf 385055) (lf 385055)) (lf 1433647) (lf 1679437) (lf 132507057823949)) (node (lf 720660063086346376) (lf 103366442524820) (lf 5704933395) (lf 141304224653533)) (node (lf 10671579287) (lf 106115557187757) (lf 68725718556701) (lf 3277083)) (node (lf 1026919682362613922) (lf 5570617411) (lf 13134568226422340206628) (lf 3375445))) (node (node (lf 10134659219) (lf 12819226795) (lf 14832738501) (lf 131957436039342)) (node (lf 120407060603027) (lf 4362543129) (lf 120960574849172) (lf 141304224686273)) (node (lf 10625756950164884652056) (lf 9298023808194401697964) (lf 139103053717709) (lf 3244331)) (node (lf 26940786663461) (lf 112713432342723) (lf 1612349146718289990) (lf 3490145))) (node (node (lf 117108257235091) (lf 106114751783085) (lf 14966989007) (lf 141303419347177)) (node (lf 4093911069) (lf 34638710399003) (lf 52233044189267) (lf 3416479)) (node (lf 6644080675) (lf 516143) (lf 15101321423) (lf 3522871)) (node (lf 96218878664867) (lf 5302198343) (lf 128108474212521) (lf 3441009)))) (node (node (node (node (lf 145140367032329) (lf 3359103) (lf 145140367032329) (lf 145140367032329)) (lf 7315365933) (lf 1044949476249731208) (lf 68726792429613)) (node (lf 1253401) (lf 33538661834789) (lf 123709085573321) (lf 8389615707)) (node (lf 4228128799) (lf 68723570860077) (lf 53332555817037) (lf 3473683)) (node (lf 95119098552483) (lf 141300197728433) (lf 1153045214430625952) (lf 3227975))) (node (node (node (lf 1433759) (lf 1638472) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 6241787981) (lf 139104127590605)) (node (lf 828750302635262088) (lf 4228325415) (lf 1744981) (lf 140754468831420)) (node (lf 14966579351) (lf 103916399665309) (lf 139103322218715) (lf 3391779)) (node (lf 3154452519) (lf 13624713411) (lf 130307766132933) (lf 3277145))) (node (node (lf 1220629) (lf 16040583343) (lf 1695823) (lf 13577312605488510992432)) (node (lf 120409073901723) (lf 31339638497305) (lf 120960574849172) (lf 141304157569216)) (node (lf 123705863954585) (lf 9298023808193998979228) (lf 9298154428528259072156) (lf 3211569)) (node (lf 97318121824421) (lf 125907840311491) (lf 1612349146315407398) (lf 3424613))) (node (node (lf 99516339658901) (lf 106114751766697) (lf 16040714443) (lf 141303419314385)) (node (lf 6241624093) (lf 94905178124558541550600218) (lf 104576584825608357357961290) (lf 3383707)) (node (lf 3422904355) (lf 105565935485086) (lf 1008928926708908190) (lf 3440955)) (node (lf 12550774955) (lf 13893165251) (lf 128108407095464) (lf 3359091)))) (node (node (node (node (lf 13423149193) (lf 3473791) (lf 13423149193) (lf 13423149193)) (lf 15906218155) (lf 113813212455107) (lf 16175177933)) (node (lf 3825410071) (lf 33538930286613) (lf 132505178579145) (lf 8255135803)) (node (lf 6375596059) (lf 68723839311925) (lf 68725718605909) (lf 3277077)) (node (lf 125905692565667) (lf 9445602264933595545760) (lf 811075) (lf 3162443))) (node (node (node (lf 1543675923) (lf 1867876) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 7315628109) (lf 7584211023)) (node (lf 50031738724379) (lf 1396146674166186006) (lf 51132995624981) (lf 8255168575)) (node (lf 35736342749209) (lf 106115557138605) (lf 121510733455517) (lf 3309861)) (node (lf 319523) (lf 55530236715075) (lf 129757943210148) (lf 3490139))) (node (node (lf 29139004497941) (lf 62126769446959) (lf 5302214727) (lf 132507192107241)) (node (lf 981886983952629915) (lf 106115288703129) (lf 14899789974) (lf 3187075)) (node (lf 123708011454621) (lf 4362592315) (lf 6510338127) (lf 3391797)) (node (lf 8560118009301034123428) (lf 125908377215173) (lf 7047258153) (lf 3408231))) (node (node (lf 810733705035423890) (lf 864788446912544936) (lf 8781650092566125297862) (lf 8892402629997261095088)) (node (lf 12684861595) (lf 104466222637226) (lf 104576584825607806998102042) (lf 3178765)) (node (lf 11476967587) (lf 11806208975238779568176) (lf 53332690051105) (lf 3277117)) (node (lf 12550758563) (lf 4899528773) (lf 15973843146) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p2466075 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13201ac71300691c163888034804b1c2401247038e060092375c7050049001e37580068dcf1b9c00346e58dca001a4a1c5db12850266165809891cf166447349018d9e2402498c5df12612426368890890ab1a7442a49cb8d2a214a4c5c21b131527260a582d50701271e2148508938b10a430249c38926103a4e0c1610b2d26fe0ad83a4937b11f42378682937719f4238868487fb0ff432a447f885211fa4dcc019016d26de31285c4936b17ec28749b385421d864018760936303ec1cf49af87a60eea4d6c133060126ae30f8621005926a642c86b6934f07dc17f470b8e1600d24d2c4210bfd268e29589a1864e1aa24cfc24304820aea4cec37113371584363499980be0c9c151499781ea0a8a383c0250f8a1c1a4cac10b0b1d264e33e844d0d0525c64b8865493231a5435346e18dc2001a380c267004a1c043ab479190021e424c7c23504660aea3c7c8070f1d263602880fd0105262e0bf81b09313006405a49878d2e1464352498584360bfa4c1c1bf0b4217424c0c1ff05fd25fe1e985bc92fb056c05b497b824e03ec0b2493f803223ea3eec93f0fb925e621383ba92ef17bc2de49758da6128c34149738cae25c6353896f90161fb24b6c3dd0b7925ae18382ff01fe219a46cc63111b11e4e40287928fc3200c3f085d092d30a2c1b482f49283250442a49678aa2153c016454b8a9615340164965805200ac1a64963859a0a2c1ad82ba8ff31fe43494961833616fa4afc18f12be24c2385c8050e15257e3b182a091cf173c47385ac92bb0a14150495b8d2a1a924acc5db0b591ec640187b092af212c2d747d790061f5a393c8030e4d25564aa881e925f16642ef892e92871a5430588cb12861a923cec8030f391dbe3c5876e92ab1f8c2e749538c7618024a8c2e30735253e34586c48fe7207c32d87f18fe61fc24a6c5eb11a1252e1af86c4929317ac342470f8e1e00d23e7c7d10f9d251e30485be928b1a6418a86a88e8f1a643a3494390fe20224a0c655102f205c49fc8190fd524f647586a892771a9447586c29273202c3e549378996103a49ac28305411e261f5878890cb015c432493380ea0aca172c2e500f60baa498c18f10f124be0c785b0925b073c32b492b8c1216b2494c1bb0ba11bbe0dd86930ba21bbc3fc492786c623a4492c2bb124720743b5c8030ed5248640e891f90061f8248ec3090d51246e31d867e8f1318ec2e746f58dea1e2248cc28b0579212e42587d6922f122c32a491589161972489c3c50b591b8640386e090c7218c01a46ff85060af236fc6ff00491b7636f86dc92230c241d0490f863e1aa2486c06305451e7e402879e86a30edc22183e8869f0d44013834e913b1b3c486888f0c662272486c6b90d6e242e2a888be8def1a5435488090dee205c42a48cf8942233a447c347111d241e483854b0c6e1ad2483c8a1120d24260af854d0b21241e35a86b70a9a223a223c4470859241622783e29207113c1f44901920218d4319886b005a0d1c35c49018d6a1adc1a2886a91ff157441d48fd825204d41d0486b8a8621aa47dc2e302c202d247cc343055d23de2b7858c91eb1a6c47448f38386078a478c3df09ad23be113802c91db1a94475c88d101123a61b186c691cf21fc3e948e5834e17b42df48e3834e17b430d85be88bb116c22e48e185ba22ca44bc2dd112d237e19682ac8e2b0b7413e839a8ddb00d4376871491bb0c5417a48db86721aea46cc62f00591d2637a874891af191c361474590061d1246ac8cd0d51234e40b86f70fa616c2468c3df0b79233e3178684917f18cc45f48cd90961d82465c63d119316642e748c78b32174a462c5990c7a176c2e848c38d8622343e448c184a600f23bec3eb0b9d117622e86c286571df4195475f901a1d7a3eac80d0fa922fe31a802c917b216c3a048bb87b613323b3c76710321e0a394c8050e5122e609c8376916f1b1c23386c48e1b00d4063870d0e57201c39548b58eba1bdc40b86c6916709f41d148b186720c02457c1a70bde16fa456c7e30ba122ae1f0802c8e8f0c3c35446f38de61d1a454c6930eba20643fb48a78ae610a428848a58ad2142a451c3d50999228631c802c913f156c361489d8a9e1ad2405c80d1015226e42d875c8ddf1bbc3ef48998946165244bc27d074922562158510912714cc28547658dea1d92448c6f7102e1b12447c34500591d8e3ec8762911b206440b46e98dd2031a445c3ef0b9d222617987738dee1dca443c6230d6d1e5e2b885948ea320043cb46e3806a1c34371874d03d51ba639786e90ea207aa442c3430d6d220e3f4875091030a1418a82a090ff20643ee487d889e00b243dc3c70b6121e62cc85ae8de301d42684447888a111a04cc283102e207437b86f10eba1e0c3b582a30702026415e48778b8216fc2288631005921d60ff8606888f111c35a47e38fe61f8a439c3010272142a438c0d90a151f6637987d890df06ec15d486d88a617fa435c541005921a619e885890cf1804303822b088e00b2432c3bd09a5218e3868861804a1c0637187008dbb1b74003485f8856181242ec007004a1b7440286fe90b720643b348598c5618a40164857865a0c0242ac3690d89214e18f86a690a306fc0e0884f800e00d437088070e192136386803490971bc44074849876e17fa423c07b09a5211641f85db1081) (q (ReplayFast.packedGroup 6 0x20aa550c1d503a6083413547f38fe61b1254fc14b07092a760dd89d2953716840da85d09533133454bc3b708860f92530c35f14c124e649c8584952b14f42664a93829601a253bc03f0115053e53b814e82f305e40f54a918ec20a8a547c6110ca92a3645b86c5030e047c11e86e29517202c3b44a89919a2512486c2d712192a1e46682a292ab191c1f7895511ad098613086130cad294602b8a50950b1c1c0c78a838fce1862540c79507e127ce18589f294f30d7c3634a578f260fc2395ca790a111c36386882705921caa50bc61b0b791cae41e83150d3a0a1450b836910721cac52b4a17907a209c34e8a1710760da452d4a178d3a0da450b470d904e0b243864a7f8b861ed4302470d8e1a2074413876b050a27d23fec51b0ff929f61af8a7b86162722386c70d10791ff605f84f88e1b1a7438687fc94f304cc287414d829a29de382873294eb03f4028807e8e1b1c34142882710860da42ae883b0ab60b2453a875d10b621ba53ac53d09a2142c02b80fd05460c244cbc8590d7523fe14289968e1b20f438688ff14e71a743fe4a718c461aea4cbc313132d28ce21f88608e1b1a743fe882714da20e42af856109da1a74421836905922154386830b146620ca537c6230b8529b6271883894d707a43004a69862e1a9c10582f294cf0db41b5884c831b185c0c649f1851627c2531c35f14c5299622084a494c70c3c530c14b0701297e23d864e94bb0f7c2694a5b8a3215744a28a5991d61b1a52bc527128a202444688ff0d8d295620d80250f45294e08d8047018d294628984d0944316642ef85b0911308ec0f547c1850a0c544a286a7087e222429880eb01ea0bd415187610eed14c629886eb0f81285e2768285062a28845298285062a25142898a51142e1b1a510c285062a2882529c80f10121d843b9888d12ba0c4415182f505e61b143638187008208f42b086e894a315ec4a24a219346203c40487610ee62882444c2851111279e4f38068949f05b410381ea949b212c3534a4b87be1712524c4d11071291e1ef84cc948b061c42e4a4387b21332520c28506220a8c37580410e5e031a51dc285062a28fc45b881d10361d844058775144a0c444a282f50a5a28ec39486de947f0a1418a87050e161cbc51f89450d4e14b429786df11130c4410588890eb928fe142880f10121d843b98a3b05e91cae293894510121dcc44682f505e61b14363823d0e5528f603282a68e57157c2b088270a4e2514407876109da0c54426872b059228ee1428a25054601740634a398d721adc31c886a946f16742cd86e08f8f1bb43e38566946b12b425786e094672404518c63d1081090611b824103a11c36142870d0eba216c3b982bd13ba011c17a470d850a2894151805d13ba1c343b449dd857a267c4ee808a8e1b1dd417a870d05e528be05c850a945b0f1c2da4a2b8cae195412e8484945307d43004a278616050c1c04a25850a0c4c511c0650545288615180e705e9287e02080c6943b189c2e14a1b8c1a122432a4a198212134250bc81d0ec20a8c50ac05709a11c3611e870c9427283417a4a118a7a1342507c59f0b42213a506c73710450c46142831089830a9434684c10b61226e31e88548f77226c3dd4a0b895a12bc36e4a0989661b92503c18f10cb1f543af85b110ca0a92502c4b10f15280e0dc81b5109d28062e085bd045206aa4ffc82713e621024fec26506fd0c46188818b0541111e311844713f7259c35a49f9896612c4060884e888f18e435b8227043a170c300860507b211dc22349f78dea208a4fac36910dd27ce13282d306fd27c61b482bc93df1e2c40d86c293db01e426b49eb86da0dac43149e9818621724f3c71d0e0527964f085510a9e216444786b68ecf09943b349e3850a1e2a4f0c6b50d72277e1a3885893bb1c8c38749db8ffa27663c5881a93af053437587328f43106c37287a0915b06ec45648b586be22d43ddc30b0f75275634e87fe93a70a2c15d49d1907a146441d447988de11e420a49cf83fe25aa242c489090a218a4e6c07d06820aba4afc12d02c9241e46c802d07c2170a465c25104aa060a40cc7fd105d20360ff89ab0c01201e4d585fe900b00ec23a86070f720802401c14b0b091ffe3fe87fe900304cc06d47ff91d220b23fec3690d8d1fee332866f0bfd1fe641e882509ce20da2f4c5e9107d1f16413882f10561f1441f47f789a6042c26647e9850208943e8c2190c011f1618a86990c161f1446686a68f6b05fc3da47c5831e22023dfc2b1055e089c0d647bb850a0b4c0c782a08f7317fc10f86068f6b086c0d5476785160d6c16681bb05761d9c1bf418d831a21e23d6c5df12bd1e9636889068f03176c46540258f02009201ac7c50069001e3e280068e0b1fa438246eb8fd21baa373c7e90dcd1b9640086e48f1b20043da473d90021cf2391c8010e451c76400871c8dfb200437e474d900e1d3238dc8070e351d2e402874a8e63200c398471190061c423c5c80d0ff10ece40683b282f720340bd477b901a1eea3bac80d0ee91c5e40c871688d32064234470990321c2239cc8190f7103e63c580f88e6f1e2c3bd47358fa21efa349c7ff0d251cc63fd86928e2f1fdc34947138ffa1a4a25ac7ad096911a63d2846887671e341d9417b8e6e05ea388c73902f51c2639a817a81f31cc407c404d8e2e) (ReplayFast.packedGroup 6 0x2d8e15882ad02122d8a5b4c2ad16cf0cd419b802c96cb0ac415685bf0b8204242288b63845600b25b0c1fd05fe095c3004b5f846a22825aec6a50d52184418c86de96b70c04183810d043a00b230cc5a50c312d6639a882096af15d406a850a96ab114c086802c941312c45044b5396a615342a588bf06761ada5a9c6b90d6a0cf445f4b5190b20d2c35c4b4f89461632489c61512252d36367827d0d092d2e36288b7023208dc4264b4989461b4c2cb4af995f2142a5a3c283058e0aea131c26310c52d1622883e49687110c2164b4181fe036a49bc10b126e154a56ac21b04012a36083816488b7116c56a4241837209042e84a898da22a32440c189050e0a92331ca89110103e6331859280c3051403080f88cf30c9c02f82a88b370e7c1cd86790da90efe1df859b0b61124622e8490967f142459ec47d0bfd046608b81190d8d2cee4058784967305cc0b582a0966f0a3c257878a966b00fc42e4b3381ae142a598c33905652cbe28f86970d512cb6245865a86370c6c1508b2b841a0dfa594c4d9081d2c9e23185ce8c0f07f43034b2584ae0dda591c31f06fd29160c58a4494470c745114b218d8e22dc3e34b1f950e1a9a091c371057a048c3634aa5864a2a9258ec37101120af258dc55d0d361b1c27c835901720c0258cc52d0d491dfe48e830086531bac3bf8328962f0ccc17f4b15865a0bfa589c24b0501289e1ae8a2696231a741b6899a961f263c32d4b0d83fa1802585c3630575252e34e894a96131a544874b07827204cc1814b058b36167436e4ab3831e2aca581c03907f12c0634a863d12e52bfe30e85fe95fb0f241e1885c95f71c5c4044af988ea143a57bc6270c4a00b257ac07b055d2bce1a4834b005921f635b86b506920d2c43e48ef8d6e1ad42df810d11dd2bc63b7869295df03442874aed82020c12575c301043a0c1a574c30f0ecd2b9e093858e95cb069c2df4ae3863e0b4c0c78abb8fae1d842d7868f05412a060968162928710cc1e5492d878e12ac3eecabb0b591e3e0d3857d8c4e189415682b1091b04240164437864a185c35343fd8b3a0a1c3c543a98d2a182c2cc85db0c7a24b436183a90b9e239c4a187df123e10ec3ea880b0fde21e4353865501ee084c012845d0afa1eac201848c875318f434a892d0d86176c2cc860b07fa118c21b87ef0fda1f5c40585ad0d4a0ea4540843b0f1e130c1e544378d2a18f449686c308c60ff436287dd024a176c2cc860b0caa1c2c37687a70f322b8c2d687d910221a9421b857d09192b8e23183a907e124b631e85db0b321a54305881d1036207c3eb891f10161fc443c85ad118a24b435286a70cae084c0b5843b046603dc43087070eae1cfc13389cb03250ff631e85db0b321a543058ae30d86207440f87d70fe20ff42d64ae38c7a176c3058ae308021952571c63d0bb6166434a860b0fde1fb43f587d71016223443c85ad0d4a1a9c3628213078a03dc3ee8ad790c22b5a570c51309991f7631e85db0c1608fc11a88c50fba195a56fc85b0e2e0af415d859f010e2b76044885095b70b7c46f4ad9825e025256bc46315ab04944264ad3857a08fc15f4ad180b20a241514acf89a2134c08688aa959b00642094acb8ac6235a562c4e5106d23de24d88f695670a943b18a20950712842cb4a4184f60e8251fc4ab09f128ee13d868094271b3435c481984ba209a0b7c16f03291f0644888088dc7167c398431184460a0212ec81915460974164836910820c5434e82850f82158c2b28a13101e20243b08773111a220418882f31566061c3714a138aca158c18a869d050a251455384f10a46149417a88610e6e21344118ab28f83210418a828510761f0440788090ec228fc151883900ae2afa3e0c841062a1a741428579128a1a9c3e086110a5e28fc3ae8a13023e048c17a87770ed60af2509c3150d3a0a1451d8a4114262aca51fc3150d3a0a143b9888d05ea2acc45b811f147d1fce30586548f8b1c1c541425d90320c5434e8285154615e442083690d8e207440d87450ec2202c3ba89450d4e2a9c17982f50c12184416480eb050a0c5434e82ed11020a8c0c281870f8a218436f86eb0f521d2c38f85bf03d61764017803304ba1fcc11c8a41091a075428f801115892b26404873909ed2b1e39b8814958b030c05f8068958705842c84ac1880e0ed41f24abf8a66134255ec5910b2e11bc25348199032209a546c9e10a9a2a3255dc7d90e252ae63f8865495671a741b588a18c8a1b1231bc637114127fe081859693fb151c268481993fe27f455188190ab6210c4848a8d93c226a41a2c3450a9520664fe88430d3a0a1455182ed151a20940b08819103a279441c8ab7107612ac5598730956f14dc2b4859095671e942cc883e947b0a141898a3c8f4b221c1a387a4951b1a7414282d706d21b1c40e876113ca20e4031890d054a0c240c78887107d27f634e828515462acc55a89fd10660d7c54649fd956a2104419869d06be27f44fb86c6956b0b4c41949ff90820da434e863d0d8a208c37a89fe951b27fc18587870f0a1e0c3b08775111a0c444ae82f5151a0bca4fec30b13f92ace368884295630da4557c63d0d892ab632d830904b60e6a4ffc833061627fa555c2d914c51fce322825d0fe52aa629583190d512a9e18b8aa58c261a9a496c8c50c1624b443c4aa38e1a))) (q (ReplayFast.packedGroup 6 0x20bc54e8826994f31dc65381390a0232741bc4ca798ee113c56084df026a329a65acb4b055d092612b824899671444080813101b532c62218604995f2d9c1594cad970e32ae438800e995311f401e4ca798de0de2652c13906f1271e4e3803c993f325c64f83e29947321c2854ca1905e20cc4158a79050a2a4440e4c7d907e31f44214c9f8056080264ec2570bfd326e01e847516f924ce5a5893299330a146214c9788860edc1f14c95905e20644154c9396960aca648c82f10560a1417a4c8f850a0c2c17a4c8d8db21a042f94c7598ea29e2645c2e1055d322620484490949321e63484d0835f06bc1164c85858e20ca641c6cf0d01320607f8bca98d3014463448dd91ba1cdc3494c7f80a62b6463480b698fb0ea44204c7b805200ac1a94c79833a08b263bcc6118ee31bc01e4c77827204c42854c7593ee2aaa639caf50ff107e60fc818298e304d426f48318d2a1a744184c6f84ae093c3004c6d8eea2372635c6d30d0131a607e80da98cf0a1446e4c65807200ec1bc4c63911e1aea630c573138d317e1c683890d012bd616f8af4973709fc5cd41218506048262ec1c90305316e13b822c98b31aec35a83330db5315e15682b305c2020256fc33d0059283e56f871706de283a62ac0d10a16314e2ba803c98a3180430f89ab17db2d9c5f64c4f826a04bc1834c4d805200ac1aa4be78da62f9a541c6d3150518d61a486350d6d312e29e86230d691106340867b048a08642f6827e88230f3c20884410775309e0168b4b184d31262228b6a988f113c5a54c45908e01ec268844f12ce2bcc15ac1a3056927a605f89e898870c545658c41958e0bd261fc27103b930f621585fe98770c7c1c0424984921a0261cc73d0e0530de2158200986b00b41f084cc986700a408184a70b1d30c64058986985f30042684c2d87ea137a5f9c56d17e530ae32682730cfd30a617181610161230e4618584984f01dc1574c258a3e13f25a5c341067e00b259ac50b0a120344212802c8b971a541b185cb0b3e2cd2519c31f0d2a1e1c407881d16460e044e5890f04222d2c0788a3298470cec4d34a818b2e2a042c64b398d6e1ad42a78af2966b0c7c16382830d8a207440d88230ec21dac40586f505760af4487885306360a8c59c80f5087e2cd2610c5491355307e53582f28c671ae435a863315e530760fd803c9837163c33b859098330c1409880dc982f0cc4197802c982b1aec609c33d18230cec0164b538d721ad419e863685cb0ab417282b296571b345a9421384262caa607c7751285303606e802d02620cec0f982fe9817192c604c64d0079301e2ff860504a2192c01e4c05895a12bc4284c038c3a180a5b1c53f0a7600b2572c199001d26b611482b28b83069c57285c108a22d8a330c227021a0d4a232ca6316762e221bec07705be0aba195c8590c0103e633080f8848325bc32a420f827226b2090c2c90376177c2cc818f0b621f4c3ed887f10b61d243b28b9d0ba60aec15f824103a20a8415284650242083c1be80f30e160caa600c5450a9200b25ffc6c917fb24845ce42018c0a17fc12882008e371c6c3904bfb8a82150c5fccaf313512d465a886b497ef18b44b688ee97eb0f7c52385bd0b821fdc2298229005911ce23983b908592fce212802d0a72032c2854bcb825e2f2a33ac5910cea163a5f8c10302c52fbe28f895a97db03441824beb83ee18025d9c5f117652fa625d85b097cf05842ca4be58be21a125f1c1b317392996102826888d711ac5324be1903621525efc36905160b0a49dc69512752f7634a895b11d623a22c3c58702be26ac3404bdb809203125ecc94b11d62e225ebc36917ab1e2c40d86ca82ef05dc0f54bd397122f464758a7890530a2c4144bcf95f61a925e6c0270ab12f2e02980da97930b3c53148358bba176c41a49598b3225625e3c08f010602da5e2c46b088212a25e1c413082a11241f44bc18032079a5d9c01903c92e5612a803c84bb073412e4b7581fa00b245ac69d1169206614a881894d31a645344a5b8d32296a20fc41f16e9275617689d494f31a7453c4aa98d322aa2553c699154d1ff634f87fc900b11f44024acb8d322eca0c6c5df031925a634d8aca92871a744b443ab8756250a0bcc20b02f12b562398b9482ff05fc56a4ad980a62b62236c41308da105a5dfc3590d892ef61b489d2926b0b1c49a407f801201fa58fc699062a2c7a5ddc06305960a8a5dcc55f11ad2ede03d8bb585c20ac25d9c3150d4d2ec60d382dd05592ebe1b18b46975b05fc0d6477d8efa103a5d5c1ff0c012ea6004808292330d6c48c423587020e1c11a8268974f0a0c15f48bd8b3a05ac2d741d3857e22f40e94ba5801601fa5d1c93d0d892e86293895a973f083c1344b9d8b3217424a7c60f0dbd1f9616683630b32177c0dd85d10fca1f8c3b7881f129e2c2a5cdc6d90d012e6628c88f511d6256a5cbc1e703ca05f40d848f58aba23d25cac3b907f12e4e30e86b497230a0c1514b8f8646098e29786a884bf097c1314b8d89ee1a9420c86090bfd2e2e0c281d297131a6418786a6970f10ac2844b85827e0e025c1c0d906092e063d4848e96ff2cec1c04b7d81b2143a5bdc9210d892de603d84d096ef16c434782a496eb18941eb85ff08f60eea5b9c27d0cf92dc619c82fe96df042c4828b6d801602025b5c1ff0c09) (q (ReplayFast.packedGroup 6 0x36a4afcbd10e8d23f634a86a882cb014c2278513011a06bc47e89050a7e2d8c29986d50bf2210431e8843105e144c0ed883304ee059418486f691fb210431e8843105e16ec2f78c9503b620cc5a5836910aa207454e82c50559076e3a388eb129505960ed839d05c605944af803911fa330206dc1bb12c5014e04680530d6a1aec59f8a110bda036c1f0812d111e0fe459e4a118d6a1aec59f85bb0bf219943fd8601192e0874483810914212cfe20383dd0bd6223c59ec7670db51bc649088548b370584663407397e21642029c6f100e6166c02946f1811a01cc1f080530bda16ec3788ccf19d51bc601b81c90e5617f467580d5196d166e0968c0909a2339c01e45938ada142c66781270cca199c2c94073811a014c2f58c97193e17fc302864b0e563072029c6f1011a16ec02980db07c204b403941db8b36076c1d0407399da01ca574c07909a101ce66d803d09a209440398ce7005a17f4125822c89b701e4617405380a604b62148b3e80a706bc04685bb0de217bc59e8b410daa0f74096805309b6336c01e82510a0e01543f4802d15d201ac08182e90b351fa60f8826f045904b601c803719a2193c3f483a1025a142a5a0c56919be014e029808c967b318404683dd0bde2cf467686f10b76336415682b305d601dc036802d007a07c4651405387ba33b420385bb0a16137c0298cda967b1b5c6544af988522cf2111c22306a91bc604685bb0de2036c1f08af919961fe42688ced0ae601bc66d4af999be0fe43b340db992e0f8c64f85ff0c0a0944014800901b600e432746f18de233a404647678ad23202378cc7b011a16ec3b383e3069e31ec67686f116822be466d4767861202342f7882f104e1d9c4204c818a16320426f4ced80723344675c5750a1532a62b48ca899d317bc1ee8b4b1929337e214856b0a11336e6518c1d001d328e3008b95196d3286179811d018d1d9e3b388328423196c108865491130be444482f498ef1a6466f49b181fe26c2574c07119252b9e067800e957f20bc413884115d220ca3dfcc390325023666d8c77011a1efc3958425152e1aec44784090d6a1b6c2b68ae70a151efe66d8c77011a1efc67486bb19462a24184855b0ad62afc02b8ccd0212109454b802d15e6102c1118227043a17d41958b9503ba0b146504ce98f7e336c63b8351100315a428447bf99b631dc04685f30f7e0f6c35a8c630db5013e027800e8f7f31dc1a888010a11143617587be81b7036c60e847d0a19339e128842518ba18040f88cd484a317fc12886049003240c1f48351005200ac287880100120802671c1c30305336e0468c7c99af065c0c14cd1806e193c6674ccb8a1210a42688ca319962b0601b864e951b07c430043e783460ab2046c08d18ee2a3428185f108860f9c6668a10951b17dc0468c771726240435d866519b60f6c5088af302120d3410e832a905b0d8c4164805953a2072046c1af011a3344227890309962d8c4028ac10a0609ec66c8b4b151a335c33283a111fa04b426f4cd7999e28a4049c00f01260152546c44f1696240c5b1827b100a06bc66b866507420e7416f8a8c99af113c4818b630996180410d8c9299a3023466b872b084a0d4454b850319a219a42fe8ce719b2338c2684ce782b22d22671c07d00ea2d2c0168c79001d334666b872b084a140c1a88ccf0a1613442b68cd119b1335e6718cd699cb28341794cdf862a0be262ecc1d0c01023666f844f1206132c5b1880507ca140c2048ce7006e339467485050bfa336462e800f00aa1efc04682ea98bb067462e4ce999d2003c06a8511026f04dc02a4ce983ea1812672c6d919c9339e36c8c0b19cb1f443404cdf99be338e28185f108860f9c670cccd09a133263958425006e333c28581370ada01546648b9a999f032c06a8cce99bf17dc2038cd70e560d4426885750a1603f466ecbcb09bd335e60585f719b60f6c2688ccd0852335a66dc3510bfd3366551882e99af180460e8cd503e200f266ac02d19a701cc0074cd180fa01d4667ccc90059333628481330a1d332e2858b7500a23326514800e90530a0c4144cc785be02d2099c13318d1330e41e8a6d104932a6204858c99132a5c1f2844f0a1131de29e8902960709d434048058a66240a0d7c805035e0edc3028c6f10920bf42888139195127160fb8604835f31dc661844f035e140c4028cc516c5140e2f685f107c906be0d78cc30a060f7c2fc45038bea06be63b8cc316c620140d785bb0a060cbc13d81f70459140e63b8cc30a7a06bc1ef85330db2140c6638b0306ed140e01d8c89049106be63b8cc316c6132c402844f158233241b98375065e09ec28181f7138a06ba281cb63065e32bc57a821b060a140c56ccad909bd332663b844f07ca10245608cc30a7a14cc36c8249198f0ddc09a813909bd330e63b88051206241420385eb1985331663781f70c021814214864e998731bc6538cc30852181417e8510998731bc26f8cb3826a00f2638c86b067628e2402cc7718de31c40068cb3100a329609c803c98e331bc6528c70994f14042ff847d0c9d31c66538c6f18ee31c41ef8c6506f204d4660c3f909bd31c6482840718e20de265fc82f128a20aa659c00b085632ca65ec4e1107932ee29c802c9973042c08682b287170e2c1c68594996f060c00749c583ea271401e4a9d8ed6) (ReplayFast.packedGroup 6 0x2e6c34082450c0533fe326827506e6161c1d04cfd96ce33ee18082ff01a233b267cc61f00a633aa67bc6170642264267ac6950abe158442688610a560c8c35441b9837219245ce4cf3887e16b266ec4a30da63374678c62114753376016815f19b933b60fb802c99d7187c212853508a931c64358b34984f14dc3668b92975b109422a4263864e098a54ec58d0c4232ea495c5d9077a24ac0294a3984362eb2515c3eb167906d600281b507e2174a4f9c3c90c2a16b2452c463075e0fc244cc6d302c22262418c12701f6058a40cc6d3094615a451d8cbb0b191e3e1f9800e8afb01d426a41d3903220c209bc1d3145615f409b86230b86210431e88a5105e209c3c78a8914722a8a3c7c82f1082188c419878f12960d7c40c882313e620aa452c19b034a0804435842514e21ad463186db084a00b407f886b114928e61a18831835221ac5384819844e188c0d08af3084a08023c7c6bb147214dc36d462d8352170a09bc1d30c4604da2bec1d3145618b409b857d0b8606a40d0886b040229c42128af28afb074c515862d0b8631c435a8a39044e21aa130c52f0a5a1b7a0e9c1d3108218f4130882f108620c451585d906d2215440e881b123e202c3ba89830afa1e3c0d385c30c122e2441985b985ba16e23c7c82f108621044158cbf154e2b2c6338ab9087e182407581e90c02181438384290ea6193c11781ea8afb074c420863d04c220bc42a881d0ed60da4421882710322afc0dd882b13a60b141688825145615f22dcc1a70f1e170a2beca9d0b7215f254ec5c3153a06a40d0842904012a762e18b3f0352109461341d38c3617ac2f682611456176454e85c3030a06a40d08201084a10ac0168827106e20bc00780cf00e20154042828b0376023c412801105a2074a668c07d19d52fce067850a953b0984418861b0bda210c415882f050a0c541b48bf3104e0b2454e4bf38eee207417986c512a707a44a94ab9862a0a141794a2b8b6e014a3e0c3150ded098609b85b90c4a2bdc13080d116ce32e46514261826e2bdc06880e30c4e18945f986090bb22ae42f788411086209c415863d0f8233142898cbb12b624ec41e88110ac21fc41308a2a998b305c6514ab981a218242ec8841108620dc415863d15721f0460b8b350a1e17ec2148ae3160e0dcc01e47c18d2a20cc20487c113952ae62898cbb12b620f4408848b1571328e28785fb06093046197821f05fd2fce30d813696832d8c285413780a604dc2e18af917e631c46788c1110d629c419e802d084a2d02608c227198a30445384c718bda19943da860097e731c435a4af991b606a4435413780a62fcc6688ca315f204dc652cc6f194933465b581ff19da10942148601033e00b432780d118de2fc2651ccf119a2003a09bcaf9167e10ac2808425026e328a668c0d919ce21c42888cc518de1094214802d19a200f2678c42b19df0eec2ff847b167d33b65b581ff030610a430082550c9d23b647686c499d72d8c26a4ce987e60eea673c0d910e22bac180851116c632ec08684450ab1337665d859098a7014c2e14bf3961a331c6298bf299b70b7c6134bf3961a331c2f68053007a035c66d85c303520684285851117e62d8c212842b16b615640078cd1826a334266dccc7161a00f42e180d70f6a181466d8425166a1ed466d802d021a0c1266dc227060933460858054999718ec5144cc999762cd2627ccc710be18041fc84df189e302a586c64d161932ee29a8cba998f10a432585fe8a070dcc2814cc1864a1aa265bc6490e1532a60d48cae84d71c2c3aa826a993714cc2664bcd80562f32395c03d01ae14420d7c827024220fa096c833063e20aa029c1af00a60edc395812d076a326a653c82f03b620ca64dc511020233720d7c12d089e06bc64d802d01a22d6a64dc12d035e3042640c58b0741315620486c4982327142828aea980f08743024ae3982e0c0a50ccae3101d1cae096850104a2141e2b98c528a0709d41d042fb8d760f54608412d85f60edc096440986c620ca096c72b025a094401e42fb80a606bc6408c55194e06bc0298c810a0e140c60381af00a632042838a190bee102417d450796d6141c5f842fb85f6110c60982fb0a0e0c1c0fb81fd0bfa00b41988109001e332464d45038a06110c5be800e980f320402981af180d327e0af8b489433320402981af025a28642f68ca318ab0bec221813785f6141c5f8830703ee07f40168109001e04dc64d4a199902014c0d78a1918aa301e64f872b180d329e0968c8100a606bc651cb3f193f141c1804a199902014c0d78c550bd60bec2218c9705f6141c18381f7143200b217dc50f05f6181262acc8100a606bc2fc83dd025a2cfc283812d060e07dc0fe8c55005932060298b3503ee142c06b8509085206bc17f8871044e003c4e788cb007931ee0e1825898c307cc0c14bf183fe0c1a4c2cb67130a32ba5e8c32d15e92d065be8b4083f307e401e4b4196d6003a59fc5ff04a2193a545c63d0fc916ee1b4892510a9059642585ac811b2a2c3a34053811a16ec02981650a7a241420385ef0bd63254420863d104e20bc29b886b10fa0d2436d81bb06d20a2c42a87e9103a329c3b582c3167b021426f49f38dea27ca0b2c053089e144c04685bb02ca17ac2f68905099614cc417882710862a8c649883314231d1c40789638ed6)))) (q (q (ReplayFast.packedGroup 6 0x20dc2728825077627ac665885481ab09e41018295105e17c441b8839078e1a540e685d90f122e1c3f4883301aa2e245c7800f0c2a1c1c0b48a290e7e18ec0c988d312952a7641c80fb0be220dc2ad84e1107a2e0c337c66f0ce22a725c1cb83199108fe5ce823f0d892e0e07d85f103ee313a0bbc62102ed271e34a855f0ac22aa468086df196e1b120d7c1f71706271a0a9c1af005a054c5f9800e8f13144c48e87470f1220ca18bc617062e26425dfca9709a92ed621b86de9737331c5cd803c9263003461b41539262331c62e815318352e6e3268c5c956b1b4c44b47898da6162c44b43bb88560eec3c488069127211c3fc4593805614cc4498b870b26321a54ac91d138f003c0cbc19703ea08b2498c6650cce16323f4c1a300562d2c49887e9138d03562858cdf01aa00f46058a8c8b1705642c58c0b18d52846171816107491ee621587b893d7003c0368bb492631b4c0ac8896900b10945b546f1884a042c016467386b20c1a334c42b198e2c34395447f97da00b217bca2919ae18ec5f141af894233aa0bbc33504f207dc0d1822c81f706bc30e847f105e210c09b81af0cbe19cc3378609104e20fc2fb83fb0ca2176431089ab0c3e038c07d8bd310660bdc41e8aa302ee04f43348d05107119a634a85991742149c6888b031012204c430888d0f9e1ea42c288d7091d0bde4178bd3106632ec64f4177905e0d041d283a1058a0d644028a7281f7038c41788270ab605dc68280fb154505de2ad882f108616641fd85d9107205dc41e855f0ac2344458189eb05ed05de2ad882f19ba20cc5c48a11101214b4446817688ff210c0d78609104e04dc41f86510c4226ac30f866916c634144158cc5126211fc4194669826e17dc41f882710861bc407186950c1216641fd85d910721eac41e8ba10a4e3444581880f1012204c430891f111a1f3c3d481b911ae19a245ac1170b091eae2b48cc88eff2d9c65146f181a2038c30485990bb2156c5a08839199220f42af856117423444581880f10c2247c0dc884c836b1ea465241af836a014c4138137107e17dc67d86f1035e14f444e86bb1a0620cc26a882b021222d4016833b105d06be0da8901026e17dc0da86f1104e20cc3d581b5026e17dc0298cfb0efe20ac17686a1104e2ad441f818f106620e420481af03760a0c5a3876910e31d7c42fc4c705491dfe5798d030d6e21ac33281f71452217c5df46f180a62a5441f88391202156c61380531a0e20f42b0855f104e0fec2ec88330de220bc34e85990376036c3f2828b0ed21db4324878b0fc61c3c25688c70ea20fc2378cc71067607dc5c1800f130228a418280d7164911fe42589ca83b7273c61e800e836b06d409b80530bee076c23f8aa3105e1dfc3788d07001e206606c8ce7114e0c1c2ba81fd007919a6426848f0232161223fc1b5026e17dc0ed86d3094615a440c847f0cd1076e09b882703b620fa378cb6b1302109460b46698c9a00f40ac859483b720ac0c78843025a2ad44198409126a1d8451941b5826e014c2fb81b51a0e13342698b6300ea003c0fa819d1452060c32681c8836b210c09b883f0b32209c2fb85d91072076c3788871105e19a42cc869507f606d432388d71223207448f8928836b20f458185991a221a54539881d1036202c55480250dbe1e6448f81b514160a2c3984669826e20fc4138843107217dc2cc81db0de220f45818871105e1764688852707f6156c2af856108fe0da417b84250a222e6c2ff87fb181218ec33486f7024e24425cdcc9d026200f217bc6950b320bdc3248b7b03710bde426870f0ea20bda581c18d0c2e343a17bc74d10c2038c55483190ab2203c404850b123e1dcc05c81b503d60bda438c32d0efe215c17f80d703fa331c01e477f998e12661b98375007911fe325849907ea11fa378c4a310e21b4c41786f10ada15ac01e864d16051bc62518cf90bb2337431d86f11251076e41c88271066076c3bf87ab905e342c53c477f904e210c4198cf70d2a16641fd86510bb221c441e85271a221eac67e802b084a127c5cd863b0c961934361803d1036035c405877e97371b645cd47ab8a4e1a541ac86c7103a206c410891f10161f3c0dc8b8f004a21843d58ca50c8e1f92652c84d091e050c2c24871894633e467e88710ad632925dfcb83001d076e421869500a6156c5df8425093e11542898d070a2202e4686882f06be0c3c3a381db101218ec3b9860303d20bda686cb6b195703640074bbf8ab6210c67b883900a616642ec8d0d107a149c2af85611a0e34446898a1110861a5467e8cab177d344e67b881d1036247c40581b919e932ae31d8649109a2184071802d0ab228a46554d118c2a27cc687c84b174134362ad8871105e2844297852d02ee342e4b1881c82ef0c3c1af8695116e1b1432481770ed2036a67bc18d109633da0bbc7d50eea063438388610ea6213408f82f702ee0bd2508ca11105d21c65b38d0b10e22e1c284800f085207fc586830501ae00f2685ccbb03ee217c5c18305001e14145b54d0996c62cd263cc1f518f1341e2158ce8998b03446624d0596c601f426844cf99a200b207dc53311262d3c60d8cdf170e19bc33286d301f6049c029816318ba133c037c06f001d33ee30e8425093e150422a4adf99f6308c56f4d0395e61aea680caa913d51e9e3d3848e9737) (q (ReplayFast.packedGroup 6 0x12c0b88239000e1d4c52789348d63304c2a086b48b2718f42ec85370b261824358885910d2057441785970d3a12044a045938a6e18f4029865f182620bc4a5881d123e164a334c005106615f433486db0ece21642a186b88ecf1adc2be4669800a210431e81370be617d400c857d0bb214dc334860910b218ac3b3882f129611fe40e881f0fae247c3f8847e8ecf034459a856b0ada00f4338c1fd060919a62be85370d75164e3c083eb0ecd11fe32a84810bb2166431e892b0ef9033e2be8137000a17d42ec88410b3218f4067877f05ba0d0c15683430d7618240c285af0fa622341a186bb0c562164314847f10aa20ba067c833000a210431e85990afa04dc2f985f50b261b6c3348671105e252c40e87d71256033a23fc0d1136a11fa3bfc2dd06860f9c435467780ee25f2338c5370052009c56f847f166a093c2b5856d007919a629b885900a619a435d466f85c201dc0ae89b88cd314dc5a88af30d62197e24e8bac8b272fec5a840cf8ad214dc28588011a0e10945798d030c5621645ba80cf15ca0aca2c3c1a3005915f609b800518f9159e4238b79188e2bd2280c513103e163c3f884810ca91306240858e89232d5459a441d838630fa1ddc98b03b90ece0ff818285fb011403442f78c3e2012139c1f7060907e6068850f08ea07ae24c830083b7087443340fb84ea19342c340d98faa1d7c260878a81770b740d181dc800b001407d85f10c3a014c0ed8837017607ac41780d903f220743b082f710560a141398839113a1aec26a830900ae321415142f78c3a014c6818b510cee2eb2139c569197907e60f581f881b314f406c41eb8c3a014c0f58273175a19dc35a42738c3a07ac60a40bb81f617c400280bb107220dc2708c27107907e64178a79120220ca0f5c86b0a0227120edc0050ab6187407d81db170e142c284842508522e4c3328ccf173600f400780cf151a00b20edc5f1106e156c05d80d9907214dc65e40bb8c3a014c29e850b0a121aec5c386b509aa10943328b75199e0cec634400581b220bc20e883d0bb203ec2f888370176210c34a8137107e16644aa83b3096e13b40ed8a73103a206c3eb891f10161dd40fc892b12260c5c55487070dd61d4c002882b09aa15f403e8ccd0776109401689ab001e07d417b40058e5e0a146338ab90e62012c06384b5005e00140f541f98faa202c489849083b720bc34a85d90a262d8c29d853f12be188413c883300a629cc40e881b123e202c1dd8cbf034624cc54a40d98bb20ecc09b883f0b32159c40e891f0fae24ac33480d91032003c32f81da81b303ec09b83b310861a542b3881b1016176441f8599103a247c3eb892b0cd2164c06c864b0c9a00f409c8b3281b303ec09b83b310861a542b3881b1016176441f8599103a247c3eb892b0cd2164c20e85f103f2003c06c8b5716fa229c01e8425094a126413982fd1066323441586091395164e2898b630d52188413c8309035d159e4218695076602ec07d85f1026e1b0c363863b06b2076c06c8aeb0acd076e4e781db001e18844d5842b16c62bba20ec0bb026e20fc2cc83b30b2620bc539881d0fae107232fcbf10cbe035c5cd41f983fe21d440686010852009c3048d0910f215d40c288c103f119a621583bb01a214fc287456796c6159a2c9c3b3026e03ec2f885330acf13340298a9715de26aa17ec17705f910764958c9a85fb2d8c67e847f005a0bf4668877f00a50ece05d813701f617c42ec84ed107e20dc42188390b321a544aa856710560ecc40d86c30d8e18ec20e8a73105d107641c8837197a20e441b835909ca209440c85690812076c3388be687670f1c2cc87d5101621ec4f9843704c6062436f87030f3e282c20e878b05121b941f683b28acf210c2cc88390ace20bc34a85f1106e13942708825107a29cc145881b0f16202c25c895f123a20cc0b08ab48acf05dc2f8883709c21eac41e44cf83122222248c3171a01035613e82dd0da62d2c1ce40bb90861a542ad80fb017603544158491105e0a142678b6316822e1c28480b9084a10a401680cb019e00f4007864d04e607ec63d8b9b06b2182462144cf905e20ac2ad82030c42164c41e84cf0af620243b983150d2a0da437b89531571133e2af882b105e0a1434a855b197e144c294850b1a02271c05c8c6d1035124641588430ab63424310827900a619a40d78309065e0a0c4198409190a28cc3b082a300ae134a06ac0bb0ab603ec2f8813701aa2d8c5c385091912109426740d581f6156c05d80d50be218842c980531125054e294861512b503560bb8d088177210c34a8137107e166407d85f1106e073432885d910720f1c54e80d5105602ec21b861702c902ee270882f050a0c541e386950b3213b40a9880f10121f5c3ce8731111a1dcc489887b095e12b40c486e1000e1b9437d87a90f861d4c3818491111202ec272856700260fbc2024153905e0a1418a83c70b3223f4289852d02a616c43e987db0e2e1d9425f82a682a7098c36f874b050a0c542cc855b0312282c3988777145e222206ac83901f617c441b855b09c220f433780fb0be220dc41c8a9d09c220f42ad80d51262014c65d815281ab2a74421855b01f617c401380d5179a142c2848bcb02d32b5426f40d580a603ec2f88137107e20e42cc855b0bb203544078809123e22340d18027105e) (ReplayFast.packedGroup 6 0xf3c47d807701ba07621e7c199083a00f20ecc01905c6013c05981d780da003a06ec00d0aee001412384110b0d02ee05d804f00320b8c059806d00f601dc0eb878e81770064171804f016601b403d807703ae003c1a188fb017600b40d18c5681770f3c209840f0be2124c53e844b0d75013e171804f13260d0c47c82ad014e07641cd8091011e013c002807701ba0b8c00c89c304e2094c0ee80bb033200b400783cf084633a24e1c03d06f20fd4196830503ee07fc016800f079e270a03bc2e300ee2f0e0ad89b89327013c254c5ef0be231f20ebc1990686315a027c09103ae0b8c00c807b00ee029c26e804f09520fcc20944dd801a06643fa88f3007a0fd45e144a9809e0f3c5a5802d04ee11fc0e581e488ff00ec01b827103ca23041cd439596960ad401641d785c6006415781d703ca0e544dc41d785c626e417182b103ae0664157847f003205841cc80b30032072c01d8255132613742544bc188e211f42ca4b198ed628ca4f1c82f13c620aa100caf70b8606a40d08201088a00b208bc0a909bd045608b811505792a9e5ce8838859f0b3c41247d18c421f4433e4113835216fa072c11301ca053a506c6111631033e0aa80ce894b17ac2524261954e098450641c5830207125ddc93302fa072a5d6c0c705f117a642085e9104d2e8e42085e78bce20da5cec837078e20fa54fc269153d2e6e43b81a500592e1e3118c53126102ae1d080ab073902be00c80ae935b25044d64b83990a20aa4c4c2e313112df60d085c2943b06a450e4b6f8d220bd20cfc19f0b7d2d9631b802d0d76089c2df4b6385c21702111c39f04460e8a2f3c5e7107d09be197826f073525460aa895096bb305c17f4b5782920e025aaccaf066a086c182416782ce040c08384d08dff1dac37f493d8d2a24f43614b4394720c125a0c1f70c4218020f9c1f306092cee1b18924966b18ec5944b3385062762596c6950d8e23ac4c8496b83fa25aa594c695174506c611481b0963f07dc57b860491db1a544764af985062eea577c11907012b9639580d719ce2fc4007472b806e00e439546078856141c326860689531054209844909512b7e25e82a28dff0b1c37f4925924a1b12543ca870d512b0614786e485ef07fc5608c510c9600f406b830505ee2d9a560c64d03fa3142205c40b005925b6317896c957306841d94ab796ce2da415781a900ee00b254ec62315f2014e2e180530b7d21ae2f08b2c8b970a0c16385cb10d51cae215872a952b1b1c36183590c76273a435c69505060d8c163886a93b71a7414589da848f079c0f1824703952a4615681a919b52a3636982750c36193433e45cb8b962c2a53ec44d095129b613b81a51265298e1ee802c945f183c0c88878941b2a9c50640e180120382514c5eb17ed0df61a0837c93d70b846224635895627aa223cc4b088d18ce36686350a9618ca3d2c6d10f49283634c8b5c81c33034070491d8d3a24724fbc12f18fd16260858c3284bb0a5412e41bd8b4206f207dc58901f506e62ef81b8930b00ac4c249eb8d2e30924f1c285163d271e29f8ae8817709dc05d49b5850a31da4c5c69918cd25f62658b6e92a70edc5a1494184562d52499c2e3178124c631185be837b19040de85d0925718fc42646c986ca1924364492180822222449c6230b7a224c2df491d86be252c5068c8e92131a144dd84a491a71d1c59d8a628feb06845b242d586be0b523a4c7490fe9224e64b887584a205fc30242d5861e0a1416a486d85162bc406d486b8e6228ca16ac2d500c6219e5488a32891f123c01982688103014407e80809033114c2258684900b27dc53e4801831217d23f4c0b9181d1f6e01c8ac08483090435247c381c600b23d5c92305811e2640789908eff002c04a477d859220aa3b3c1a504591ba63bb82f48cbf0a2c34c830f17120d6c62045f586fe0e0411881130dd115f621d8cf2879b167c1e6435390ce08741a9412b825604d405a447f85ba32d2205c42510d907e613b839a835f1a6464c41378d322ae2067c2e30745001e047800e800b001409b883e800b001442081af104a033c2be81370be617d441e80070c12216431585430cbe277c271883903f220bc34e863d099a13442058a7508fe227c28541f98a8607e459a465f9056210436d88330ece197c417476790b2150c358c8690d71001e2fa857d000a014c00386b10a7a135462c8c63084a3332358c1af104a17d4536883c800f17d40028841019e15f436d88330ece0c2435880068beb001442080cf0afa17d442c862b105615a46388909105e20cc32fc30b000d17d62be8537000a210406781370be6014c32f86bb15120c2460980071065164e5e284a908e217fa1d7c24d0302072a0d7c137000a17d42f9857d075e164c17180190efa04dc00285f30bea15f41d7859305c6006406780530efe341c420863d05c6006429e854110d6223c13b8197035e003c417808f0166263445384a9081e0fac42a89210f011df631488590a861df23bfc6bb0666223c1a384250a1e33345e580b28efb056c05b80b500f203f445384a90a1e142c1a88b288cd31a744f145938da2058455b447f8bb211fa1d7c0cf0afa04dc00285f3108220cc33483090b261b6c00388690d61001e31e8599105620bc34e835f050a252c40e881b0ec2247c3988775118a1e041d78c9105e6))) (q (ReplayFast.packedGroup 6 0x1aa45658775050a12fc02e878b018e0474627417986d60db40bc8bac989f04dc4c58c4f02f12f4e4058699062a1aa42768bd298a7202c34c83150d521494565843f0eea0a146298c6298cf293c09b423b8d320c5414282f5136a08ec5274c6398721e2a62bc5ed16e5314e2798a0902da26d261cc215187205ba628c3e112111aae16586ab14e5313e01780c68b4b1d3c444443d80ae0a9c0c2805282df16940b7443b887a10ec3564c478da22792124c2750da605845c383a312820922189c31311112dee42384cd09a61fdc00d800f005a0fcc62349f3800e0152231c3f108bf117c23184f6920b188c4438bcb14de1ad423085ef12091ac635886b4891b003423b4365844e12320dcc1b90c920d945bd48738c2a21cc4f942c191d62fba04dc2c101361322625c49d07ba105a0bfc9310c4621d42de895307ba0f4c01d817f08ed311e225840e85f71344266807910b20bea622c07b12412d865a387de8c9f2d843274c4382b22f8a23bc6010c0a11dc21648cb9196193a567c1d700a920164028a7c90e7212c4ad447590e619c4285850f08ea00f2439c0d710e5248615881a9159e0aba000c06900022482620c41b09ed30f64b3834912ce06a461e82b2987f0f642e14c3d92ce06a42a886370996170a4cdc51919811906320892a928b095c65948f382b200f22edc5db12890e1e1c3825b0d010d9e1b3899a82af0fcc1fa8019011e02cc05a81d702ae0664479803c95df0d9c5774b7f96fe1aa2566c3f307a22b325f2c6d304fa128c5f249a18a4a268251dca3b18012be66008ac291530a0c4548af88cdb0564369866d09422f8a61bc56f0ae200f261ac27b18012c9e36f8413032216d250cc8d70c8e2c9a45ec6cd117922ce0c485b09117191c44548ad8aca0d9c36346b982c21b4c45946878ab616522e6cc0109ad129e437868f12510b4e31e85e305a502ee35c80bb16a111be34785cd057d01ce253803908de01ca169c2d305060d8c0dd886f124a1db434388ac90a728644294c338d3a20ba11bc467046e1c2a599c1a50a952c960f6817a96330a2402e82a4946f28dc2d785ad03122cca563caf71155049608f8125192128be60084cc906b2b2c2edcac7026d073e2688a4300dd008e01181ce8b0f0b1c58c40d38b3220d2066c6990b0d01d62ed8a2e801f01d40074095819a003a041c0d3001d01ae035800e80a30144007400b8016020a004c0090129205e40b891691e301e42a488f0957b057c55e425983fa09620c1c1a1030501c63fa8071055d08960b0858e8437042c4b3853d00ea086c592410788a60e7c1ce8107044a00b2606c51918192d1e14185990592177c5034a638bbe06ec3a187690fbe206c0e881230372298c1354b1996322d1a613c2cd0506309a4fdc81b0d8d21a635c833b10d227ea35cc6b90aa226a2616c69b0791309e0c78c2491ab23541504c2594660c7c4d94c198212089c155834c84a7094c0e44b3b8c7a2cea52dc36914b511ee23d84de86b70d6c3d0405580aa003a477c8ef0d6903f619c8b31060a014407e8b24970f058436983a492db17ac4b64b5b88a62d6a31ac62314de2e1c31a4b5996b213e253fc5bd07ae00b243ec27f0cfd18d631a86ba840329fc3118b51110e21f4086820080e301c400746398c72044a608c081055d303e6098a709387113c4e14b338dc20f0443047a185162bc44e9460f8c0211dc30243c9966623a20b9c59907860f2448f84ab0d36231431e87810e621b0c0b9881b0ef628fc27b804908be1e8228ec1730bb6166428e8521039e2bf460785b0839f176c517860f039d303e0b982830f7d30362ae893a96b72d6c60881010059302660b8300980f07fc1824ac98a322b244c34a058b3e28125fdcca710852fde6008c34915716fc2de81a911552fce03e854909a12b164128ac510712fb61ba82fe97d70b744e68b4b07cd2f8e60b837507412f4e41c851f10750a0649e8842843308641404975803225d24ffc9ff1501279e2558bce811f0fcc04748818312000444082a101e6279a5b1c5ef16c5090e36182430d8d22ce17188b28a9b1d3437080c311110cf62f788d083b3076431b854d067a1ae25e5c6230d6a16f4477c44f11dd2eee35c854d13512ce622884cc906b20d42e84b25867230645b84b1b911a1ce458d4a7f8672221a53ec55d14f1298e46b864708c617524e1c62314fd264e27e84350d4925d625185f10829253e13e85f112e9243e2ad8a7291f71c5c404890e917b151c5c9487986c60b1c14180dc90cf128c207482d804e07dc19544dd8c4e2faa047c01905c2024404784dd001d1e3e1848b2e8c6b113c1598cb90996154a230c941021a170c22783b7180e00b2001c6970006010431a8a3f08c2106a3c4cabb0f111bfe44688f48d5720743b589f08c7f04045a14131860a0bfc0988b248c1b1fdc0164587861e1aaa254c1bb07de18fc2ea449391d20d8c37f881c883b215441686c487cf0f9c01644138c1a253a208c3ed07de213a0e7c8790cae22f410681cf0f7d0f3e2b78c2c83b31adc35a833b0a95037618f88668177250459c407794da298a036c2e300322eec0f2404f809e0b8c00c80b3131201b40aa807701760f3c3c784de817701dc0278c2c80ef02ec00c8077095211e203bc04f1312055400c82e3016601b41e7878f00320b8c027898902aa) (q (ReplayFast.packedGroup 6 0x1c6239fc86108b51c661fb8b3e8b7316e41f08bea8d970b4443746ab911e316a01cc039006e0fe400681ca8d3f2c1c2bb469980f6259c35982b48d0f06ec34142b585c20ad2317c6af15d2216222cc07b05c2069c158443187c218ba0dac80308621164273886103691a0e47a89231615039607283808c5b01f4316802c8d0330642e146698bd6292a317c62f0b89014e0cc80528a372d9c33840f781ee14c227fc4ff09f6282428d87028c731df4413461983422b6a2e5cb470ed1169651c86008a9b0c745ab44a790fe216c2534469858e28cc3b585ca8897300459c802c887b207434787e088770f8460b4435865a2fb2206c83f0b3220bc419886d104d0ff6145882e87df17c420643c7905e20fc1b6c59913b50dae4228841107e209c31e81bb06d22ffa1a0c155012202c217cc1d705af001c058426183ae0aba10cc245043109761a1837d132d08c60b08231169108ee5a58a908463128c5f38249186d08be2f58bf483c30b740f085ed034e0d0443b42178d2e14644c386a909ee13e410b843501d21f12111c28d158108560ff81f701060324211802c82d7187436788851056088c0b582150d6d088e30e86cf110a20fc35a88871796223c2f68445138505ae30e86cf106e1adc36789e510720f1c2cc861d110a20ac199882f12020a1441d84ab0d3e088c0b5827d0e2e209c3e9892e8447223c367844b13c105ae199882f111e240441d869f0d9e279441c84ab0c3a22144158285085e0c242ee83c70b32320c31d86690e2e1a4c3ef87d30e6e222c2e785d10b620fb40b5819113d2153453382f4842b223c367861d093e28a441f8215104e17c45a64215831e166436789e51072240441d84ab066620bc14283090d3a1c5c3ae82c90541082e12a806c840f151454141d384fa074a0f0c1a70559074e1718bb2832b17bc5fa418b812a00b20c3cc2f00f22fda0bfc1930b6105e62f688ce82df01ec5db81a3185d05b61e884cc824b24c409286390c4616f443a817f0886325c4b38d02824b2a740e940f9843a152a075cb5f04cd031e00784d080a70b7446f404b80961494291870680971aa435283230c2a1c1a002c02d180222ea000c80b000a2b2c34c83150d5210fc000821502de1dd4142883306be04dc4c5816d01d61c1c3f380530f1613cc0254053842a1862002c16f000a00043ba880b0d320c5456586a9042a10fc0298369026e05b4542880b15961a6418a86a9087e000410a8703050a30e4629804b0f15014e0b788410eea1d7c34c83150d420a1414a82ed01c614ac07588ff107a0bd416286d302c20d64111404b8002202c56582150d320c54354843f0e0e1d4c375872f0eea0a14444804b018e00bc08e8c66800b05bc420880b000a2b2c34c83150d5210fc0008285104a274441e84ed1346014c61c878b0002202c5658699062a1aa421f82150dd61cbc3ba829505da250c02580c714a604943554053852a07345514005800205bc34c8315050a001407c8825101606140c7883f0ebe243416b8ad1133205e44a386ad0a4620ec30d805282f3063c0c585791016291450285310f8a1ab207cc8250596202c18a8699050a000407c80050ebe20944cc8ad10546018c41c877512860da409b816d040e05e452886ac82f3209c13e86d3030a18245b98be5003a07845ca811102f218542df883e82f31bac3818c390e5e1b943c584b1018d00162ec80f900021dd43ea8699062a0a144128005107605e441385ed0be220fc41b8191031228142cc878b122628244f485a482f30004002883b0bb21d7c4058699062a0a140c782d7107e266456885eb02f220dc21d852300221ab421c8435030e0fbc2b1864708d21e6c2024187800200143af8285062a063c41f880b0d3220ec16b899915a205e429186ad0c1206142e189530316061c50286e50e9e1dd444480c10dc217ac41b80110bb21b4c5338a03109e04dc11782310c9207a401e81d50c0605643a08667111a1a1c3654179940a291207cc6d3093603e401c800102de202c34c831515961aa4304843f042a001441d85250f8a302c0c7868104fa209a07cc49b0da6202c34c831515961aa430485130cf611f42c640f582c22e1c24d89bb0d0626f44a080f880031d7c1428315054e05bc405869915961aa421f80f50002168c3e2880b050a1dd41b48a6880031d7c1428315054e202c34c86a901ea257400084bf008a05e4051806882f3202c34c83150d522b2c21f8775050a1c6438f87290dd6082c53482f906da13cc06340018ebe0a1418a82a710161a6435480f5159610fc3c5800100b220fc5828bb480030a143af8315054e20fc4058699062a1aa407a8acb087e1dd4142843707fa1bac383872f0e3e1d4c00088890a3e0daa0b7c7750ebe202c34c8315050a2b2c3548aa5087e05e425b81950a4a05bc4ae82a70dd61c1c38f8753014600020b7c1950eea202c18a86510d322a943548acb087e14943838753047613cc39f82850f1609740b7419590162b2c304860b0d320c54354851302f212dc3af8285107620fc21e8a4882f3202c328883904c21d2c394869904c62f4c18a86a915961dd43af828504ba065415384bf00ba0dac3c5817905e906564058acb0c161a6418a86a9087e2a943ba82850dd61c1c61c872f0e7e1d4c3c581950476012c0b68ca086d7202c34c8263062a) (ReplayFast.packedGroup 6 0x20ea29dc53b107514fe29f883a8a87150c41d45058a0a20ea065c0cb10750346068883a81af035c41d453d8a7a20ea2a0c541107515d62ba883a8adb15b441d456b8ad620ea2b4c569107514e629c883a8a6f14dc41d45358a6a20ea299c533107510a6214883a8ae715cc41d442b885620ea212c42510752256350896f134520a6328884487ab177c1ea42c987520b22234c36308d1055e17081568f731a2c4de41b786de06da039c97d00e51cae34b8ac88007147c00144d38d36134a343c2cd0d0d03d636980f48e531a5c4cd46f180522af2355c5ed173519ce01586aa8c0f1a6c45640778bde01da254c5e3095117d60158b54820f250408345cb8bde29b21cac2dd072909be1b9826e8a23153c45d41138c4e044a283c51110751246420883d10d620da205c69d0d8d05c64148b83105e20f441588330d3a27541858493124e206c41187750dea3244179854d06fe011c10281710be90e0e00387b886af0c2c672432194e6000440d42f78332338a024c37b12de194441e88431072149c024882f17f6257c1af830f0e8e119c32485810ac2203c40488150e161dac3b986f50eaa0ff406d838314ca0bca024c839107a330c421837b12de194417b883b11ea157425582ed0a4e0dec40e881b10161dec3548b8f042e13e4184832102a6166405c83010dbe1cc4338872900920314088837685ef20f442188390a4e25bc17b812d0d522024446840b06ae102459a440b8ab6141c3038a950d8e07f4655867285ef0bdc20586071956075c4f9440b85ee0d5c2e58c0b179a1caa1abc895092232b420586f1179a0d5c1804491975620340ff8b4101a2124418246f1995a102c5e683570de122562e582f7179a102c288842519fa2d9c378440b81a2102c65546f1914e19c444a86f100791cae57280d70e561bc24dfc36704861c2a4dec4f709fa047c5ed49a5883213ea330c66116f10b3e1678832933309a43728758831718040c585fe8f7301ac02a440b8f72102a378c139026a1444378805492df1a544214661908e113c4b78bb713d62d9c330472d8dae01ca28bc28b15e22462188c311074513fe27f851709f51c6e2af8954863b004455042c78e36022a020c69b05060b1c4748493185a249c40e881b02ea1d843bd84f909ee011c08d83b10dca1cb4020831d018911c623e84710b1d21262298b388c1b17fc42484230c190d5e08683568dd32694016416d850a030439886e882cf259c0b640af959a01bc00380af00aa049c0b3499384f208b24c5ca1b0dbd0c7618e82a292f321845c044778c3618044a685ff08d61102021c04308ed25be03d8c8a92a71aec17f81f712cd25462e885d50b3e0fc24a3c489151d154619682b3055e0b740d640e18aa2038249bc623091a068468183e114dd24be02b82b4884f07dc1edc1310c010856600816d82da0f6a063c16d018d05e613e8178831707f40fb8215007a1084213818a92471844431490d84fa0b741ce49018c2a2182225c5450056112c65884cc9147228c06342ab8556134247fc161040e2d2c57a48df8b5e233e14e86a6919309f45c348a18eaa09a243fc5a10dc902b6171806b0159170616e85c087b7133426883db19a9216e291885a90db0f8460b898090bb1344266807907c22d923ddc7bb01b5216e34b87bd101e264a1b0c1c106c20aea416c72301151e9e1418ad28d3f00d43ad464f8bd60f7c2518629082e069400d46299802291a2e5c2f71959164e17189be8b0f09f45084577942a21e227ac3630b0d134e45689690e1511de01f82bc88eb042c2cb4255807a126c2b78be684a7002c00341c7838e07241298255139d010602080e7018901ce4ff844900e511ce2cc86ee8107020c18041b78c8a06dc492445d88ba1c2c3d343d58b322d8449443b98506172c437424d91b225320e2c24d03890c46188839e872f25bc354436b80ba019442e41f39712197c40784f50e61045e08b8343188e31ca0c0c36b105d03f61a18c4713ca22740c081f318b2259c0fb8c2301fa0e3410d88f883e7279431188590c52273403e8beb071a2cc451c8b70830314f44cb80d108e9045e623889d0ff2037e4f2862f022e06044b3854f0a7a1acc0f980df192907ce0fb89c5105a11dc213864e822f27943178c4703e6316419989670a9e14f424681f7022e01bc00382ff07220e34058411787a20fcc1db84d30b261a7c08b840e83e7216c417418193ca18bc6238c5919b2037e17189e501be1aec26684d1072e223c1ea83e1088601bc3028875030217cc0ef40df85c607cc62389e50aa2259c2a7848d0d6609dc06f84cb00de0edc1dc803d0aee31bc12881f908e6029c26f43b98122254409c83b909bd0ede1fb897881bf09dc17184d30682037c4f983d9076e181443a85f3075e077a42dc2ed03e6311c42d82e300321f9c42c886d10fd22160378007016521fe4cb88bb111d21b62a7848d0b2621b426980b307a2001a436c06f07e624da42dcc4715451f9e03c87e683e714f44e38ce1132e109444740e18a9e259c29e8c1301c207ca246c54f12ce14f40fa848c893f17c424f84168fcf0b8c5e147e18c7623223d6c1cb075e1934300412f824e04bc05a42c9831e0a0c16482a10f5a1d7c30b8a628f3731ac24d84a1188600f206cc5df01b2298a3becbfd0d891d0632486c48e330dbc45043b98772))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc07f882b050608a4369850106aa20e413e8b87128205840f38837068e25bc30486750ad212ac2cc85dd0fb90d560b08207092e00b2114c2c50c7206bc01b80ff170609f40f383bd154e08a43698161170e1404103894113da00b21a3c27d117e1b3c1a34229835e03fc1de8037058a18e45c1827d03ce2a9c1aa884312de20f4304861f1356056c03c8a6509ae144c29f86a50aba29620f3c0190be22e5c11481e686ab242c26641af93e620aa07fcb83035e00dc07f8aa701be31f207fc037107e166407f410f8faa043a165c81d10361f5c087c80b119e16d207fc037035e2e8c41b8841107e182431c81cd170616b43e987d90faa223440887ed021e0b2c41e80ff18f90b2e420882b06f6122c270865d1072037c4b78843086e054c44a870081ff058431580fe821f043c4b78718821f043c30486450e32207c3f889170cae20f412d86d113be28420d7c037170606bc5448c7c835f2e0c31c8037107e31f4420882b058a21644ef87e710720b2c2a181ae8597043c41e828304e312ac2ae822b8b3218f44f741af8fce056c00c806b131229144fb84d90a15043e34e869b105e21644ef815b0a8601aa083c7d51016237a035c0d1180e043c035842b0a1d03fe2a586d10bc61bc4226802c816f00644c48659016e00f4129810908fd00de30d882b059620945c1803702b62bda01bc623006e1b54421896f1056136c3048b83058a03fc40d880b00021a9c4178309137503fe31180370daa20f4421896f108220ac14184db0c722e0c162899d01fe09c401e81af020e0e7c11583690f4a20ba115c83d0d8e156c2ae8af70196142a0d7c60906b2126436386c5116e20bc2ae86450e0a213418a8acb035e20d457b872f0e9a203c52780e30ec2287c15340ff907a25bc1d283a3128208ac1ac84990d8e0d542ad855d01fe142a01bc623108625bc420882b0596209426d86090c722e0c1628161006e00f41388589103626541cd8359155d26561628b830c1220ac311896f10860b2c412816109b600dc01e863904e2162440d8841132a2ac4417499597061e961988af68b13202c00086a7105e0c241b9839a806f2bdc5c182c510560b2c41281610c72136c01b8c370cb216241a04659812226222b7c0190bde105a280c2770456284226dc61b0c722e0c162850110560b2c41284db106e17bc5fa88390c4615e4304896f10861b545d08809111a2bdc0ad856f0d8e29cc1ac882f06620e7a2b7c55b0aba10a44dc810b0a11136e41582cb0c36210428085790c122e0c1628af70c4625bc42186d509b6156c2ae84290a0e040428444db8916038c22b837b09b619142b7895b1012204c44687cf133a164e0a685848adf144c28c842903de143c63289b089b7303449d86c30852144c40d800103de20ba24bc02709b511e600c85ef092e26e423c89948a032bdc41e861b10821824013850104b62e0c41e87a5108625bc41582cb104a058422b856f0c7a164c1b783710e1e1e34528818710722fbc40887f10cae178427545938d8a23b440f85130fe2163c24086588a0320ac16588250c722e0c28086d1068f0d1c2c94501858a2e0c014882b059620940b08a6501c60a0c30d88410c1218e40e6837b12de210c28085d90bde20dc31e86c5103a206c40f876b123e202c3f88aa50cae195424387010382175416183eb010a15bc26f4501858a2e0c014882b059620940b08a650c7200ec2b7816100da20dc2f0863d0d8a14044764a6586b20da41cd8c17105d298e0168a5381a2142a528ca290ad710a42b585088d830cbc1988bf6880310042ea46bf8ac2157c35f86c10cb608445af869f01d5292e21285089493138441c441395122e0a195c6dd082504be31d832a825702440aa812b025e15d409d42539752094a522c0b7131a143c1a88bc5081d082e0e985f104fa082a2f1c6d10a96165a0f7c0d10a1d02b600c83d3015a01da0c1c5e3104d003e0078bf3030607bc5fb4a3d915a142a519c02b004e155a514c5350a7200b20bcc6d302f126ee24c839e83ab004416881d48d0b1b4c4dd86850932320250ac4e510492526251894894071ec407684c893ff2d2c2508be693e70b2c41249d58ad2274605c850a939f138c41e49c7929a17b413e8c510b79270e42383d9108e2de422784ed197204040d08382937b0abc15981a705d523be2df85bd0f6a23bc22786b315da154a056c15b0159266e41384090376266a4d1cb530d6e1504609499b906609b4492497d87b216f218fc309063e1aec42148818a862202493c3df099a2df43fb8c3d16f600ac27648f1987e003a345c6910d1615745ac86c291031504016483b86ce22dc42647fd909a213c430818914791a5e2ba857300790d5e1b482ed10660d5c3ff41338a1204cc287466990562e0c5c8454d8aba20cc4158b8307920a1c2a6814994121c0a0a1c1490286218a327c77b0eea1ff405f8b6e8c630fc4314c7950f321b840de86ec849b18a4478824c8c53193c31486310cd11a5628f84ab10161dec5c642cd89562bec597426d859a209a058c2e3074a042405840eb81d609b2011c02100450b2634a82c880971a5c0254287850e22023dcc6910f71062e5d5818a8aab009c58f44ed89da15522abc4ed0aad154e2768552885b13b4216450f8a1e20ea284c5091075142e285883a915b32ac41d48a795ce) (q (ReplayFast.packedGroup 6 0xb20bdc283103a206c48f880b154a098c50686a90dbe1c0c14f87930f220adc452868d141606fc2eb412b8216210c420896f00260fec4158283035e18e463e85a3032a18f441c86c3103a206c48f880b00022a941318a0d0dbe1bac381874b0f261edc3c8812b107a149c140829f053a0adc34684ad141606fc0bd85d703da00cc1f842b78f621cc41e684c88257025c2bc84ea821700dc5c182b9111e1aec5c181af01be20e4165883f17060ae44478639035e00dc00982b7107a0064420882b05060b140858543005a09dc1a283470c7a166409585610abe1adc1c88b17105e215434e881d123e1cc460288c4825718e415c8543005a00dc5c182c5035e004c00c827705960d1c3398185107e1664420863d105204ac1aa86890d8620743eb8be886ab00dc5c183c706aa183c01e43998c1e099a1aac543005a00ec133410b8aa6056c08542cb97060ae44478639035e004c16285cb005a056c538810b821626e215cc2cb17060ae40d78639002600dc16280290a220d141cc86ba868f0ebc1dd434580322f1c4c442cb970618e40d7803700260adc41e884110560a0c2a78541089e20e4255869b0aba08ac4bb883e85730ae42a788390a8212ac227802905962e0c31c81af006e004c15b883d0aba25dc1e342cb97060ccc4d442b993c22e0a15bc6d108fe0d144e0849d111d004e00982b7082620f215bc013021e20e40d780df1705099e0fb89c50932141457141f98fd2143a0dec4290931065e41e810f89c220da07bc98301e2167c37240f1930617442e781c1082101362f080c1017e030c43087030c82260c372859f07da173a012ca090dc61b92009c8410c7a20dc42085e1004a144c0d78b8301e20584421896f106e2104415804d00260c94552861306a9004e0d78b83108620ac01b8639058a004c40d8001105e125c26c851f030e20e2009c513035e2e0c0b0884312de00dc31c82c50e321b0c36288550ab60dc441784c106b2043c2bc8097039a0dec07b8012821f0584217852d182e20e4083c1f9030d03de292849680271c0456b88610cb61bec42687ef0026158c3ce8405098614c2026c025035e2e0c07881610af2210c4b78837108220ac1418639039a0dec41f860b032e25c432a829f053a0c9419387ef0fda1fac3f887d7021e041c4468a2d077e0f14346859d0d861b1407b870309e20ae402686e4832f210c305851312de20dc2408483090e065c0de832710c208cc20182ca84671c64361845b0d8906f635389731012223438c86c501d60dc434f4197908625bc552834710110096078884312de20dc420882b050618e40e68b8306f6065c2418487004a20fc2f3860b0d4a23b4407881106de0dc43eb87610fe200d438586570eb6099c0108203064a083459382a7077a2a9c02b85cc804b21042f08841037a121c241884312de20ac14182330d860a0440e881b064a0c9c48f877b0e0600944c18a050f4628246204233908206f424384831056210c4b78565046610043ef87e31016207c55289a10e321cfc3624233856e07044768b29109a184c1938860837b20ac42187c1105e06bc5c180370c720b1424b41979056210c0d78b8301e225bc41b8841006e18e416285e10f8220bc0b081cd06f60904305883f092e06f40cb881b103e202c3f88aad0d51065e38c86c30aca158c0cb41bd84821f0441786130c220a0c1bd835909321b145948457103a206c40f83270ed6247c3bd87f10e06009432d87a30e0208cc16181bd140a2824372841b008e13f226cc277065e07dc3b3449782c20e5c24c8497065e07e224bc161145211342128c1700d600b2226c251007a15b428443978852155452841978482184c3088035109a1d6c4308267064e0e5c32d40f192de20dc420882b050600dc0d78b830c720b1441e80f1032e156c2b0855f14621134426836f0e3220743b5891f0bc207041618a2b0ba911365c180371056210c41e8639035e25bc16280f1032e1574518855b108220dc24584970a2614ac293852910c220e41928aa50c2620244b8888d0bb22e8c42a844d105d125e5c180371056210c41e8639035e0dec4b782c501e2065c5188841106e122c0e685e1048218443098861064e2254594881110121fc444686be832f210441b883d0916210c4b7814d09ae144c29385291072065c4308aa51012223431e86c2832f210441b883d0916210c4b784d91036207c00087f1105e125c31e87f30cb620fc12d8a43099a13441f0807900de00b460b819689b31c644ce892b0d85135e0a6858511861f2c3e486450c86202c4468aa512b62674491414d912a14ac49c40f18daa20f441b8841027a0534078858109ad053641e88431082025c1bd84d90afe15842af814d0c8a0dbc47686110c26275a26cc6d5107a20dc420813d0b06135e4b7863d05021b0c184881f074a1fc412d886a85af25f44b0806f05ad125e42085e1106d11fe3688a110d7a09dc2a544798bfe2d04212802c889b25f44b08a3c86ab25c44048481068f223444f858e845311e405b40ff93a2250a01bc229107a2e0c31c81af01fe0b1401b827d03ce20dc5248b830c7206bc07f8347045220f4421882b12de0b1401b827d03ce182430f89ab02b601e45328355165a1b1c1848315103620bc618853f00d50d562ad855d0a7e2efc2844229835e0b145c18639006e) (ReplayFast.packedGroup 6 0x4dc05d815d001602ec006883d096e04162ae8833105e0d7c415830b0d361ffc0828805103a206c41184930ed6193c37a803f00d2289c163415d826e14f426884cd152e04ca09bc0bb026e20fc0ae8097001a20f44158837106621a436d861d0016102447a8283103606c42178c1302f607dc2cc85dd043b281c4328827030a264a0d8c00b106620ac47a88230dea0a0c40e876106361a6c25b85990a99057600687f8826f003429e81370aea1a5c29e886903fa1b6c14e861d084a3052082c8330cd21bfc3ae407f884a143c009c01301ae302a03cca75060900362a3800d00fe01e436684a30b2e057445f86b480f301fc006854709a213341e8806f00f21444016810510b207d430286010c1e10b42b4850b0fb631a2082c869117618bc60a407f801a02ec2a38833105601fc41784d1099a01e44cb8859069a259410e81af1486180430786050c7610b44ea891c80ff151c17d84d1099a01fc03c806f020a0f920d7ca970c09059e2b48136820b07fc225407f899a21741f085b7182900362a3800d00fe1b342518a810b2e0414509407f801a02ec2a3883308122094420882b13fa009c417830b0132226a013ca75004e042419d807f02cd009e4cb8c07004e059a006c8bd0a8e02ec20489fd056a13340068a4307c229c431182cb02f50036266869b00ae02ec4158841104a20cc173800b001a1aec1848109013219a45d28607116e1d7c1f28785035e2592006c83f105600740058b45001a06c42f983b9048e209a165c21d0c0a183c21642b58a8e27f42b48a750a15097e41284e71079086e34084d482c7228c01640bb8176151c5bc80bb0a8e058c063821b06920d2c002421b932e01f415982af03320baa0b1c0bb0a8e086c15389fd00fa265c42c833915e6306426688a3152e17fc46587db02c611c205dc21b0db602ea10dc0bb106622f441e821b00f62de4289853d12ce1acc34c869b11ea1574413881d10361dac3bd825f01b620ba12fc1f70bea04c405c89a51805086e20488bd107a187432882a71066097c412814b056a14f44b3869b11ea1574101881d1036208c3b586f5070a086c1fe83c70d0628144c78687096606fc4cc421b8c3a123405d86b312ce05dc172821b0a190ad646d8d030d760ff441783090d3a29843c287830eea223417a88f50172109428742a7987a29c449b88a315e50a766058c0284bf0b3c4f581de849f0d2415a41df84da20ca0edc161040d06be1848c1306fe0e04217814504bd01a6021806882f700b44b384d102121aea0aac82f07fa2f5a09bca990a1104ae214850881eb0cb415982af05ba2d0a067c02d08ea0aba02dc53514522d2c13d86210b160e9202ac1dd03be17c400e40398a3e279a01bc18b10ad004e0688149101a22b2005c12b0c722e0c009827d006e06bc162816b12de210c02a816111921b4c35c8309001620fc01c8c6b0942126c60b805b0ad21644514853903b5016e41b85dd0b3220ac41780010fbe222c3b483590506025c02d80cf0eee1de439b87d70e621cd440a8913095620e407a802f0c9203c207ac4b1012e03d409b81110aca00f4127860308322a5c57084fa826f2144387882d17bd03d606080bf09e62134356861710c1033e415882f00021f7c4458769192204dc06081e901e2180c324842d0e1e0e9c391885101162f7a02dc4b30186237201cc6b9119209f4605864b128a15c41ba834109be2f9c62683650072199c0ef400b8d721b4c0b0827d0bda315c0bd8a8d01ea302c4a28c370682137c058800b07f101561628b830c7206bc01b8013025605ac421896f106e09f4415883d02aa033c2ec85ed107e166438d829d0042016c0718055133a213443084370c2e06444ab4055806e05245c1801302d6210c0958837105606bc40d8001105e2eac00388ad00aa01bc5244149885617fa071c36f0c9207043be405b912a2024446805b06de1d0202dc895101222344ce82830b32203c39887610fae14ac19380e30e3621343828149077e0a9c43d805b096905263a68a4f08f220bc1b485da804325bc2cc871b10860a0c28c855d14b60524010832713420a0440788090c921cc444684b309622674427884d10a20624384874d03d905262ae8599053a1c6c0a4880f103a1ca44ce824310c505262cc829d0fae052430b81910b5d052614185990e62296c383870302921d4c504864903da06240df8710853b054c42589128293157460686c302922072067c27d019e19fa0a4c91f0b32177430a8731130605220bdc5ed05ad05560b5883d108618ec605864b02160554048882f09320e6c184817b0276035c28c855d050105ee41e88430ab615d428c8280819f05ac421827d105611ac0bd8029092a033c417810b0c76201a067c27d0932201c605866b019d05ee23589090cd617fa095c6391706004c01b81af0416074c1d78600821700045f040b78be2172c117802d02b602da009c10b108606bc31c8013003200dc5c182c50256156c0bd8513053a17bc46888390a4e147c41e849702c224fc4fb850a853b042c63e417b821631f4095810b002600dc0d78639170617bc46888390bde23442e585a3108621044b7801907f620ac162863d0f8220bc0bd86c506b20a7441e86d50aba0a7c0ad8077005a11b415cc425167d0a7e1cf833106890a762f788d10b9600640b08c4b0452))) (q (ReplayFast.packedGroup 6 0x5cc3bb8787103a0bcc1bf894b047a081411b88a0821b18740098c1304e605b205ac40900461874086882f0d3a02d416281df027a150421286bb061205ec36381f9103505ee2ad817e827b18745798d030a860f9a05ac023021a20bc34e883f0b320ff4204800d107202bc41e88330ca2330c270883702f61b1c4ed881d10461dac37a8bbd13e2036c1b081bf010a209c51a82e100321d5c05a813d03fd05ee057883d001a20e46618023021a20bc34e883f0b320ff420488330c3a156c2c0855f0ac205fc0b98af31a061e1c40e8543070a252c016825b0c7631e40a481d7049e169415941738ed61cc46028bbc82e3150403f416d82fe142c0aec543005901062af85610081043630e80130672236c18285430a8233b2069c1d70561010601a81430eb607fa011c0af001a1b6c419883d1072008c31182010d6a20ac289810d05da034c255855d0081043605786db0046188c35a8887021a08040068c9502da0d32011ca31001a20e442080af107a20fc422817b02ba1a6c28a84ab0d8608ac40e881b103e1a2c3eb87b1123e05cc3bd87f1118a1e0426484f71436008c10d80e7075a29520aec17b015e20cc36d812f02ba20bc1af817082bb02bc36d815c82f7211441f8a31001a20e442080af107a20cc36d855b0aba157c2b0812f105605ec417817f0362150c52941b1982602bc36d89a882ff1504525417b8b321a741af894b050a0c2c40e881b103e1cc43eb8761123e1dd43f884ad095e01d446282f3143608e43fe416d844e24120aec6b10a86150460989a8825f2d442a1854117f103e61db803c81a72d4c4d185430c6d030e3af8adf0f1502be05786cd0812187406186b501f214da061c63310560a0c005800d107220cc41f8599165620bc619830b01a612ac398869306b6145c454816d0eee1d940e08c9105e62574061808b149e220c39240f98c6618743668b2b110e1ad407c8965025e152a07cc6cd172603e45dd412f844e183c30284610859034e3668537172502f606b856d0a1502be4208833017a02bc204863d01a620ac005828305a6209c2f7862302ba24c4097881d030a0c244d940d3908218f42048833017a02bc311815d01a6207441781250ed6036c2f78826825f1aec59985be817712741ee80ba817b02f4162883f001a20e44208833015e002c136817b10b206c40ec863d0b321a6c25583fd13b2107205ec83f001a20e44208833017a30cc41783fd0b32226c40e876b123e1cc448c8781095602141f5856909bd02f6204883f001a20e44208833015e21141fd812f0d3612ac31e86c5103a206c40f87d7123e1dec3f885991516038c3c088c513061cc459b851d00460a0c10d817f0aca13dc51f8173075a02f419585ac82ff166438586310e760f0c0bf421b8d36117a0ecc33911b6076415641ff870a2e7c1c041d98346152a0bdc2cf0cde09b205dc42508a902be0068833108202bc311863d017630cc417835f1296207440d87610eea0764415828506160bcc0f48605192e05ea0ecc8410c7a20cc05d882f1296206c3ba881d0f620d7c057800d112617e46198623107206c40d384ab14de0ef464b81d914e2144c2a584c9125e2b120ecc6230c0a07a4417830907fa0bca05dc00d106602bc420863d0c4602ec34d80d3105607640ff881d18a907660ec86230a961acc21341ff8ec2188c538831f182605ec0ff8ac482f729bc0c2893481a70ce410e40af881220fc0068839173a2e8c4208837106618f4123882b01a614dc2b4850b01722474417821b015d034e2cc863d0d3612ac362881d103e1f5c3d8891f0e621fc443d80d305120a6c0c7851d099102be29b80af02f615a4285812b08560cec0fb80d7007a22b417f825718b9091e41f8599108218f40068839173a091c61986c5103a1f5c4ac8609036212ac1fe8730848f0ce410d821d91b6109c2a5421b8c7a1824315895902f61f4c34d889083ff325c1eb85ff04a22cfc5b58007186e11ea0d8c537015e1094681417b8a9615a4057850b084a0344016415d92961b1434d80bb105d04de453850a810707fc04140bb8c460e5c29b80bb089a1094609412f8ad214dc057850b084a03446098996817714dc35d40af8ad214dc284400d815e003405d8623088e253436d40bb801a20f405d882b106602bc31184470db604bc417828506161a741af813714fa206c3ba82f303d21814300860f0cca25f42de83e1085904de05d882b106604bc417830b050a003405784470db6188c29e8a7112ca086c1ec8137104e20cc1af869d01b6266c3b4863b0eea307a09bc6230bda1aac4988961114e21d4285846b18561a5a097c00d015e111c36d8623107a02ec415883302ba0a0c34388270bda24c42de81a507c2259c6074105850a28244f4874f06261c0a070c3eb0fc102be057800d017612dc41e80e100160412070c137017620ac41980af105e0c2c1af869d0a7a134402b80e10ab61b1c40e87610cd1038629e84cd07a21344288850b017231a40288b75019624740fa812e815f04dc05d800d107e20f42888c1310d2057436d869b0aba18740bd86bb03ee03840d8881d1036208c3b586f504061664328883d0aba1a6c4158833001610241418baf07920d845a3821d037e209c2ec8a09015e1d6454f882483631b1c1ac895282bb14f443486db0c3a1aec03f8c12826f) (q (ReplayFast.packedGroup 6 0x82c092801905c60d1c30040d9804e1664581818f01b100260058008818700340138843149a16ca004c83f0b3220e44158009154e030c14181208187009c41c8ac50b3220ac3698283025e209c35c858706b20c24061876901c2015c4c681090546094c3ae8717095615a40b4850681c330a404282bc801320fc2cc8839105604ac07085df104e04845f280090c1212ec2d580f482430034013882b108620cc096812105462a1c3ae84b90e2d048601384c5097a23ea004c00d107e177c41384a30b3220e441588430da62f9413e813d0c1220940318129030a048425584b90ad216342ca89411452056410f816b062a20bc17f838b09320dcc02a83cf0012072a0b5c0270546233435641218bbe209c2cc812082530a943b185b281c30034013812b094620fc2cc88391056210c09483bd0976131c261878b0e2e1f7c404875d16120a94419818f104e253c07083ee82530034013812b094620fc2cc88391056210c094812f104e17c400c8975027a105c1f5812d06a20ed406183e90fbe11442e7863b0bfd04f60928be4825f009c2cc818f14422acc3e984bd0e2d04a6006812b107e20e44158843104a018c5598827025220cc20480dc8253009c25185990da62f944a786090c761f7447384ab07d615a41f784df0b1a165448181290efd04ae141882a824b09f417181e68243003401388391056210c38b88090eba048409686a70b520a82090c0270da62f943048039179e15a42898b4e823714b44394065804e0c9c2978065150d045e19281910f1104360138649047d004e06889ab002503f62b484a3169e163c28586d3106103ee2518b4f0b2e03ec61b40df801a037c42140f5804e1c5c3e9875d10be16ca06fc409184e20ca03cc33100f1009e4b7800d801a2a240134075893200f40ac839e804f009c06f883d00ea15740b6853d09a101d601380df001a227407e82a700ea060206fc02701be00340b5834314e2188c31a81a10352330c16f8cdb04c211142278cee81bf01d4413800d107e05ac42085e901be0ff4417869d01ea18f423940f5801a05ac03a85e91082209c346863d1222226a06fc02700ea003406f812f023604f435788810a860b7c56d819d02e223e206fc027001a20f403a80df198609741be8adb10b2154c624817081bf00342ae869b1072145407a88f901720b7c51f812b0ef60d644fd4027801a05ac013407580ea05ac006407989320e8203ac079001a01d4086811680eb003403c807501be013c66140df907201d40cb4079804e01d6544800c804f01d43118027104e20f4415884100160a0c03c8839192a05d462c869b0aba1384255851511de176431e81bb0d861bbc492881d1036167c1b8876b123e1dec5d385d5147e118c10d80470c5101e60138c95107a01d400680df104a188c1998c5912ce07dc03c84e714ba20da03ac82b004e209c41f818f10821a840058aa3050601d441c81bb0242231443887de80eb20fc413882b108218f41ea4027804e20e441e882b001a002c03a862309c220dc2f785bd12c2138c1e98825000e02b203ac8410c7a0a0c41e883f108a16640b98125105e1a741b4889b124a207440f81bf0fae1d8439887f100ea2894505898a82e71a6c1384027907a20ac420800d13ca05cc06f883f00160a0c08b88450c7a1664013853d0d5e259c34d855d04061b0c115881d1036207c258891f0eea21943f88983030a286c339810503ee20ba013c00d0a22223c41f8841099a134435d83bd004e18244ac882f0fa6223444d417b85be19da0bac623001a046c440854104ce10a42aa41738c46003419e811682e328e40eb81ad005618142a9842a82db00341a1807d0a7a265a06bc69701ad05762558515163504ae0068333130204aa09ec00d066604bc08d85430a8200b40fb8c23060a0e34608412b801a215c61180810aa1035e095850b01ae00f209ac5090a162b5456c4125823600342a1854110b200b40fb83988237003419986bb132e07bc21485fb09322c5a086c00d0a222faa05ac6e10e42213404587a6815f06fc5924023940a21fc3c5400d816a02bc0068023001620cc41e88391056157428a88f50d3612ac14184e309260f2440d868302ea1dec27b8a3f0762011c08d86e70e4a022a011c135016a008c30e80af001a238c1008833107a20e42ae851511ea1a6c255881b0ef613e427b89cf01721064412860515fe1fec0e28c0b0c96049455c83391162083c4a284e1021a20da09ac0b5015e003409e8135107a20e441f855d09560db209ec833107a20e441f882b0aba1a6c2558599079104d605a80af001a20cc41e8839105e157428a869b095623d419c881b0ef6138427c89cf106e02e441288b1180e19c445c8377026a043626f83f3159d02d605a80230c3a02bc006810d027a20ac0058833105e0c2c38685ed12c2224c49885bd12da06140d283d30d562574453875d02da2234487413d8c3a080409285eb0ff6109464b8d03143a057205ac83f001a20e44198409016a20ac0058283027a0434417869d0616102c1ab881d1036208c3b087750dea166449a8a230636250c59b8800821b008c30e817100461874009810d02e631bc45c417398260c0c0fb815d0d7504f605a882b0506002c204883f001a20e4057883d1066008c328855b0abe15840bd8599021a20bc34e87bb0616) (ReplayFast.packedGroup 6 0x32fc1428663101e20240c4821d0ee6017e2588104806320fc2cc81750c16210430a861706f61a8c29281970dbe00c4417828301c60b244138171104a016405784ef0ed2206c0fc8b1d10990166105821f040a1dbc3f1804390362c74173870a8063166400087df10360b9c0868369109a15942054025850a094450489f90e9e099a010c26d001220fc010818f006219440ba812d106620f441584b70bbe010c40e881b10461d8440586f5047e054c44a8991004a1bac2d487570e3e0a84154823505122a4a021c5df0bb220ac41e8833008220bc41380430ab615740c080130a1614fc4d5802d15d609e41ac867d0c760762021c1ef106500c6010818f006220f2020c2d302ea0a14000894b06be29e43b4878508ce29ec06e804313b900c641f8009096e01640ba812d106620ac25b8031103a206c41187610ed6202c37a823f02a62254375871f081219a44e4806880631944419817505ae0b4c01882b513961e2440788150322247c37a810d0e161d541348409164500c6328883302ea185c30a80310ab615740c080130a16144c29f8b09005a203c40a8aeb123e1bd41ac810d01be0102018c6150c2e182416982d70d92079c18f8143109a18ec36f8025029a205424086f5070d009611f8153112a2182010c26d001220fc01085d9107a17742ef8837104e01b44128599105605d4018805f05da039c4c38c0d1862203c32386490b921da440d87610506048c15f870f109a021c012874d03121c44150820903d9017e4158175105e00043b4810b0b922ef2019c32102e900c62ee865102ea16a402f882f01ce00c440788090ec2223433c8118806315740ba851900be185430b85990ca222540cb82b70ed6046440d88210f9e00c40198283015e0872018c65102ea14642ae803112f221342c2809d0f4d00c6018814112f2161208cc1970aba146430a861705ae090c4bc819d109a1f2408c42b78f9a207416b824312f2213408cc1190b09017e000805f1036065c16b8b1106d2213432481d880430024010883e804f009c15b4233804e08ca071c02701c50d1e01387188073009c01c4105804e04120aac02702a90d0e01384d6804b009c012400d801a28ca1a0c02710750cf600689c28677009c4d042cd804e0b3219cc0270d290cce00684ec865700342ab4049801a012218fc027137d0c6e013840c86270034396430b804e11720dbc027036d0bf601386ee83e7009c0f942fb804e118a075c02701d50bd60138b7e85e7009c59042e7804e286216bc027177106e601381b885a7009c1b342cb804e2352163c02716750ad60138852854f009c50242a5801a2fea151c0270f410a760138bd4850300341404243804e090a14dc02708390a660138a0c852f009c543427f804e2492139c02715290906013824084e300341a94263804e098a136c00d18f9099e013888884bb009c4614253804e283a128c027179d093e0138b8e848f009c59b4123804e048a08cc027023109160138aa4847f009c21b423d804e24b211cc027147d08ae0138954844f009c45b421f804e1c4a10ec0270e61082e0138692840b009c3c54201804e1ffa0fcc02711ad07be01388e883cf009c36141d9804e1b120e2c00d0dad070e01384f68363009c36341ad801a1b520c7c00d0db105d60068842828f00342ac411d804e0bca07ac00d069d0086013800d0b32194441e882b108612dc02c80e70aba051c6188987181a1f2c40d880f0c8e192436387d701ea16bc2d68189023a00840ba411d801a009c421898710121ce421983c10e5613fc259811d109d05d60138861031d051e013800d107a166432888430c2a05d440788091026247c44687cf143204340ce802183421c2c3d98021001a009c2ae88430a3211742c2814709d10686013899c833b009c4468197031f26744264175804e003442186150c2e20f428c82ed0ca2225435481970042009c375872f0e0615742cc81750f961f7c40d8a19021a1b1c4bc88b5109905d601387910b321f540ba8a050f160f2c4598a0882eb1dec3af87d50f720a6414b83ab16ed039e0c78013093215cc0ba4059801a009c2cc882b108620bc1428001062a1f7c40d8a19021a2c443878035109a1c743a98059033a1a9c4f18789101e202452787310ee626d407382fc833b009c18a82850c2e065c44a852b10122a1c46a877301ce133a02cc00d004e210c415882f062a017c0cb86a713c61e24407805903221f5c51b41978c2e240202fc027062a0a14295805f150d05b6369816c80db09f403640af85061664381870714121d4c0c480ae831f004c60481818a76187c03f417f80260c0433884990d2e05d6214850680db0b8c0e98acd003201b40e1888482e726ac2a4815f0662049433a41718da6161c0ed8c1682db14cc2b48ac3169e04d20b5c6d301f630845f241698bee04863698c0b0cf619f424d8120827b1b4c09e412f81f630042a2862104f604bc2c58be3181504f607d8c21025f128c51d80fa825304a433d412b8c021f4433e824504fd029e0538c1a825311ac2ff41258da633fc61b407982be01e2090c27500790026006800918f904260138aee81eb0c940c88aba8047009c255802281b3062442740098016003400480d9009220ca06cc009107a20e4087800d1056002441c8cc305060dec421883d107e194406c882704fa)))) (q (q (ReplayFast.packedGroup 6 0x27200ac0650a4e073431e837b012a1fb440d8947068e0054309832516020834165409587f60194293863d0b46202c122806b05321b7c3818791012a027440e891f1306282c10280270b3e0daa04ec34705ae213204ac0190bde0b8c0e6837b005e06841b88701103a207c13f876b0fe206cc15e865b03c60214240819b015a15ba049c10b105d022e415828302ea0004420883d0042065441b81cd0c7a0dec0498841106e178441e848b02ea207440d881f0ed6202c3f8808b112a091424889470e01024e2f0848b0c7a06841a382d703ce0764385857b0d7e09043f686110c26202c44a86de8117267c587407f842203ac32d407980d207dc514406d82c20b8c083406b848a0a64131886080d302f42b5803c80bf0b8c0b084970c4e2bdc514833100d500ce17181610bde08a41a240258ea2254200ac8610e0208cc32d400180160002004c3f3135d00060128015001220ac000883302ea00cc41c84ab08d100ce0ba80330aee01a4413403b8582079a000c01500020094004803b00da2b1430d8b0d04aa0dd402f406d8012005400080410c36302c0368bab185e2fdc3068cd280db302c5a040698a8a1524355405f8ae20564369809117ce164409d84a102020caa020c57102b21b4c1038591186a2f8a01dc0470bd61b4c01d804100be006c1188045182e0e4c40c405f807609342f584a30da6105462583f5065600f413a8078808b1b4c44c81610a0630da020c03b049a1b4c0bc827d129e0cac0af8bc100f10006012865102ea20ac417828500020c543b4878510360104419894b06be3094324837f0426134c3aa80db04d10106417882b0082009400a8009008e0564369817500021da4142857100be2b145f38091008a1644250827d01620caa02fc57102b21b4c10385910a9227d43558826808f056436984a30f2d010601280150af200240ba882b105e0a1400083150f0a206c02380f5106601041af8a790c0e252c41c80dd184a30ec1bf821300ae0614076825b046e1b7c30d8c2f045a148c0f485da808f002400a882b02ea00043b48285008a17b400e404593ea209a01dc4a30da62d242c6815f186e236413a8948804b009402280150012186c00985690a16144c29c8a2908f207dc31d83db060e0c241ac8b2902e900960228025002a002401d8ac50ad21b4c0b08be70b22128424d8a29182e12645204045804a00542bc882b107220bc02080090c3620ac01d86d302ea000440d836903b218ec62b86010bfe1ed464b85c2808305d4000881b0f0a0c54142883300ca0b541af894b02120e041138649029d00ee3698569169e00ec29c88d880771b4c2b48b4f129209ec5144025802a0024299824d09a215a402080250a1200ec0c38ad5033e029c26f40418a6615a409a403b91b2040c33a40258a6615a40e78134803b186c09040158012007401d8aa3105601144178839107a05d427184e1050620dc2f580150082206a00ac8370bd605d441381a105ae06ec032837b0a4e194402087430ed221bc5d3836f0e161c1437c87550e4a00540458a77154212bc023829706120c9401286df0aba216c0f385c70439010629385a30ca2202c3bd88fd06120094255855d042d0096020802504ea1a5a01dc01d007601160248832807700ec00440418c3601041848c17059601fc0c2844f0b8901060098025180e15cc34b87ad0932193412c403b84fa20e441e85ed09c2330c41b82e303a624cc00c817d039600ec05b83dd093d00960098507085207aa00ec00902ea20ac00e8827004a20cc019c1bb09e90096004882b003a2a8c417883d104e002411788370bca0dec41581750b461944073855d0a320a0c012881d10362084273876b123e202c3bd8c310f9e21bc44a8729042e0dc41b787c50d1a10e44458592804b186c0f380450361007641e801d106600cc417818f032a17b430d8a1712fa0f84012403382ea000440d8040803b00cc0ca801c806720f441785ed0c36285c4b0897d07c200cc355855b0aba14fc09b40598a7e00b2022c27306b218ec5a0818b0356241c1988300804b17b430d81290d562584605809519a6024a00ec27d0bda186c50b802512c225f41f087ad182e1aac04a8383060200741c681e4804b186c4e34009804a20ac41f817505060024419840909ea30942e485a903b223ac4e54009804a0084004883f0bba20dc2ef816b104d0096012826c80872d04374402582ea20fc4158025025a19440108009106605d420480df0506038c27a887908d230940df80450322010c2588a090dba1d641348b230f0a202c4c8833b0c2a1b7a021c5330aed00c601d864b0f350096136803100120084415816d107e00940ba81170b320a0c071804312b609444078809096612c43eb876b123e22342d7812305ce0362021c82f02ea144c291852500b2010c4124025804a05d202cc6d303b62b0c60b8124804b16641428001062a2b2c3ef881b0f12203c40482e7021a06440c487d7043a1dcc012857d00bd00c6004802102ea20fc305884102da185430b8609105612dc2cc803100d20a0c0718059101e20243b0876b123e087444682e7096612c4091870b109e1b7c0c48679050d0166369812f05da20fc0ba833b11fa0c240928043104a05c45618af90bee09ec34240438dbe038c141859900b202bc3b487df008501a64158175105e) (q (ReplayFast.packedGroup 6 0x43619b800082170cb4000410983520002083c1a7000104160cc800082070b7400040f785c2000207ac2df0001032e0c78013161a032c1ed86970bfa141a076c00100f6211c0c383e11951032600085eb16c6044c0e380ed12da02ec55c8c0b005a03241c140ed8002186c586811310f901a65148069000101e6009867100f20c12034c0130a1e01a4212851a81d715a428440e780020cb40bf40e191e2000206fc00102c2044c3fa817b05f22bdc53f40d38ace000204cc001034e058404c86250b86112422783d70b1e034c61b81fb05ed037600085ef0b81036600089750be2055a06ac16f0001032e2ff86010256109421484a50881015e330800080ab00045a580d5156a319412b88f2804f0004063827d0da62fcc02b802700aa31944608159040e2faa063c00102c21ae446480c702720de45a584a104922a0a063c00113fe232205ec23b000102ee2f5897e816f29ac08e40b580022874517406d80022de426883130999002e29285230dbe01b40054051800205242ff84250c0202c4016827103ea014415940b18292032c62e88a6815f0df400040ad8002142c2848081019610941ca4061817e1484186806081572de400040a9915e0002053c28b13a62b7415e40a586ba2e1204ec5690af20a6c10082270c7619240a486010bfe1f1c2128429022200f460e81f1145204dc016409980022d2c5d840958b360002015c3e10056189400280011156170c0d385f88127000400e802d035228741f18b6d192500762f580470039022e000802d028e044c50e850b080e2b62043c2ad0001003e0008bf317ee00ac19f81a90da6236413d8c3f045a0ebc649800f0c5a30dc43b84cb11ee23cc60d407f8b720002037c00105be3112036c2930db901ae063800080cb000429d8425026621d415840638a5e0c6447e405d800215a4369816105be016c2c840578002068c0cc8c0102c5009e000827d11fe0b7406a890d11c212842a288490556056447b8c6b172a0152010c53b1175005614a80008017148c29286df13d20082000c001001605d44158833025a2104136863d17061024141846910f213d408581d91652309425f81b3105e02642898185107220941d981ce8017002c00a40218e96099a00bc5350c4a02ea00ac05710720004420826d002a20ac0108017104e060c0138837006605d428f84ab0c7a0a0c0dd81b700ca0bf413f859f0b420dc40318563109a213c035805d101e1ec448f84c907fe1752031c1750a3e18f40f38281007620741928611123e1b7c254870a804f000442080170306209c0108057107209b42d1801510560fec01984ab0c7a05d414181bb036e019417e827f0b3e16841b880270ac61bb44268799014e01aa013c1750a3e12ac31e81e7050200ec40e83250c220dac3818791004d00ce02f8033037a1552019c05f00470cbc4d340178042015c000884104da0054415803310722094037805f158a12ac03181cd0c7a15e40ba837b07f60a0c03280230ac6159403687050e1e213439986fd00d6054400b880f10121c9c1298087014901b60e0836f04fd017e2b48a291496298a019c1cd0042015c41c8001108209b400a882b06f6025c0198283106e017c2f0817500ca18f4255851f0046158c2b2806d103a206c3b0876b123e087440582a713060a645f780b518722c62036c5e10c7a0d1c01a870f109a1d6c035880f10221ec448f87f101ee01fc02e84030991008e0ba851f0956019431e81e7050200ec40e881b064a18443b0821d0e0630e458c802280af0004136801500421b0402b882701260004420863d105601b460082830115024e000884100ae209c00a826d00421b0431e882b0506061c045c1bb04fe0d644d34057802a0084000826d108218f4415828300ae1b040368c0100df189c26c406d89a2290c53a8c07060a334c0fb8bf680af1b040b082e3030e01b413b81a504de0d6424c8c3703b209fc40e81b30ed6077407080a909be31841fb806e80430004420863d1056024c0ba40158116330c0458001002a325441388410c7a06b4010882b05d20a0c0dd827f06b2015c2fc8095062225ec5f883010876280204ac96b03fa092c183897b0745015e4158175000229741ef805714ea1334289829706120c0c10c839c8117000400a8c951082060c413863d0042168c0d6883d105605d414181bb036e09fc1ac8371011620e403284e1037618f404a881d1036247c4058a9b1252091414c859f06d6027204ac63d05ae0254387806b0ea2029e407891f12a1022e00088410306022c2fc80a716b616fc2de87b507c22d72053c4cd10da073a045c82b05060004420817514ba0f7c52380570a260a5c1848327064a02ac242821904820c0c304818b0b860884589401581160054661409d8a4e18f403b86110912090203bc63d0dbe218438180950f22207448f80271306282a00ac83d011620e408782e3107a05d404588390a4e0004420863d035a008441585cb021620bc00a842f0c2200b4476815b06b20a7a00ac17510560004420883d0042022c41c8283002a18f4085882f0b9617bc03282e3012e149c0d6837b013a202444681d9012a0d64430829f064a056c165802d00ee06144db409d80ca149c31e824500d62e8436f8653012a20743b5809d13ae09742af870b03820dbc15d409d8ac204541a140958342) (ReplayFast.packedGroup 6 0x20cc41381b906be0c3c0ef80db0fca1da43b586470eea1e1c0728942800b05d4006800b059e20cc417883f039a00144128041004e15e41af830f0ad200c402288370bba038c0238513054a0bd4323813f0f8d011e0ba8569106620bc1af830f0a1602e432f89430c121dd440d809c808b128c07e85f10a2628a4152862104f2246a020c175107220cc417835f061e1664166851f09562cbc1498291054a257c40788150c8e19242b287b10dea0184387884d109e1cf40cb83c30186132408c80a30425002e0ba80051072009c2bc800d106620bc187883f0b320ff41668569001620dc2ee80e30062010428982a50e8e191c40487c70ee6047c4a1404182ea15a441788330ad603ac2858ad5085602e426f80070cbe0244082860918160142018c175106620bc187820112be206c289877501fd002e25185f112ea006420b83b506a2240c284400582ea00c40068833105e009c06a882506be0c3c41f859902c626ac1fe82cf000a20dc2ee80e3001607cc2b28563109a065c292803d828a0bd2005c83f0bba20cc417835f0b3208041e3822b103a12cc258876b014d00160ba83fd106620bc1af830f094617c4002820304f219fc31d82a5053609fc40d81bf0eea0a9c0054031804e0354091402782ea0034419882f06be0c3c41f8599107a012401388270bbe33dc0dc8031104a2aac63a814b05b21e1c3c282f50fae202c2be8cf4806320bc0ba88270156036c289808c804f20f441f805702ea2094419882f06be0ff41678bc908ca234c3c38783087e185c295876b111a21841b08340801b013c0208053004e00c40068ac5021604940c486d301ea2f9c24d8074801b042c022801b008e128c08586d30312049407d803d0b2a00341fa815f005a113c433404180a6009c0188040804f0154413804f004e20e4255882f00a620fc2cc83fd06d206ec10282a30ed20b141688bdf104a0214118801f01290156027802700a6040c41c86d3018e016c2ad8ac5129e2f945a7845300a9016e0ba84ab107e16641fe821d0f7a147c4178155047218ec3238649017e03044a7884d106e065c2ee823c804f014c0cc8825105e1b4c41f859907fa058c1b48027104e177c0dd86cb0eda1bcc3f189290c7626ac09e88370bee075412d867c804f040c013405382ea013c1bd883f0ca220f428c855d00b60bb40858053107212ac270815d0f5e20243e48ba102a62cbc30b814d01de03cc0748585099208e42d3877b01c6206c0d0830a80a720f42ae883f0b32014c41385df013e18ec032812e813f24440f3406582ea157430489ab0c4230c403e881b04e6066a029c10b00a6059c60583750242049c094405b809e20f42ae805b107212ac1e3405b905e013c41e805b104e0ff40868825026e02ac057844f0665016e0ba882f107e013c41e855d06f607341fe83c706d229cc25984b1103a206c3b5880b1862054c5548317032e1b7c3b886dd037e274c161809f0239013e027806900ca013c41783fd00b6209c41f85df06d2166402e88250d961db43f189290c762b1436984a301f633c4514405b80ca013c369810300b6031c2b4850b149602b46348139022d01960b6804f81ce20f441f8599105e0ff4032883902b60fec02788270bbe06ec098881d1036247c10e880b1252174c25680d30c8e295a0adc10f1071013e0278cc281a705d441f815301a504c60ba883f0b32046c071836916220b5c205870b0dda1e64069880f123e087460288a5118d034e0ba883f00c60c5c36f406587fa20bc41e8065104e04340698824821b05d441f85df01c606ec1b482d10d9609fc3b4876b0c8e1f54405881d031a054c5548b1110c50196081815b0c3e019202fc1ad03160852015c133021a00aa019c03300be04540fb813109b905c6212862505722dac283841f1159032e099830105fe034467640138c362c340cf801300d2032c06b86970a0e1114099416982c62fda070c1070bda06ac21888d900fa050203cc16302e203840848bf680d301a408a807880631b4c0c4810b020600c20b3cb41025e066c03e89aa825f2d0401b8bab0932066c03e8042824714cc07e816680b3060400981330ce20c1406b81f700b101060b980408107042c0bb83750105010602081690da604ba035c19d00d600b40fb81ae8063048c13e807502be26ac018418986e607f40c441b18aca0dc40d8416b81da068a001c00300cd033e5b5816a8003033c00041ad96fa00020d5c8e5000106a6493800080b7016c00041a78c5a000201bc037000106964de800083470cf4000419f91c600020cec8a30001066e2a88000833323fc000405380a600020c9c4590001064630c8000831728740004189962a00020c3cbb1000105fe5bd800082fb2adc000407180e200020bdc1e1000105e6130800082ef10d40004113822600020b8c921000105be563800082d7075c000416397e600020adcbeb0001013e0278000811f023c0004015802a1efa0abc9ad0001054655c8000829f19bc000414d802a0ca20a4c1770001051e4c2800082872f440004141995e000209dc2e5000104e65a58000826f211c000413599b60002099cb67000104b65b480008257273400041298e2a0002091c897000101f603e800080f701ec000412190ae000208ec01505b5046600a8192822f0abc0004067802a019a08ac3350001))) (q (ReplayFast.packedGroup 6 0x3d40c8817d02f2108c004400f800a05d43088613037618f441783fd11361bdc17e881d10360c642cf891f0ef621842ea879505f500361ef80b480170004136800702ea001400585690c7a00cc00b882f07fa04e444d8369030e207440f88ed104e060c3b587f10a2619543658481044a2092005c0050c7a18240198017015204e441381bb001a0b141688087104a042409a4007800200140ba863d04da0dec41e80070aba146460681e70c12184c308881d1036247c3bd80a9104e060c49e8a9b001606a441c400b800a18f4255823901d2053417789e905e2167c14e4007800a05d4000883d000e20e4293863d04da002c49d88ed0ab60d641b4882f02e2032a005c175000a00041368007107220f41fd863d0c12184c30880a9104e060c0dd800b104a0b4400681890d2e035c0b8808b020200540de8506801b20bc1fe85ba80170004136809701ea002c0c4817d0d2e05c2005c175000a149c31e83a9105e0ff444d86f7063201dc40e87030ed61c745ef803f00cd001e000826d07be008452e81a70fee2bda002c8410003003c000800b001a001430d819f161a209c0e4840903be05440dd8011106e179400385ff0c76302c13f81d902221a3c147881d123e03c2003cad5192e2b1461b84df012203e40034011800a003430d819f001e00042f584a312da02ec08980c9026600b41758070801f0004419800b00910006006810b0016001400c86d30002302c0ac866d041e1652000c6d30312186c08585ff168200dc3cd8499071e0e2424d84210001002e006800501c2209c30d894d106e17940078833001605ac0e382eb02a201e441e80130aba1a1c31d868f013d003e006800501c2209c0a188250c36253441b80110bca002c007883d0aba06ec168801d0c76302c0f38083103a30fc3a28b8a803b17fc01b846b0932317c0958042801b05d40058005105e003441c851f003a20cc3a3819f101e258c413401d800a05ec413800b001a20e44178027003a20dc00f81bb142a05d436980f502c20254042809117be09543b4827510161e3c1d24027800a003400cc839107a043c2f5896d022604d4661400d905e00640068833129620743b58833000a067c06d8826803300344198005033e209c31d882f001600640b48163021209c409d401982ea20f40d1855d18ea2092006c82f000a003c03783fd107a0034412401582660c040688081028e00b2009c18f08ed002e002800b002605d40058833105e0d7c18780050c36067c41381df07fa036c0dd827f0ed218ec3ba80b68017039c0ba882f001620e4002817b104e168c32883fd03760da400c885504fe206c168880b0eea20940318a6900ba20f45d087c5085e005200cc0050c36002c31d85ff0852109400c856900ba024c29c80b10a150066661801581ea02f2005c00502da01bc41e800b10490036002817b104e0b440dd837b0ca20da44e9827f0eda1dac32386490de6207430d8b11129a00d441b875b0bca0c72005c0e702ea00140bd882705a206ec1bd8651105e0ff41b489d304fe1da43b6876b0c8e192440587750de6207430d8a691622253413588370bca0752002c175001a20cc41f8599002a209400c802f104e177c67b81b905b2001441c84ab0a3e046c0058363037600c443086df109a134c04487aa801725a4323881d1036247c3bd821b0b9d001641f800d106600bc413800b000a1f9431d8b41004d00be00c800b002a00140068651005e0524013402f82ea073441282ed106620fc2cc88390956147c1678409005e15942b1803901c619240e088ed03b2169c40e87b10ed6026a01cc1750a3e00c4255870f006a21343ad819700722fbc111880f102a0f0c3d886f5099202840ff403182ea0c8c01e402f82ea147c25581ef17ba207440d88230c2e18543d8821d10161dec12386f5051a012c12782390eb62bf437584c90e5e0284062802f03fd009e6008163099a26ac016844316d601aa00cc031001705d400a8825001a20cc41f8651107a052c00c882719ee06e416c800b0a321574204868711ea0bd4348881b10420c8c3bd87cf036a070a00cc175001a20cc00a8825107a052c41f8651039a002c28c855d059e102447a8b9905ea208441186170c2a0c8c3e786f510c2200c1c287570f52139c247401582ea00140068833107e16640138579002a209c2ef8cf70372006441c811b008212ac28f81df08121f9431d8647008e2a9c0228565109a21841278323101e280c17a4047812e0fec02285650e1e1e34275404582ea07bc19c881a8083009c018c0690009006603d80ab185e151408a8157028228e41ed4015804e00140068833107e073406a8069002a15942b1801902ea20e441f8599106e2a9c2ee80e30e1e213439e803102ca2fba018c1750c2e065c1278323101e0b343eb828d023221ea00cc0f701aa128c2f889750032053c20b808f07e626ac1a880cf016500560ba88390a3e12ac0e6859903de2f7440e881b0c2e18543eb821d1016091c146824f01b2005457e88370bba16c2013c005001a20cc005804900f602ac09b8057089e04cc199863f0281002e002800d10660164024400582ea0014413800d1066002c41282d9107e06e40138579105e0d7c18780db06361da43b5880b0eea1e1c40e87471286029427982f2801700140138579105e003441f809702ea) (q (ReplayFast.packedGroup 4 0x61441e81d10e922452004c00102ea001c0068abf001e071c0a883df00110036002800102ea002c0078193032a0034083800710660714204863d03b2206c405806d02d2144c2a2818b00e603340a0882e801b20dc41e80050bc2001c204863d102e0762005c1750002003c003860900222afc005800d01da00ac2fc82eb02de25f4038400b800a00040038833104e09940ef8183001e102431e800b094e1fac24840118c12003c08381930152170c00881750002001400783e1106e18443098007081218f40ec881d1036247c3ba806d0a66132c0d28141061220bc02689428023003c30480a903261fe2007c00104d900361ef860900bd002e1ef8609035a00260c5817e800f00041368007106e00242fc8113003e002c41c84e1107a2b1407a80de801701bc0b4825e8013040c03f883909c220f404c8a14800f0014000817504da037441381bb0306002c003800d1072147c1fd863d00122fbc01d88ed101e158c2b2836f123e0094387400982ea0014000800704da03740c188270016003441c851f09560fec31e86090c2618440078189186e0024412801b05a2004c40e81d900220d641ee849d006e297c2074013800a209c0dd81830ed6247c49485d507d62cf42374011800a18f41a3896903b206c41ac884d00461f0c43040098216) (ReplayFast.packedGroup 3 0xb002200140ba800f0c12041c2e183bd0c22184c00688370bc2002441c80071066102431e81d9103a206c3d8891f10161dec4c1824f0dbe1c0c3cf8a0b0e3a000428f84e500061322000c001001200340078609020e170c64b85ff167e11f4562800d0012325c007810701ee1424002863d000e144c227812d054900360068011800a209c0dd800703be060c41984090c7a0b1c21e81d8801b003c0548609001700140ba800f001220e40038833081218f44768bd90a4e147c4178033107900260ba8001000a003c0038833001600344138abf0306077c13281bb001220dc2fc816f022600a403e8141185e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466075 : (runProg 6 (evenMask 217) (s2466075,get4 s2466075 0) p2466075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h53 h58 h59 h60 h64 h107 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u27 := (R (R (R Z4074 u60 60) u91 91) u124 124)
  have u51 := (R (R (R Z4155 u60 60) u115 115) u124 124)
  have u117 := (R (R (R Z4159 u53 53) u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have good : Claims4 f s2466075 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1051 u69 69),(R u44 Z1804 44),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨(R Z469 u66 66),(R Z1212 u72 72),Z2011,Z2909⟩,⟨(R u70 Z668 70),(R (R Z1477 u89 89) u125 125),Z2304,Z3373⟩,⟨(R u65 Z830 65),(R Z1610 u64 64),(R u44 Z2442 44),Z3613⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3885,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1095 70),(R u117 Z1881 117),(R u117 Z2783 117)⟩,⟨(R u44 Z540 44),(R Z1291 u58 58),Z2051,Z3158⟩,⟨(R u7 Z703 7),Z1496,Z2336,Z3424⟩,⟨Z880,Z1637,(R u57 (R u51 Z2503 51) 57),Z3665⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4162 u60 60) u124 124),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1129 7),(R u70 Z1935 70),(R u51 Z2813 51)⟩,⟨Z596,(R (R u27 Z1347 27) u59 59),Z2126,(R u63 Z3231 63)⟩,⟨Z746,Z1519,Z2363,Z3508⟩,⟨(R u51 (R u27 Z916 27) 51),Z1699,(R (R Z2591 u113 113) u122 122),Z3746⟩⟩,⟨⟨Z434,Z1176,(R u7 Z1973 7),Z2887⟩,⟨(R Z631 u69 69),Z1415,(R u44 Z2234 44),Z3319⟩,⟨Z784,(R u27 Z1539 27),(R u63 Z2392 63),Z3566⟩,⟨Z1000,Z1736,(R u51 Z2653 51),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1065 6),Z1837,Z2753⟩,⟨(R u27 Z480 27),(R u57 Z1226 57),Z2025,(R u57 Z2924 57)⟩,⟨(R u70 Z676 70),Z1481,(R (R Z2323 u105 105) u125 125),Z3380⟩,⟨Z854,Z1618,Z2471,Z3619⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4049,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),(R u117 Z1892 117),(R u117 Z2787 117)⟩,⟨Z555,(R Z1295 u58 58),(R Z2061 u72 72),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u71 Z717 71),Z1502,Z2343,Z3441⟩,⟨Z889,(R u1 Z1644 1),Z2554,Z3690⟩⟩,⟨⟨(R u1 Z385 1),(R u71 Z1144 71),(R u70 Z1944 70),(R u63 (R u51 Z2824 51) 63)⟩,⟨Z609,(R u27 Z1377 27),(R Z2142 u58 58),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z755,Z1525,Z2368,Z3515⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1710,(R u51 Z2601 51),Z3758⟩⟩,⟨⟨(R Z443 u2 2),(R Z1186 u8 8),Z1979,Z2892⟩,⟨(R u6 Z641 6),(R (R Z1425 u91 91) u124 124),(R (R u44 (R Z2247 u43 43) 44) u60 60),Z3324⟩,⟨Z792,(R u63 (R u27 Z1547 27) 63),(R u107 Z2409 107),Z3574⟩,⟨Z1004,(R Z1744 u66 66),Z2660,Z3823⟩⟩⟩,⟨⟨⟨⟨Z161,Z3877,Z161,Z161⟩,(R u6 Z1073 6),Z1848,Z2767⟩,⟨(R u107 Z507 107),(R u57 Z1234 57),(R Z2035 u8 8),(R u57 Z2928 57)⟩,⟨Z686,Z1486,(R (R Z2328 u105 105) u125 125),Z3386⟩,⟨Z863,Z1623,(R Z2484 u108 108),Z3635⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4088,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1113 7),(R u6 Z1909 6),Z2792⟩,⟨(R Z576 u108 108),(R (R Z1319 u89 89) u122 122),(R u57 Z2081 57),Z3199⟩,⟨(R u71 Z726 71),Z1510,Z2351,Z3458⟩,⟨(R Z896 u66 66),(R u1 Z1659 1),(R Z2565 u58 58),Z3710⟩⟩,⟨⟨(R u65 Z399 65),(R u71 Z1152 71),(R u70 Z1950 70),Z2859⟩,⟨Z616,(R u27 Z1383 27),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3306⟩,⟨(R Z763 u8 8),Z1530,Z2374,Z3522⟩,⟨Z973,Z1721,(R (R u51 Z2616 51) u59 59),Z3763⟩⟩,⟨⟨Z453,Z1194,(R u71 Z1994 71),Z2897⟩,⟨(R u6 Z648 6),Z1434,Z2280,Z3333⟩,⟨(R u1 Z804 1),(R u63 (R u27 Z1553 27) 63),(R u107 Z2415 107),Z3582⟩,⟨(R u117 Z1034 117),(R (R Z1768 u3 3) u43 43),Z2692,Z3829⟩⟩⟩,⟨⟨⟨⟨Z187,Z3881,Z187,Z187⟩,(R u70 Z1086 70),Z1852,(R Z2776 u53 53)⟩,⟨Z528,Z1275,Z2043,(R u57 Z3112 57)⟩,⟨(R u7 Z695 7),Z1491,Z2332,Z3412⟩,⟨Z873,Z1629,(R u57 (R u51 Z2490 51) 57),Z3651⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4120 u60 60) u124 124),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),(R u6 Z1921 6),Z2797⟩,⟨Z580,(R u27 Z1328 27),(R u44 Z2118 44),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u71 Z732 71),Z1514,Z2359,Z3481⟩,⟨(R u51 Z905 51),(R u65 Z1679 65),Z2580,Z3733⟩⟩,⟨⟨Z424,Z1158,(R u7 Z1962 7),(R Z2883 u64 64)⟩,⟨Z625,Z1392,(R u107 Z2214 107),(R (R Z3313 u124 124) u127 127)⟩,⟨Z775,Z1534,Z2381,Z3547⟩,⟨Z990,Z1727,Z2647,Z3780⟩⟩,⟨⟨Z460,Z1202,(R u71 Z2002 71),Z2903⟩,⟨Z656,Z1453,Z2299,Z3351⟩,⟨(R u1 Z811 1),(R (R Z1586 u91 91) u127 127),Z2435,Z3595⟩,⟨Z1041,(R (R Z1795 u67 67) u115 115),(R (R Z2698 u115 115) u124 124),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1057,(R u44 Z1810 44),(R (R u117 Z2750 117) u125 125)⟩,⟨(R Z472 u66 66),(R u57 (R u27 Z1220 27) 57),Z2017,Z2910⟩,⟨(R u70 Z670 70),(R Z1478 u125 125),Z2306,Z3375⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1611 u64 64),(R u44 Z2448 44),Z3614⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3886,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1097 70),(R u117 Z1884 117),(R u117 Z2784 117)⟩,⟨(R u44 Z543 44),(R Z1292 u58 58),Z2054,Z3178⟩,⟨(R u7 Z704 7),Z1497,Z2337,Z3425⟩,⟨Z882,Z1638,Z2541,Z3670⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4165 u60 60) u124 124),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1130 7),(R u70 Z1938 70),(R u63 Z2814 63)⟩,⟨Z599,(R (R u27 Z1348 27) u59 59),(R u44 Z2128 44),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z749,Z1520,Z2365,Z3509⟩,⟨Z925,Z1701,(R (R Z2592 u113 113) u122 122),Z3752⟩⟩,⟨⟨Z437,Z1178,(R u7 Z1976 7),Z2888⟩,⟨Z633,Z1418,(R u44 Z2236 44),Z3320⟩,⟨(R Z786 u72 72),(R u63 (R u27 Z1541 27) 63),(R u63 Z2396 63),Z3568⟩,⟨Z1001,(R Z1741 u66 66),(R u51 Z2654 51),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),Z1841,Z2764⟩,⟨(R (R Z496 u3 3) u43 43),(R u57 (R u27 Z1229 27) 57),Z2028,(R u57 Z2925 57)⟩,⟨(R u70 Z677 70),Z1482,(R (R Z2325 u105 105) u125 125),Z3382⟩,⟨Z856,Z1619,Z2476,Z3620⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4060 u60 60) u124 124),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R u117 Z1895 117),(R u117 Z2788 117)⟩,⟨Z565,Z1312,(R u57 Z2070 57),(R Z3182 u64 64)⟩,⟨(R u71 Z720 71),Z1505,Z2345,Z3443⟩,⟨(R Z892 u66 66),(R u1 Z1647 1),Z2557,Z3696⟩⟩,⟨⟨(R u1 Z386 1),(R u71 Z1146 71),(R u70 Z1946 70),(R u117 Z2835 117)⟩,⟨Z610,(R u27 Z1378 27),Z2161,(R u63 (R Z3237 u59 59) 63)⟩,⟨Z758,Z1526,Z2369,Z3517⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),(R Z1715 u2 2),(R u51 Z2607 51),Z3759⟩⟩,⟨⟨Z448,(R Z1187 u8 8),(R u71 Z1988 71),Z2893⟩,⟨(R u6 Z642 6),(R (R Z1426 u91 91) u124 124),(R (R u44 (R Z2248 u43 43) 44) u60 60),Z3325⟩,⟨(R u1 Z795 1),(R u63 Z1549 63),Z2410,Z3575⟩,⟨(R (R Z1027 u5 5) u53 53),Z1746,Z2685,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3878,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1074 6),(R Z1849 u108 108),Z2768⟩,⟨(R u107 Z513 107),(R u57 Z1235 57),Z2038,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u7 Z688 7),Z1487,Z2329,Z3388⟩,⟨(R Z866 u2 2),Z1624,Z2485,Z3642⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z4099 u60 60) u124 124),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1116 7),(R u6 Z1912 6),Z2793⟩,⟨(R Z577 u108 108),(R (R Z1320 u89 89) u122 122),(R u57 Z2083 57),Z3200⟩,⟨(R u71 Z727 71),Z1511,Z2356,Z3472⟩,⟨Z898,Z1661,(R Z2566 u58 58),Z3725⟩⟩,⟨⟨(R u65 Z405 65),(R u71 Z1153 71),(R u70 Z1951 70),Z2871⟩,⟨Z618,Z1386,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3310⟩,⟨Z769,Z1531,Z2377,Z3524⟩,⟨Z975,Z1722,(R (R u51 Z2618 51) u59 59),Z3775⟩⟩,⟨⟨Z454,Z1196,(R u71 Z1997 71),Z2898⟩,⟨(R u6 Z650 6),Z1450,Z2283,Z3335⟩,⟨(R u1 Z806 1),Z1562,(R u107 Z2419 107),Z3589⟩,⟨Z1035,(R u107 Z1774 107),(R (R Z2694 u115 115) u124 124),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3882,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1089 70),(R (R Z1875 u5 5) u53 53),(R u117 Z2780 117)⟩,⟨(R u44 Z531 44),Z1277,Z2045,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u7 Z697 7),Z1492,Z2333,Z3413⟩,⟨Z875,Z1634,(R u57 Z2496 57),Z3652⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4137 u60 60) u124 124),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R u6 Z1923 6),Z2806⟩,⟨Z583,(R (R u27 Z1344 27) u59 59),(R u44 Z2119 44),(R (R Z3209 u122 122) u125 125)⟩,⟨Z735,Z1516,Z2360,Z3488⟩,⟨(R u51 (R u27 Z907 27) 51),(R (R Z1687 u105 105) u113 113),Z2583,Z3735⟩⟩,⟨⟨Z427,Z1163,(R u7 Z1967 7),(R Z2884 u64 64)⟩,⟨(R Z627 u69 69),(R Z1401 u60 60),(R u123 (R u107 Z2215 107) 123),(R (R Z3315 u124 124) u127 127)⟩,⟨Z777,(R u27 Z1535 27),Z2382,Z3550⟩,⟨Z995,Z1730,(R u51 Z2648 51),Z3783⟩⟩,⟨⟨Z463,Z1204,(R u71 Z2003 71),Z2906⟩,⟨(R u70 Z661 70),Z1462,Z2300,Z3352⟩,⟨Z814,Z1587,(R u44 Z2436 44),Z3596⟩,⟨(R u117 Z1043 117),Z1799,(R u117 Z2736 117),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1060 6),Z1822,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨Z474,(R u57 Z1223 57),Z2019,Z2911⟩,⟨(R u70 Z673 70),(R (R Z1479 u89 89) u125 125),Z2311,Z3376⟩,⟨Z845,(R Z1612 u64 64),(R Z2459 u64 64),Z3615⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4029 u60 60) u124 124),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1099 70),(R u117 Z1886 117),(R u117 Z2785 117)⟩,⟨Z548,(R Z1293 u58 58),(R Z2059 u72 72),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u7 Z706 7),Z1499,Z2339,Z3427⟩,⟨Z884,Z1639,Z2548,Z3680⟩⟩,⟨⟨(R u1 Z377 1),(R u71 Z1139 71),(R u70 Z1940 70),(R u63 Z2815 63)⟩,⟨(R Z601 u5 5),Z1375,(R u44 Z2130 44),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z751,Z1522,Z2366,Z3510⟩,⟨(R (R Z947 u67 67) u115 115),Z1705,(R Z2593 u122 122),Z3756⟩⟩,⟨⟨Z440,Z1181,(R u7 Z1977 7),Z2890⟩,⟨(R u6 Z635 6),(R (R Z1423 u91 91) u124 124),(R u44 Z2238 44),Z3321⟩,⟨(R Z787 u72 72),(R u63 Z1543 63),(R u63 Z2398 63),Z3570⟩,⟨Z1002,(R Z1742 u66 66),(R u51 Z2657 51),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),(R Z1846 u108 108),Z2765⟩,⟨Z501,(R u57 (R u27 Z1231 27) 57),(R Z2033 u8 8),(R u57 Z2926 57)⟩,⟨(R u70 Z679 70),Z1484,(R Z2326 u125 125),Z3384⟩,⟨Z858,Z1620,(R Z2482 u108 108),Z3623⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4077,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1105,(R Z1900 u69 69),Z2790⟩,⟨Z574,(R (R Z1317 u89 89) u122 122),(R u57 Z2072 57),(R Z3183 u58 58)⟩,⟨(R u71 Z721 71),Z1508,Z2346,Z3445⟩,⟨(R Z894 u66 66),(R u1 Z1653 1),(R Z2562 u58 58),Z3703⟩⟩,⟨⟨Z391,(R u71 Z1148 71),(R u70 Z1947 70),(R u117 Z2836 117)⟩,⟨Z612,(R u27 Z1380 27),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3304⟩,⟨(R Z760 u8 8),Z1528,Z2371,Z3519⟩,⟨Z951,(R Z1716 u2 2),(R u51 Z2610 51),Z3760⟩⟩,⟨⟨Z450,(R Z1189 u8 8),(R u71 Z1991 71),Z2895⟩,⟨(R u6 Z644 6),Z1428,Z2276,Z3328⟩,⟨(R u1 Z798 1),(R u63 Z1550 63),Z2412,Z3577⟩,⟨(R (R Z1028 u5 5) u53 53),(R u51 Z1749 51),Z2686,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3879,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1076 6),(R Z1850 u108 108),Z2770⟩,⟨(R (R Z521 u67 67) u91 91),Z1269,Z2040,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u7 Z691 7),Z1488,Z2330,Z3390⟩,⟨(R Z868 u2 2),Z1627,(R Z2486 u108 108),Z3644⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4109,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1118 7),(R u6 Z1915 6),Z2794⟩,⟨(R Z578 u108 108),(R Z1321 u122 122),(R Z2086 u43 43),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z729 71),Z1512,Z2357,Z3477⟩,⟨(R u51 Z902 51),(R u65 Z1670 65),(R Z2567 u58 58),Z3727⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u71 Z1155 71),Z1952,(R Z2880 u64 64)⟩,⟨Z619,Z1387,(R (R Z2168 u105 105) u122 122),(R (R Z3311 u124 124) u127 127)⟩,⟨Z771,Z1532,Z2379,Z3545⟩,⟨Z976,Z1724,(R (R u51 Z2619 51) u59 59),Z3776⟩⟩,⟨⟨Z457,Z1198,(R u71 Z1999 71),Z2899⟩,⟨(R u6 Z651 6),Z1451,Z2289,Z3339⟩,⟨(R u1 Z808 1),Z1563,(R u107 Z2421 107),Z3591⟩,⟨(R u117 Z1037 117),(R u107 Z1777 107),(R (R Z2695 u115 115) u124 124),Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3883,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1091 70),(R (R Z1876 u5 5) u53 53),(R u117 Z2781 117)⟩,⟨(R u44 Z534 44),Z1280,Z2048,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u7 Z700 7),Z1493,Z2334,Z3415⟩,⟨Z876,Z1635,(R u57 Z2497 57),Z3654⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4144 u60 60) u124 124),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1126 7),(R u6 Z1924 6),(R u63 (R u51 Z2811 51) 63)⟩,⟨Z584,(R (R u27 Z1345 27) u59 59),(R u44 Z2121 44),(R Z3210 u122 122)⟩,⟨Z739,Z1517,Z2361,Z3491⟩,⟨(R u51 Z911 51),Z1693,(R (R Z2588 u113 113) u122 122),Z3737⟩⟩,⟨⟨Z431,Z1170,(R u7 Z1968 7),(R Z2885 u64 64)⟩,⟨(R Z628 u69 69),Z1412,(R u123 (R u107 Z2216 107) 123),Z3317⟩,⟨Z778,Z1537,(R u63 Z2385 63),Z3563⟩,⟨Z998,Z1731,(R u51 Z2650 51),Z3784⟩⟩,⟨⟨Z466,Z1207,(R u71 Z2004 71),Z2907⟩,⟨(R u70 Z664 70),Z1468,Z2301,Z3353⟩,⟨(R u65 Z821 65),Z1589,Z2437,Z3598⟩,⟨(R u117 Z1045 117),Z1800,(R u117 Z2742 117),Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3868,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1063 6),Z1828,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨(R u27 Z477 27),(R u57 Z1225 57),Z2023,(R u57 Z2923 57)⟩,⟨(R u70 Z674 70),(R (R Z1480 u89 89) u125 125),Z2317,Z3378⟩,⟨Z847,(R Z1613 u64 64),Z2470,Z3616⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4045 u60 60) u124 124),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R u117 Z1890 117),(R u117 Z2786 117)⟩,⟨Z554,(R Z1294 u58 58),(R Z2060 u72 72),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u71 Z714 71),Z1500,Z2341,Z3434⟩,⟨Z886,Z1640,Z2553,Z3689⟩⟩,⟨⟨(R u1 Z379 1),(R u71 Z1142 71),(R u70 Z1941 70),(R u63 (R u51 Z2823 51) 63)⟩,⟨(R Z602 u5 5),(R u27 Z1376 27),(R u44 Z2132 44),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z752,Z1523,Z2367,Z3512⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1707,(R u51 Z2595 51),Z3757⟩⟩,⟨⟨(R Z442 u2 2),(R Z1184 u8 8),(R u7 Z1978 7),Z2891⟩,⟨(R u6 Z638 6),(R (R Z1424 u91 91) u124 124),(R u44 Z2241 44),Z3323⟩,⟨(R Z789 u72 72),(R u63 Z1544 63),(R Z2404 u43 43),Z3572⟩,⟨Z1003,(R Z1743 u66 66),Z2659,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3876,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1071 6),(R Z1847 u108 108),Z2766⟩,⟨(R u107 Z504 107),(R u57 (R u27 Z1232 27) 57),(R Z2034 u8 8),(R u57 Z2927 57)⟩,⟨Z682,Z1485,(R (R Z2327 u105 105) u125 125),Z3385⟩,⟨Z860,Z1621,(R Z2483 u108 108),Z3633⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4087 u60 60) u124 124),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1110,Z1905,Z2791⟩,⟨(R Z575 u108 108),(R (R Z1318 u89 89) u122 122),(R u57 Z2074 57),Z3198⟩,⟨(R u71 Z723 71),Z1509,Z2348,Z3446⟩,⟨(R Z895 u66 66),(R u1 Z1655 1),(R Z2563 u58 58),Z3707⟩⟩,⟨⟨(R u65 Z396 65),(R u71 Z1150 71),(R u70 Z1949 70),(R (R Z2857 u115 115) u127 127)⟩,⟨Z613,(R u27 Z1381 27),(R (R Z2165 u105 105) u108 108),Z3305⟩,⟨(R Z761 u8 8),Z1529,Z2372,Z3521⟩,⟨Z952,Z1720,(R (R u51 Z2615 51) u59 59),Z3762⟩⟩,⟨⟨Z451,Z1191,(R u71 Z1993 71),Z2896⟩,⟨(R u6 Z647 6),Z1431,Z2277,Z3331⟩,⟨(R u1 Z802 1),(R u63 (R u27 Z1552 27) 63),(R u107 Z2413 107),Z3579⟩,⟨Z1031,(R u51 Z1752 51),Z2689,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3880,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1077 6),(R Z1851 u108 108),Z2771⟩,⟨Z527,Z1274,Z2042,(R u57 Z3111 57)⟩,⟨(R u7 Z694 7),Z1490,Z2331,Z3407⟩,⟨Z872,Z1628,(R Z2487 u108 108),Z3645⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4110 u60 60) u124 124),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R u6 Z1920 6),Z2796⟩,⟨(R Z579 u108 108),(R u27 Z1327 27),Z2117,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z730 71),Z1513,Z2358,Z3479⟩,⟨(R u27 Z903 27),(R u65 Z1673 65),Z2579,Z3729⟩⟩,⟨⟨Z421,(R u71 Z1156 71),Z1958,(R Z2881 u64 64)⟩,⟨Z622,Z1389,(R (R Z2169 u108 108) u122 122),(R (R Z3312 u124 124) u127 127)⟩,⟨Z772,Z1533,Z2380,Z3546⟩,⟨Z978,Z1725,(R (R u51 Z2620 51) u59 59),Z3778⟩⟩,⟨⟨Z459,Z1200,(R u71 Z2000 71),Z2902⟩,⟨(R u6 Z653 6),Z1452,Z2297,Z3341⟩,⟨(R u1 Z809 1),(R (R Z1585 u91 91) u127 127),(R Z2432 u127 127),Z3593⟩,⟨(R u117 Z1039 117),(R u107 Z1783 107),(R (R Z2697 u115 115) u124 124),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3884,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1093 70),Z1879,(R u117 Z2782 117)⟩,⟨(R u44 Z537 44),Z1281,Z2049,(R u57 Z3124 57)⟩,⟨(R u7 Z701 7),Z1494,Z2335,Z3417⟩,⟨Z878,Z1636,(R u57 (R u51 Z2502 51) 57),Z3661⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4150 u60 60) u124 124),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1127 7),(R u6 Z1925 6),(R u51 Z2812 51)⟩,⟨Z590,(R (R u27 Z1346 27) u59 59),Z2124,(R u63 Z3227 63)⟩,⟨Z745,Z1518,Z2362,Z3495⟩,⟨(R u51 (R u27 Z913 27) 51),Z1696,(R (R Z2589 u113 113) u122 122),Z3739⟩⟩,⟨⟨Z433,Z1172,(R u7 Z1971 7),Z2886⟩,⟨(R Z630 u69 69),Z1413,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3318⟩,⟨Z781,(R u63 Z1538 63),(R u63 Z2390 63),Z3564⟩,⟨Z999,Z1733,(R u51 Z2651 51),Z3786⟩⟩,⟨⟨(R Z468 u66 66),(R Z1210 u72 72),Z2005,Z2908⟩,⟨(R u70 Z667 70),(R (R Z1476 u89 89) u125 125),Z2302,Z3372⟩,⟨(R u65 Z824 65),(R Z1609 u64 64),Z2439,Z3602⟩,⟨(R u117 Z1048 117),(R u44 Z1801 44),(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466075 ok2466075)
