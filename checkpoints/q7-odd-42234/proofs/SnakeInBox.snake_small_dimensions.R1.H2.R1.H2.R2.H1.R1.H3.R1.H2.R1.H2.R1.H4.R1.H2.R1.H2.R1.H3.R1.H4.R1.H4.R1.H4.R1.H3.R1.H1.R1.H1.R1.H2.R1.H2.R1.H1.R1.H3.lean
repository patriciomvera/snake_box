import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2462271 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2089213) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 1187845) (lf 6644129827) (lf 6644129827)) (lf 139101174472885) (lf 14564384981)) (node (node (lf 647199) (lf 3162383) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 15436144742) (lf 102816082665643) (lf 102816082665643)) (lf 106115288670369) (lf 14967038159)) (node (node (lf 30238650343447) (lf 3391797) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 12885426216) (lf 3691421747) (lf 3691421747)) (lf 99135754527523827993837576) (lf 130857387475110)) (node (node (lf 981886983952629915) (lf 3539291) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339638497305) (lf 14630469704) (lf 31339638497305) (lf 31339638497305)) (lf 132505178595533) (lf 69826572574823))) (node (node (node (lf 873787397950718084) (lf 16980345020) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 1089608) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823350956087) (lf 12765570287955625000986)) (node (node (lf 663569) (lf 3408153) (lf 663569) (lf 663569)) (node (lf 401453) (lf 12080783412) (lf 401453) (lf 401453)) (lf 13356277955) (lf 14832836769)) (node (node (lf 100615985488019) (lf 3522875) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608782372) (lf 116560312827956) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 10805813397) (lf 3408231) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184537) (lf 139652204838996) (lf 136902151184537) (lf 136902151184537)) (lf 46734814781461) (lf 132507192090799))) (node (node (node (lf 1237127) (lf 8523751489) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 16644087928) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372703) (lf 12839492372788972978204)) (node (node (lf 10403094675) (lf 3391779) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 15302008932) (lf 3154468903) (lf 3154468903)) (lf 125907840311491) (lf 7181459523)) (node (node (lf 84628054252196339615170568) (lf 3408201) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772698647) (lf 125356540198966) (lf 31339772698647) (lf 31339772698647)) (lf 14027432133) (lf 7181459531)) (node (node (lf 86441664369572614550798358) (lf 3482023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11584834534455804051482) (lf 126459138850916) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1761367) (lf 1974385))) (node (node (node (lf 1286289) (lf 3326211) (lf 1286289) (lf 1286289)) (node (lf 31338833174537) (lf 12214919222) (lf 31338833174537) (lf 31338833174537)) (lf 35738356162593) (lf 139103053717661)) (node (node (lf 117108257235091) (lf 3522857) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 102264782405656) (lf 16040583343) (lf 16040583343)) (lf 98530627489893313900199942) (lf 57731273482311)) (node (node (lf 7969822190145161560200) (lf 3375445) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 855785096552431766) (lf 136351925076026) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448523) (lf 8389484589)) (node (node (lf 10805829789) (lf 3416479) (lf 10805829789) (lf 10805829789)) (node (lf 35738221977645) (lf 138554572243056) (lf 35738221977645) (lf 35738221977645)) (lf 122060287959238) (lf 132506722107568)))) (node (node (node (node (lf 548883) (lf 2089195) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 10201636888) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 14564384921)) (node (node (lf 1695889) (lf 3293455) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 16107233392) (lf 102816082649251) (lf 102816082649251)) (lf 869299194305052832) (lf 17114587295)) (node (node (lf 47830836371475) (lf 3522869) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959873587) (lf 14630469672) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 57731273498697)) (node (node (lf 4093878299) (lf 3277151) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023593) (lf 16107044936) (lf 66524816023593) (lf 66524816023593)) (lf 5839167571) (lf 61030076833871))) (node (node (node (lf 303109) (lf 8523604031) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 14362386518) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 14967087323)) (node (node (lf 1712273) (lf 3522841) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 12483436602) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 999920078052524192)) (node (node (lf 6715326495144419672198) (lf 3162431) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464596172608667668) (lf 126455917625396) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173398212802) (lf 62129453998121)) (node (node (lf 14832345237) (lf 3539303) (lf 14832345237) (lf 14832345237)) (node (lf 1116998273120780440) (lf 128657222615126) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 12544182333624451366932) (lf 140203907735759))) (node (node (node (lf 79790579942186610048679940) (lf 8121098305) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 17046741118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309487) (lf 16980353243)) (node (node (lf 29138736029715) (lf 3178789) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 15704662122) (lf 7449468967) (lf 7449468967)) (lf 1026932878448541828) (lf 6778806341)) (node (node (lf 101715094462613) (lf 3539273) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437260579666835947558) (lf 136351656640566) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1695823) (lf 61030076801067)) (node (node (lf 14966595743) (lf 3473779) (lf 14966595743) (lf 14966595743)) (node (lf 12819325083) (lf 138553766936676) (lf 12819325083) (lf 12819325083)) (lf 52232641470487) (lf 925801))) (node (node (node (lf 1417349) (lf 3514795) (lf 1417349) (lf 1417349)) (node (lf 89464347790445215167578120) (lf 12886007872) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 4362575905) (lf 69825364451415)) (node (node (lf 99516339658901) (lf 3260715) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 117657945423896) (lf 35737416622121) (lf 35737416622121)) (lf 127008023044291) (lf 13208364209916567371814)) (node (node (lf 50031738707987) (lf 3490133) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772813353) (lf 116561118134336) (lf 31339772813353) (lf 31339772813353)) (lf 13893198023) (lf 8389533773)) (node (node (lf 10805813401) (lf 3441023) (lf 10805813401) (lf 10805813401)) (node (lf 95509714830349899919622172) (lf 139654889193596) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 122060220711062) (lf 203416228479026)))) (node (node (node (node (lf 1335429) (lf 1925307) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 12080685108) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401632412) (lf 136903762026649)) (node (node (lf 1433759) (lf 3178773) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 16912539772) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4765294659) (lf 9371950412022486253726)) (node (node (lf 84023517438318590189256710) (lf 3473719) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840787) (lf 16107044904) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 62129454243881)) (node (node (lf 4093878293) (lf 3342691) (lf 4093878293) (lf 4093878293)) (node (lf 101717107974297) (lf 117661971955796) (lf 101717107974297) (lf 101717107974297)) (lf 6107619411) (lf 69826438291535))) (node (node (node (lf 1351813) (lf 17114587327) (lf 1351813) (lf 1351813)) (node (lf 1026919682631049348) (lf 15301910628) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 96111964126363120197550110) (lf 1810525)) (node (node (lf 3422724115) (lf 3277083) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 1187912) (lf 12685025453) (lf 12685025453)) (lf 55531042021443) (lf 120960776274080)) (node (node (lf 1253401) (lf 3522881) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 138550545711156) (lf 103915996881045) (lf 103915996881045)) (lf 5436448837) (lf 136905372803303)) (node (node (lf 2214846487) (lf 3178861) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399003) (lf 139652339056726) (lf 34638710399003) (lf 34638710399003)) (lf 121510599237781) (lf 131407411994799))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (node (lf 127005875364007) (lf 1187975) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 139103053766861)) (node (node (lf 29139004497941) (lf 3211559) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 16644186232) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 13134550210374361710628)) (node (node (lf 101715631349909) (lf 3342667) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437260579116744491030) (lf 12482838586) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449747535) (lf 7584178277)) (node (node (lf 12819095703) (lf 3375481) (lf 12819095703) (lf 12819095703)) (node (lf 35738222026797) (lf 136354877866086) (lf 35738222026797) (lf 35738222026797)) (lf 12617996333166656897046) (lf 132507192074417))) (node (node (node (lf 1679533) (lf 3211529) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 14228185172) (lf 1400875) (lf 1400875)) (lf 106115691421873) (lf 69825364418639)) (node (node (lf 6641530511650192507012) (lf 3457327) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91882494649641645491191824) (lf 128653061865496) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1035945575395639430) (lf 131407277777095)) (node (node (lf 102815008792731) (lf 3424599) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953558553) (lf 126456722931776) (lf 35737953558553) (lf 35737953558553)) (lf 16040714439) (lf 13429734147099646853164)) (node (node (lf 1335331) (lf 3211649) (lf 1335331) (lf 1335331)) (lf 139101174472891) (lf 48934106603545) (lf 8120901689)))) (node (node (node (node (lf 1597575) (lf 1024093) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 12483338298) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244527) (lf 52233044189211)) (node (node (lf 1187857) (lf 3211543) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 10201735192) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 14967054545)) (node (node (lf 118207768879251) (lf 3391803) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538661834789) (lf 100067638165556) (lf 33538661834789) (lf 33538661834789)) (lf 129206375243971) (lf 66528037642341)) (node (node (lf 10805813403) (lf 3457381) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297241) (lf 128657088397396) (lf 136901614297241) (lf 136901614297241)) (lf 6107586579) (lf 110621361578709332299202606))) (node (node (node (lf 188423) (lf 8523849841) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 15704563818) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405487) (lf 68725718605901)) (node (node (lf 3422773267) (lf 3211553) (lf 3422773267) (lf 3422773267)) (node (lf 3288719403) (lf 14362484822) (lf 3288719403) (lf 3288719403)) (lf 55531042086981) (lf 6778806307)) (node (node (lf 48930482233367) (lf 3342661) (lf 48930482233367) (lf 48930482233367)) (node (lf 103366241058964) (lf 12214403126) (lf 103366241058964) (lf 103366241058964)) (lf 630853) (lf 136355549880550)) (node (node (lf 6375596059) (lf 3211631) (lf 6375596059) (lf 6375596059)) (node (lf 34638576115739) (lf 131956025983066) (lf 34638576115739) (lf 34638576115739)) (lf 120960776315028) (lf 9372026984762366017710))) (node (node (node (lf 368645) (lf 3252619) (lf 368645) (lf 368645)) (node (lf 8486322024707295297670) (lf 1105960) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751483038) (lf 14832803997)) (node (node (lf 83417800140907063963435012) (lf 3408169) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 17046839422) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 127558718357668)) (node (node (lf 7969714099905612644488) (lf 3178833) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642742935) (lf 125356808634426) (lf 105015642742935) (lf 105015642742935)) (lf 6375989319) (lf 8389484645)) (node (node (lf 1318945) (lf 3506553) (lf 1318945) (lf 1318945)) (node (lf 33539064504349) (lf 136355146301546) (lf 33539064504349) (lf 33539064504349)) (lf 122610110881991) (lf 132507124957360))) (node (node (node (lf 647185) (lf 3244301) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 14630838362) (lf 58827831861283) (lf 58827831861283)) (lf 106115691323553) (lf 14967070935)) (node (node (lf 1237015) (lf 3244337) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 139648178307096) (lf 132504104607917) (lf 132504104607917)) (lf 48933166948361) (lf 130857454854342)) (node (node (lf 102815008776339) (lf 3359067) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136281) (lf 138551351017536) (lf 66524279136281) (lf 66524279136281)) (lf 62127843434569) (lf 62129856929895)) (node (node (lf 6644080675) (lf 1105925) (lf 6644080675) (lf 6644080675)) (lf 139100906021037) (lf 66526426865737) (lf 16712007864))))) (node (node (node (node (node (lf 286725) (lf 2072811) (lf 286725) (lf 286725)) (node (lf 87650737709102135901454371) (lf 1089553) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472877) (lf 136903762043093)) (node (node (lf 9961593105864873607174) (lf 3211535) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 15704342535) (lf 129204361732267) (lf 129204361732267)) (lf 7121298999747529801888) (lf 17114587351)) (node (node (lf 47830836387863) (lf 3424565) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959857203) (lf 589864) (lf 3959857203) (lf 3959857203)) (lf 99135754527527676485877768) (lf 1908841)) (node (node (lf 1286173) (lf 3195229) (lf 1286173) (lf 1286173)) (node (lf 66524279119913) (lf 15301640264) (lf 66524279119913) (lf 66524279119913)) (lf 16174948559) (lf 62129856897103))) (node (node (node (lf 1089541) (lf 2089087) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 14227767301) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148527) (lf 12765570287955624935450)) (node (node (lf 1187977) (lf 3424537) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 12214255633) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 14832771233)) (node (node (lf 118208171532435) (lf 3178813) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464596172608782356) (lf 117659824472116) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053955576194228418) (lf 57731139051561)) (node (node (lf 12684894365) (lf 3424615) (lf 12684894365) (lf 12684894365)) (node (lf 864792845495992472) (lf 119861129461846) (lf 864792845495992472) (lf 864792845495992472)) (lf 48933972254741) (lf 140203907735783))) (node (node (node (lf 1368199) (lf 8389599345) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 16912449541) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117047) (lf 12839492372788570325020)) (node (node (lf 10403111059) (lf 3424547) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 15435874321) (lf 4228243499) (lf 4228243499)) (lf 125908377182403) (lf 7181459491)) (node (node (lf 84628054252200188107210760) (lf 3424585) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638307680279) (lf 126456051843126) (lf 34638307680279) (lf 34638307680279)) (lf 14832771277) (lf 7181459499)) (node (node (lf 10805829787) (lf 3359091) (lf 10805829787) (lf 10805829787)) (node (lf 11584834534455803985946) (lf 128658162139236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 52232775720983) (lf 925807))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 31338833158153) (lf 12482723847) (lf 31338833158153) (lf 31338833158153)) (lf 4362592305) (lf 9298154428528259072156)) (node (node (lf 99516339626131) (lf 3162411) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 105563317338136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98531217821735768159698950) (lf 61029808365607)) (node (node (lf 1269787) (lf 3391829) (lf 1269787) (lf 1269787)) (node (lf 104465886920854) (lf 138550948364346) (lf 104465886920854) (lf 104465886920854)) (lf 14027448519) (lf 8389533797)) (node (node (lf 10805829785) (lf 3359103) (lf 10805829785) (lf 10805829785)) (node (lf 68723839311925) (lf 139654083887216) (lf 68723839311925) (lf 68723839311925)) (lf 122060287959190) (lf 811091)))) (node (node (node (node (lf 548899) (lf 2089179) (lf 548899) (lf 548899)) (node (lf 93469629776035) (lf 327685) (lf 93469629776035) (lf 93469629776035)) (lf 7084401006900703232156) (lf 136903762043033)) (node (node (lf 1302663) (lf 3326223) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 16643981319) (lf 129204361715875) (lf 129204361715875)) (lf 869299194036617376) (lf 122610245099679)) (node (node (lf 47832446984211) (lf 3359031) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405347) (lf 15301640232) (lf 3691405347) (lf 3691405347)) (lf 58829979639883) (lf 57731273498665)) (node (node (lf 6241361947) (lf 3318163) (lf 6241361947) (lf 6241361947)) (node (lf 66524816023577) (lf 16643981384) (lf 66524816023577) (lf 66524816023577)) (lf 6107603027) (lf 61030076833839))) (node (node (node (lf 565253) (lf 1720444884026638398) (lf 565253) (lf 565253)) (node (lf 810742502000967812) (lf 14630469637) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216705567) (lf 14832853147)) (node (node (lf 1204243) (lf 3162395) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 12885426193) (lf 11611234469) (lf 11611234469)) (lf 46734143692867) (lf 122060556402848)) (node (node (lf 7895918115861830975622) (lf 3277119) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 128654940913716) (lf 103916265447589) (lf 103916265447589)) (lf 1679437) (lf 66527500509225)) (node (node (lf 14832607389) (lf 3391851) (lf 14832607389) (lf 14832607389)) (node (lf 1116998273120764056) (lf 131955757547606) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 12544200348022960848916) (lf 140203907735727))) (node (node (node (lf 79791760533807327459983364) (lf 1729451534465237056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360931) (lf 139271) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 14832853149)) (node (node (lf 46730922074131) (lf 3227941) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 16107044881) (lf 7449600047) (lf 7449600047)) (lf 1026937276495052932) (lf 6778806309)) (node (node (lf 119307280507029) (lf 3162443) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437260579666835947542) (lf 138550679928886) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436465227) (lf 58830516477995)) (node (node (lf 10671579287) (lf 3506547) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844155546) (lf 139653278580836) (lf 855787295844155546) (lf 855787295844155546)) (lf 47834326425623) (lf 925777))) (node (node (node (lf 1679493) (lf 3547567) (lf 1679493) (lf 1679493)) (node (lf 89464347826474012186542088) (lf 589831) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4362477601) (lf 52232909938719)) (node (node (lf 117108525703317) (lf 3309867) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688745) (lf 119856968712216) (lf 62125695688745) (lf 62125695688745)) (lf 127008023109831) (lf 13208337187768711561254)) (node (node (lf 10404224882845128286226) (lf 3539285) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772813337) (lf 117660629778496) (lf 31339772813337) (lf 31339772813337)) (lf 14966972619) (lf 8389533741)) (node (node (lf 12953329821) (lf 3473791) (lf 12953329821) (lf 12953329821)) (lf 106115557187765) (lf 1777753) (lf 2039929)))) (node (node (node (node (lf 1597573) (lf 1794235) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 12214255621) (lf 55528894275619) (lf 55528894275619)) (lf 9298010295745849426076) (lf 16711884953)) (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 17046683655) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033730115) (lf 14967087321)) (node (node (lf 84023517546408279781031942) (lf 3506487) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 16643981352) (lf 1482805) (lf 1482805)) (lf 113813212455107) (lf 66527500755017)) (node (node (lf 6241361941) (lf 3375461) (lf 6241361941) (lf 6241361941)) (node (lf 136901614297269) (lf 119860995244116) (lf 136901614297269) (lf 136901614297269)) (lf 5839151171) (lf 69826438291503))) (node (node (node (lf 1613957) (lf 140203773386943) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 15435874309) (lf 1368103) (lf 1368103)) (lf 96114251527134608856825886) (lf 51133398294605)) (node (node (lf 5570207763) (lf 3375389) (lf 5570207763) (lf 5570207763)) (node (lf 12684992677) (lf 14227767313) (lf 12684992677) (lf 12684992677)) (lf 46734412161093) (lf 6913040483)) (node (node (lf 13745439023113) (lf 3547567) (lf 13745439023113) (lf 13745439023113)) (node (lf 103366442524836) (lf 139650057355316) (lf 103366442524836) (lf 103366442524836)) (lf 6241787981) (lf 136905372803301)) (node (node (lf 4228128799) (lf 3244397) (lf 4228128799) (lf 4228128799)) (node (lf 33539064487963) (lf 125358956118106) (lf 33539064487963) (lf 33539064487963)) (lf 119311307415701) (lf 140203773452495))) (node (node (node (lf 368657) (lf 3195139) (lf 368657) (lf 368657)) (node (lf 819750800901554310) (lf 10200743943) (lf 819750800901554310) (lf 819750800901554310)) (lf 7084410014100092207262) (lf 139103053766813)) (node (node (lf 46731190542357) (lf 3227943) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 16912449553) (lf 12819243183) (lf 12819243183)) (lf 47833655337027) (lf 128108474179749)) (node (node (lf 119307817394325) (lf 3359055) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015777091751) (lf 116560715481146) (lf 105015777091751) (lf 105015777091751)) (lf 5302214727) (lf 8389533803)) (node (node (lf 14966579351) (lf 3408249) (lf 14966579351) (lf 14966579351)) (node (lf 35738222026781) (lf 138553901154406) (lf 35738222026781) (lf 35738222026781)) (lf 12617969311018801217558) (lf 132507191877809))) (node (node (node (lf 918828892453732484) (lf 3227913) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827026571307) (lf 14362001415) (lf 58827026571307) (lf 58827026571307)) (lf 106115691421857) (lf 69825364418591)) (node (node (lf 7822122132367603810436) (lf 3522863) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 131951596797976) (lf 106114751783085) (lf 106114751783085)) (lf 1035945575865442438) (lf 131407277777063)) (node (node (lf 120407194837147) (lf 3473751) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023607) (lf 128655746220096) (lf 66524816023607) (lf 66524816023607)) (lf 16040845519) (lf 13429788193594112835628)) (node (node (lf 2617548835) (lf 3244417) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 66526426882121) (lf 1693419987324829752)))) (node (node (node (node (lf 1335443) (lf 1024061) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 12885426181) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244511) (lf 51133398212635)) (node (node (lf 139273) (lf 3227927) (lf 139273) (lf 139273)) (node (lf 368683) (lf 327697) (lf 368683) (lf 368683)) (lf 5570650179) (lf 14967054497)) (node (node (lf 100615985504407) (lf 3440955) (lf 100615985504407) (lf 100615985504407)) (node (lf 29140480991253) (lf 102266661453876) (lf 29140480991253) (lf 29140480991253)) (lf 129207314784459) (lf 62129454227529)) (node (node (lf 10537361557) (lf 3506533) (lf 10537361557) (lf 10537361557)) (node (lf 106115288703129) (lf 131955623329876) (lf 106115288703129) (lf 106115288703129)) (lf 1744981) (lf 132507192090855))) (node (node (node (lf 319495) (lf 8523849793) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 16107044869) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 68725718605853)) (node (node (lf 5570256915) (lf 3244321) (lf 5570256915) (lf 5570256915)) (node (lf 3288719399) (lf 14630469649) (lf 3288719399) (lf 3288719399)) (lf 97926090784102505085681668) (lf 7181492323)) (node (node (lf 48932092846103) (lf 3211591) (lf 48932092846103) (lf 48932092846103)) (node (lf 846777897163456660) (lf 116560447045686) (lf 846777897163456660) (lf 846777897163456660)) (lf 761933) (lf 1925227)) (node (node (lf 4228112407) (lf 3285391) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 136354072559706) (lf 34638576050203) (lf 34638576050203)) (lf 118761551593620) (lf 8855513644349823500462))) (node (node (node (lf 630789) (lf 3260675) (lf 630789) (lf 630789)) (node (lf 31338833174565) (lf 12080021511) (lf 31338833174565) (lf 31338833174565)) (lf 9371806279240076607646) (lf 16980353229)) (node (node (lf 83418980732527781374738436) (lf 3424553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 10200875032) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 15369535652)) (node (node (lf 7969822190145161576596) (lf 3211601) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104465954168998) (lf 126456320278586) (lf 104465954168998) (lf 104465954168998)) (lf 7449731143) (lf 7181475917)) (node (node (lf 35736342749209) (lf 3539321) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860085) (lf 138554169589866) (lf 68723570860085) (lf 68723570860085)) (lf 122610110881943) (lf 1085498367650955440))) (node (node (node (lf 253959) (lf 3260685) (lf 253959) (lf 253959)) (node (lf 10994520702001000833058) (lf 15301640199) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171377) (lf 14967070927)) (node (node (lf 17044108140563) (lf 3260721) (lf 17044108140563) (lf 17044108140563)) (node (lf 864788446912544912) (lf 12080021544) (lf 864788446912544912) (lf 864788446912544912)) (lf 99135754527527676485877828) (lf 130857454854310)) (node (node (lf 120407194820755) (lf 3391835) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953542185) (lf 139650862661696) (lf 35737953542185) (lf 35737953542185)) (lf 62127843418185) (lf 69826572574827)) (node (node (lf 2886000675) (lf 1089543) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 48933972287513) (lf 16711876792))))) (node (node (node (node (node (lf 548869) (lf 2072795) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 1187973) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 119311441764505)) (node (node (lf 1302673) (lf 3244303) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 15704580202) (lf 102815948431523) (lf 102815948431523)) (lf 869299194305118384) (lf 14967038111)) (node (node (lf 47832447000599) (lf 3473717) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187619) (lf 14227767336) (lf 3557187619) (lf 3557187619)) (lf 99135754527527676485861384) (lf 62129454243941)) (node (node (lf 2214830107) (lf 3277149) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119897) (lf 15435874376) (lf 66524279119897) (lf 66524279119897)) (lf 16174948557) (lf 62129856897071))) (node (node (node (lf 73733) (lf 8523735135) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 14228168788) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 12765561280206010400794)) (node (node (lf 1319057) (lf 3473689) (lf 1319057) (lf 1319057)) (node (lf 368677) (lf 12215001142) (lf 368677) (lf 368677)) (lf 13624729795) (lf 14564335777)) (node (node (lf 118209782145171) (lf 3195197) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363446580124630417428) (lf 119858847760436) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173398221003) (lf 66528037642313)) (node (node (lf 14832378013) (lf 3457383) (lf 14832378013) (lf 14832378013)) (node (lf 1116998273120780468) (lf 125358687682646) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 12544200349672429731908) (lf 132507192058063))) (node (node (node (lf 1630343) (lf 8389599297) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 16912523388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117039) (lf 14832853205)) (node (node (lf 84672462880915) (lf 3457315) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468971) (lf 15436226662) (lf 7449468971) (lf 7449468971)) (lf 125908377247941) (lf 106993846205060452603936802)) (node (node (lf 84628054252200188107194376) (lf 3457353) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 30239992635415) (lf 128655075131446) (lf 30239992635415) (lf 30239992635415)) (lf 14832738501) (lf 7181262891)) (node (node (lf 10805829783) (lf 3391859) (lf 10805829783) (lf 10805829783)) (node (lf 11584825526706189451290) (lf 131956697071716) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 48934106488855) (lf 7584211025))) (node (node (node (lf 1679505) (lf 3416479) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 12483354682) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4362592289) (lf 1826911)) (node (node (lf 117108525670547) (lf 3195179) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 10201137176) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 56631493189671)) (node (node (lf 50031738724379) (lf 3424597) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 139650460008506) (lf 1515577) (lf 1515577)) (lf 14966989007) (lf 7584129101)) (node (node (lf 12953329823) (lf 3383707) (lf 12953329823) (lf 12953329823)) (node (lf 68723839311901) (lf 138555109113976) (lf 68723839311901) (lf 68723839311901)) (lf 118761685827734) (lf 811059)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089147) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 1089576) (lf 1351717) (lf 1351717)) (lf 9298023808194401697964) (lf 16711885013)) (node (node (lf 1433735) (lf 3391763) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 16644104312) (lf 837765199746654370) (lf 837765199746654370)) (lf 869298094524989600) (lf 140202699579599)) (node (node (lf 47832447049751) (lf 3408183) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405331) (lf 15435874344) (lf 3691405331) (lf 3691405331)) (lf 58829979607107) (lf 66528037642343)) (node (node (lf 2214830101) (lf 3342687) (lf 2214830101) (lf 2214830101)) (node (lf 66524279021593) (lf 16912449608) (lf 66524279021593) (lf 66524279021593)) (lf 5704933443) (lf 69826438324303))) (node (node (node (lf 1122437) (lf 17114718431) (lf 1122437) (lf 1122437)) (node (lf 1026915284114751620) (lf 14630821978) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 69823216672815) (lf 14967070923)) (node (node (lf 1543675923) (lf 3195163) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 12886089792) (lf 12684992683) (lf 12684992683)) (lf 55530236715075) (lf 122060556337312)) (node (node (lf 7896026202252887867526) (lf 3350935) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 131953475846196) (lf 103916265447573) (lf 103916265447573)) (lf 5436448843) (lf 132506789404901)) (node (node (lf 8117414157133615939732) (lf 3441003) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (lf 12544200349672429617172) (lf 140203773485287))) (node (node (node (lf 79791760605864921497911300) (lf 1729450434685173824) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 1187847) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866551) (lf 121510733455565)) (node (node (lf 29139004465171) (lf 3309861) (lf 29139004465171) (lf 29139004465171)) (node (lf 91277957943850287122169894) (lf 16107315312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8412670172895966150788) (lf 57731139018789)) (node (node (lf 101715631349911) (lf 3195211) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437233557518980268054) (lf 139650191573046) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5436465223) (lf 13355938164155175485482)) (node (node (lf 12819095707) (lf 3539315) (lf 12819095707) (lf 12819095707)) (node (lf 1548349) (lf 128658296356966) (lf 1548349) (lf 1548349)) (lf 52232641372183) (lf 925745))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 1105992) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96716463925156082222497824) (lf 69825364451407)) (node (node (lf 117110136316053) (lf 3359023) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605737) (lf 125354526933016) (lf 35737416605737) (lf 35737416605737)) (lf 963883583311200390) (lf 13208364209916567142438)) (node (node (lf 10404368998033204142098) (lf 3359063) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136309) (lf 119859653066816) (lf 66524279136309) (lf 66524279136309)) (lf 16040714443) (lf 8389435469)) (node (node (lf 12953329817) (lf 3506559) (lf 12953329817) (lf 12953329817)) (lf 106115557187757) (lf 48934106603593) (lf 8121032793)))) (node (node (node (node (lf 1204359) (lf 1144052859522465978) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 12214902838) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 1117012018962530456)) (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 17046757502) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 14967087313)) (node (node (lf 87421443301523) (lf 3522871) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638579237) (lf 16912449576) (lf 31339638579237) (lf 31339638579237)) (lf 120410416455883) (lf 66527500754985)) (node (node (lf 6241624093) (lf 3391845) (lf 6241624093) (lf 6241624093)) (node (lf 106115288719513) (lf 125358553464916) (lf 106115288719513) (lf 106115288719513)) (lf 5839151123) (lf 110620845065368920025317422))) (node (node (node (lf 1105927) (lf 140203706269886) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 15436128358) (lf 30239321546787) (lf 30239321546787)) (lf 96114251527134608588390430) (lf 68725718605909)) (node (node (lf 1812127763) (lf 3522847) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580123812) (lf 14228267092) (lf 846773498580123812) (lf 846773498580123812)) (lf 55530505183301) (lf 7181475939)) (node (node (lf 48929945346069) (lf 3457347) (lf 48929945346069) (lf 48929945346069)) (node (lf 103366442524820) (lf 102266795671606) (lf 103366442524820) (lf 103366442524820)) (lf 663629) (lf 131957033582820)) (node (node (lf 6375612447) (lf 3309933) (lf 6375612447) (lf 6375612447)) (node (lf 33539064422427) (lf 126458467762266) (lf 33539064422427) (lf 33539064422427)) (lf 121510330671253) (lf 140203773452463))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (node (lf 1035923583015338118) (lf 10201653272) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9371810785588751548590) (lf 14832804045)) (node (node (lf 46732801155093) (lf 3260711) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 16912621692) (lf 16040468655) (lf 16040468655)) (lf 56629748359235) (lf 15571132612)) (node (node (lf 119309428072601) (lf 3440975) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015777091735) (lf 117660227125306) (lf 105015777091735) (lf 105015777091735)) (lf 6375989323) (lf 7584178253)) (node (node (lf 14966841503) (lf 3449251) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311931) (lf 139653412798566) (lf 68723839311931) (lf 68723839311931)) (lf 12617996333166656798742) (lf 132506789224625))) (node (node (node (lf 253969) (lf 3178765) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 14362402902) (lf 58827831877675) (lf 58827831877675)) (lf 106115691389105) (lf 12913148743045081579550)) (node (node (lf 7822230218758660702340) (lf 3178801) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849709) (lf 136349643374616) (lf 132503030849709) (lf 132503030849709)) (lf 40136939708425) (lf 128108608413863)) (node (node (lf 102814874558611) (lf 3490135) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772715033) (lf 131954281152576) (lf 31339772715033) (lf 31339772715033)) (lf 8781650092566125297862) (lf 13429788193593710182444)) (node (node (lf 2885984291) (lf 3309953) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 48934106505241) (lf 136904835801273)))) (node (node (node (node (lf 1597587) (lf 8389369917) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 12885991488) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956091) (lf 52232909840411)) (node (node (lf 270353) (lf 3277079) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 1187880) (lf 3288703013) (lf 3288703013)) (lf 6644392003) (lf 14966988961)) (node (node (lf 118208171548823) (lf 3473723) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638464533) (lf 105565196386356) (lf 31339638464533) (lf 31339638464533)) (lf 120410416439491) (lf 62129454227497)) (node (node (lf 12684861595) (lf 3539301) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184565) (lf 136353669906516) (lf 136902151184565) (lf 136902151184565)) (lf 51133264076883) (lf 140203907735787))) (node (node (node (lf 581639) (lf 8523817073) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 16107217008) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117051) (lf 68725718556749)) (node (node (lf 82814444134824463330082835) (lf 3277089) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228259887) (lf 14630920282) (lf 4228259887) (lf 4228259887)) (lf 97926681079912863791333380) (lf 6913024067)) (node (node (lf 84626873552489231146975240) (lf 3227975) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (lf 13758980293) (lf 7449960523)) (node (node (lf 6375596055) (lf 3309935) (lf 6375596055) (lf 6375596055)) (node (lf 32439015923739) (lf 138553095848026) (lf 32439015923739) (lf 32439015923739)) (lf 120960574849172) (lf 9372026984762365821102))) (node (node (node (lf 630813) (lf 3285391) (lf 630813) (lf 630813)) (node (lf 22542605918217) (lf 12080701492) (lf 22542605918217) (lf 22542605918217)) (lf 1581121) (lf 16980353181)) (node (node (lf 83418980840616371454885892) (lf 3457321) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226791) (lf 98966247473176) (lf 12819226791) (lf 12819226791)) (lf 56630687883331) (lf 127558718357668)) (node (node (lf 7969822186296669536392) (lf 3244369) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465954168982) (lf 128655343566906) (lf 104465954168982) (lf 104465954168982)) (lf 7449862223) (lf 7181475885)) (node (node (lf 35736342732825) (lf 3187075) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860077) (lf 139653681234026) (lf 68723570860077) (lf 68723570860077)) (lf 119311441649815) (lf 132507124760752))) (node (node (node (lf 385031) (lf 3293453) (lf 385031) (lf 385031)) (node (lf 10994736874783114616866) (lf 15301927012) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171361) (lf 17114587355)) (node (node (lf 30238247673875) (lf 3309873) (lf 30238247673875) (lf 30238247673875)) (node (lf 1080961229026328720) (lf 12214255656) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 99135164195684672269221896) (lf 127558852591782)) (node (node (lf 837756402579759250) (lf 3440987) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953542169) (lf 14227767368) (lf 35737953542169) (lf 35737953542169)) (lf 12396716465226540220432) (lf 62129856929871)) (node (node (lf 3422871587) (lf 1106053) (lf 3422871587) (lf 3422871587)) (lf 106115557138605) (lf 66526426865689) (lf 136904768684216))))) (node (node (node (node (node (lf 286739) (lf 2072763) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 10200743941) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 16711885015)) (node (node (lf 1433745) (lf 3260687) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 16107044871) (lf 129204227498147) (lf 129204227498147)) (lf 869299194305118368) (lf 17114587343)) (node (node (lf 30238650327059) (lf 3506485) (lf 30238650327059) (lf 30238650327059)) (node (lf 3557187603) (lf 14362001448) (lf 3557187603) (lf 3557187603)) (lf 1663051) (lf 66527500755045)) (node (node (lf 1946378261) (lf 3342685) (lf 1946378261) (lf 1946378261)) (node (lf 35737953443865) (lf 15704342600) (lf 35737953443865) (lf 35737953443865)) (lf 1080978823360118928) (lf 69826438324327))) (node (node (node (lf 172037) (lf 8523735103) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 14362001413) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 12765570287405265141786)) (node (node (lf 1450129) (lf 3490073) (lf 1450129) (lf 1450129)) (node (lf 499757) (lf 12482723857) (lf 499757) (lf 499757)) (lf 111063963566275) (lf 122060556402896)) (node (node (lf 118209782210711) (lf 3277117) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464594523139899412) (lf 125356405981236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053962173263995074) (lf 66528037642281)) (node (node (lf 12684861589) (lf 3506535) (lf 12684861589) (lf 12684861589)) (node (lf 1116994424628740248) (lf 126458199326806) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 12544200349672429731860) (lf 132507192058031))) (node (node (node (lf 40134926082057) (lf 8389533761) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 17046683653) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117023) (lf 14832853197)) (node (node (lf 1220629) (lf 3522851) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 15704342545) (lf 4228243495) (lf 4228243495)) (lf 954875284410613892) (lf 1876069)) (node (node (lf 88520954929301) (lf 3490121) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307581975) (lf 131953610063926) (lf 34638307581975) (lf 34638307581975)) (lf 990906280989769924) (lf 61030076801099)) (node (node (lf 12819112095) (lf 3424627) (lf 12819112095) (lf 12819112095)) (node (lf 11584834533905444192282) (lf 136354743648356) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 52232641470535) (lf 7584211025))) (node (node (node (lf 1286277) (lf 3482023) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582308) (lf 12885426183) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738221944865) (lf 52232909938767)) (node (node (lf 117110136283283) (lf 3244331) (lf 117110136283283) (lf 117110136283283)) (node (lf 26941189365801) (lf 116558433779736) (lf 26941189365801) (lf 26941189365801)) (lf 127007486173379) (lf 13208364209916567371846)) (node (node (lf 50031738740763) (lf 3473749) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953558581) (lf 12885491776) (lf 35737953558581) (lf 35737953558581)) (lf 16040730831) (lf 7584129069)) (node (node (lf 106113677893785) (lf 3408255) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570810909) (lf 139654620758136) (lf 68723570810909) (lf 68723570810909)) (lf 999917878962077846) (lf 679987)))) (node (node (node (node (lf 1204357) (lf 1925339) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 12080021509) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697948) (lf 14564368537)) (node (node (lf 1695879) (lf 3490067) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 16912449543) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 140202699579551)) (node (node (lf 84022336846697872777953286) (lf 3424567) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840803) (lf 15704342568) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 62129454243913)) (node (node (lf 4093911069) (lf 3514795) (lf 4093911069) (lf 4093911069)) (node (lf 106115288719541) (lf 17046683720) (lf 106115288719541) (lf 106115288719541)) (lf 5704933395) (lf 69826438324271))) (node (node (node (lf 1220741) (lf 17114718399) (lf 1220741) (lf 1220741)) (node (lf 1026919682161262724) (lf 15301640197) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 69823216672799) (lf 999920078253801626)) (node (node (lf 1812111379) (lf 3244315) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 589841) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 122060287901856)) (node (node (lf 7896026205551422750854) (lf 3408193) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 136351522422836) (lf 101716973625493) (lf 101716973625493)) (lf 630859) (lf 136904835916005)) (node (node (lf 1302559) (lf 3457387) (lf 1302559) (lf 1302559)) (node (lf 34638710399019) (lf 138552827412566) (lf 34638710399019) (lf 34638710399019)) (lf 121510599237829) (lf 131407411994831))) (node (node (node (lf 79174032212100) (lf 3162371) (lf 79174032212100) (lf 79174032212100)) (node (lf 127005875298467) (lf 1105937) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833775) (lf 121510733455517)) (node (node (lf 46732801122323) (lf 3162407) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 16643981329) (lf 11879702699) (lf 11879702699)) (lf 1026937276964839556) (lf 6778560549)) (node (node (lf 119307817394327) (lf 3244363) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437260579666835849238) (lf 105565599039546) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6376005711) (lf 130857655943338)) (node (node (lf 14966579355) (lf 3252619) (lf 14966579355) (lf 14966579355)) (node (lf 35738222026805) (lf 131956831289446) (lf 35738222026805) (lf 35738222026805)) (lf 12617996333166656897094) (lf 132507192074449))) (node (node (node (lf 1679517) (lf 3178761) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678565896) (lf 14227767303) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691421881) (lf 69825364451359)) (node (node (lf 117110136348821) (lf 3440943) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446953) (lf 126454038577176) (lf 62126769446953) (lf 62126769446953)) (lf 1035941177349128326) (lf 13208364209366475784230)) (node (node (lf 87421711769747) (lf 3408215) (lf 87421711769747) (lf 87421711769747)) (node (lf 35737953558569) (lf 125357211287616) (lf 35737953558569) (lf 35737953558569)) (lf 14966972615) (lf 8389435437)) (node (node (lf 7084274890716363292816) (lf 3178881) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 66526426882133) (lf 8121032761)))) (node (node (node (node (lf 1335431) (lf 2072701) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 12482723845) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244535) (lf 1794139)) (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 10200743953) (lf 3288703019) (lf 3288703019)) (lf 6644342851) (lf 14967087265)) (node (node (lf 100615582834835) (lf 3359035) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638579221) (lf 17046683688) (lf 31339638579221) (lf 31339638579221)) (lf 120410282221763) (lf 57731273269289)) (node (node (lf 85837127663781805736280084) (lf 3424613) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136902151184567) (lf 126458065109076) (lf 136902151184567) (lf 136902151184567)) (lf 6107586627) (lf 110621361578709332567638062))) (node (node (node (lf 73735) (lf 8523849849) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 15704342533) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405495) (lf 51133398294557)) (node (node (lf 3422740499) (lf 3178785) (lf 3422740499) (lf 3422740499)) (node (lf 1433647) (lf 14362001425) (lf 1433647) (lf 1433647)) (lf 55531042054213) (lf 6778806339)) (node (node (lf 31338296188951) (lf 3490115) (lf 31338296188951) (lf 31338296188951)) (node (lf 101167217803412) (lf 105565330604086) (lf 101167217803412) (lf 101167217803412)) (lf 6241755205) (lf 136355080093924)) (node (node (lf 2080595991) (lf 3342701) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115755) (lf 128657491050586) (lf 34638576115755) (lf 34638576115755)) (lf 120960776315076) (lf 9372026984762366017742))) (node (node (node (lf 237573) (lf 3227907) (lf 237573) (lf 237573)) (node (lf 1035927981531652230) (lf 327687) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 9371810785588751548574) (lf 16980353237)) (node (node (lf 46732801187861) (lf 3375401) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 17046683665) (lf 11745452199) (lf 11745452199)) (lf 47834058006599) (lf 15571132580)) (node (node (lf 6789122479188201341064) (lf 3539279) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107859607) (lf 119859250413626) (lf 101717107859607) (lf 101717107859607)) (lf 7449731147) (lf 7584178221)) (node (node (lf 8191210140627843104918) (lf 3473785) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504365) (lf 131957099724906) (lf 33539064504365) (lf 33539064504365)) (lf 12617996332616565440534) (lf 132507124957392))) (node (node (node (lf 385041) (lf 3195149) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 14630469639) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389089) (lf 12913288357382309134366)) (node (node (lf 7822230220957683957892) (lf 3211569) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 138548666662936) (lf 132504104607919) (lf 132504104607919)) (lf 48933166964745) (lf 131407143297191)) (node (node (lf 120407060603027) (lf 3539287) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136297) (lf 136352327729216) (lf 66524279136297) (lf 66524279136297)) (lf 1712209) (lf 1957999)) (node (node (lf 3422855203) (lf 57349) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 66526426882073) (lf 16712007896)))) (node (node (node (node (lf 1597603) (lf 16980353213) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 589829) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211743) (lf 12765570287955625001034)) (node (node (lf 401425) (lf 3375385) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 12080021521) (lf 4094042157) (lf 4094042157)) (lf 97322144410151951708749891) (lf 14832836817)) (node (node (lf 118209782161559) (lf 3506491) (lf 118209782161559) (lf 118209782161559)) (node (lf 93089501971846011145191444) (lf 12080185396) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 129206509461699) (lf 66527500738633)) (node (node (lf 14832345243) (lf 3359079) (lf 14832345243) (lf 14832345243)) (node (lf 136901614280857) (lf 138552693194836) (lf 136901614280857) (lf 136901614280857)) (lf 48933972369429) (lf 132507192090831))) (node (node (node (lf 1122439) (lf 8523817025) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 16643981317) (lf 30239724199971) (lf 30239724199971)) (lf 106115691372719) (lf 68725718556701)) (node (node (lf 10134659219) (lf 3359011) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 15301640209) (lf 7449485359) (lf 7449485359)) (lf 117111747289283) (lf 6913024035)) (node (node (lf 84628054252200188107210772) (lf 3375433) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638441930775) (lf 119858981978166) (lf 34638441930775) (lf 34638441930775)) (lf 14832738507) (lf 7449960491)) (node (node (lf 6375858207) (lf 3342703) (lf 6375858207) (lf 6375858207)) (node (lf 11584834534455804051498) (lf 139652607492186) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 990910679573102740) (lf 9372022478413690945710))) (node (node (node (lf 9887797121271134814212) (lf 3293443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128487) (lf 12214255623) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260913) (lf 139103053717709)) (node (node (lf 99516071190675) (lf 3506473) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 100065759117336) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 1892455)) (node (node (lf 7969822190145161576584) (lf 3342673) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101167352037526) (lf 131953878499386) (lf 101167352037526) (lf 101167352037526)) (lf 100949364644900102929465414) (lf 8389484621)) (node (node (lf 10625612834976808796176) (lf 3219847) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 68723570860061) (lf 136355548954736) (lf 68723570860061) (lf 68723570860061)) (lf 122609976533143) (lf 1085498367650955440))) (node (node (node (lf 385055) (lf 3326221) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 15435874311) (lf 96218878664867) (lf 96218878664867)) (lf 106115557105825) (lf 14967070879)) (node (node (lf 47830433718291) (lf 3375413) (lf 47830433718291) (lf 47830433718291)) (node (lf 1080969475564880016) (lf 12482723880) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 99135754491495030974873608) (lf 1071984270166769830)) (node (node (lf 981871590655615122) (lf 3490139) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023605) (lf 14362001480) (lf 66524816023605) (lf 66524816023605)) (lf 14027448525) (lf 62129856929839)) (node (node (lf 6644097059) (lf 139269) (lf 6644097059) (lf 6644097059)) (lf 106115557138589) (lf 66526426767385) (lf 136904768684216))))))
set_option maxRecDepth 524288 in
private def p2462271 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2504661c9e112c533063688cbf985a241265ec83f148d32ee4f289e2996f1b9c644cc5513a131be61d87f2927b136437348838d661b4212fc9451382275a002c233026e06dc07c825f000a1c0c63781051426321451f893d0a9208cc6348a0f03b2015c4ff8029004e00044fb8c89142e05ac456835f06c621541cb8415089a220c50d8a4701060b2465b89e310da23fc19483e31973201c5214cb7905619943348841107628ac51d8a430c9232562c186ac991331a45078c95060623fc436891708d2286c1e78cb6927b31a4507893d1912286c50b83cf192a0c0c47f886d122e32de65983be996b18343fb4cb3882a0d8a658c9ff000627dc0418249110a234e4e788d298df00146508a2688d30e5c3fc431f99261fe2002c25f046604e409b81b701f200a40138025000a0414509831f147e31a45078c6f04de2364432890106be0e5c50d8469065132566348caf141d3206181832498df08cc5098c81057631a4507805713fe00044fb8c6f0106220c42a88ad02d60c0c62f8c95077e32a6436891698df15246448c6f142d3226644836298df152449e8a1b08ce11846348a0f060632544f28c6e927b28044fc839706c2110421f8096863f04e409b8029004a24f418f4c89940227e42258449012d24f615d8005020a04e409b81b713fe27dc64481b7127a11ac63f81b700ae27fc000896d192e05b4635cc75115524f615d8c6a800b097c1198139026e06dc07c80570052009400089f7000a284c08988971132214442a88ad02d624f451f8c69141e32bc480886511b232a41374caf860632b60148027064932ae1cb87fa995308cc6348a0f0606317c64a886d18de320620a846106c20e5c50d4c5f85ca076462f4c6f85ca076448b83bf18bf0f342338a1b072e123249ec029004a317c18fc26f04f7320446e400584be04e409b81b7068a0d1c11e823918de09ec51f8a1f05ca289c51981d900ae27fc0158029004e0094002800113ee0c7c0418883110a215442c88ad127a05ac2718501127e25044368865122e240465483be863f0b940ec8029004e317449f894110da219448b890119560efc18f8a17141e319c50d83eb073a1232655c2e503b200a40138ca9879a119c50d848d19270e741928a0e991b1cbc3fb427b836e04dc09c8239047a31bc50f827b13fe27dc6444c8393b20ef628083bb90d2251a13dc139026e320a12fc2330582097c1dd823d04f60ed638b8a1e84f7284c0db827b076a0ef409c813701f2324a46ac4df0b9e157437343bb84be06dc160827b076a0ef41dd8233027204dc07c805713fe00a40138003000227dc5198ca31426092446888d311aa215442c885d115a221444e816d0106044c333859119261c0c6548a3f18d2283c18f88ff10da25b46464ca98e061c9c51d86fb0dfa1ddc3d184d1148e173c653c82b194b25c44ea89e8992700a4013802504de236446e886510ce24044eb8c92994704e409b8105144e31bc650c703190a323c51f4c9f943632761ce87f8991f181c3fb4c858e56287a637c9ff005600a4012800513ee09bc46f8869128e287c62e85010106138c4428c6d939e24f212fc1b7058209ec1da83bd046604e409b80f900b2015c4ff8003000227dc12f8c6d02da31bc5098c85144e16446478c9510da25b44e18c970106220c42a88e504fa326e35d87e89933287c26d8500992f164433384df0b9d3256014802711fe2744649c31f141e31a43f98a3e99230e3c6384c8f858231ae00189f7049231ac4674c8d8b9e322e26886fc990b00044fb85c1022631ac44b4c6f836e0b044ff89f7020a08f46378a3f190a32260418c6b1101321e2c585a8990b097c09c8137143e320e62e89451903219c4eb87f298ff21b463ec9d10fe531ee0148027063e31e63f98c7798722402637ca2718de28ca63ac851116e077a62ec02b004a3172637c05713fe319c63788fb10ba22f40ef4c738b16288a638c401091931be02c89ff0f9a0bc2636c8ab18d7214462f4c6987260d7a633c2ef147631963038c638e621fda630c8011485317e45b805713fe11ac0ef4c5d8a02153428248e98f121b9a13dc05900ae000c000816b04f622c44dd88e898b70c0c1ed832098b30c041b4823d064a1bac62bc8ff18ab27944cf4c53896e1b42628c6130ff5313e07385b8989b13142d9833907fe312e1fe80729893180c2f14c438ae2310a623c7b50ae2025a622c2e10f4a025a621c2e1012d310635a874c987f267c61ec9e511ad30ee4ca8c3993c2274a61bc10d0216301261ac3490dd230ce4888c3193822692617c0c70b4d309e43a8c26985b219c4cc4c2b820a0d2a614c23d06913086610896c984f1d9c02f4c2590ca24041914c2390ca258c2d34c2190da258260fc22b0db530762f58c1b8e061fda607c00d0436303a328c65100e530664ef88b8982f220c43bc05f10aa21da60ac7790dd1304e42880cf109f213c0064c11801a303e02f884f13ba21d2606c00d12b2302e4ee884e98132744603c9e51215252e4a589dd12b13016120824318070034041885313be220a600c88301052ffe4e189e513a12ff608f85e497f7083436d4bf989861b6a5fbc0ed0b752fd61bf8b3697e72cdc5f8c38915f92fbe5f68b3706fe2c625f6c36d06e62c725f5cbeb178e2f443828bde97d72fac5e0870d17892fae3838719179d) (ReplayFast.packedGroup 6 0x40b588ab10a2357e49183e89abb00a40128d25191d354e1ce87fa8dc327844804341800a03e401380250dc20d041a28cfb028a2284453886510d224044ec8d52863f00a4013831e9aa7354c6ac8a3e9ab71c4c3f94d598fe632145054d57990e28ac6aac6790bc5354e3038c938052009c64987fa99f7342c67d8d43947e344e2ff8a1e99f717ac6a18029004e312433287fb0fee0e746898a0f14761f0e19288ff10da278c3e1882a8dc300143708cfb06ca0de467f8a3e9aa325044cac9e1132933ee0158027004a051444f88a110da2194485896306921f9c18485a9142e288c67d8a3f1aa220345234d51804a009c0a2889f10da242c1a483091973285c41b8cb899f7180c6a646e181f217ac09d8d4d147e17f45118cfb0dc2291a67dc5eb1a9a28fc41b8a4319f6195c5078d4f880220826a6c029004a1fec3fb839d0e06283c505830104d60d246a5cc0711ad35264ec8d45931e229a09cca2701f204e45138d451a17342c5234d459a8a351e41f8a3e9a8b17ac6a0cd411a87288c2fd8a1e9a8327e462487f70bca15bc69fc83b1082290c51d87310cae13bc25085b69a7b1e1c3774d0b943e17ec6854d3393ba22aa689c731146608f450546e18bfa342a09cca1306e20014013802502720512235c805145504e644f886d121603e409c846b1002291c21083490612347a09cc0f9027211ae52188451076344c51f43b58c0e178a09cc801148e20fc51f8607114a219c46e87f7141604de3818029004a08f41378a3305de1cc451d4005836e03e409b8139000a0ed4082846b0dc134c601480251a5b34943fc4d07872e1fe45008023080231a4199848d040a0abc17e873304591b8650d8a1303b2015c4ff800103be22dc45c88bd10a2215442e8881115624a44c188fb02d605b42c88d330886291c33486e1147e341c52180291a5a349c62d8a0e9a0f00a40138d39141e0c0c69846e18886291c68381d90dc134ee2c187e08dc3110c52384150052009c3708d39940227e421f8441012e008c200838f091a0ccc1af82af040a08b417e82550b061cb462287d69a67286c5098029004e34cc51f83971a36121c50783cd1a5a0ca2699ca131a66290c69c8837086b286c5098029004a10d415e8cf5141e316c480886511b234ba69ccc7b1a6f20dc5234c7b943601644ff8029004a33d44048a0f146e0f6c62d830318f623fc4808a0b10da2194393891711b20efc132827705e134ce2c88a1b1426016c02b89ff0052009c4fb88171a6a283c1818d33064a23fc483886d10d225b44bc89691a52190c69b86690852187c2e78553010534de4008a469a6b10041c784869a6716444008a470cd200a40138cf50dc3283c181832511fe2404436886512da270c4f189d30b9e1fa441587f309a21b843bb87030df228ca698cd2d064934be1328a0a88d70ed40828a13000a04e409b8029004e32f451f846b1486349c5078d2d07c60ca2696c029004a2404483886510d223644b48d29144618343fb8d258e063492695cc310dd534a601580271a3911ae014802708d6349c50783250606347a693c02b0052009c01283930ff61fe43068703144616242d4896310ca2364692c26b141533866708a469a471ea42c187dc9a4313140394d1f900e285a235c46b141534762c485a888d7240443288d90052009423582649a370e4c1ae4d19920a09ac68ac86711b9343e3f488ff13ca270a635c4bf0b6d0ed61da8415144e03e46878d15143631ac509839706b931ae0db80f900ae27fc0008cf1148e109c635816a9a2f081c1474d15944e03e46888d1399e2291a688c1b700ae00044fb841d084205ac08988ad13be2262687c005027204dc6874c75822631d444b4d0f947e282c686cc8519d9342e6798a229a1313a42f44d07906e290a673c82b197623fa60dc7c50a090ed65138ce7147e001409c8137036e03e402b800113ee0ed4509811311322154456816b1836282a682c6030ff5306e0148027004a181c6818a0f06060c94480886511b2306c1354d0387261fea680cc3d13c533c63038cf0990f00ac0138c8699ff181c3fd4c9f8d0a178a633c6030fed0ed667d8a0f14160ed45198c9f06921f943f38c6714360e7467f87030ff133fe0158029004e009413588d910ca258c4ca85a90da2288c517860319fb1cbc3fe4c67805600a40128c6704ca181c46f8869128e17942688a1f0fee1c0c2804c9f80520094485886d11ae09941358c670e06327a1dac3b5005600a4013802504d6235c46c886d10ca242c4cf896306921f943f386eb0b52134451186030bc933ee014802706020c941a48cf9980e23fa675c8651341339e0028137036e00044fb8ceb0226225c42888b719cd33de33285e299eb0e3c1ae4cf38c0233c634185e299cf015c4ff8ce699df1c546764ceb9416015c4ff800119d621b44858349061205ac4558851116e339a676c029004a09ee13d826a99d700a401288d7190a09aa674c68b0bd1339e65e81de99cb28044fc8ce50d1a1a3c04b4ce5940227e42f484eb0dee025c2238834997b338465e4ce38c02178a670c84518c1337e1e6848c99bb140450f490990d62422002c0051415336e2bb87e099b3100c0394cd793c224041924cd58b52334e434896899a313442f24ccf8da233362d48ccb933227044b34cc992d2331e4c78906998b)) (q (ReplayFast.packedGroup 6 0x285c21b8363141608cc68644fd868628fc1c2813b0052009c1808325120221944e987f31942282a235c343147e344c1a18a3f09fa284c48b8a1b01f2283c67a8443148e04ec0138025106e11ac521814503b234e248bc343147e33841a18d4689fb03e409d8343147e245c5238c61197a286c1bc8a27004e009462e814503b21a0c27e87f310861c0c51d8c5f125e28ca62fc7a3106a111467286fa89fb33cc51186830056009c01289d313ae21944338963128a13f262ec8a110ca258c66b491782760d0c51f8a0f020232f450d837900b2015c4ff8027004a11ac0a2883d03be22f442e88fb1416245c6428ced04720bc4651446b914221944b18837148610044c68a23190e11aa4c6c657104113f62d68a1f0c6217a435684d10aee13f24a3c3eb066524be1bc8a0b122f08f4677488b931a218e041886311150d0e1a18d2701f224bc0828a1306860d946928a1b0ff6346c21f8d6501f224bc0828a1306860d9409d8d2514361fec3068a231a36110c52387f90e0634a44b188651282317242ac3db0781119e4cf89e5127d0d0e0128027027603e4497810514260014081846710aa286c1cb8d11142e0d0c0a28947141e0e5c6888a1706061fe43818029004e009419288ff120221b4432891711b234c41198a0b06c209bc20a8c5f0781251e4978105142603e409d810308ce215450d83970ff21c0c01280271a22285c1a1814503b200a467a8c69088610fc1198a471a0e290c505826b11be21a44a38c5d993228cc398883914750d0e014802711422294432886712022374640834290ab00a4013860d144621545078d2912d221a4483832907c60f3c68f8a4288cf284c62e8467192532c64b589090651119e0ec8d03141e00ac0148027004a1fdc3818a1f1416119c13788d911be2194434890112c6251c194850507c615dc52186b10c62195c2d68a2288cf1c0c014802708ce0bbc1948a3b120a1cc43998867146628bc4cc888298bb284c62e8c939956286a62ec025004e05144528867128a237401580290fee1c0c50f8a0b18ba1404135826f05d2136c658492f944e24bc6494cdd86ca1fea649ca270c0e289c09d80f91a16286c6a98a0f1956284c1808cdd10ce24146494d0b81f204ec5138d0b14461fdc3818a1f1aae00ac012896310ca250466885009a1731242f2856f19e6342c5234cdd8fee1c0c2f284d1005600944a28cdc9a171fdc4fc8d3e99f71284277433f86020c9209dc33f0276350a470c86b11c104ee513813b0bd6342c50d8d53141e32ac509830119f60d1c6ae88d910ca24046494cfb8bd603e409d8d53141e0c0467d8d4c91b7275446d4d0b944e03e468585eb01f23502453cc3f0dd50ece6668c52822717ac3fb4005800a06dc07c8113020a284c19f83b3114e28fa455c073098a1b6a441c02b0052220a453cd13114e286c0138025028a2284452886510ce240446e8a0b188a283c6578cb9142e22ac4068d36988b0e3c50089f90052009467a835f087e1104119809704d6099438187150e4e0b945198a3b0b0631143ef4d59888633d2453c027004a0e2c0a288a710d227646ac43b3822604145098005067e03e41d98d61148e349450d84431a36349a1dec3bd134d358607c800502260414509833f07660d940988d25143635846934d678d661b9a6b0c0f918d2346c681843f0ff235845198731147620e46b2ca431a0e358e20086a1104135864fc80230dbe095400d820506660cdc1ff860d01e534be26d8d2d8d661baa693ca0f0702282a64cc02b004a3262692c387141522b66948a22912f1d6451743b38052009c0128145114a219c46e8c81141e32e41e683b3148e22b450d8397088612141b082e5046634ba1d9c025004e0514452886711ba32045078cb9114221944808029112e286c1cb8d11142e0ecc1924d11886e0d72640c029004a31a41c982331a5922b64068a17079e215450748979076290c4038a1710aa283c1e78cb890ab31a41198d26867f17d450f4139932a2362089c005036e03e402b800113ee289c09c833d0226225c44c885110aa2564456816b067e32046888d13871a282a688c027004a051445088a510ca219c4808945195e283c65e8a1b19ea110c523883d140227e402d89ff0056009467a843f0882025c2a486810afa17a426884fd143d3206689833e86873204507433f80ae06dc00089f702720cf4089889910aa22b40b58a27000a03e451f833f082a0ec468d8a0f068624bc65cc029004e00940a283290dc222821a1c0f9027228fc19f8a270bd61fec1cb8a1b1a22342a19fca3f00ae06dc00089f702720cf4089889910aa22b40b58a27000a0cfc1a1892f86ca33fa42cc2dd012d0d0e0138025028a22844328901195e283c1a0c6071a050cfe51f8057036e00044fb8139067a044c44c8855115a05b40b5889b10b22214472800501f217ac09d8cab0bd628fc513805913fe000c4fb8a1b1a06283c6578303079e23fc480886d10ca245c4f1892f077e11b415c808304fa342c18fc66d0f1a20aa09cca27000a03e40138025142604e450d8341067e0d1c1a1831f147e344c0a288a110ca258c65c8a4719af33cc511880b190e28aa65cc42719710c7e50d8029004e009466b814511422294432886712022374692831e99af286c01480270bd6354c5078d5d19ae2362455c05900ae) (ReplayFast.packedGroup 6 0x264c4cc886d10ce270c4b387e90b560c0406a8aa507322a62680c30119d708f43f486e919d627124cfc7030e662ac454e8acd133e2a941cb8dd0933f1e042c5823d10822ab41d08a9901aa17ec2d3896110da267c6ee86e8921f27a42abc9d5121d07de1b28d03086a354c5528a99155a2a7421081f715821ccc5588acd008e1e046de8d01105507de11e84210e06162c3598ab1096e17ec02385a512c2258c4f28865121625e44cf88d90c3e1ba4375826b0aae1e4c26a81f69bb727a44d1c9d5134537663fb87310e5e2b3456087511bb5374e10c8321197e314a6e8c841155934de56c8dc50cf22af455a858b0d26373c05480a71ba62a8441f8aad1ba22a941808dd913a221b44e187e91bba2b146f18ac90d6a2b0441e8de11a6d378e4018dce9bc31cb46efc83d1599377635d8ddb90062b226eccab515b2371433c8abd0b16374c5508693107e2ab46e88aa506da375c2fc8ab08b471fa44e1886d11fe264c19285a30da1375e05480a71bb21fca6e8c6310152029c6e88dd7153234e46ecc703107a34da6ebc0a50146375608f839502bd34e62fe80d51a721fca6e8c0a501460d941c28dd09ba72b646e7881f100e374c05380a5010e0214648845b0911374e41f8aac9ba32a6408f815e9923029c0528c909b9f371403280610cf2198a6e6c83715a1372e4ba898f122537264b789e11389371e1c98aa09843162426d84b70b9e30842d24dc58112021403280610c52198c40086909b8720dc56a4d3f814e02941b283791a7d37062c4872f15622b142f684db11bb23746d04dbf84320ca26dec7030e5e1ccc5628acd047a36ee177826c9b730e346d94db7953a1cac5584db590ba27426d9c72b0fe536c606380d5066a2a826d7c1050ba124ae4ba892b0fe536b64b0810510da25b42e84da39b460c8a6d5c3cd064136a633e86ac9b4f16242d24da58eee1b9a6d1c85d11fd36862c485a69b3f13f45624bff8fd22ffc3f94d9d849e1c02498c24f0df921ae43589309b371e1c3734d99820a365e184834a9b2b0e4c1994d9389b61baa6c8c7870dd1363e1c7848c9b1b12b426985009b1704146c4c4170695361e05480a5011202143568d859002360e40286909067122c41987dc9b0308f43754d7f8b1a163c6084d7d8e621fe26bdc90b13ca227a6bacac90eb21d4456a8d75159935e606383369aef293450080990196034c6084d758152029c04480870fc21f7440087310f7d35ce18487e89ae3174c27a814090a7277c4294c17982e020a6b7c105069935b6180834a8a1f1d34297850e9ad703441914d1d81aa34726b4c83715b107de5268a0101320d241a781f7061a04046014d6586fe0c0c1e783209ac32b146aec7a30fb921d643a805e9aaf19943564d4d8432314a6a3c0a9014e1f826a1c665105521462c480d50b4d213e428884e9a83136c2e74d3f9a622a9269cc9d919a6169a69bc7e1159934c6221848a9a4f03541914d2584ea09e4310861f02ca05a428685091821103e251853d09991036207806d0819347e1028357066d344e35986b517a21e6c5ec4cdf864a0c9c1b28cde9a1b16143f04cd9880a3362685c5410da9341e3d3824d0df5260e275898299df05cc3174ced8a8a131a672c4e919ca1be42f487a70f4a049c04b4ce5803e13a437c86fd0f4e094a670c6071749335e3038b7e9903320466b8b030e3a2e0a66bc7290e362c2a65cc7a70fbd32be05280a91572181c3574ca38f462b12640cc811789328638180310066288439186d9146132661c08c93808e0512643cbb10c062e82642c30106062cd44068b4c99032e243918b1098f731d45c28723161931d6384870b1605194e0e281d109111946329865098c3100419a4c5f8f461be262ec6050bc930e661c87f2988b1a043534c1981da183c0ad49f78bde34a24a2c9c11289260e3d286f892e3089c36b4897912e28da497ccc313a524ae43489d892030e7c3fc4137947e240409b43bd877a1b9a480c005140e184c66e48ad86ca1fe209bc137147d15fe436899f0dd504de0028a070afe283c4958a2718a200a401383990742284c50d8a0b06020c94480890710ca21a446c8969026e1fdc2f58611115924ae0028a070c161fec0028a070c1615fc5078029004e0e641d08a131436282c18083251202219446c87f7026f00a40128703026d24964ea8970922f1bac47dcc3f04d5237661085ce90bb27944b6457f800a281c235c39f18a110d61cf87fa826f04dc135443185de09ba1a1c39f0277182c3fd4005868628fc689800480b3020c2188057910e26ec495400588d604145098343147e040c09d800501f2245c02c8a4718c2284c50d8a47088633d4507805713fe15fc65c81df116e22f4428885d125223ec5098a1b148e110c4068363142e08cc21a8c7a8aff0f6c4068a1680b715fc2a340599436016402b89ff0052009c012883714862374507805b144634a44b1896910ca21a44508907028a0ca465781df07d222e44ef892480b7290c02d805713fe009c012859b100a201c5158a170b2219a465788ff120221b44328979114218840a2864303be30644c148dd804e009467a8d3903b2051445288671416237462244fd89b61b9a235c0f902760d0c51f8a2708d613f45098cbd14360e1402b89ff004e009400089f7125e21944508145036231d2497c901195e))) (q (q (ReplayFast.packedGroup 6 0x198432f80729c57196c32e80729c5301bc038840a9c4f075422c4e25866e0ccc0d380f29c47110408d835c9c43202c4098b649c3f2efc4068b569c3b0dbc1848e1b882e0d2270cc9c50fd1385e11e8e158d7630d21dec0470779331666285009aa335442804e13847a26943734e118e66323a42cc04310b1383e01780330b75383610c8e0b896e332a704c30306022cd2703c6030b7138160e885e89b931acc35a8bcc9ae735cc6e48dae827304e4135488193ba2202701c4a30a4538063f48dc90b9d37e601780330b79377e2688d769bbb020c0878887137622726ebc3030641332e2d28ccb0da135de07c85d2981736642e749a598660d224b1ccc50b49242e032864900ca191456a8caf18162b1403281f7015202943188ab50b121abc2f5861315322ac426d8dd71582242c566870f134a377437386bd0d7e258c4f0896f0ba620e456c8105154a07fc4238aac92c7258c2d285a709661dac6bb4ddd8ef2203c56449a58b12021c52889a1134a27844e0896312e6169c2e980c701aa03e40828aa1154a31a41c98337044e0952485cac50b12136c6eb890b1581375e25b87090b4a258c4f089410a02011c54e4c0b9816203c032496593aa2592605cc0b1b6e2b246a38acd0ea62b524cbc9d5132d370e1ce8aac914727544514caf9b862b440fb8cae9b9b1acc3858ddc928727544a14dc39b9a2b646db8dc29ba31aec3c38998922b24cc48a4dcd901601926e0c4b70b5936de32480649b63136c6cfc5cf0dce3666618897280cb01940fb8d75815202943574cc78e5e1bea638c92f0b49242e05480a71ba1019655e81f700c20194318890b157232bc300860915a22ad43318ab11532162c6488c71158236646ba496992d2331c1914d998152029c04380891002200c3de87bf0e5a1f826bacad10152029c4008ad90fba377a638c5eb0e3e12dc2d28c399872258a4b6c9d30fe5242e030806512162b44306866312da2b044018d7493c704141b88daf0842372c1a5496d92162b4403280610c1a198c558861315322ad455e85910bd618c46cc8ad90cd225b45508c71155a278c552810506e236bc2108975131e244c1a58309100e2aa24f1ca990c620e4c3fc8dc1103e36c24b6c0d51b4237044b0896313ca27844b689e3114236bc2e78aa509a2136c56287f9072e1be454e8aad0eee3264232882a9b33242c568806500c218346cc4c71814e02941ce8c7092172af403080651b6e19a456c890b1b3320043314347868e1bb2442c8850105242e55e8db70cd22b642f581f70152029c307865715622a6456a8dcd108621145668aad1216328e3818ca292171fcc4eb89d1138227944d2890b1b3220d43bb87a310ce367a6ccc415088610f45528d991551371626d85d29b6f2af42c88db715b2371441e8837159a2b5432b8ab50bd618c45588dd713a627444f089e512c625b42d285cf095212dc26d8ac1158a37ce39686d49b8b36dc56c80a7014a0d946e1883f155a12342008aa107062a72648c38b06f20e145568aa519222a826dbcdf31b6e3712651c7df0e26328a6f9c8011b9b01840328ad50cc621143078aad1a7e2a626e2cabd0b2217ac0fb806100ca1fcc4e889e512da173c4008ad50cc6210c422860f159a2ab45588a9909b636bc5628aa51b4b1e8c63fc4431069302e3978d751581229e487834a90db31fc48548698b2236ba419c72f0dad07fe05380a508860e5c24541f79bf22b546e688a7157207dc05380a500c601840ff8ad1108a210c5568acd0c8a2af44198da510da21a45528443091220341c7841290d316444348c0a9b4b0d9405480a713a21f8438187f30be62ac2605c9c30fd20c244068aa890d33714433c7a30f3a2b1435d8ac8906702a405380a5106507fe0fb81ff10cb18343fd41ff9bf22b540fb860d03ee1fdc38188a7157219943188645157a16440ff8aa5072e0e645568a99108e2b343988733158a2ac456084db0bea1acc2e7897310ce26946d28dc483ff164438181ff155a211c56687310e662a745628ab1158208f426d86b30dd626844d2886510ce27144b987e90bae0c040828aa1086a2a620ffc36508ba354c1d08a9d15422a645588105060216445268a01013217d402385d112da25bc4ba886d10ca21a444f897b138a244c0a081430c3e1fa41a6834b019203440d9849d03fe077c0068c0b116d30f63f4826b187a270a6e6c8a703ee022404286450d21229e0fb868315b237e456a8dcd154a20dc41c883b15a22b34556860d0fee1cc46a987fb0e061ccc54e8ac515622a841b283a1158208f43598219153237cc02385e504d613444534dff8eee1f726c0c6b31b0137f607681609b9b1a0c56c8df915aa37340fb86030ff61a0c56c8df915aa0e5c41d8aac9bf70e640af4df98cae07da6fbc7791beb1aec3734df3810a29440328a050252007405f84c90b75334607c8cd09be30c041904def89a236926f0c0c71bc137b62688deb828237a607c85e49bcf039c19c4de5823e31726f1c3a501da0ea26f0c4a90b75371605480a70fb907de6e2868303ed377610c86d09bb31cc43ef4dd18e661f826e7c5db06c536f62d28d3798aa25824cfc0d50649266611e86e883ef2b646e78dc5156a199431886930cf22af42c58d3715a21fec3fb8dd9158a07dc550899f153a2b1456086b30e06086455884b718a6) (ReplayFast.packedGroup 6 0x24541a44e8d8606254a745c3a10ff53a263a88be09d0f0e643fc4e858aa614bc288489b91362212741c857129d3a062bb87d69cff16442e84e7d9cfa0e241bf8afa9cfb2c041c18b1c9cf739ec1bb8383163139ee57d836d15f927961e789e49cf30c241a44e778d1a1a3c00c4e1996ba2dcc20b83c09b2325fc3ac89c09b0303bc1ff8334984304142ea4a95952a2bf41c68ade952b0de41bb8ada95232d143ac8b40951b0e34023826e95132f2c3908b16950b0b6c16f820a950309343804a7d978e1d645ec4a79808a01042f24a758d763642538c41d084e2cda536cbdd0eb22f2a52cca5917ae1d645e24a6997962c5c5ea8d8116992996018802f066d29860e9812a8e3b1c743938bc6809f028c027420386121ad411a821104f20d34101891094bb297457e837115b529761c3836f15bd29663a98763178529565a08a05163129465758105167d293e2dd81a90b6d2916092835c93fb006c4fe4a3580de05f2516c04500861c022e5c9530dd6172c1a649df840e277a502c21918b527f607389f9866e0cd4159822c93cb0c0c1bd89e184320c824efc2ab045527762f68c20804328f401049d5945227524e7ca25139d273650e89cc939728544e549c9948a27224e3ca41138d270e52489c2938328e44e049bb944226ea4c8ca111321263e504898e931728d44c5497f946225fa4bdca0d12f525e650c897892eb28b44ba4097940a025a4abca0512ad25565018954807f00b401f403593f600d2496c0231259013e016804e8097026c025404981360122026c09b0099012e01b804a809300dc024404d806e013204bc9fd012d006600c8096802f005c04b4015802a025a010ca890041275653a8020939f29c401049cd94d200824e5ca61004127265488020938f2a3401049c3952a00824e0ca85004126ee536802093232974010498f94aa00824c5ca81004125fe53e802092f72964010497994ca00824baca790041255e528802092ab293c010408d811a0082045c08b0041011602280208087010c010403f807e008201ac035004124b64fc8020811f023c01040418082008202fc92d00bd0036496800c8107262c041485f9316217a43dc9bb10f521864dd886090b726ec42d4857939e215a465c9cf1195226e4e7889a9127273c4494873939e21ca4a6c9df129923964ef88e49253277449448e393ba238a467c9dd119d23be4ea88ee911b2754446495393c23862447c9e1111d02f64f080bc926f27844bd491993c22462476c9e511d923164f288c4916b279445a488793ca221a499c9e512f122fe49988be911324cc44441c192660702490c933124122a649988a89183263c460487f931e21fa49ac98f12fd23ce4c78974893f270424f42cd93820b32101c9c104051fa64e687e891e3272c3f448ef938e1fa2476c9c30fd1231e4e487e88d8b2644362455f92ae157a462c9530abd230e4aa855e893f24d424f48c1926e127a166c8f1059922fe47982cc916b23b416648b391de0b32101c8c50405223e4608202911b230c1014889918e080a443c8bf0405070645a81c0832f22cc0cb40bd911a02f243fc88f0179020e444808290f7221c041405f90fe017a43cc87900bd218643d805e801b2184006485f90be003242dc85b0019215e42b800c9ceb1c3438a8b10989b00cc62640578f02015a6e9c7231ba5339600c8ce4986f00e461b4c058076301269cc3851a7134f635d8d3c9ce70e547114c47808a311a088c03902210bc604f82f083bf02740ef40db804e036a06ec02701b908860148220843b00a410e421f8052087a087c039021d091e01d8246848b00ec122424980760922270c03d09c1138e01e84e2897b00ac25e44bb805612ea025c0250095012601280488afb02842be404d804a013206cc02701b138861ce894699f7011467d4ced806633b2276c04509d913c602284f089e7011427944ef808a13ba265c0330995013e01f804e8b0f02a42c340f1805e03c207ac02f01e903ce01780f281ef00bc07b42fd814e0bf217dc0a705f50bfe05382fe83df02940f74c43808a310a094c041025104ae020812a825b010409642578086095a129c04304a504be020812e898f00cc2634231806208c212cc04304b109560218254899b00cc26644c980661322267c033099d08b6018822c845f00c4117422b806208aa701c53d1c05387e7108e1e881f00cc2074e718bee36ba737c4eb0e0139b60f686b099371ab435381ed0c2927164f089c5193539ae1b58c2a9cd3128437e49af938226ba71dce3b1735322e1198c8a9207275448149ab93c226aa733c199090d39962c88b909cc716143564e6189d615d2440c881010538d626d8e349cbf1a1c41a4df589b637d272ec2cb05920d2272dc0d107ce0c8a72cc1930645395e3f3834c90fb017c4c5887c9cab19a4729c5910b9d38c67188b949ca30c04082836b069a372c2ea4e4f89a21782726c6b31729392e3a98b9e90a7214c0064e49857a0aec1a44e47841a1b72722c0c70645390e0828ae69c831bf4119834c9c7f1d645cc4e3d84821afc37440578f061e140418057086538d671a86e69c771d4c5cc4e33973638cc5cf4e398a3e129a71bc591172538d63f185d28b9b17341a64e338ec62e52718c763173538be18484270781115e127836288ab115c04884549c5b04142fa85d28cc3)) (q (ReplayFast.packedGroup 6 0x3edc281509189ba137c601508f880e1024039508d882e422e1a59089922a1fa27e9c5890be23f4a843c5890be20354842c9690b51420e4d086e8a1030d2c83fcc25121941f610c8b16a0f71f9419041c9839207ba607c213181d41e635c830512a541de1c9835aa0df00f443b906ea0eb0f6c31a8cc9864633242d350738736251a838c1cb025141be2ac81bf18010b1e1a582c7069941b62c984d30ba541ae0648307064534862dc85bb03563482625cd811895305635d8c14a0d31b4c2a35067802e0064020506583da0582831c1a70825418626386dca0bf1e6c37d505d841a316a622c5831889416e2f290598ade33ea82bc5ff0bea2eb282ac60d1955414e15786d6a0a30c94827ccbf1f1541362628df2a097028404d8505155d412632b865b0c9201945128cd916d1411e3348ba4a08b1614358504383da0e540b0504185f2122281fc58b0c4140f605f80f0a0770be43ee5039975e3fbc57b50378cae19145de503598ee0c8a819c5ef1e3d40c60fa829904f940be38c8b0aa05b03540a04137858a3002012c027004a04dc6568f6d140d40ae0a19029915225da813c2b105f940963a98bd882b707b40ad502382d2059406d415b872a056a810c5a9203f334c478501d83da1aaa80dc37d1a4d40662c48b04a02f381c2dd8655202b128426450138c8a16e2445c751175119d64458674a0231ad46e9500f8702267a806ccc90b51402e45c81dea013200c80250078d0a1a0478c50058ea22c3a801c0c70b51400661688c69fff00dc01d8a7b1ffb08641354caf814a02a465786ac9ff73cdc10c8abe9ff307b41ca84869fef200c4028bb69feb050445c81b103bd35d625984fa83ef07dc6ba4ff3805e00cc51286570b7d07de05280a903ee1ac27f8c6570b713fbe0f686091ba93fb601880330db53fae2c58303019e05a443f4fe9807a00e42e94fe790de012a7f2c26f04d60aec1784fe38c9219e43554fe180be257a7efc6270c3e05a40b2863318213f762bb86b09ebf0c0c1ec8f5e9fb720145dc4fd98c6616927ebc38306f62dda7eac9e517653f4e06a85a89fa31b9c3f185ce9f9f1cc43fe42bf857e0b241364fcd847a39e27e5c6bf046e1ba27e4c4a30a7a13227e3cfb709f53f162c585a49f87134c7dd4fc1857a09b27dfc9ab126e189c3f1874c9eeb08047ba4fbd8702349a7ddc5930b9d3ee667d85ba9f6f217449f4fb58ede21d27d9c60b0ff93ec62c485ce9bf7047c3058dfa9f5f0e046b58ed510ed3eb67888bd09f5708347884fa997b21ad45e34fa7884e30aa7d2c0470a013e8e0e780c49f4309443804f9f81f20502125c24b06b53e760cd80c101e13e6e59f8eb91769396618183d91cb13e6610783249ad70c0c1ec8d6a9f2f30c43764f95885610a46004eb386123aca7c9caa1002a006400b89909f2314444a8805f149600327c7c04702853e360dd81b302853e2e359870b0da13e2600b897a9f0f005c4e34f85921a24641e04f83808e2df274bce9701b53e0605685950ba13dfe3b7876b172a2e6c7bec73308d13dee06385b89ef30be42454f778f0e2f427bac74304f93dce0138025000a05027b8ca6714de3a645294f6f823e05727b6c9071a8a05027b5cdd71daa3da61078c109ecf165405a85d09ecb130c2db4f638dc239142dc4f618ac61f5a7afc0d7064d3d762c780cf0b4d3d6e61888c69eb31acc6e94f578ab6173a7aac76f0eda30427a9c6b516553d46595877b16593d3e06981449e9b1acc6294f4b8d721adc4294f498b1a163c4294f4789521b627a2c209051933de07c8cf69e87131c36d4f418b122ec279fcb7b082e2d3279ec9691b413cee3058e9e9e73093c2758f189e6f026c04f826e9e6b12dc39185a50fc6314a799c2bf0592099a24bc49712a512be2c684af0b49226e1a58e5d11360442798c5a51e5f12a436d4f2d978a1dec5e14f2b96e61dec5ba4f298d6a2ea2793c3a1072e2b7a792c3a102753c8e571860b1d4d3c862c686c111dd3c7e2c485d09e3b0c0c1ec80d706453c6e0e484889e33006400a80429e2f011c1364f158a5e1d32789c0470a093c4639686d69e1f1afc6014f0d8f361be2785c72f0da93c262548bfa9e0f0e0c76ac3031da93c1619285a18fc616843684f03828222a44d44f01841e08546bf4eff997e0c9277ec58d0b1e213a77dc72318a53be65b7872f16e1056e08f815a9def035456d4ef581f23122779c59910ad1dce3b9805f136d3bc63a88b10911f09e44474eef958629fc60b4eed84323782775c72b170537864ca86e10da237841924ee9818e16ea773c6051dcb047c2f14ee38d823b862cb89529dbf08ec11b8c029dbb15dc3ee4edb8c0a16da76cc4a90da93b5e08f835c9dab0f5c769c21506413b462cc859702ce300a767cadf07422cda766cb67072e2ce2765c0c71d460c8a692c91b12fa34941df4ec98b520c94763c4a91c8d3b1642d889c9d87094c760c2050dad3afe10686d69d7b1aec6d84ebb8e661b5a75cc42718513ade3978b849d6b0e843ff4eb3884e0d2a758c57109d93abe2bb8ead8eee1f5a755c72f0df13aa62158429182d3a9e3fd839707322b8a752cdd71d470f344104ea18c223a7e1cc87fa9d3b03e41ae4e9b82d2304274cc6111d153a5e44988789d2b200c5ee4abd957a006400a801712e93a4e47f89e49d2312f400689389d1f) (q (ReplayFast.packedGroup 6 0x28741f190df218e282430990fd144a28541808367108e28f4859d0ad0fed01ae0098011001e280c50e806b10762722035ca03143a285421080130022003c8638a0921be184c4bd90fd144a1624180836700d600c485b898b047a0d2448689530d6642ca85bc0130022003c3fb90b7225f200c4e050df940628740098011001e271c86f8a490026004400790e0883f0c041b3841f021a0d2a7b4c2151ed1437e0098011001e437a896c67109ae173a895c9d110ba275c4a284db1a8213ec33285770d4d43f686390fd141144a60e2812ea24f28c4359898aa24b2874890c0130022003c88fc83f108a442c52450c7a18e447c52450c78026004400790c721bf271c50190dea1e743cc4ea511f8026004400790c7138e280c50e90e1900221144e450c7942a0c045018a1d06ce004c008800f21c228a408290c7222a447c6b889baa23f280c87d8a1c9ae316242f880d51ae1431e50a90e1145204141808a03143a0d9c0098011001e27241f190c70bd618345128a2101aa16246b8d087064623fc483885d1a8a35c24b4c0d50be225a442850fb8026004400783e3079e272487ac80712f137062fd8dc0a1c3181c863c13114060c4c61ac3a30ff5280e0098011001e30d450190c69b5b162c2f888510cd236b2501c011001e004c8708a41217e43845208a030026003c00889bb0bd617ec88f8a089407438452090fb1492280c87a8a30a23305046bd834ca10708f484150f5806600c487a86d8a20f08f426d8e50a1eb004c008800f0e66444a501c011001e004c0188c3521c229047108991142a0c04501899d121225ec1b48219064a03548834a038022003c0098031186a43845208e21132228545108a0314193d56309911e94070c0450189fb00460da410c872318a6433c35c86b701ae033c7aa50cf84321c8c86750f18f1a2202876c0af02d510be21781010695438688c8c350026004400790c7900e2722366c8f10fd2254c669890913a616a419286cd0fe542c606a85fd1406008c69c85a9032a14dc493c3e910c2249a61aca1521f628648788c352162282452480130022003c4e389c921f226441b68ff3218e24544ed897b002600440078ca10fe643d44dd50c783da0044007801321f226441b684270612280c4fd802f005a008c1a5834901f2056451085eb0c1225ec5148ca1046a08e42c4810d02161fcc4e88cbb10ba431c41585cf0ab6134c60150c78026004400790a38cd2428a7f9c00f002600444e7860f1fe542c60098011001e27248588df9939e195c6fc50b19492003c00880131392271c1bc90f91322109c18480310bfa0354870834921da431c5188f112162262a876c0130022003c4e38a49107a0082870c90d19861b8419183cd21da2082863d0c7064a1b844e990e10fe530d60078011002643c44e490fb149230d450a4e0f8c06383a884c6b31c0130d6008800f002643e44c88a19084e0c248848c352242428a891c5fb137530d6008800f0026200c51c87f70e0642dc4c5897b0f0e1aec61a51219432109c18480130022003c2f586070c2628a44c786692149447e1d09064a23b004c008800f0c0e184c514898f1442446e25b9086a22b004c008800f139e18347f950f1943243ec50a9115142244648788a40a23343ec41b8a48a22b29240098011001e445488bc837138d445688483db1492109c18480130022003c88a86070c1a184c5148a25131e041406a9080a22b29240098011001e444c88483090fee0f6c019802f0026004400790ad0b76273a889c83900414196017802d20c944463099064a21f0cdc2378338a21b24541a650bfa17e273a885c801139144261b6836b1482441e8818a08a20b134485dd0bb122543fe2c590fea2070e84628510189b638b287fc0d520e943c6017803121e143f63078e0ea1f7003c0098011101228e440089c9006600c436d8759146143ce3008e0e986b08f48798c34a1f300bc01890f788020ce287ac5eb0bf23fca879c36506d2299450850f1873a0cda877c7790d7633aa876c0130022003c318864912ea43ae2c585a69b4317bc6d050e98a6214cc6d350e78b1634e2872c4210691438e66189530d921692870c7211419437e41f8a1ca1bb13bc2f440978f561ea404b50db8c0e354a86cc6f921af1bf43d38252a1ab1acc11e8e79122234544a28c3104da14143748dff85ca15dc6ff50d38d6e1ae442750d184324142867c4b718a60c943f1900c9b9b004c008800f0e62262c6e6897aa19b25a42d64f6f805e00b47b750cb8d6e1ae460850c9864a431e10c8a0ca18b40a40a050c389b6011c38180d50be2162448288ff120e251442e8cd31a8a140c6a085a7193243062bb86650c6207643564f6d9eda0c92856c733215a28c285fc60d1c1d42f647890bb91e638b285cc4db1bed368e2c485f101aa368c6d750b780260044007872f0e6228c485ac751004142ce7a18a30a16308f44bd50af8dd6040c76f50ad802600440078731131625ec7ac8a20a15712e42588c10a1531b6c51850a78d76367a852c0130022003c082834b122623cc6d78591214720144ba50a18c0216e284fc23d0d7a0d340858856a13b03b419a509b8ba642666cc86eaa12f136c38b80470dd64256233850288c308f408284db0e2e011c716897312ee3454454891504da050c230834ea127136c2fa80471c5a) (ReplayFast.packedGroup 6 0x274c4e8885b21c621744c2853b229e1902018c03300622824034c6131d3d00c6008800f002600c44c88fed1462025c2c48a2901aa25ec1c08ccc80cf004400780131392019c50e88451482288485f80130022003c01989c900ce28744228a4100d225ec1c989910732263c1b2809714523fb45188589141b03546664069801e00440098067143a29944c8806906f62832034c011001e004c4e48067143a21145208a65132220ec524880d14320c0c1f18865144a211c51e8fed146242b488e87fe80cf003c00880131392025c5148fed146200cc0338a49106e290482a83971eaa2894532897b131e16244c8838101aa33344dd40678066110c0078011002627245148fed1462447c4c88da5138e019c1b2897b0e4208643f989d30dc2316c89940678066110c04b85c100d2019c007835d101a104c2438ff9038a04aa6d2c0970b8200cc1cb8f5508d20d6c897835c812f004c008800f13aa004400780130066025c0108da51482181c68189911c1e28945148fed14621fec79d87f719560d944c78703143a25ec06a821921f6433c5104da580260044007884321fa272204bc097141928e6093835c812f004c0078011005a00cc51c89cd1fde263c5148fed146237344e38721071a025c52488371fe627243f9860121f2274c5128a211322265406a90ce812f0044009800f147227340198683088636948ad809710693fce009800f002200b401989cd1fde263c1c68fed14621c84514802f106e27243f990f91fe2274c4c88a2519861b8410c80d5064a0ca43f38303054e42c26d2c0110026003c51c89cd00661a0c6d24dcd8026003c008802d006628e44e68fef131e28a4303839721b61ffc4c88381219128e60198fed1462004c008800f1b9a2724422883b148229247078607144a340c5108809132228e41f186b512f60dec6e98f6f860644ca6e6c0331fda28c40098011001e3dbc4c78801149220fc5208607222a340c51087fb0fee264425b836501aa37344bd821921f53dbe019802f005a004c008800f023e18240ae8399224e271a514c0330026004400785eb1452282487989c71fe627547b7839521453fce0098011001e43cc4e38a29141217bc4e78ff31392211483289cca1e728a450485eb1d3e00ca514c0130022003c5149123144928a60098011001e43cc5208e0f145217d44dd50f3801e004400985f721e543ee4ce890921f60ca2832c033002600440079055138e17dc504839520c9459e4ad9165808e3c4c5088500a2c7072c0954ccd8e4612dc66690ce8837040c8b141c182ce106c0e051638cd63c7a8b0c2ed042e099a8afc70b09b612dc7d2515d93a62654629514b808e452a8adc033002202440939130a2b3049c1b1515787ce0344194515585a2122a832c60f20c9453e2c8914ea25f00cc0348011001e04ac1ac8091038a0954245873105f943267f68a310022003c0098a65132228840198f55131e415451284b701aa44bc4cd899d19a624242d487e7219144be009800f002229944c8803320aa28947f68a31096e3734010876313921d4489750cf8432433c3f28c52a2a707142455151895a1adc368514f8cd217428a6c5830fad452e26a8500a29303e420a835ca28f16244a951458b12174a8a1c0d51da545061ca811f1a2144fe08f86091aa943f641e90fca27b07bc357513b85ba095289cc2df04a900c6019802f00620e4c19b513583da120a898c25506c5449639f83bea23f00cc0178031071e0cda86fc1e50d51429606a898e940707f40f983208067004c008800f0066271c50190a3a23e2872650cdcb0ba52856186858f12a528462a6857c80d712ac60840338026003c008806b142200bc0188337073e263c89283390bd6437c5018a1d142a00cc5248421194227241fb8a19061244c451490a321493286501883b143900ce009800f002201ac508802f00620cdc1cf898f12f644943fa85eb21be285401986d9146244c45148105226a18345128a21194212dc860834b226f0c2489950c1808e24344888913198625146a288f31b4e3c4c0a190c11e3d355e0ec8d56a26b280c50e8a15002600440078417226720344bc51318c0e44960358a111406287450a80130022003c892830912f244c489989c8a26300bc01883f706714496892800f0026004450a8a03143a105c4bc8421226144960358a11140628740348067005e004c008800f00620ce489289c9082244ce41d9131901a2922892c013001e00445018a1d224a008442090fca24b449452090df0026003c008897b142a318c650898b047a0d244888c311002292453a912ea24b280c8925127907e43f64008a48a1bf01ac508836514c9431e39987f69da7162c31a85a687c30f8476950b38c0a16ea846c899022101ae8638a09142a0c045018a1d06ce004c008800f00d62754304908d13920f8c4228847148228f470790b3144942364008a49001e004c008806b13aa423433c8975218e28247f9858b1406287450a84210c120c041b3883f1082290451e8c6321be25ec4c590a98fd23a3e11e8e8ea11b280c50e8a15218e28247f9800f0026004403589d50c120c041b380330062201c40188050bc6286451c897501f2162c84686b52151437e0098011001e20fc4208a41147a1fdc6318733224d42de469824680d701ac52488010026004400789c91406))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa688689a8954b081c1164aa1823e356254ec01b01ed2a6620b8d96949b006c1028a2494130c041a6490b869a219e6a5826a83ef0c0473540a99d32354c07840a7803a03c2052c8d10491028e09280c481331acc3744089840a08b2043c4a509dd0216180832280cb16443348d4080c7006c0be406180c6026455a8aa915aa02a40528087010a02240fb85eb0c1a183c3008ad115322ae45588837108a210c56c8aad159a34fc05187f313a2217450486ad157a19942c8806080c7026455a864500c9018605380a500c601846d785d1154a03e42218d59101a104c24440a38152029c651409995522b5404c80a315b220dc0fb861315a1214631e84b30b4907fe06380f902b1028e04c8aa915aa07dc3098ad10146210c56640a38152029c6b080a9014e1f7404c81f7156232bc26d8d470e06184c56885890bd602a405280a30eee219c6cf86e70cca26844d38c310d5a330c47989d70c62174c3f985a701f20d940638156813302646b4859b03ee170430a40999ad22a645548ad50152029c052890b0d5a2ac433281ff15b220e456680990fc107fe33285890be245bc0ff8aa51b5e25bc4b98cc31862169442884b715422b0454e8ac5149a1cbc56687f9108e370a54ec4db1b8e1c0c3998acd153a08f484987c70dd9371e3fc8365073a2a742308aac83ff16242f881ff155a211c5668a4d158a27746a08ac112de1ccc66187f910a2371a526c0a9014e1e8c6ec4a018e5e1fe204cc7031ad22a642f88a4d01322804399873115622b0454e8ac522be136c857893ea2ef03e468d517581aa0ca28b9c1030ce617427abc55d1ead44ce11383389b6f1ca4218c047070e10c26b4cab91ad244cc5684d879db216926b4caa915aa32bc6b44d85841a09aa648c42118552b2638786bb21492aa605480a51b6e1ab40fb808501122aa456886071b092aa605480a7010e02244008ad9107a2b343ee87e115522b0439688030f7d2aa60448087010a36dc410880115b220fc55684011f260fc45548303014e02a441e8acd0fc21c0c0fb8d87100a200c3008ac9156a1ad405480a51b6e1ab40fb8087010a022455e86910c122a645588c9120cd1f163e284faa2e30cdc05f8a24a2df021c04280890c6a19f455e516d8be636c28b5c5891b6145a6332885d1a81456e3348abca267181c0fb512f896e18d4665512786123d6a657cab90d0632ba891c7150c6a34e2890c953223f24346154f99860a3e6288ec16102be02fc097511581da16e268bc6d10fca0c92241c437071e01b4884819b03420f2c2418811059e345c1995109871e0cd287ec3d5166943ee59a8b651ba22d7287cc35f22760d72879c1a919da432600e80f2a17f0ccc858c3f307ea01ca857cc5510ba3f442e785d50f221f8c2c98595215d3f4662a885d1fa142b62f88850a14b17d46d850a38c0616da779c5971de506663178813038606640be508f8f4a1a042ba50678b1617e45ff5065932e240c803d07b0da13fce30085e09fdb0be42424fcd968a1d4c5a34fbb954a005c00a801913953d560e981289e7319148504f199c8e2de441f8be89c8f20dc4228b7a9c372de45b18e1b169538ae5038a9710f9389650a830b10ad383e02f89b70ee137e6365907a9b9b0744094498f9532005c00c8015131d36a618091089b4b0c041b383489aaf07440954d21834e03c266ccb1f165a2c8c38784db1b3e1de45954c6f98960d241a5823d020a2bba625cba71f9a2d5260fc4911f75003e0078c4a981f003c8474a79801e401a532c00f20cd29260078d209483003c79c4a3d801e3c62455c00f11550236007808c8117003c0454041801e0102047c00f011d010e00780429463003c53c4045801e0112516c00f1459198600786609453003c7154a25801e3892510c00f19b1194600786509433003c60f4073801e01ca504c0a9014a36a24fdc53d0a4126460ce817c92af0aac1464217842e00844ab839d1322271a4abc9fb0802353c007895706660abc71549fb801e010c0208a0906be003c4fd808b011a2862504c00f13f6022c046838f143127ee2008485073a271c10b80211323200441e89c2842f003c200808b011a20144c88a0912ea0e741cd838f138e263c4fd8803104228644e088070c62122414982b50d46195c10682290fc2273c4bf87030b1617f410b86b5199527ee20089fa943b06842444a199002201c22d4a0988020be44fdc00f12ae27ea4c8c00f12ae10040458043008202344c882f913f738ac41049918802201c242880106be116a497c4b90962303a10bc97f096e26ea09fc5d30ab2174204bc23b1e661ba2033c1030ba206d409f40338ba2355c09f4031842e084460840239c8e0ca2009c213060a0c92008c105027d003e033800f002600446fc8a211fda28c40098011001e00c44e3871f012e12dc2c48067145200cc01183650fe6274c66185a92242273487c8395214a2642011c067002600440078031138e008c8938a1c8047004c008800f0062271c7f68a310e3e025c25b858900ce28a487c880113222924011898f070a0354017c7f3005b24bc2d440238022003c009806721f2264401889c71fda28c438f8a29005e00b40f6815701f225ec1c18c6f1fda28c40098011001e00c44e3871f012e16240338817145227ec0118219070645446298ccd0fe61f9435c80cf01ae) (ReplayFast.packedGroup 6 0x4a8e34c87dca54307542b982e1253f005400c89c2a53b15cc0ea82e1002d3d3e0ee8f4ea5374a5c5ee5299824a17a294bc75117954a562208859071e10fc8c9835ea52713ac948c01724ed4a3e0658030a51b2dec4248be2a517461432b9289865a2082943c585250b303c41052839a2a2514136850305ca15dc3ef52818eb22dba93fc8cb10f149f634781270dee17a293dc759178149e63d18834a4ef13a42758015008949d60d181ee93ab006400a801713a949ce2f484eb22f949c64228bd2a4df094451e8e5f8f66397a936c251148217a2437d26910690136437804ca4d706a407952698f561ea45324a118a02284428252678ec62f4a932c073098a16da931ca2501e601b411652618eb22e1a6a4cd490281497e5c387531711497615782fca4b7494c5d752598ac613b292bc60f23f216e292ac227066d494e91e8ba8a4a30944227835aa49f1ecc3da9192a49b013c0af524b84521b6a73bce770bd149262c48e00a1e30b4417e50e98f1e43c26bad0e91ae945b63c386bb22d9491e0748334a48b18d4312524387fe0ff4039524181d601ca91fc6030bc1072635881c90d4d48f63a98baaa4770ab4148523983c6114408d81d6a46f0e74432523593ca1acc6874eb18df63ac437e5233844e1b6a918c75917490a2e1458016a45f246c1df522d880e0ce2915c4ed0e0148a63a98ba8a44f0fbc1f6807287f70fec1fc8072a44b142460b52238ec62eba6f1c3331bc60ce2910c7591751487e21b835aa43b2c1c1c48b6aa4371e1c90cc6692149485e26d8e00a42b0dbc185823521c9484e1b283371cf548469088b0b0e2a2f02908c7070e422c3285fcbc90e422c52030c061217d003e030800e981f01846074a7980c229e2532c06114c929260308a489483018452048ab80c222aa00bc061002d005603080148033018400c4e7780c239da330c0610cc128a60308a2899cb01846724a2180c22882328c0610ca131360308c4c988f01846234c4380c2310a039c06100e5193e0308a3d002a006400b80450dfd1936030864f0c9a01ca907c1a3213937162f98dc4a41b20044028bbe9f0f018400c8f86a41715bc2b98d9ca4132f8c2108b74a40f315460391ef0fca0d322a1c6ab0d5e150c2c352059bee30cc1a550b180c242c2901c2b3240306ac2084f8980c200647c451ff8ea62f328fec843108a2dd26afc5e308bf02fc094413982723e2a14fc369047a1c2c35982190da2264c4ce8c55180e238448480990dd60d241a6809704ce0c84192855b03760a7c22f81911102357a8fdc2df04a53f1e7e385d2a3f3018432a865900e547de00d8c69072602fc4fc51f580c2005c00a801912f147ce78c8be4a3e32d3c41f8b60a3df08f438b86eaa3db136c2fa918723d736642ea51e98ad2129429051e7824a0d8a8f2c091012a13b48f1c01d025546560e59194a11f13ac2c1908ea3c306840f751df8e5a1bea8eec5f90e3e12dc27d51db8f0e2caa8e7d1cf1659476611e8241043908864658220a3af07b435751d58ea62caa8e9c8e310e938967128952a1db189430f81b921d947462f5896ca39f1d4459551cd85ea1f728e5c6b517fd472622384451f25471e17c848ca38b0c245ff51c380c240ec51451c180c21f643eb82f90b0a28a45108820a37f048c04551bd884e0c241a84115822a022a8ddc5870d4d46e60f286aaa36f074c0ea835ca36b1a743ee40b9817205aa662c047198946ce30385e0a363094437d51af92a646b64f3882aa35712dc2f685891a82468c4b751a9965a469e41c8b32a34b12dc2f685890d66136c38491a312de26846a088250dcd468e66188190b4946863ac8b2aa33f2c6c1848b189b130d9c6c4519d96b2086457f4a5594aa2bf28cdc36706f62bf28ccc1d108a5465e5af876316b14656061817c8e0b1c243828b88a327018400a8a64a323132c2a3518f823a178a8c6cf5b1bed00ce1808589020a03542f8836b185624344898cc31a8a23cc2d38631006541fe83f8c2aa317343c4f2518980c2005c00c8015139143be16f8a3ca0eb049c2f14a3d80c228f2744ce8917913f7e38890ee88c317d42304da38b1641d2648c37119211ee61808da28f6f1edc04a87b89d0b162c7ef449989323a12712c7e51c49433e39190ce806300a4018492f805224ba230c36f08c1424601e9090a0eb0c0c83a4f0180523c0276fc03b1dbd45b6389916c95931de4564515f8be2457a87fc30321fd425e2fa90969b470dac6d14eef94663bba20dc5f108350f861bd83e0951b1cac5464d9b8d76366a8c3c70f21711eb63d68700a30b18047f84f7585363dd27a2c2d71e89021e2b4808692af081c4ab5071818641c28c1cbcd0ea62f3a4c5c061002e005400c898aa3031d8c5ba517f80c2005c00a801913993a267448bdaa2c7030c8b1517d80c2005400c8017145945ee0e9836290b3018442c4a3d802e28f28bcc8a912d545be4e986e11bad39ae184834c9cd30e3c6f8c44306b537ae2138e789bb308cc73c4dc787261fe26e1c01b044e28926b4c3e31ac30d9c6f84d4b9cd2131a6a3c0c9064934fe023838704dd346610286fc995f081487c4ca3823e0e441af4ad9823e0e541ae4ad581aa011c6f54ad1803603c2566c0471a32267a562ca2522e2006c87c4ac18e66327255cc0d506d60c8a55ac4211b492ac63768aad8602)) (q (ReplayFast.packedGroup 6 0x337c9cece030ac21a9a66fd3bb0c5d103e9d8880b081e4df420a84a90e064e7422d809505c20b7416993a50fba4a8c33286790d3a4eac9df85b9018e3a646a987fb26660d94487934913d220ac99a9345133a24248ed8e0919be0c8c1ed919ca3b7476c59453bfa6fa202c9ce845b012a0b8416e93a50cf24eac39b4fd1906e2d8c5ed8b4b16622ebc5e98b8d06120db43c385f309b63f44191490f97b62d2c5988baf17a62bdc3c381f7121e20aa9decb4d06da2cca9ddd3510b714e769d8937d269610fc9dd867b27394eee20793b120aa10fc9be8fc90e6e4eec356819908f200543d287dca7771f3c2c1917ca7730e3c4fc53b78bc617848c993b5824a139402253b1a63a103c9be880b08b24e9433282d305c2115420a84a90e0619e495193af0e62340c75093b116c62f245ed8b7917d22cc45d78bd3162a2bdc5c689e50f0e17d426d8fd19fa223fa9d8d3b127672dbc41d8bcaa7634d144c98cbb14da20ec4158b730f0e2dc29d7c80b23e54eb693d8bcca6fb024c9be53a5812a380c31793a526394eae38093a9894213b29d3c0c302554e96207809126a216e416982dd05c218343ee854109921284380873694fb20dc53e53a397b61e1c5e953a18b12367a60ac0150041103e409840e97eb08f460a4bed97da2d241b38b7697db2fb45fa539f96ba2d643a88b5ea73b006400a8d912311103e20781cd14694d368c987bf26760d7a207d34d081e18bc0ea84cb0cf600629cdc4db2491445e33d8019002a4a7c88b9188a5534aa45f3883917bd4d460609350a73324843f45397908e2daa9cac5891fbd4e4e8128be4a7231fec9c7c4770d614e365e58ba1171e2f548d58bb0a69b4d3417082d327121f729c5cb870bf22e6251ac4cb099e007451a53898a82133a9c3c2d305c2490c2a087dc882301bc0388410a70b2fa45f0884116f14e0e5b783e3164d4dee11182b4a6974d2c9be801705b221649bd86d304154e065c68bdb17a62ebc5f08af723da2d2a883cbcf16222e245a38af3220e2eaa954c837255147b608291eca6ff20f45f0537d83aa0734317880f1c054dee407801f09921504402931d26f30b4c17087dca6ef20e499353759bb637429b9cbe917961d8c5f1537183aa0734317536f88a2113c00b536d96c64dae5ac93678eb22d729a8c19b02f94d2e409880b26a24d2c369867b0126025422d936708b2006c9b590550e714dae04a809308b2160c356819908f24da62b687dca6cf0254049801b101e093c105920b052201b40be862f26cb15a42b68d9ca697024c409801f00361324037853d2695364e5d88bd51b262e3a42ac30310a94d8e5948b231656461c58f5351803e4d4428a84c6a6c30ccc19c839123c1392e5cc8e4b17354d7e0ae815f034203da9aec6bb0dd14d6e5cd858917554d665cc86bb172d4d5e9219355871e0cca9a9cb550b122d4a9a7c01f00364d3c31753519026007c2638093003601bc9a5c17d26954d3e0be806f098d4d36402931ca69719ec3175349932e268c9a29342a68f025499853459b924cfa9a1cbc3174a2f045c1934189b6366a99fc6d10eb24cf65958219161d4cee23a87dca6730e6c84e533797b22f1c3ac8be49eef3ddc5ec533597861e1c5e051f39c8e47ca999ca6d17d14cc617d87dc853f0c0414f532f8dda2e1c26d8ba8a65b2eac5f18bcf17ae4ca4853c787214d4cae5c68be1175e2f6c5e98ac915ed4ca65e784db171137266e48bc30d762f02993cbe310762dd2812d02517bd4c965ca8b990ea22e6a445c88b17554c8e578875115d921265f08b7910922f92990c30106914c7e59891d5a3aa2cb298eca591d114c6e5e38bdf0ec62f9298cc541098d4c5e6028348a62b072c061812ea6272f4c31a8bb498bf1cc462f531189b6162427d83bb11e14c3e037807108254c363af8f6aa617013c0b0530984320dec135530786ca1fcc78c85fd07362be2982c423084a30026adc3851ab54c0e11d878b0dd14a760f6860907364a7424682f705f24c0c35586af0b0a013c03981a902c14c0e3428681253d4a761cd860903da490c2c286af0d0a1a0494f82f709164a743ee529f802e4a7a980c5410a8a1ac28c6c6bb23194bfe21f848aa5fb1e7c3d091929c8f391c97dcb7710762f9a97ccda70b4a162c5d1524780e6490c92352f78dce322664487f2a5eb0c4447652f38c0a4452978c5e10bc613ac08e9192a5df1d445a352ed9d360f02975c0ed21654ba65a3876316953a6e0b28e9aa5cf2d143a88b40a5cb0b7412952e38eb22d2a96fc68f25bd4b865488b4aa5bf1a3451e52dd908a4b064008b4aa46348c45d4527d906a4b041b1927d24d94b6e3a98b5ea3cf09441b191e70bbe2a0296cc11f0c12178a96bc11f25ab0e541b052d389861b52968c75317a54b3e2dd8a4f01e14b365cf8e3f9c7e2e52965c75316614b2695d91e7089e20bc93b87009cef00642728e769e8f3d1c2d452c78bbe0d8a911cbab24462e92962c0d5169e368c5bc52c389d20112960c127249d479e95d836323ce493c95fd2b500814af62fe85f915c94aee2289158a57312ac74252a1809e056294ed29d25414ade87786fca52313ac220843f25214ad62748700a5671ac43408586a563161c3584edd85ca3b7428152af91523e7c1b152ad898a4aae5108820a553210c5f152a782d202f2952d29b17c5) (ReplayFast.packedGroup 6 0x19940ea93ef09864fd4a0587330e5e013c33c867b0c961a5c3248693003201cc16c82d3056a503c206843f08de4f949f3911d1072243aa07cd0324861152a06cb1716663ef457c540ba7ea4fbc1aa840f0c924dfc0ea867b0d2a4de400c5409907e20f45ba54058c9601ca9fac67d06a94e9e5cf8589175d0d569a586d3081e151420a870327de007425184a10986202c40283551b9a1cbc3db93f523664c9c9d3843f088232ac00c869f0ae94fd69fa940508aa0e4ca03c06915893736405880526fd0d569f7840f003a2014405934b0986128436985450c6212a4381872d0e66192c1aa8455280a501c2f085e90c123732a03d4031cf650045cf8b8d175e17b48fe5403973a2eb45c585ed28055006a00883727995016887924301e64fe61cd833286ab192c039863127ee4fe42f586a10d3e0d54a019401173e2ebc58a93ff1661500e5ce8b6117b22eb45e88b2f0b12369c35d8303203d500641b8bb116662c5c5d093ff870647f21aad379227e17a40e8835508b20be424683cd27f632dc5b18b9f162a2cc457b838327fb0c0c3f98c771f794fee5ce8b6116262bd459780d507020c0c8664cb7906e2d945ea8af916662e3c5d080d5070a32dc6ad53f9803e47cc17c843f08820a4c00c82b50b0611cc35753f7a6ae47ca9fac1a903560ce296dcb5d25b62d8a9b8c09326e14fbe207864527dd4fce5aa810515c14fc65ed8b8d175e2f4c8c38be0a7df33b420753ed88ee1aba9f1c5fd0bde2ba28fecc391b4d212642491fd17be211c5bb53db86123f7a9e7c391066d4f263a989c0a77707449d2c1cd018a022a9c8c3db07aa2c729b8c09508b54d2e2078645269536468c48019002e00546c8534b881e444e2a284ce881f203c2074fd1a1620ce265bc3032069103e4098805279e4dc4207880b2226131465b873320aa116c04a85870c1a4e4265bc80b26fe103c88984c50986202c9e793710da64d2c25487030e5a32dc22d809505c20b4c04684ef274a19946f3867925461f742dc85770d3a031c07093e3074e12341e68fd1171e2ec42f993869bcf490c6f353a5a6e2116c04a8e0305a60b842548cdf0c5e17ac2d980c3221e17a430787dd270e0ef42bb883717b62d2c5d78bd3162a2e349dd8af6996f202c9e79371269610fc88b8cb6801f0e3c0078332a6fb40ec0394cb79016103c3969113279e4dc436984a90e064f6c9d2937d0bd6183c9c383bd106e2f6c5d78bd3171a2cc457b86bb0f0e136c65b8d5a877b2f645c58bd116262eb457a86bb0f0e136c1de538797ce2e3c58b8b3317aa2ec457c84db1ab6320e0238c82a60f2e1c5878bcd17524f24578511390164f3c20786d326961c0c88993070e661cbc20a938727da19e49d353ed8cca4dc422d839d0666490c2608d53011a17ac88780df0cf24fae8f69381279620e49ad932ca7d32f6c5a58bd31ba22c529c3d37108b6025467d8e03082a18bc9a8910f270e4e9e9f293e710722d8c5ed8b4b173e2ebc5e98b15274e2cc29f3cbd716be2eac5a38bcf16222cb499483030d761e1c1b48e12a7cb2d945ee8ba117c62c5c5998bd517622d349d3c30327294e1e2f485e10c1641c2983c80b22264dc422d82d305c24f3c20784a9274e4c1c9c3937ea7af4f045f453878cca1c0c39686790fba15dc9c393b5173a2e2c5d685ed27ad4ed641b93e517b54e1e9e693b4a60f103c9e7880b22264e9c9f087390cca202c9b8911308b60b849e7840f0da612a4381938706660e6c99d85770d3219e49f1930717b62fa49f2cb9f175e2f4c5c6858922d94f8e5ec8b8b17a22c4c5a48bad15ea4eee35d93baa60f20dc5d08b8f17aa2ec49e6858922564c1a9d3d37108b6025470186d30c5e4d4488793e12533380c31784a90e0633ec94c8c9b0aee1504263801d03321aac2f593b527ae20dc5b18bdb173e2ebc5e98b8d274e2cc29ebcb9d16c22f645c58bd1175a4e9c59753b596ca2f745d08b8f16662f545d893a786061aec98850fb96b643ec57f52998bd217843049070a2274f3c21f880b26e2103c9a592990e664f749d3867b253e006400a911323114e9e3978255072e18bc9da8cab0c264e9c1af53b5a7ae181c9da529990164a649bf534d8f7a45f294cc40f279e202c94c934b087e1cb412a9371087e19ec00c931926994a669e7843f10164dc494c937f193615042c18019098d4f86396937ea7bf17cc2f78b7ca79b4f345d04f519ea22cca94cd3cf269610fc405929927b64dfa9eec53d0946131a9bfd2a917d24dfc5f253b58bc64ed42f053dba6e24f3c9a5843f27ae160c356847903d611dc3ee90f90ada4f668ca862ea7af464c9eaccfb0bd14e969ab838f0a7a0cdc9a8862ea5334dc493b92990bd24e948c9835903321c042b386ac98972cf46258b06a7a7490c19c53cf900a4f3a9e8cb61165e0c0c1e053cf9016103c9d793858e664c9e9c2932726ee211c5bd53cd971e17b45d853cb97ba2e3c5f18bb117aa136c2c486bb0ef2367a9e4c4db1f493dce8b8835e940f3dcc50353c7a6a62d3c5aa8b3516a22d6c57f846115c147b65cc8b9116762df45cb8ae723da2e6a9e2cb6b16ce2dc48c38b74a6e3024c7019370a7870c0c1e783c0a7832f743a98be2a77f0254229440f9026103a9ddc23d212d4ec63c3882aa74b380c251808e881f2014207931ca33b467458d537da6fa))) (q (q (ReplayFast.packedGroup 6 0x8f40238369020a17d488c4087810e18b491f53d9a6a2131400786d328aa4e1266fc5870126159466f5385801e202c9c25351801e1b4c40583551e8633b49ee806f00e215044079351261e4e149f593d9272b1cbc399919f0e064f94995861328fe2f4c5f08b1517b62ebc5cf9395169551fe397873310722d7c5e78b8916222e6c5d58b2d15e6519e86183db1f794cae3fd86a70742199499553eb8e660e5c1ad90f109094f66303867927b14d462a093dd19da1cbc39986d30e064c9c1ce833728ce354c86d85eb28fa070c9a8862f0cca4faa9ecd3d90bc5519e1ce946715894cae9c0932b10724d6a995d32b23da20e45c48bab0bda4cb2a3ec6131aa5519e1ce83371a36052c6a9546397822c345b889e51651413e10c904f13c951566a9839d248616cc19d542196e2105c5a153f791fe301c70e4cc1843233044f2521386720ccc1cf80f2881f330c6d3400f881e003a88bc5e11ec713446cd4e1d847a3872542d39128aa2c6a1dec11b2325003e402880b222e12a4381880f001e518c3968a852426519c97b8f6316c22f645c58b1317a22d245d684db0f0e1aec213830923e6384c1de836906ea17ac597911515e93d8e97b8f63106e51dca149420a70f041475952f797ce2f745ea8b17171e2d345d886bb06ee17cc26d9386a4272a1488b94630e5a003c407880b0da61c0c9ee84c700de4bdc33c862f26a246546aa85e90bd6182426893f724262d845ec8b1317a22d2457a87870d76109c18483751c25484e90987f313ae30c4a27c83727d14fde5f38bdd17aa2c5c5c78b4d24261aec9c3d44f0fe54bde381880f222e518c396880b150a364c97b934f96c22f645898bd1173a2d245d683091ba21aec2c48f5aa5ef131c2a091f3276a3de63328c9a9b272d945ee8bd5162e2d341548309047a1aec6c988c6950b445ca31872d001e203c1aa8a8528ce19e47bc4fdd9dae2b127bcc4c700de4f749a7862f232a17a41b184ef012a0952542c80b222e518c4078355150a131439686d309521c0c9fb91f31ec62e2c5f383bd0bd6415c2dc8af501d60e540f68f7911550ef65ec8bd1175a2e2c26d8d9b134e0eec1de84fb0c1e07b47ee4f639ec620dc5e98baf162a2e345988bdb0f0e1aec2f9838309b64bda7b1cb6517d22c5c5c78bb116660e0c2f983db06061fcc9c389d30c1e3d8aa3dc7d5091550a6a1490570bee2dfaa3ccb51083a2d9aa3bc60f22292a1688b9463098e15049ee880b0e5a003c40786d306aa2a14a3991f3193619949da8b6117b22e2c5e88b9d175a2cbc18186bb28eb16242f69216a8e72d945f38bdd17aa2c5c5c793cd05522ccc1818383138a50e64e98db2950b50e49a8862f0cf647cc1c7947105ee1f748778a85287e0d82a38ca3d23260d82a1cd3cf0c2a50e2a37c5e328db15bc277546b84be3c4aa33c6790c02337c70185690bc13d0619b847b067105ee8f086aa8187030c020400f901e202c88b86d306aa024c0488e0319de518c39684ef19d23d04262800f04ae4ebc33f81e5038605ec35587d52486183c1d3848a9e7f3cfc5b2400f8126380c262872d19de1b4c1aa84a90e060d8c1ae823306ca47cc0078e730cfe07940e186ab0aee17ac9c383bd0fe6275c4a28c31260e29d45c28b0d1e262bba6c9cc311b253d060498e03098e15040e14cef83a6072c31742a99e822e820e1c67f28ce18ba0bdc62f19de05ec0e1807301161224154820aa8d31a74244546783861ab2a32c2f305690dfe599837f16f5518e405937ea8c3495c1d4545f974e36bc577545d975236bc578545b9fbe2b6aa2ccb8915e62d1c9948e2ca7c74f8c5d68b9d0be22bd29f1d3e3172217dc5735457878a0f04161827ca8ab0f8c5a754538f3a20d2a28ccad141d399e0ce8e66a89f275ca26cc3123dd512e26d91eea8932d5459e8b6b082e312aa23cb391a822d0aa22c4db0d76510e1848e00943b069c50e527fa4fe0872a20cb75082e2d1a540c309169128b68be8a81145950fe05f8040a5df2d049778b44a22f20144079116a5d34ba45a04d1d975e2e7c5988d1d15ed50f60bd808aa22f445c98e543b8446082c1568338a8730cdc19c841108fa1ac2a1bcb4f08422cd2a1ac3db0789445e4079116a867179405f8a30a8632ebc5e98d41171950be20b8b4aa33f38248cf542d884e2cea88bc805222d506653e8be4a22f202ca0c84c90a82445aa15cb8d17a62ebca0e84fd1bb7376c415542995d217cc57251178cf619fc39b91f32822005c88b54118f4e5042532d429002a299451e8362a8531e9c12893aaa84f2e94a12d221175d508e894941d96c6109c5a551299522109c9b549fd82c227f4894815ca833133440583550e063f2426484cb283218bc0378541232a507ca0e85eb0c1e4ccc53e942196c62f945a58baf15ee0c242138a9510da30aaa0fc62f0d52070c66f541d8c023552a0dcb59083a2dbaa0ccfc9099218bc0378541232a0d8c39b84570dea1bcc12880430aea05ec00a541796c610745bc541584322cc2a09c7ab28230bdc3ee540f803608b2a05c41716dd0d564098354a7eb4fd43c0877b17994fd65e7878717ad4fbe33d8574899b151432284cca7cf1ccc264534b85b20b4c15a4f299e522e92487cbaf16622d2c0fb8af686ab203c1aa446f8b5e33b2207c64519d90d569a586d3081e151420a870306aa) (ReplayFast.packedGroup 6 0x17ac32285b69b6317b46d853e584523f429f0c88111ea0bc2995c517138d4c2e3c38d9e910f083c1828237110d352641b8b9f17a62c545c68af70706011c6ad80d51a9147ae304901ca22720ec5ed4d378b0640ea1aac58327d902a65e88d9b17b1003e04380a9001e1514322932a85271cbc98e40a99016003c32480a905264f84043c0a9010e0a4e889800e82fb2ddc1f18b2e810f003c324880b0526003c2a280a923d6204c04384a1003e0074369817d06aa12a48d9880f0c964c9ca008d372486484a69bc0f7233e4f9469b861303da0e849854d37a8fe34daa00c39719560d6c350915504a94ffe0e285428527003c3248292a7fb29c479f429390160a4c9bf53fb9ce651c2149c80b101e02a44098087003e1b4c0be800f0a8a18c41aa84a90e064fec8f9864b00e60a4c921940328022e7c5c68b15175e2cc42fc93fe85270be424482b50d460a4c16d903aa7f712842a28631095217842f591f30c961a8430494c300e60f34158924309164fec65b8365173e2d8c58a8af727fa2cc2a61c64b0d4241068208072a98308f49ae54938552524a69bcb9f1a6e33bc5d754b98d461222a53cb05047a2ceaa32c83b16e550be9ae86ed09b62e1a9f7c58327dd4eae35984fca72b50bc5b153898f5220d299ec6bb0dd54cae39784cea3d71ccc2674a3597aa2c5c5ee8b7b169a2d945fa8c331c3918a63148bc2932337d426d91ea8c534cf466544cd96a22c0c5c28b391c3a2d9a0e1c7ab239905f6314800e81531914007c355001e00742518991100a02a40e1880b102618bc0cc86ad0a82161c049817d264e399c3fa86aa8387128c409862f0e66133451a938903851336251801d0332183435540a99016204c054800f101e264498e86792756519404a86650946007c00e87030da61cbc26093510b0e4c9c2669395283e4caa266c397195643e430984cca94315cc3de54658cf619fc00c53c5a78a2dcaa15d26117054f665cd8bab168e1ee457953ab89864c729c6cb87161e2ea45958b9915e216246778a0c944b489ca3280728b3b0bdc24440a9900a003c33f867b0032203c1aa899110161cc433c87330cca007c00e8703102602a49c484cf00e208b42ce87f50c261a6c5308a2506ba4c3c6c994b92755167626784a926024e346e482f703da354c65587dd1b26467c3bb859d285502a640587310e660074381860d0b7202a435887d527b24ccc532941997b62e345e98baf282e1e1c6ed8df4815300742dc87fb034202a40a881eea7b32874054538da7564e345f453ab9b924e6c5ed8b8d173e2f4ca608baea73720ec5b78b6916d62dc4983d1ab16cd4a666778b7f0bf62ba2677c5ed0be22b922cecdc919de373499f8993133623b466992990b1216742cf8b7f1b822ba294cd4a7173137365c18b950bf62bb2677cdc919de4cfc4c9899b18aa23b41dd9307294e16245838ba71ba22cf2677cb83172a2e949cd8bc099d34ccc532c83b290526466e6800f09462994402880b101e204c317801d03320d5438191f30d5a1aac9d585410faa17ac1e689912486122c1b28ce92666506441b87f316c62cc45e4941522dd33a6251880b094233bc6748805003a066435685830d5647cc407881309861cb430a8e7325314eae24487d50d5929964028a6494fb1d445ba4a659026003c33294a11016203c33c94c323e619fc33d801905ee0d543818737282229943d3854127121a6434e9333275652e4245823324860d9453e919f17b650745a58bc9282a2cc435a93d90691530e8f987030da6130c260872d276a51cc9ab8d92a76b4ed45ec8bd117162e745d686bb29831e1c9d054bf973a16245d654bd841a4d5aa5dc377167535be59d8d6f15cd502ea058b58a97319ec24482f7003150269468be717be21045bb528da8124a329d0c4db0bda4e82a5bcb2104322c12a58d4b1170d52d60828a08a8cb0a04a3254b3969210845bb54b197322f345d4938b295f16246a051a1a3422cc2a56c21916252fce5f994ab86e60ddc58054a98be62daaa53c759173d003e409800ea6a34f349a854a5968a2ea43dc8af0a947468459354a18cfa4dfaa4fca7d266552765868787161d526e2b285730fb952665a2842116e5525e142820aa92b2b5c5498bcb162e2ccc14f8b4ca9272f5458b8b8f17622d345bd846115f134de9f88d371a3952465f18b17169a523e1808fdea91b2f3c41c8bd4a9170c048c65415a82a2c52a44d209168d521e5b88421168544ae89587f2a90b0fac99c548396de52063ac8b72a8ab1d445b9415382a6055492a541f8fea184c51253cb970a17cc5d3400f900a003a9c2ca63154e2d6457f8b5b053e2cd29a4c75116b11336677812a801f003c04384cd0e624f2a894c25106b5133600793850c1a404c04384cd101612a4381945527ce3f2403785410d4e1ac4a0f8665101e1fec6e4815103920e7482a848126661f743bb942b269227a4894882aa8ab021c9e553d99bc224329e5c80f26394e162658087900a021a9a8d3cb1741021e9a88645010d337e3c086ec810f4d44262800f0e5e1ccc40593d9270a203c306905528aa021c66f941f8cf2507aa2ad19f0c1a16e4063872f0e663a647ce862d273a1994883883927014e769ce862ea20f2e245d58b2d15e617d4883462d8c5a2ec29f5cafb13322c62316cbd5162e2e3c5998b4d15f2)) (q (ReplayFast.packedGroup 6 0x4d6ca888b46aa4b11142239188aa27544c5e855238f5654862228834aa3f136ca8ece1d186647baa8dcb53294e39e459d551998962c1c1bb8b3caa2f2e5ca538d6eaa2b3e4c1ed91f4aa2738745a455118612254a2e5c9d1180e275c61889d306ee08f418485caaa1f0e0c502550d973e17bc5d7550b95864bdc5575509802e00644bf5507aa062e0a326c5bd13f20cdc111864caa0b1bac1a288ecaa072f045ca94af174954065ad8b5516a24d4c6a054ff812602543d48453106953f65858b6f1c3a2d02a7dc1eb0d5953e608c8040a9ef0f341f8832306062d92a7ac75115e1096616b820904b153ce07c815e930f1d445ae464180be261c32054f186da35b2933cbcf24ce2f02a77c1a103460cd2a76c0b301b54bd677e92f5109d53ae215882aa9d31b4465f8d609e37075478d54e586021acc10c83691ba23c144d054db860623b2a39c961215946d617b87a12369513e05f822321f1500648a834ea1530c2485453b5921a0d2280ec60f203931e663c8dd6a6f7100c410534fa44e10e424440a981521cda782c9950dc23c144a9532b803603ca986cb5506062c8a97bc0a101362adc26d8502a53b156c2a891dc9aff0c6c2d4451b8b0a146a2d6c5ad0b4a035c6bf51eb83da1232556c23d155944fe3c884df0dcd40d612a83609f130a1c9bd4f79802a3e22747c21104dd32de15882fa98331e8417b8439236a122228dc00f0a35303611d87930131146e28d86470a8d2a9601e803b0dd5271e1558aa4897724e425d49c3961626645a040a9901e20140548be92782203c0548bdd100a2fa430b8e1f010e1c0c8f98c1925ee0e3ca72924b280a271ca6d8d8100e622ac2a382270a2e270a4e3c33d071e013c5c78b170f822f9c5ea8a93148e2e844e38bb1261a0aa464d87890cf6303494a80f919e9271e5d085f9162e4a744e38af91a8a0e344ec8db2983320148f980a9162e2fa45f386171c3e204c40780870e062ccc74783db06060e0c60c9473280216f43f980c7206930665c7867923d62be42ff8cb70c0216da4e3cba10bf20e3c58b929d0cf22be46e186ad071a011c87c81d901f2050a054c8051026203c043870326fe47cc02780a9227e3064a72838f249650144e38d8129b601cc4558547044e4caa4e3d405138e3de49da513f810e1c0c41b8b63289e0e3ca72924b280a44fc6c094db00e622ac2a3822729d144fea02838f067a2c5402780870e064d3c33c913f0d5a370c0f590f900e6151c09294e98a2e2722054ce8f0151271ea02838f227e19e46e186ad21f207ac0928073138e145c0cc52bda57a2b9c2ff8b7ca9cf460c5e954e5871e16143ea858324864a5424254e3a52a0d72a70c58500e5537e5a885f916a50e2e1c4838b15b553765ad878716b9536e07385bc836f0c249e18d89036e02d460254d9822e010271ac6bd0dcd0d1e2f984db068e38d2a67c86312be533a5fdcbfb18b5535e2a78502836b06f40da54d587b60c0c1df509f8d7e427aa69c383071a2b727e0c23b1f8153460988110981b17cc26d86bb1b8a426c4b7897311e608dc66189c5128a276442883110fe609842808503095630342be41b5836a050aa67c5010a0614c42be530d976217cc26d86bb1526291c6fa89a1134e30c466188f313ae1fcc1c68af903da35245d082a9138a37146cf830f062203e40de930ca5ef2f545ee86bb171e2c5c5f38a9315ae11743e092f7169a4a741bb823d15f217fc02387f313ae274468a8c31180e09ac136930323de4d7473c829d0ab610949f0534f971a2f4c5ed8787175e37d461889d7134e23cc4d08cc317ca17cc35d8a8f14861fcc1c68af703da35245cf93b50b1219cc6e2934f12a54c369868156a89f2c545b18bd3289e2d2ca0e89a906ee08f448a8e78a99b19cc415534f861e03e40ab8311261b031c08785a9113212ac4294c1996c22c4c5ec8bd116920c246e8823d084e26a448a834906a20d941ba80f915ea07b460c815f0c124d3a6a4c64528ed269657f8377166902a64d280a917ca2f6c58a8b8d16620e0c6a487f30bfe17cc57b913f175d35265e98787171a275c6188d9b1bea13445d78679227e17a42f080f90bd618046a440a9906e02a45e88bd916262e2c5978b610b6e183c3c3830307b616f43008af5018e2eb41c08df518ae0c8a747c6311d1e19149868be716ca2fa45c78b33174251cc1ed85f9227e32da986c0a914862a3c5698bd317ca2d8c5ed8b15171a2cc45cf83030f0e1aec1c185f91b66274c4eb89d11986254c6188cbb1eba16342c48d9b26063f2c4298baf09b23e54600913f105606f46a440a9906e2f445ec8b1317162cbc5b08b9d0f0e0f6c181930d114226840548df509a22eb433c913f0bc217a457a85eb01f2011c06a93bd87020502986c6e1138a3ef42c48af5227e2eb2747d19f0c8a269456b8a4715262f545f38b6517d22f7458b8b8f16662d349de8ba10d760f6c2fc8db313a61b844e28a151e3a163498649a5a33e269473d944f106e26a45e98b151696507474749a5a33e2f445ec8b13165e2d245b083691ba208f421389a4a96752cc5f354cb971a136c5d754c989e6129aa63c23d1ba20c0461990e49bef2f6c6fb8be0a48f0e6c9234f87802a3e1aa62c5891b89530e00b8019002a27542f989baa80b191ca02547f8c12475a96ac43725a9167621c859ca803) (q (ReplayFast.packedGroup 6 0x21a8d4c84716e1021e0cc8087210752345e940879016021a709c36907022b7a043c0870152420c0cc87031c262d8c5f08b1517d22cc418193271e4a46cc3038cab15ee203c26885e3169650741c08bdb01f24812709d083010e02a40cc87032352467c8d98607101e13443fd83651c2620e49e04e1396be2f8c5888b4717ae4fd421386bb1c2546a604380a90332181c861ccab264d021e05480872ae6420c0cc870321862d8c5f08b9f171a2ebc598830309b616248c691a7901e2f6a861d0830152013c0cc91a9218655fc99350c3a33e1c0ca3391a72ada0f6c41c8ba117622e3c58b90c315f155b65b28b510f0255b2abfc61303da0e842a18093223946a60cc90832351519eabf8b2ca35302a403491a92afe20e45b28ba117622e3c58b946715f155fe5af8bab17362c445c4946715e555f641c8b2caaf73d6c27e41b7882e06daabccbe10f022fa2abbc0872ae555d69fa877917b9420e0548467210555ce322860d0b6d55c691990f8a107202c841556f89b61624a93c23d2801305600b8c14a107420c054819921b64c9a84ad0950dcd420e40780a92a4e06648418b9f175e2e345ed93f10b1217b426d86bb134e23cc2e980f92ade2d2ca8f8e2d28fa2bdaab7c3932add420e40780a92a4e066438195711b264fd441c8b5f17ae1aec8415571a78220e49fa839317562f5c5cd935b17124ca42f68df5134e23cc2e980f92adf01a46e190f8aadb2d549a98aff166a2b8426d823d1c5a3664376556ba87e27e2ab4c4b7171d559e15782b10671549e0cc8734a1072c445a395272105542600a9508aacb0c2459c4d79841a35e2ab1c75917ad06664078198aac30e0484350c196b60c245d385ed15de0dd408290c118dd27f6076839f0c2227f2aafcde11341519e1819466a84f1acca1394e589b64694a0f8a23156629bc5828b2115ce0e04502890511fe30c48578825275535bea7286b309b646945828b3b294e2b9c18491ef06ea30cc6b750c3a1863ef2a00ce2d020a0dd4a008976aabb2c1c5b58b2306f60c0c6e9555790762da2801ccc32005553618490bcaa7b23cc47854e5960e2e4459e8ae9096e17ec74e547b809e0e840f6861302be1abc88e81d128f5509e5838b9115d22c8c18183db0702374aa11c21911da264c629541f8bda17d45735127896e3a721d9c4b7066a0ccc063820d0765406680c8b069d3b011c213837521a90666054819908cf1914306800f0b6d0666054873324f602a4399819910163724381861708ce3a743038d0326661fec1b292cd14ca2d8c5c68bc9162a2de45988303079e374a74ecdc9259a3a745d78be917b6290c5698b8d179216242f684db274612dc373875b0eba268466191271b4d3a76a1593b3259a1d645ee91a51751119e05487331016372438184672366134474e8b63171a2c545bc951d16953a769d99261276637243ac8e9ca73b20ec5b74e9d96ba2c3c5a2951d16e5119ea119426833302a4399927b033202a43998e9d033202a4399846710161c0ca13860721b646cc6aa87fb233e134407c83652a7a4e745f48bdb173e2c545a594e516614e768cf953d1c7e4e74a0f8b03170e2e3c59c94e5163d54f66e48bcb16822d645859335084e384aa0fc4b726894e764c9899d18aa301c48490fb14d23acc52a4e9d9956181ca128ce09b2313bc0e88629803a04a20ccc0a90e66119c0cc927a88cf19143068e990b72354c2db8f9d2739066640585c101521ccc3818e9d28463644655861303322fa45ed8b9f171a2f2458a8af7274637d4233915e833302a43998199285632ac2f583970e66372438184db1c7e162427e89a1134e23cc2e980f921f20d7c00d8205283e555c5ac8e8d164d06662c185c10eee18a432385150d5a06649f7801d09e13a7693d8dc928460e5c74e8b6317d22f6c5cf8b8d274637d42c485ed09b62684a168e8d01f2346c5984e9da8560e5c6e484db2a7a13f44d388f31c7e16242f68e9d0ba554f626d8dc92aaa16242f68e9d285b426c119835aa8471724a118d92a28f50b45a95127aa9a16a26c8d427082a36442e4927a9b2310fc2208d908b9317046e48d932a7a449c27e85c913422d8c5cf91471695449e5818b8716fa2d4459c8589224e37422e4c4fd134226a4618891513d620ac2e48589234a254c5a0830916b117265a98b3b294e0c241a885c9118d54f6aaa955929ba1e1c2c484db161e54f45a2555b97621e1c5d44caf995e31a2314c0a926e241542c187331b921c0caaa8589266a55642f686290c621ab423c87dca97b476c5994629896e1d6466594bd0c5155665c38787171d4cd699a8bcaaaaf4694536555597321e1c5d0551f96c62e3458a8b792a3e2d2a93dcbcd24f62f4a054c80b0151554e15782b3091155462f78b9a987317bc61c8da0aa9f21145b4554d83261902aa5c5850c8e326aaa4c5852485551e5af884316c555165eb884317b5550e5e7884317a5550626d918caa7f0da4597553d86123d6c8f7553b86122aa2a9cc10506ea0d32a9bc30323193a0e7ae8e82aa6b330c85650818216033c8405533888a111c7c3553196d22c744cf8ae2aa5f2f3c5ba8b471c3a2c42a96cbcd16e62d1470e8b0ea1732d6c5af8b5116ba42e45aa53bf81264efaa95cb270d662ca2229d34b08a554a65ba83cf16591eee04980910f75451e1849146aa4f) (ReplayFast.packedGroup 6 0x2dac41d8baeabaf1624aeb8e8d12de5766a578b8cabaf162418188f111e652bc5c795d590762d9aae9d29f2ba320ec8bf55cf96de406c57655cd96d22e8441d8b9ea94b2f6c1ed94a4ab9720145e955c9a15a2be2ae3caf91b5e2d32ae1c0150032570a9fbd3f713c926ee00a8019002e26eaae1c017139d55765bf83cf2ab9552e370901aa8070f3c181901b13ca2b6a9d7c59309ba38029c9c57705ca1f82043c04d17a2570c043531b9db23f4a043c805009a2f94043880f2725021e40793af009a2e745b08303175a16244a9896f0fd22484476896126362f1c5e88a8b159e28fc5ec880b17ce021ca018af503da1aac3568b8b2a9617ac2c184db295e44b42e988290ce62154a6a8163016a09e413b862f110a148c2478856a80720648564087a75e01345ce8bad010e0c4c3189405215a0be457a8d3b0fb207b43df940305c212a424482b30db94c6e0268b61010e2014363830317a24c6c5ce8bad1eb62e2aae2cfbd16254ebe40293aeab871aec4078bd8ab8321d443c884f1196033c191832706f6087a9d7c04d275d56fe06b85a6868f1c4c1a3507f860241fa8f3c44f23cd4eae38493aa97eb1c445fa52458b164912abac7c12ae9120e1fa8482a62f0d2c086810b262d435638490d48b971c542e54d758bda35d29a2c6c726892b361c08acc82731c2c09c547ba8f63ad29f0c09f27c1531e1bd94c6a3fb17bc8fe51e78f6a479a903c23d240d452e38b914aa1271c5c8494c0d8e163032a72c5fb29c936ce2fc8db2a6071aec9814d5b8bfe356a6c4c3011b1152be2f694aeaaeb1b7caba48878d7e221aa1ac303286948e63449238ab7b1c1c3f9415b8c12056aaddc68325b13e661c18f989483094452053fd875a4ff25f6c31317d956e61c78c60a8531faca14537790464dda879c5b521e527ee25189faab6f1e2c121935c946b2f5451a8711162d517ea2f8b42ab6b2e445b48ae71b162cea026c805009956ce19195b1a9b623faad7d4db11fe406aad6cbc3170e374c5874e439c862e42026c087191e0132ad5cc330dd956a66198dd0ab4f569c38b870f1621569e5c48711160556965a595a39c3a2c52a26c2790a1d444e5a98b9717222e845738b3b228e2df458294a7020a136c8de940112221f8ca26404d810e444c64e804cab43151436a404da226021c2349113010e185c8cf8eb5009a2d8c5218ad3173e2ebc5988b4b15ee17c41b5810510162fa4a0e8eb320fe24341eb83d9198642b468e85370c81566e41c8b5eab2320e45cd554dab222e82026c0871d6a467c405880f009a2e445aa8b3d16462ec4574842707b603541b5832311fe301c625404d810e202c75a919f2a9a566c5538b5b16a6298c9a98b1b166a2d7457089c50be203541b58105114224344b78141085e0b1c50485d3027e220411e84db0099566e0438eb5101655348cf95912b362ca45a18aef07b6109c83f559b810e3ad4405954d2b2216248cf959b16322cac56e89c50be204144b785d309b62c7aacdc589010e3ad41ed959b15be2d1435d87e912123ef457e559b87b616240438eb5084e41fc57886bb138a268457284db2b2b47bc56d507f81aa0dac83f5591a33e2e5c5118ab314de2c8459d91471732555457383db03ee0dac48685570dc224644e289e920d6316ca6a8593105607d413b86710ce6300aaa6d54d16c94f1e48681f6a227021c8898b9f175e16249e38b79175e2f4c6e389012adf2e345a58af708c22c529e3d11316f22d8c59883cf06062e7c5d7858917a6021c9e38e87162a2bdc7de880f11fe2f6c35d88eca78f444c5d78bd3101e2f6c35d951ea227444c40580871b8e24049e38a719b8e524c538959116e22da45b58b3715c62d9cab78b00ab23371c41d9492aa9b2f545ee86bb2a99444e043880b2b423a1c40795952b46444c5a78b6916ce2c745bd8b731602162438b83030d7656363c3957aa227444c41d8b64a22756442c493912b1a566c181901b11fe23b435d911317b9568604395a0ab47565c5b85595ab2a2daaad0c7f90fee564e30983a2ab1f20ec5a6557f9db2421a7adc5ed0b121acc7ad4eb58c263ad2988ca051621362e18483711b15220e359888316fe2c8cabf8b0691071acc63d858919de23b44a9958f132623fc49f896f1342564c3b6888314aa542c7f488d526224c145818faf163d567e5e0959d974e2ca45868aef0b1217c4a728b84ab3720ec5995599901249eaacbc83b17a9565641d8bb0ab2716243598953121a268461593111671564641d8ba0a9cb0e045064c7587b60c0c2f58c752182563ca728bb1284e335aa72c6b30b1223b44a988ff13423ef49888b02a18331d45be8b9129ca2e826b7c7ff0c0e184c86095910d6631d4aa68d6f16fa335c5728b3916061624184908b884e04141ba908aa1832c345cb8bc116862e145ea8723084e12dc8605591972a33845a08aed17062f2c5858589084e549e26d9526aa9b0aa45c78bb115f22d3426d954cab1f1acc5728ae90b123d6e7ad9310ab1b20ec57c558b86ce0dac5715589841a314aac3c30921123872ac2ce3f0b1248c2648c30912a624346485583856601ca988c6b3096e1c249d58eaf2621066e060819b01e530be3f38c2f0669560635984b7203d55fe1ed8dd2aadb1c5c5854087900a021aa33c9450a0948161c98ac4a03f407c2d240879016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45aaab6cc7b2ada2e0ab0ccba517062f045a0944b16154e369c68bc2ac2f16143eb556daada2f02b0ac69f0fed584e16887d8ac1b3e4c7bc917f0032262cb068fbaac232ebc5cf8bc9171a2cc458a961115ed570e4c78f792a1227544dd95c31f2658462c494e4ac1f46945b4560da98e2702b05cb4b10762cdab04c6130fed4d46ae1929f214f006400a801713aa26ec4c58f791382162426d8717214d444e3f58813010e0134538867b0cfe287437187eb010e29c4026867f0cca2014b0495a32226203c9c0925326a21624677883926590bce179934eac130e840f68613009e447263ac3a103da31d2b03c7350fed58165d5884116d5580e5c4884116cd4d465ea8b8f17c61c3c9a8560191fe3582a48cbdd29222ccaaffc07114312ae61808ab8aadf2ebcab78bd2abfb08a419c55fb85ee1f62afcd5c323ea26ec7dd929f1ef2263c4c591272a1157deaaa8b96abeb1d64af9ca3715062b1c60b55f1945e29ec55f8c16abdb011402085e8abd32cc45a5830116622d2c57b95e786d6267aa38c11f073251c476b55a596c656945bc55d797a62f2435995d6abc31f843eb82d505f557763f394e4abb3049c8c955d78e12314aae5caf10eb22bb2a97d52f16bd569e63488591a35568ead38bcf161a1ca45c25205841a48121b3c36706de2bea6b6c3671ad9565e02380d5223155f625086d4a8e321641af54278082010c1af54198d661c241d953b3861a215a46ec58911b94e6e11486d6a4cf0e7c911d0b100c20cd411480e900e546d636d800f0dad38d626e8e349c672e1c38b8b0e9adf1ccc36a4ce7960a0dec59d94a7060243923efc03d007200ec84d467d809a19ec1ce867d0e661ffc407869b0d32339c17b848b05c21f7a673c7bf2bcd1726026867f0cf61b8c402867d0cca1724933880519ce488c9748427061238cc2c48d6f2bc2509c41c91558bda2e226b7cbc92af21acc8d74ce7900a4dca2e4c805009a19fc33d839d0b92262c28d927a8b93013433f867b0dc6201433e85c919cd1b8e1ce8cab252a0d6c34d915528e11726026867b100a0e7433f85c9175e2e944ea92210a370bdc3d091b5091a490c28d87d88b930134402867d0cca16249cd85c9295e17b44b78977124a330c48a89e91a5235bc184842712a620ac35986bd0d7e1b8c3c88793157e29ec8de91ab821a042c6014d6f969646ac5a045c9900a0e74026867d0cf619fc59c8b8d1376109c6b782f70e0617248da851b248612329cdcbcb279a2e3c5a686b32bb1339e1ce95c305ee339c65592950d36122a673cb9516fa1c245d08b91228e1724889804f236a31d6309911c943b013433e8b3319ce2014598957d14e21b1c5908b231652013433d867f0cca3df450e880f233e2cac35d8c7499cf01343328b2716422c8c5948805166246ac58f4a7194e2339c5a7530786de4392673c04d0cfa20146738b6494e3013433e95e9260e2014aeb804d0cfa4e6c35d9327009a19f43998901101e29c45ed539b809a19f4993804d0cfa1ccc4808dc714e2220a983d30716e2572c026867d2b2d4c1eaf48805009a19f4aee804d0cfa4c1c35993b2a60f57b4026867d0cca4c1c6e38703101e4ccc9cd9418a60f1624af8930716f22d2c1848953121a568a983c83b260e2dbaaf8cb7b169a57be1848953121a387458b55ed900a203c96655eb90762cc2af4c04d0cfa2cccaf48805166157a641d8b1cabcf1ccc3eb55e5934247baaecc309242d4ece9d98bc8a94b1d8c5b1546595da2d04a16cdaf1b96362a8d3c89101b1220ea8f8bae8f730bdc3d087d8810f021c44187b916b61aec4078b5ca1832d8c5b2883b169d1ee633e867b0cfe1994a32880521822f4c1ed948d13162e9c5cb86650626287417b8aef0f722d0c1cb8f7d087e37248da848aa18320143f283130d661aec860942d294a469c1ed88392a9a2e24a57896f0dc2013c5888fbd15e607b41d095d8abc31accaf054a586262874af28f7d101e5292af2cbc9174a2e0c57683db295e25bc37095e39f7a2c2aaf0cbc92bbf20e45e2542d8d7650b2aecc6131d3e4472a32c8050cfa5194aebcbd516e220ec5e954658cfa1aeca16880f28ca2f6aa16c80f17b9220e043867d0cf619fc4418bd5285a572c5cb8ba70b122d6c18188ed11fe0c4c1ed948d143a2bbc7de8b0ca85b2dc441d95ca9107021c33e867b0cfe199444195d716a647d49a98b5506262d4426d85ed2492467c1cb843f06ba03e4a16871715fd575e5b288052b9b2d3c673c83b16c5220e4028303010e19f433d867f0cca0c4cae690c111062ebc2c488f111e65762441c3130cfe19ec33e86652b9a430418188832a9a162447888f3295e339c5c4554d976220e45d554278b12380426d932919cf20e45c74883862657348608303143a220c381873319ce31d45d24ce787b60c0c1898ce71762509c5bf4ce78b1246ac4768ae5160623fc7de488387b60c0c4418c7517622ba45d28f7d101e2cf4aad842719ce2ae263ac58919de23c470088f309b6541c78f8ae51efa041459c488386060c4c3638c750ffe0d941cb8882943b07b41d08613009e44740b0815f022e464c07b82f7087e2872860cb9117422e7cae18839173655345d0883917360bdcaeb90c0aa9b2e547be8733101e3ad4aa655d783da0e84309848b009e10fc88e55cdab9a575caeecbb12bb7) (ReplayFast.packedGroup 6 0x2e4c8a78ca5994a5cd29fecb6b0b125b3271bce372dc62e429ccd33326db4db448695db2b9a56d471783090b124e629b6c9191c5e4db2548c7311e1a1fe41b287f70c1a371c64789010086327400d812d0df21bf43bb87a30f4a43bc11982092afa2a4433f881308aa5ca419c83cd08225564b9b81632e563cfe79f93fd286d5cae99992e12e56243448c8e2f2b995cde33f862f0d42075ab95ce7927e60d3ab94c19b01e606840eb4a9180861cc43fb860d193a24043fc801b2afa323c6e383650bd62054b9480c7033603ccb8f84152e664cccb9a89e912ca155c548972aae6b20ac33495daae672ecc5de8759176d2a46b7185a90b4e5cb45488635069e5cc65288ba2ae5f3b4c2d4972d971a12dc5e4572b9676390c1a7572986723f441f99726aafb55f419c8407181e5c9e2c295e0aafb0cb407981a91041010e02182271e21435e3d287d69c6f5b8c71b404380861cc46e3957d21ad5c965bc863516d15c8e5708b5116aa2bfc9a99400ae434ff473c40438e62010c6e390d724b213b493b825325f949de16a8cb8a1af435cb594123ad661e94b4c40438e62010c4c1927702460054877963aae3f0fd41e552778e62010c37d86fd0f4e49dc091c123076b1a141da571d9da65c6e8bc8144a77716cc9dd4fa382463e8c2f157198d061a9ab8bd71319f6024c22f4783847a13643c186ecae1b17942f081d32e195c560e9845eae23180cb8597112e255226a448b75165a35b45a357138c06416c62457118c065c34b87c09303a633ec91f570d88be04a42dc801d0cbe1322b85c5bb259e02fc00e9709989251b42f2565d8c225972613c765184d5c1e1b28d7cae0b2f2cb81c7511d295c0606a85fb0b515bfe5a68bd52dfb08f450456fb9a2a34fab7cc22900e55bde00f82051d615bd626a84d9180504ce1808993133a301c4708909141209ac0998324ade70db418096f18e3e419ab77c6c312a55bb677988849af335e42d456eb898e13b42d990a0aab3556429156e988e60cd2b73cbb32dcb1d8c5dc56e38b1616245d156e1803a04ba6a3c385060e351ab6fc5670ae61aba907c0ef073e18449078160adbb162c5df56db971e2e842f585f90bf62f9c21a8af8a57f046495f56d98bc60474af6492f925e16a2b6bc37d07c618d44b456d590ba1bf42688e2c836706cc0d8834aada72dac2f78b68aad32e84ab48bcaada35a845ce56cf96c62d7c4238b4ead9b2cdc5b78ae306125ae260ac01918294ed64e293b4ad970ddc58856c9908a2dcab63c71316cd2a464b88a90ad8b1c547bc56c38ebe1d8443c49c18032005400b89c0ad832c041c68ae2ad7f1d0c1df56bd8d6a2dbab5dc7030dfd5ae65b58b7318561ad484456b797222d4c59d8e43194256d2b5ac8f30ba55ace39686f8abdb0054af656b19d8e267ab57c20904a55ab611e826cad572f6c5f0870d26b94f2600c93c8ad4f21e443a88572d4e042c16356a996e61aecb4a42ab85560a3ab37c11b2cdd451601e8039228a29cab53c881109e042c09f56a596ba105c5a2540ba8162d02817c7250e4e2c0a38ec71d205e2c4ab51c751170d5a865c584b7178d5a7e4de879697e30dcc5f8569d98662fd21e8c3d110ed5a6e35a8e00a16b5a64a848a3d0f5a270432790b4ad331cbcb0d53c9802a005c9e4569780723772b4acb4f29b62c72b49c71f17815576aae8b22ad232b6ca168afcad1f1ad46b9568da7521b52b45ce75170a1c945e7568985f21f62b43c32315f55a16244815109095a0e54f8ffb15355a06a7e8b58acff216480a8700acfb2f247c58b14acf72f246b38bd2acf32ebc57b8b3116960e14a5a4bef97da2fbc597567797c22cb41ed8b5eaceb2f6c35a8bc8859f0b3c4ab4d2f971a2ebc6978bc8ace733ec36a53af8d7a4ebab38c2830e9d59be1c8835cacdb30c44eb8d5aa4e349c45b8566b96e22ca49e18b5aacd31c1c3898b82a8972f345d48b8728962c3ab33c2250dad59965f087191791598e38f8721160559861bd8adaaabf1acc18091ef0432557ab2fc6b32cb5597607085baacb759443f38460acb30c24b28565796e22b8c5b58b671602594459b488391062f4ab2ad46316b5594eb2884db0fc638b2b28c4db047a0dd40828aa923dd193e398864eac9f13b4b0d564d8dae1b54115964b80e2131ab24cb5116be1ca457f5263a4c627e2b23cb5f1cf22d1a327c7a30c9d5916400931cac871ecc27386f89a0f341c00b564185525882b1fcb7908422d2ab1ec7a72c770b543ec56398ade15cc37c42d585aa0b4437d56378d321fdab1ac2d705b61beab19c7a5229958c65d88b33169a07dc57c562f965a58b65cd935b2c572f145798b1129ca2e22b0ed61d173558a66778da6ab932e84ae48bb0ac4f2e243bd8b869e5b3cb45e554f5a9ea2bcab12d61b10b2310c37d40438086011437e55ed8032005caf65623964e0c045a0562197422e3c5998b1715f253945e5561f8dfa1be416f87bca56f4adc516561d8ef62e62b0dc6fd21de1be2aacc56d0ad21be297ec6fb0ae21bf28fac80b0099444e2b186ae9b53136c6d44a71a44e121a50ed5591709021e2f68cca809b021c33c8813009919f697e874e8b934fb43fd451b966e21045a340878fd6444c4098087009a29c450e86650cf619fc1ce867d0b922d545ad8b5316ca2d448fa8b590bda1c24359851b29ba)) (q (ReplayFast.packedGroup 6 0x25e2026c019002e00547bc8c1d1f76313c7c9839d1afa3f3c39989bb12fe01344ea83432562498a026c98b0d661c0c11e929f02a2006400b801509b634b44d388f300ca25d40268e99131e59443f38e2c9f9f313c64e8f92989f0c4c00b801923163f3c62780170032005460e8313007e1b1c63a95c29f9f26ec00b8019002a462c4e78fcf10262af42c58f79062600fc8c98e1112fe53944c783a10c164d7a9a8c23d06d20c0408296531b9628228c5cf79183a3eec1808019002e00549588e9913aa263c4dd860d0fee318c399898b12fe1accb284fcf983a3eec7bc836906020c4c94f8151002e006400a8979084e3f3c9588e9913aa263c0fb8105121a244c37088f3229e25d440291892a2a0c8c0638fc69f9f005c00c801512f23f3c00b8019002a273c60e8fbb253e109c7bc836906020c4c4c5804d047a2af41a4858b121a3a343598c4faa121cccb264c1d8032005c00a8c1d072e509a60ed193147a31a47c98017003200548bf8c1d2562275430687f718c63de4399898b12fe1acc8c5929f26a2201c6275351a32628f422c8362a317006400b8015101620347b78abd12f216448c552b18c0628c260ec017003200544e79193147a31a47c98069131e03548bf837d183a27547e791f5002e006400a89cf157a162c7bc9193147a31a47c981511376333470895089f9f005c00c8015008a28f439886fc983b005c00c8015139e3074034898f232628f46348f93008a17047e781232b853f3e2e0929f002e006400a89cf131647d455e86691f9e03540a888dd09b626ea7e7d1f5157a005c00c8015139e054431a89c910064d4260ed193147a31a47c9917f00d2263c1be81510032005c00a880b0c9e20347b78abd131625e42c590ff079e272480d88ff11da1aec40189c082a3530cb9c92b1131e3a84958898f02a2305400a8017003217aca618a3113aa30747dd960d22fe3f3c94f864f0fee10d44c589bb0e663de47c9823d09b625fc69682190d6626844d4899511c21b4427c9308ac1b4ac44c78015002e00642f594c3146200fc63a4fcfa9863f3c958898f073e45fc00a8017003217ac0a88c15183a318cb064fcfa2fe4ac44c78151182a530cb9c8c1d0bd6006400b8015007e464c7e7815d01da583641d89c910065832958c015002e00642f58a3113aa17d44dd4151ae7626ec3e097390bd6006400b8015146227542fa898f2e7e272432b8ff10b6e054498092b0ae7f5ce4a6189bb002a005c00c85eb146227542fa898f1d32211c8bf573d8ea22702b9dd4c30bd61feab9cc017002a00644e7973913aa17b44dd5739802a005c2f5801914615cde1e78f58ad8b03ac0f48158a9873e1c00b8019002a01148c989bb298617e42ff89cf18ba263a60ed73713163074b628f86ae6f005451e80170032011438186fcae570e743ff4f0f8b261b044a94c4f9076462261bc1d3189e04aa3c2c10b186e1bb437587851e1d5ca6598884316595ade0d58662ab6b15042a286acab0b183c7b24e1b9c362d8c1848b4aaafb047408c8d070081526627492c30992089c6f154378bbe074cb0d53fdac72586c0e985e4a7333aac8fdd1fb0df9445e6189116a6db1f9c1c28322a62f17c4a1652618d4e1abc909c1a503dd348632b91851a422082474d5b7021a4c5c84888e8a25f2aec4058ad6a1fb1d049224fc78c1a404a7dbc277077d0f461e983d0994f08145484ca5872635f2548c9f9017e498a528c4a121b1129602f895f142104b63988c9d12021fdc3fc860d15220074528957d025911563348fb0825b1cc46e38a91003e04b43cd8ca6825b1cc46e38a91003e1154021812d2665115639887a30df6094c16e92772c6e20d2154c2a9101638da096c0430e621fdc3068dc7191e4b840969585274d04b639887f70c1a32746e38a91003e436465288131202323c021882308aa294427384a5003a04b43fc8365194e1e9c87e80192e6e058c0b9936d079a484a652c0430e6224046478dc70fee1834548801f21b2134464e92e1194a1ddc653c6fb2c76094a652c5eb1c6e329c41193991f6e33845b78b8317663f1c2108ca49f6f49847db896f2bb63f1e7168fb10cd22baa7dbc4b719864be468cc6352e65329e5c68af7162a2d2c5cf8baf17925cb40238e2d0e463edc2804a5195221cc46e3801f21b2139c2688901191e007409687f906ca1fdc30685eb00863274106832b065e08b4ab387d90fc21ddc3d187a70f3615dcb1b869f0d4a00644108d19102638dc99990fd14a22e3457b8b1516962e7c5d78bc92e5a04147e34a519c6e17ac897939914a233845b78aed17062ecc3348421194e38b29cccb69084250da528d39917462e045848a512e513f1e3918fc6a73318d493084b725f2332c4b0872310ba2b6c7168b06a25f2cec5a08afd16722cfc391912ea1fb59d487e8b410d6a2d1287ec7e5273220ec87e5399a9321084b5e50fd95c65ae45b74d1988aa3cfc0eb81631a321f8cb3a96b725c24cccb95883b27f9346679f8d19273243f4ada9332a1fb2cdc87e8b4aab6b5cac9fe95b515ee2ebc2c48c90ae572d645a88b5515fe4d4c9f997298e4612dc7e355b587aa4ff29ccd39925c134665b48b9f16762e845a983d526d92a463988c8f21ae2a4468c87311b8e323c86c90d789da496486b4a918e62371c54890d8a86f2cec5c88ba11c86) (ReplayFast.packedGroup 6 0x86496898b003200d494f8015002e0114078864f004103c601a929f125a262c3d1917c806b3de401a8f8702a2005c00c8015104620dc41f89c922fe085c7c9838313aa27044e5897f0e42086435a87f313a6265436884a91376314c4e78657104216f42db84050c1e03c24eac0351f0e20f460a892d1316005c00c8015008a1e6c51649cb925a262c00b8019002a011495b872d2699249e192832103220a9c4934979808e533a496c0351f0e00fc8bf892d107e4a7a4bac23d264100fe4ba80170032005401f8803139125d600c8015002e27544bc80351f0e3de438a8151007e272410b8f9307061fcc4eb8c31125a4a7c8c98a3d138237444ba89ca93ab00d47c38f790e2a054400a8019002e00fc4e482171f260e0c3f989d1180e32ec4eb8c3113a624b494f9193147a263c4e5880313821aec6cd8e8d196624b494f87871056171c33295ed13a900fe496803f253d263e1bb823d1bd525d621b836282473de401a8f872326006400b8a3d002a0e24091917e868f2744603823d06ee275c61887150dd21f941a6834903761af43768fcb10ba34541a38105021642444278fe71f8124b64ba917f183a3eec496880b157a464c00a8a3d002e006401a8f871ef225d48bf812317ee33cc4ea8591131d307651e919308860d8a091c36506ee048c4e54bf7806a3e1c00b8019002a273c4058abd0b163de438a897522fe05448c987f313a62fdc7c98d591f7624b44c7cf79006a3e1c38a81510fe6263c4e94bf7802e006400a89cf10162af42c58f6f131f27148034975806a3e1c00c8017002a43824aaccc31e6124b600c8017002a44da016cd5b01aa00b23d6ca2910411e1664b870d0b22350426d8dc50cd61e12327ca3d0f5a4f22026cdc51b6a356a01fc035106e3e1a01ac0170032005401a80210c9e4a7c41c89c9108245fc401892d009a27540a88f79007e272c82a89cf23ea456c853403f802e005400c8035004224b44c587110c9e4a7c41c89c9108245fc40189c1042e3e4c02689d5007e0cf46e8823d06d231d44d4898f122a52d2327c017002a006401a8021232628f44aa8f9312ea272c3278bf692ab24b44c58017002a006401a802112aa1c447bc4975867a25d402689d5125a262c18987f70ff23de4ac983a1131e4d444dd4975937628f48c98c1d0c9e3eec38189551f2601344ea880b157a1644496898b002e005400c803f09b620048c48c7512ea263c3068e2d139e25bc31a9534983b006400b8015006a2fdc0104c0b91e617424aac017002a006401a802112aa2fde8bf8847221525568c995a71f7601344ea880b157a1644496898b002e005400c803500420544881898f1376041426d8f790ba608f484989730f8e3e5a496c955125a4a7a4aac017003200540229699006a008441c89c90032005c00a897f006a2554010487f860616440b480ff019241ac43f890694630c0c91a497b98161bb24bacd531f2601344ea898b1956440c4dd8f791f764d444c7495590065cf2496c019002e005402290b4809b181c026464f872e048e2218360809b006400a8017146100d64dd8019002e00544bd897521b2263c3088015002e006495889d5008a3f3ca8481231316136c3998c1d1f7601348bf864f253e108411e80352a3a47bc4bc89a9122a36947c98bf7098a499a01ac23d0e2e0dbc26d81510032005c00a8955125a00d43f187e50d7e1af487289111226345461888f30dae1bb42e9912d041a3ccc8d550d9802e006400a8975256243644ea50f5acb61f8c2304fcf802a005c00c8975256227547e7898f21b3193c94f804d22fe30747dd81510032005c00a90d91392201455e85910cd250b487a50d98c9e4a7c02695d09f9f25d43088c6313161acc00a8017003225d43088a3113aa318c4c584db183a3eec026917f0c9e4a7c21084351ef23e4c11e91ef18663692327c9750c9e5424757c7331969193e327898b002a005c00c86c70d6625ec327898b002a005c00c89752562275426d880b157a164460e804d22fe3eec01f965b23de263c4d089fd12a63dbc7c949758032005c00a8fcf12fe25d47578759200f20244e04eaf92ea006400b8015221525d600b8019002a273c4ba873123ea2af42c58fcf12fe262c3598c1d1f763de4026917f2ba62724403958712f125d600c8017002a30740228eaf12ea43648fa4eaf802e006400a89cf0b163f3c4bf8f790e4630740a88eaf1392201c4bc90071f2604b448088012bf1401e60e8fbb061201348bf836f0032005c00a8fcf12fe273ca7283cf131e3d643098c6313153abe00b8019002a273c2c58fcf12fe3de4391804d22fe30747dd836f096e054431a85a512ce25ac61689091d5e3e4c10c83e3200d3abe4b3894512c2315400c8017002a3f3c4bf8f790e46273c25b8c1d1f76054409689011316263c11e80991d5e3c4a7e7cfcf1add498e255918b90ae5b0a7e7c019009a1ccc627c4c70a8201c4af0404d989e013464789d4809b26ec0268c4f193a3e4c60e8fbb0c9e262c7bc93511d6a263a627c019002e005401f8f79183a3eec026864f131608f44058abd02a21c0c39989bb12fe1acc62789d509b6164484d810518ea263a627c04d0c9e262c00c8017002a1ccc4bf86b313761c0c60e8fbb10162af40a88801256246244e7858b0c6a12dc80f8ccb1ede0c241068f931c42))) (q (q (ReplayFast.packedGroup 6 0x24bc3d18b71138a25bc6e28b66925f03e44058b6d1436299c5558b371ef2176458e824710022de43f58849101a2d3c4048b73272223445b58591060220d420a919929e20b7448689c512a62dc435a91df16dd234618086090d06178c07c8119023a49a441a841529e2243437089191dc6316c42a83bf02d205940fa918a848f176458e8f790fd62b8c123880b100220345b68b7910922d3c5b385ff21fe2da4468868319e61804a7f85e113961e8c497872d0dea2c045b782191f9d272e2778cfb003a4b3a497c80d0f461bec41a82dd233123465718b670bfe091c4068b4f0fd62004424880b16da20242ec8b1d166e0c047bc8b6b181204142c8804d16de2dc439687a30df61be411984d119420d32123cae3048e17fc5b3424796ce091c6d88b70848f2d9c5718b371ef23c649468807169e2dec2ec8b1d06023cfc4028b6d20a22dac8538eb301fa03e4b90842f10062dcc5558a6714361b7c85a87f313a627444ec8cc30dc23b8c65d8d451ad6424c0f9885710a6217c45d88d1119a077c1238b69139603542c5892f07ae326410f4247860218048c285e3018e199464c882b1cba091a849d093163942d63958b00a14f2b8c58e890d122a1b844ed87f316ce356c38f8b7116de3c441069093aa620c940639184a0a317dc0828fe703ed401e0828c2b1fcf372c8a74f93802a1a049304cdba9de07ba64fd2130d4d30264058b6d16d616442fb830916e61ad46048d73082a254c332883513a61e8cade8b7098132dac2c896b88bb3327c5b38f9316f64a3478c883d10062dcc4038f3f169e2dec57185ff1ef22cdc3f58b010752011c395801316e217643bb87a71fce25148038333080e0bec3f98c0919b5401e4038b4f0eee3f9c4a29007166e200c5b9872b00262dc43d287a7002a06bc023880516da17fc7bc820d151a09ac17282bb19b61cac2ff8aab14ce155c48a89e913b620ac6d986650cda19a45b4897916d6393e3008e4e99b71e943d38015100e2d3c1848eb3185603e45b586850bd213443788cdb0a053f9e59b83091ef224444eb89eb1fcd401e59b83091ef2235c68a8cbb180e275c7f3c82b1d6630ac6d9866501f22dac6718b6890cf081412945d9966e2dec580880316e6201c5a7872b00262dc457180470fd60ea47bc85d9041a3f3c11988672e413f3e39580470bfe1c0426887f313ae34544a28edd1519176640283370666101c0d38c0f103e16140e487dd05f6025404882d124ea1c0435685d90d213e4e64f8ae316ce17fc7bc8b370fd62004406880916f221245a78b7316020ea4023872b0fe627647f38f931a8a2dc45b487a31f9e083419b80c7028203e40828cf316d53f3e3f989d71a2a1d641358b6f0466477a7c9c9d3166e20345a7830910122dcc4058b6d0b36162c7c996bd12a5327e3f58c9f101620047e78848993f3c6464f880516d93f9e4e88c0713a60c244058b6d0d7627142e5823d0b162dac1a68fbb16d13f3e580880d1ef21fac5b3872b1f9e36cc3f98b690bd617cc07694770b762dac92b85450d0633cc2f094ff02321284277949909923f561598f109f9f2c044008b7910122dcc5b6928113a2301c59b880d169e0c244048b731ef23e4c076925727361cb45b886bb0b9608f45b5834d1f7703e46794f93966e20345a7830910122dcc40089d319862da4b92858b0bf216944e284a91be62dc264fcf79166e2dec9468f19100e200c7b78b4f16e62da4184858b16022d9c3958db30026274c4e88b7112a6301c35a97211d662dbc11980f923be1cb437e92fd0daa1e9c9d480150c12327a7c3c33110413de6a558b369edf03b4798c60f1fe13b3e479914e9d2f03e42f14db18fd636c45b9880323e536c65bd8db1106e2de26d8c71316f62cdc4038b4f1602004e6e88c33131d001e109800700260c840c88e969967214c7a484910b51307601c803b1412297a472c8e510a630560b4945697ef1644abd48a38432195c7f885b7018e12a48284865900e2cd44028b3f10062d1457e88651676183432b8ff125121fea432cb3910ca2d045a1870b169a1e1c359858b096e2b5459e860706862b7c2fd88a317ed2b562c586691b6121964328a2d8e664e6c36b87f91452265e195882090cb201459f8b4d16862d1c4cb878110060e7486d8b4516721fec4328b3d0d761c3c2f58b3b0cd245aa4cbc51b1699228e5a687fb0fee166c8fa8b3f0b162ce426888a316821ccc4cb8b19073a146a4cbc807166a1fdc57e87330ff60d9474688a10a362b5479348a396862ce426a84d10b3647d459f8b4d0ff6162c4038803166a2bf45a28787145a1fec4018b450fee2bf44038b4d06ca1c0c5518a5f073a0d0c59b8f3f15be011c2f085e50cca1a14094882b015627a44cb88a318a61d6c7a7803097ef366c4d089a71d1a0eec58c85010686011c56f4abd8b3647d459f8b430e121acc2c58b3d0bda136c4018b4513aa28f64008b4c945b2c64a728a311d9d2756334930a939f1ca468a89451b76322c28049cba0362ae459b49c988a200524bfc313079e0c844bf9403296d26ee5b68fd51611262e58e8841165925feae78b94925b1f3cb0a464f8aae23bc3599680842f2e945b7946516b1054651a8be281e3162c665404587262d3200ccb5116fe2b945be93171671005eb518b82802b005c00c80150042272401a8801253d) (ReplayFast.packedGroup 6 0x51be6198c28817f49ac00e80bf28de50ca45fc23b05d222faa84d39b250d53be4019554a99b03a4a66528794524a1caf054cd87220cd2a5ac9b70ee9038e071808aa9571cc436b84692382323c3d394a190ce4bf2496c7310dae1b548538c8f025a35f41d192fd049e593411584a105660abcb598821125a1f829fec68727f9526636a93992c9a139c9d4546584664bf2a14c39f0c2633f2983cb051676529c9835427adf20cca9fec68900294f2649a891ea6bf15bc0e98014a69b5ad44785321803e3ac2167c7d70fb2160c4fd82cf0e9d4bf697e968d0df91e863cf87a100294c5e3688c2d13ae1fcc0348be68f5b20145df858b1006201c5ee8b8f16ca4c2c38187330e5e2f8c5ea84db2a6e2ccc1ce8401066608a43d6530b962e17042cd93cd171e1fe464e84691d6a0d945998b4d190a2be402380d5020a18b40a09119113e08ccb6a52fb838e07141b14e6f8612422473c47af8f5e39ba8bac3e322e94b3e07581ab0b714af6308839f01da057222cc093012a116295bcae5100e2d446b9866910022e3a958c76317653b1676281108d1f1a3c00a40e58c1a49942dc8f6501ca022a94fc3012bcd3c7e6778f1ea18b17c48628f1ea51b2f545bd8b4d162e38745b25289872643e404881d104aa41da035c58b0bf63b4c2d2885101a6032c0355281901e47a43a74ee18d7a3b8201fc447088a00fa934c47324e9499e97d8be4a1bf2bcc2fb8baaa0af0054126828b0f620b8a7d1c68521bd3d562748de7a7fa1782051d4290145003e8c485eb001e4134396939b242601ca051cbad15ea17d45c5400fa31217ac909926504521b6c2f59189242648d48c484c31bce2bd42f58b8b20ae028c9099265045201c40079268814717ac8c4921324ca08a4038880f10221b6c05186d69bcf46242f592672852484c932807104524a0440788110db6028e2618f5501ce379c7d18337075206040514f5581160a1c7aa5265a3f24992940d18924ce50a403882290db6003c2619269a4d246149e98fd1066e0ce440a83a9055a33cc1ab820b259149a603891890bd6039c2da808b1eaa082413f926909d6161c00a86850bc6071435452698bc21c0434194a09eab082c12786f50bca3d542f05267a31217ac90992358dae1b5411484c500e5484e07786590b7146ae57c877b15e1466657985fd1735462eb1c961aa3134af457a8b9d0bf62e2a8bfc43b002945f637d92fd0f79456e1bc8af29c0b0754702408d8ef62f7a045c08b0119023e45b81de811b023c0468014a27b18d497c5137a29a0052885d1f90d6143863cd87d8a1b3489c21d8488a16b03542fd821906d20c044cf8cbf219d3ece1d08fb2a14f184c6315093973a18d45dd50518f4e1e9400a4fcf8c2a1aaa53cca790bd13de63348bbc9e333e54a668c008a6f2884243418b8a6e0f041df818b04023a4400688571a8221e413a86c4893b246c4be83c1077e187c100849d0a5e0a6c74d4ecb8d6a20245784db196b62dc45a18d8b15dd33de5748b0716fe2e44a728ba49943173ca0f8cef16f921a62fb886898131f8c01e80390bad27365aa8309167924be1c88ed691a35c6467986830cb2049c89e47ed938a274a08cc9830bc2178c08c811d1a0e4b0a2ecc6831069091e7bc8b370bb22c7418087ed16f63c644038803100a2d3c79f8b7316da23445b786b5048e2dac2c8866912a624344f39721105608cc3bb878716e21c0426889cd2885091e3f68f1910062dcc4688b6f0d6a20145b685d9163a2cdc1808f79048e1b846508952848f091c3f686091e32200c5b988d116de1ad44028b6d100e3cfc5a78b7b0bb22c747bc8b370fd624344f38eb301f2178c2f2866510561e1c5b884e916ce0e9402796f302be2da434b85b7104238a426448d18fda3c644018b73251a201c79f8b4f16f6091c2ec8b1d166e0c047bc892f16d61824604890d11a233dc7594c09900a2db44018b730dc230245b889c51943162c5b486571d964612604c6e1198620145b6872d1e222d9c36a820d09520c8419283cd018e20848c2863116d2162c2fc85a4925f20145b6880316e62dec59b83011556299c50d85910cd2234437089371dc627144a98b710d863c441068321079a0f5c41086310c3e18842848e9a91a32dec59b890d13ce5c8441582330eee1e1c8ef8b708fdb091c2ec8b1d166e0c047bc87eb1556299c50d880b100220344048b6d16f221245a78b73272223445b585910fda1a1c416892f16e227144e996c716d61fcc4e6c5f316cd24be94088e98e5a5a34b5947ed90162db450d8a6715562cdc7bc85d9163a091c4008b790fd621244068b4f10122dcc9c888d116d6164418094ff181220d420a87ed16e223a435a8b6f0e5a477cb5982331cf224349d486e120ba1b62474c80d169e20045bc830129b6254c47f890d1cf208cc8ef8b01140a2dba3f6cb370bb22c7418082470fd62004424880916e6286c5338aab1ef2202c5b68b79101a2d3c9c888d116d6302441a8415125e164435d89c52d524ed43f4890d12de268447f823314062484a788c5b064621541df80ad021a0834063816304e2082c06289cd091e301447487ed192d30264058b6d0b221ddc3d18b710d762d9c389957a925f1fac4008849101a202c5b68a1b14ce2aac59b8f790bb22c741238b79169e20245b9939111a22dac2c8830101f2)) (q (ReplayFast.packedGroup 6 0x2af64028e3703161cc44968217224e45ac2f69283125a062c39888051c6e500c79f864f13d220ac48d916b224e085c8cf8019102e12dc3098abd0ff60d94a118da92709508e0c587312837200c8ed4da98bda36a45198ac314fe2ed45b88b0d2caa59ac1e788ff02ce05a41df8dd310ba3d2c162912d1801500e5998bcb16ca2dec58b8a3117a94a0e5858b5916822dbca838bc11b9638728b5cba516aa2c8c5b58b0714622e9a893cb83163e2d445818b6714622e1210bcb9516a62c145cb8b2114622da200cc3a30ff6062c398892d0bd6183471b8807042e00645b34217842e446c8cf8cf7224e2b745738ae115b62b8c577958b2e6d449e8cf82171b5e25bc37096550d665944b2b969115fd446e58c8afd16762b7ca728b389d273a4c59f418b8fee18340c550d58b225a3a0c5c7f70c261fdc303818aa10f011c86a4fa7aada2efc5d98b8116122bac5ab8b93167e449c5da4e9397662e045848b2515d642d45c944a5964a162c590418b900a20044968e372c265884b0988051c6e1fe41b28803100e24b49c6818b15ba2b9c5768adb15ca574435a87232845062e49688051c6e584c67b87f906ca200c9c687f70bd6201c506818b08ba0e5c8cf84a51f4e3a4c5a04fa79f4e0414486891312a623cc35a914f176533de67b8b229d272c6457e94e5167512965c18b7f17023b3435a86691ae5062e49688070ff20d943fb85eb100a38dcb098a0d10064e340c58b83163e2df45b386b52805062e49688070ff20d943fb85eb100a38dcb098a0d094a28bc53d8abf164e2e545d2941b16de2ecc516830301aa0f3c4bf8f3d210e21fc47f84ab195221740c588ec894b24b440387f906ca1fdc2f588051c6e584c50684a516022becb2d83cf223512963fc83652c2624b4401938d0d6a201c3fb85eb100a38dc5069631094a2c844a1d4db1d25129649688070ff20d943fb85eb100a38dcb098a0d2c621074391804710064e3435a87c129ca12dcaae8a9f141e2c94a55916b12861ddc41584a5197605941e980d30c6e07740cb49438df61be411984d10b9e4a0c4b944a5905627a43ad875d128612928b5d59d23b645aa506cb1b16a62d6457f8a0d16a1584e4028e370ff20d944018807100224b41c9812d10ca0e7479f8dc92ada524cb09958d19222d545ac8aff16a2597c5ad4c91861232444a9890d289156365708ae915e22b9457783092b195a065a28b5d161e54d457855b1812602443df5403ab62500ab2dcaff06062bea88dcadb160a2c1c88d8afaac632b8c58e94e516d1585647f8dd6a6832c3c5819341160d0316062808aac275b345a74f539ea62c9ab06c447091157461818b5329ca2b82090cb6506062cca020c1210081513eb6e8ba0a763109c9d85047974e19a45da4a2da08e2eca327d19f1206193cb2a49e1a33e59544f08c292d0d278658c8b4113c22bf2496c7330fee24b439986d7055e1b543068a29104228b43fc847b0456578400f9318925b1ccc40187e10fb21ddc49680910f4e1eac17082df100a1b5436b8d0b095208344038a2d0ff21fdc1b285eb191e1834309869f1c6e4c64410801d079a288409583631e7e467ca27832111fe241c65d8c07195223b4669963126b216942d4882b01aa2b8c5758ae10c324f0aa27cb3315ba2c745928b1b16462c64935c669285924b63998d3b0fb2200c40087f70f7e183449651bb85be584a804d301202906962a1806f034a46ea778cb110c0e32348048b1510723bc458b50099622181c646900916153bc658588091de22c3a08bc11707162c042018a9506ca583458b8837107a2c5458895d108020ccc6308d8f090a079494a85831a9e26343ee8a2924d64144a27560d822e0e2c5808a9508060d94b0687ef88860d6c3f793fd106a49e43d490ef04aa0794102848b26ae2b143e986550d591fbea9192ff0a6f1a74a094117822e2c0441f884520322c5a08bc403022e2c5c41b883d162a574c588411788061fbc3f88365022e2bf429b960d9622210c80cc801162914de0f695f92c1a111c00a85830f521f740f695f927fa111c00a858323ae18243079019160a1ab4318843d15fe0c243d4847110120cd458780c70b4e1f5c4b088ed0d7614dab06c1ed2bf24ff4581880b1612121c2459453106a49e41f58b0f0eee1f4c5868aff0d76475c1848bf70c122c1aafcc2f7088a122a926cb0f0eb22c2a8e3c1ed249914de58686b50e5a2c2a201cafb070a2b6c73e81ed1cf60d9408b8b17106e20f458a8b1125fe39cc00a85830a6e100c51495f90d59100e20191c6abf3160c2b9903b1452579e4108471293514de1b28e7b1cfa2bec1c28adb022e2c5c41e8b1103da4bfc41b8b151ce6005429b865b208a1824af38b06a5ff0bdc97f55e786ca39f457d838515b607b441b8b15107a2c44437880715fe0c0c4028b090cd216444018b0f0fde1fc42c186b10d5a2c0c30785730ade45b45828b0d2d662c2c35a84b7063b23b44c9896118a60c742d4486f903e471c514411783da110c2458801162a210c58882f71ce60d7400a81170d0e21baae9c1ed0736100424695d185f2573e5148d4eab871afc4a981fd0dd5355e83b8d5718d147ee8fd86f8ab4f0f1c9e48624ab2705941e05535820a0dd46d78dcb1d6552ae3348805164945565d587030e5e4554996492da95624b2a8ac2af05f5) (q (ReplayFast.packedGroup 6 0x2ecc5848b2529ca01a45754367900e062c39881b7094a1c0c496916b0cd201a4acf85ed0b3635044b786e106ce2c9c5ac8aed16de193e181837d12fd0d9e2f68d4112e630c44a2896f132a136c25b86b31b5234b42808c5304ba596a0dbc4a5100a062c3988703125a00642e381b7100e500c334916a836f24b40c587030e6220142e38019094a205c0db8a3316522f0453f8b4316e22c345ea9487060212dc40382190cde4e143279655079e246c47f94e90782301c35b81691ad906de0c58703125a205c0db8b6f14ce2aac5808b37163a12dc11e836925065c8414f41b7925a062c3818731100a171c00c81b7164e2c2c7b18b40836f062c39884a5125a205c25b81b715fa2c644038a31270906de35984a506ce06dc5998afb084208f4737941a836f062c1b386b3096e1cc42528703125a205c180930714162a6c58b866d08421fa447889151242201c1a49385079e06dc40195ad09aa1434460530786020d9c11e93f71c3a4394a4a45c797662c2459f8bb5177e2db45928301047a5a3a252c80503161cc4381892d0fce171c71b8801289e557cac595d12c265554983858b167e08f4b438f2506862db4252968f86de4fdc8725687a60e162caaa818b100a171cae888010e6224b445188070bf63e9a983d55503161cc440285c72c2624b4ac588010e064c1c5b49687041a52dcb35c39d08020cca983cb3b2abe513c3f387e3260e2444618966aad0f171c0c58731100a584caaa94a716765744aaf8e3710021f8c3818f2511460dd4023826b11ae3154b35d4ef1331555640285c71c6e55541a084a4aaab20142e38e371e76228c0c595d1125a562caaf87e70fc61c0c1c082192aaa314c65f899eaaab062c40285c72abe38dc79d88a3070259ac3989613125a562c400944f0fce1c0c5118ab314de2e4c5b48597100e2d4c4bf841d1006241447f8b992aaa30c4654875d0eb63f2c74d93c2acd720142e38e372cbf181c655488f846e223ab09cbb50b162e5aae8cb810b162df2ac5cbb30b162e52aafcb090b162c12451cae70b162baa2e3c5c71d42062c39888a30c06340c690d70b2e26049469048a38b8e228c47dc60d1a05228e30687e7100a062c398892d0ff60d9447d859117662c2459288a3176923ee3f38ba5160e2e9c4518b228b8f201c3f188050316013c3988703125a23ecac586112b3a485c4fe859100322ecc5c08b09164a2cfc5da85c706d2557aacec611125a0d0c3fd80190cca31242f081490b7216ec32f9014ab17062c398892d0e061f8c40388fb100a364c90b97112517180c94587faaabb17842f2970d03a6117c2dd521796d62cf45838ba716aa38744888c3113322004401955a91f720140c587311d3223ec6c992171646512e1ce8d5308020cd42d88820a42f3a640c58731125a180c6a997109b271f9c3f1859117022c245758b3f2ca22ed247dce991002200c402818b0e6224b418997111a9a23ec619cb3d0b222cfa47dc80503161cc43818c331b262dfc5838ba717522ba410c8369008e08f447d8dd09b2716445c08b0915d64d445da4d4d976216445df462d90020c0400c8d4d0316201c38188030e6224b4a5589a121f63a644868dc90cae18342dc87fb018e0d943168eb32b1a109c0828c4a9a9b062c39888010602485c381892d100e200c6e48d932956231c4d089e7185a43eca2593b1170a2c346a68b96aa0f451c5d054d18f421f72a55cdc912a54fae5818b071a822c3290bc92d164e2d04619919b90022f2a619c92d03161c0c3988bc1161608f41b4880710062d645e184271cf230cc53a401983161cc4381892d100200645938b0b16822dbc5e08f639796531c4018bc2803324b40c587030e6200644009217100a3d8c5198b2914fe2ed45a18b71161a2f5410c8421100e2d6cb2a890511fe30b465491512cd6059c0b48c071adb10842e092151ada181c3fd885b07462274a684f6390024faca558f6316022cdc11e83692e42201c5a74f63803220049f594ab0d66062c3818731242e466c7b18afd100e467c59a83cf0c0e374c4518b3a9ec7062c8cd8731003220047b1880725193d8e180818b0e0610846b68c2901f2181c4038aff10062c3c9d889e913463d8c2f254ab95f62c6458e8e1d2837201c58d53eb8d66062c39888010e06244461894ab1666506c9f554ab83161c0c3988801242e52ac941c9111862345448689950d662c0459b823d23de08641b4928304d552ae48686e103161c0c3988801242e52ac57e89e5100e2cd2a55c55713d220040c5870327ee2c5c210882b0f0e200c58753f7922230c468a890d132a1acc11e91ef04324c24941c4f51f15485e58f8b0316ce2ce45c28b8f298e200c5c34019900a062c398892d100e467c00c8b8316fe2e045c284cd0b221acc8444019900e062c398892d00322c2c5ac8ba516822dbc5e08abd89b626eca8e4019900e062c398801916aa2c8c5b58b3d160e4fdc5d34019900e467c0c58731100a24b400c8bb52caa16444f0c8ff11da26ee4018dc88033201c4028019166e2c6457e8b35167e16445184019925a062c398880500322af430888071376136c359919f23de2c2457f8b0115f6164420b8367079e23b43f488ff122a278432b8f7a9377268437092170b222c944dd8b56a42f30c4359919f118d2af64038801157936a62f686b3242d) (ReplayFast.packedGroup 6 0x12942e3886522d6136c00c8ea10e06500c334860d100637244f185f5214a275499a94bd161e28c45b949e395da2b6c7538a3115b9219647d80188c5b136c84c8d408b8f00640db84a503161cc44968b7d11f6449a00cc4a50316013c398892d0c5a30f463a880713c627f48938c3d18ea062c49689e3100e2194398801916162d645a08b6f157a2e9200ccc3d18ea062c496804f0c5a278c4fe80190e62201c43284a5100a1c0c35992171002500c33485c699cf2c243348b1699232004a014c75987a219431681b703161c0c4968b9516fa2c1459d8b690d6631d45c8880106862e8459093f719cd31d626d951d100e2d4a61ec8650c5a06dc252818b0e6224b47928e99172a2df45828b3b17221acc26d91ef1342201c401846b233e52aa432c62d036e062c3988b971d3206dc0c58731172e278c4328c7493c756743164865836e062c3988b970c5a2014027892d13fa411c00c462d836e1294402818b0e6218b44038865170a2d0c5cb8aef16b6512c184880116e22f5461e8ba7208e17d44f14c3d90ca062c398862d036e4a2c5cb48658c5a062c398880110ca18b461e944b03161cc44008803100e1c0c64884cd16062e3cad48b8699232004403818b0e6224b440184a5100a1c0c6488dc91ec63e9c5d88b652cb22be27d3c23d1b9256341ba8fa709b62d54843c4271cdd3e9e6e491ef1342269ca5588f31c5a27327b1cb09160e2b6c57f8b1709b617d43349442992318b49458c3d900e06dc252892d172a2c1459d8ae716a6529c35983751cde2004a83462d900e06dc252880503161cc44968c3d16522d0c5cb97110c5a411c63ac80117a930f68cf8c75036e12940c587030d6632445be8b0515ce2c84a5b94a7070230f2648cc750d66467c252880503161cc4381892d2e22324459c8b3f167a2b7c26d85f5118e380461888010cd229a2648c18b0e6224b4b888c750d66467c2528c9116062c1c56d84db217932460c58731125a5c4463a86b3233e129411e8c9116fe2c7c572810506d242241a64c9183161cc4496971118ea1acc8cf8c9115ba3a76b288b229923062c398892d2e2231d4359919f094a201438182190c5a0da46488aeb15d219a4711c80115f1324611e8c3d808e30f263ac1b703161cc44968b2716162e0c5e08b9516822bb4b889351174906de252880503161cc4381892d0b3620046488e23100e200c8cf8dc9295623c448689a119a643ec0db96211aae3a4c63a86070ff60d9474e933513853a762cd911b084e30a45818afb15b612dcb804c759aae37242cd8cf72c324d0467786692d02374488d41b7992206dc0278f25074231d4309947b03a6471a711c1b7073a100441089bb1aa535b6a0780f29aaf2f049418b84992306dc530ccab072e26ec3038069100220140c58731104228842c28c9125fe1ab44f084412bce1a424f0c35d06b627845304c9188fe11cc0f287dd06ba0d6c09582df13c3006c12a49bb8d4221ba327c65b144115360a7836088c3388c00a41b7900206da1b3c4171cdd06de0c581b716062d9c1b38ae5070e20145c08b8f0e622e144968b830d662abc50f8a6b094a1c0c4038b5128f2449c4018b87143a118466b8d0321522ce2230c6b30cd233bc4ea91af1056137c26e8311061e27a442b8925134645cc606888486cf062c0db8731094a24b4403846b224d06de2cd81b706ce11842358805100e062c398859b125a2bac2fd8fa71a06181c6ab4461836e11841a0846113c2166c0db8367096e201c18984a503161cc4381892d1e7e26ec303886510061fec1b2864f0a9a2bbc56d90a915c1153679f84b70bf632445868b5b179a011c1848e6f12a6407c11c890d128218dc319875d085e3c4c280854d1ddd32462fd8f3f1922282c54d8aff161e0c24737958111da090431b863313261d7493f8c52992317ec25b823d008e3a7409c8b4f154e298c5ae90fb0eb63d8c4d3464fadb62c5c5ea8b65210e2be2230c9e10b3606dc1b3880703161cc4381892d1ada355c32789bb031629744038731094a1c0c43288032b1a324457f8b5b08c22d526abc59b094a062c3988703125a0e4c6818ac50bd6200c6e483b3080e02248fb8d569adb166c5d88b1717aa2be4a49915f0d660e4c4a08ac5132a56224f0c46b036d193e59b8b7116f62dac5a783090d6619a4a3a4367900e12940c58731125a2f2c3278069125a20140c587310e0637341b38a2d2a0625cc4018c312685193e5e08b59168253f4184890d100652aa1b3c5c119c2340a0dbc59b094a062c398892d036e0d9c79d8d6d164e2c2c5b78dcd15da0dec4038a0d060627843274d6d836e0d9c79d84a5100a062c39892831ada2c2459294e515d54a0e5948b0d29ca2bba6b6c4a5036e0d9c79d84b70d6635b457d8adb0bf603542d4896111da36a6403965a9adb24b4252859b036e0d9c79d96212c6235b456e818b0e0612941c38da90422283c52d8a9f0d66201c58d841d1006508c595875b1ec6269c4f688f1181a1b9c41583110cde5bd27b1c3870bf6011c25b8cd31a8a0eec2d48f4f22964a3a6d4c5fb008e283c52d86b3096e1f047c581391996264c4cd82370c660eec4038a1122962c6c97a89589adb5394518880715c10d9e0db859b094a20140c587310e0624b46b6836716662f2c5bd8b1717aa4f34b10956904320dec35993169adb))))) (q (q (q (ReplayFast.packedGroup 6 0x2de2961d45f288e17446a0810515c9297652e8ae316020dd459b5225844e082a85ecb7116d62b8c5808b372a4e2d9a84fc5f5285937769898b969a3f2fa45b18b4b175e2c54a9a8af6986f12346ee848682ef05dc04540e392e2038c19a40f38d3603cc596469b86064222079c0f30d362d1c5ef95b90802031c4108401066618c432b8a2917360abc1148223091a2c445e281ed0d421a5c3908af315220e342f18c3917551a6e184908881e72f7c9bf80f3168e0c2434d40f3a6fe2f7c0798b2d06061a6e406954681e7427c1ad835d17be42f48e583ff091607b40f28af324de2c445e7838d0e2a1a6c41a82df01e51a6e07c8bdf0cca1a6c34b8683186e2eac9f18b9b125640ca079d26f27fa005412a88350ae2006c68f80f31fe604aa8e5d0bd07fa43c6878835aa17b0d6c24282d124ba0cca84fc443087a2d1c1848b5e9fb71c848e54c1f864a16a460f8f689bbb0b4c92e441f86ee275c4e883471862301c42e920723de04343f187e5213e3d5c72e8884868b184c1a2841f179e1fdc74f87fb086a1c0c5a383a1100642f21a2cfdb086a2cb474f8301168d02de3f285ed09b6162c4b789a1295e325c2e984fd0dd619ac05b8345059237727edcfdb17362e249a18bab0bda107c5e792c323ea2ee45f0863515962a1c51d8b1108d6440c6288b2d16ea0d941f18f3d01ae4e1448692251d3e2d1a912c33d24494e161f185ed0c6a162cac08cc30dc2254c770885107c21afcae05343a5863cec5a38fdb1736107c8fa8bb90b162e245e7846b0d062cb42f083011622134495e934190122f5a961d32707422f8c20f8fdb23ea2ee45cd8be10c6a2e245e78f251756136c33485ed11ba031c907c04f22213f6e74c8b75241e2ee44058be31fb620ec5f04fdb9fb6483e90792838c221fda90ac0f91411483e9418be3242a2c4474c8ea1168e483c59683010c222e2420f8bcf10122f5c35d92c319f64b145d593178d061782962c4db0b224af2961cb1116ea2d1c5c48bcf0d0e20345af951d09a24ca42f08baaa57b1aec4e295e4a5073a645ba920f165a3a845a3841f10464c9c3818bcf1622531c98352158c223a2c90a8be11d42107c95e890d0dc24a0a95ec8072a5d4a0e90a8be1241e2cb47508b4716220da418086110b76031c1919529211148563088ee9241e2cb47508b4716220da420f8301242a3a645ba83e3064623fc6039225901a54ba90acbe310763a645ba520f873e3f8a097c0ed073e013c907812f068627f4262909d2b060cda097d2bd073e18446fe81c52cba4bac097520981da4f3a7fec3010d660da43858eec9aab08f41b4870b1ff9305e0b38c168b8703e48a7441f80d24a0c5f18d5517562b2c5438a3b168e4b0c5ba9209244a2f146288365073e2c44596821910762f845c48c81100e2d7c4f292c5120a23fc6168cbb180e4544a4492152e42107c08585c310ae08e441588850f1a4c1e4018bd6a58b28ec5438acb17c62d1c5ba8b2d043220ec5f08bab13ca241447f8c2d180e21748a89489242a5c8420f810b10ae08e4442912d0b223f6a961cd5517560e8474c8a0117364d6c5e28b890bda184c6a98b2d1622013c1b49111018e3332941d283256720045f0528f860208644769600a5171cbc7439224a507355440b9283244a3b12941c817073228047625225991a1cbc308890129323b0676092fc9fc718443fd4d559fc620046aa4fe39aaa182c6468ec590124c726aac60b086a182c745813b1712182c6468c8117c648645ba8b110c1620ec5f081311d8a2ee47f1814d1aa93b1651d8a8717c62cb45a3830116ea48246468bc5043220ec5f085c1100e2d7ca9489e5120a23fc6168c071952454490a94890782059c0b48ec4a4330e643058ee517fa4894522ca45243148963058bfd09d63b940ea9470a4334b0c2ef8456a42f0754b1251f7a0a21bfa8e3d11b168145ae27486f8a1f7069c1598331081542f600c8b75165a2c445eb94c710022f8a854cafb1fbe2caa84cc7c1264d42264038b5e9f4f2d4c5708b5115fe53945ac47b18f624c727b1caf7173e2af45c64edd8126079434285429a432ee45c48af3165a2d7c2fd90fe993f0694b6f8567193d32460d281c70a85308e7a786371846228263acc7515c6598456e4c7598ea0e041be8b0098eb2c741c38afa957b2cc458a94e5179106962a181a503dd29865b48ae316ce17ec432492d89de158c049926090cb2da45718b1d258a2db22e3d36f09d63672252d2b30d55085e578945b15dd06de5cd8b0517322e5c7ef8b3a814b142c912401980322984052418b90022e82052c019014a0d044038019014a3cec0db84a503161cc449682170c063482052c807003206dc252880503161cc4381892d0b8e02945a78b5915fe2d5c5ad8b5316aa1acc7508ae110ca467464880470bea136c50b8a63154e19a485290af0eee235c49f8edd1a7d219600c81b711f62d4a052c5c7003206dc252880503161cc4381892d014a2e545c98b970d6601a45c88ae7100253bc90c8ba0814b1294402818b0e6224b443280a517662c245da8b6d14622c92052c5c710ca0064750833d094a062c3988703125a45ac55e8a33178229fc5868aef16e2518c594804704320e044828909079e0c0c68a87e910fe4c2469f86b91e960ba40524abd90022af261ec30311e12af6496818b0e62) (ReplayFast.packedGroup 6 0x23644ca876721961b42ad4cb55154e298c8368030a90f18f4319948716c536360238d15128a36dc6c68f130af600c2acec0ff019653be2d49179028104ee02b813b28cb1cbc5ac873116be1d8c96dcb63240f1d444018b5c827704ec6478b5482771fdc309813b169e28362348b1b15c203545a885ed0b1217042cd8b35233e041458d836b16a2015c57f8a0d2183011ca329118827704ec5b18f979002567209dc63516ae202cace413398521f944cc4057827647d45ab8b5302662d6c5538a6316a2015c5a78f9723e22d9457f880900d21c5c5ae880115c22d8cb6780470c6a211c3998c8f1b8e2d5458d90ad12c2330c62a90b9a6064e7a7cbcf9708d642e45aa8b5b166a015c57f8b4f16a204ec8fa8b570266467c9628b5d240e2d7c00c873329de4302903c0570f82570285ccb3500ae2d3c7cb8aff0c2604ec5a991f516ae162c0998b5b218e2d7c85c919f10823f7cacf8b64a1730d0c7cbcb5b166a015c5a78b5102662b841b88f970c0e431c5af870f15fe011c11e95cc9f2f015c5a78b3515c22d445ad8b5521ea2bfa02bcb5102762d4c8fa8b570b1604cc5ad805716be00643998f7d16c62cd431a8c8f1d6a2d549f985ed09b6174c4b78cc32c5211562548d6e80af11548818b3516b64b6c22e813b16a647d45ab858b00ad11565ad8b5125b62d5426d813b16a617b48fa8b570b160e5c7cb84550ba62d9407c844306b93e5e5ad92db16a21c3c3e08973186242e4401880916c620e45b2405796a22b8457f804716aa136c5a985ed0e1e2a9c531823d06ea4fcc9038e2d2e46227c4b98f8d00ae3e5a96dcb5b16a21c3c09d8b530266436c3038f25163632ac57f8ae10702035459a919f008e17ec11e8acd2232083407c85e50bc6416436d413b8276415496d42ff850e0ad410582d105fd4b6e099860d218e56a45b2880110124b6aad4c1330c1a431c5af8841169d563607b9712827704ec5af8aff2b522d3c59a836f2b1a2d6c388823d16a204bc57080472b9b36ec46b8c5517ea57045ae55a9a46e56365ad8aff166a04ec5af8b1b2b1a2d944208b4f1d322b843068b5126a22d54b858edd2e26117c8c2883916c5563609d95a91d325632ae0c8032d9d56a65a88aff166a2c6c1b4813b16be2d6c11e8ae126a22d54301970b2e26202407c8b5d2d3a282209dcb3515fe04cc5ad87330fee319c09d8b510c222d5458d935115c104ee099873316b62bfc59a8c6716aa2d440978ae121ea32745a7413382761834099558d90025b3a608c70b132a1db48a88c10a73f17d426d8591128225bc2e98c970206533a608c6e10ede455c8358c10a6cf12a4b8541338fee1cd4ad4813b16ca4e7c00c813316aa573457f8e9915c22d442fa8b5b16b2563459a813316aa4e7c00c8b6316ca1acc5a884db23de269c479806516ae203c9b3558d827641549cf8019218104ce9cf801916ca04ec301813319565732099c13b0c062d649cf801916b62d943598b352b9a3c946a9956d2e162bfc5708b1b233a12a411e81330da1521e4028b56a73f465c5b18803273d04ee09d8b352b8247d45ab8b5b2b1a0e5c5b28b5316b22d44a438cff16a95636ae0958c827704ec8fa95c116b62d5c5708b6516a647c45a7833d0b162d6435995d11636467c47688ff233a4a7aae8d0db16aa521c5a8558992c2169a09dd1f52b822d945a98b5b02765622ae0d5a9232e56b64008b62ab5300645b18b590eb2567e4048b5c82772d5c5ac83a116ca2d44a43813b16a9521e33486b30e1227749d086350f02521c5b1559da3e22d92ac6cb652b1347c45a746e58fca1b941a6417b8b0e024c2b2817aaaab084ca819078aa5f07b41ca848aa6931b1c9a45529838a117aa93c443088e180435793ed23ae357cb7455038fc61f9c78254ef991e2d5400c8b63067a202c5ab87f70c1a184c5a88b5315c253bc0968aff21ea2d6aa77cb1b233e5b5a8f8c45d2b9a47c4420948780322d7a9e8c0eb0daa1314261948700e506fe0dc81bf27a1493e9278834a94f05a47db549983ca1ab27dbc30910ae214c44293051f6d52564b891faa92747941b154899fe2195c0758f6524ca521eb3380e0a8f701040b780c4a8eb183c2dc8f6501c151c62c3856328c71a042f053f789a219942f042f38caa47e434b82f2a5871acc3165175ae36169a3c2c5f30f09308e0698c2292ff11744bf413386ea04ca840c5c1258500b62fe802c93ab1aec4ea4a518e464fda0bfc01f14a105e6180908080271c5400940e786fa45d2045c0e7011505d60ba808a82df05bc045412582f2022a07bc12501150386070808a81bf037c04540c18182022a055c0ab0115007600e80f681eb00740bf401b803603d2a2dc01b02fd04a600d81288257006c0954e778d0639dc96f835d024e43bc41a52df88a2216273bc095089a370c73b835924fa0952218cbe1162a2de42188b8ca4db2c2431a8b049e875c945b64e77889a024c6e1926d21f1104620896b70d591136497811f1946110c228844f089a39dc96f926d04aa089c400833308223d0aa25c9c517ad511e1c08b12894b196485081a10949510e404937ea84718cc2d3541b8cd60434819540f97722ef441c8bbe98170d14579490f9c6e2ef45a58b9f121e2bdc5d78913020a17c43348c0aa80758fc5f4538596da162c5b45343818e03e40ae5313aade)) (q (ReplayFast.packedGroup 6 0xd94739931d2b3e110c6ac835b1be20ff4044814725fe3a0409141479ab2051c9e74df1890e12140a382f91be1567e1318fe3293d566e41b93329fc7193423585808c9b098c2c09369249a528c1c19103266d021e3ac8219096e021c5d44263a6d216041b2967517922c541318b31282a0e0c99b8b8d1fc61c8c5cf972d18a6266c6168cd31e4a2e7c5d793a70bda16a418b88c684c72c542c08365263a19349708377266e04bc6be8b8d2ada2e7c1a18baf0bda098a9f9c1ed25fd4fbe21f844100294a5694a892ea3e30254740c7a928c919369b4858106ca19347398e8117d249448f880149d0316049b4931d06ca11ac027864d1fde2ebc7399051266e59d4740912919ea0d6c00a80f9049e536427393ef173e03b44fc53ef8b122e3499b85f32cea4da41b2931d0b06529428993ef0aea5ccc332914f12de4fcc4a94e81971a2ebc2f98e7320a242fc1b28bc9252a160c3ee8471213a2e7c9d383b29be3022419d464d809e16049b48fef17a64c741b2858126d22f242358737171a4cdc85f8b152cea2f6c5d785f309b6098c5cf9209213a03b410683fd01123a047c584a90c9a5ccc2c889d51be22fa2740cb8d175e136c4c9899b18aa0eec69784fd04c21ddc740850284c72f4c5c68baf09b62f24b9682631a5e096c1308d512bad098e4d089a7132a0eec7c582630a014da62c09369162a2de41c4837b266e11ac59853698b024934acd936916dd566e92685810eb22dcc9b4c38906f64cdc7f6c46b294516067f6924d2b960e1ca41959f25c23fb4ae5924d0702528c1c6933706ca4c746be85812b5a566a2c0c43f0882005421b84431afa16046554fedab3e4b841b2931d162a2bdc1c08387071a2cc45bc93371afa340c7f68443252a110421b8581ab5a57046ca910f26ae2b1423885810b6216cc9b48546ab8308b40448c690256180c8fa8814ab5b35f40389357044643e482a8a909fdb2bdc58a838716f24c741c08b3106ca56b41fe8fecab5b567c9708b1515ee0e3499b838116624c741c38b7906ca35f4acd559fab3e2c541ba8af6ab3f49341ba95caab37415483b8089158952969218487090a07ac17c8072a8cb4ff441a53f3971a185c85f8b15263a1f9c5e48bdb0eba1d6cb3a8a4315a62a3c4b78973124a23cc49b89e913b21fcc1b2837707060e349708b3115ee07b497f93f317a6072c7398b63002a414418783110a9247c42c193330fba51941ae835b049e53642478e9b10a6189c7ca873d105551961878b8d0fce2f243ae8a4315a62a3c20a84711056427439e8b9f2e5a3a14269849ea7e71f9c8b692c317d208cc6f851f1a63a47c43439278a6a70c241bb8fdaa3e34c744068b6317922f6c3d1880b2e6610542218447088a54949708309171a4fcc381873126a62c5499b8b9f0bf247c29f9c7a30fae158c37c5353a63a1e8c5c68bc917b6202cb9987030e622c5499b91f10be62ebc9a4c681216d47c61bb8fdb0fe616444e88baf180e1a341a580f924e546ee3d1872d1e22477c8dd886683970fac241838f086e34441ad81cb07960b5c10482ab128d072e8f881cb28b547c606181cb01e9465e34a93a90b6d42de30084eb0bc13eae0f2960c9f4f475ca0993fc9d8f15142644d8d8c122ff2033c7911279015e0338b35141a2d7c02b8ec716c6200c5ae934916b21cbc2348d8c9d8f3b1c5b28a0d2b353b1e0338b35141a2d7c02b880916ba20049a48b590e5e11a4b67413b82762d947638b590d6a567a763c0571f4e4a2c0338b3500ae1cbc09d8b6508d23e9c5aa8dc716362d3c4058b570fca3b1c5a98ae12dae56b27d3c0571f2f1cbc647413b80ae04ec5ac872f00ce2cd48f88469169d04ee36386b516ba28348cb880316c5019e02b94651f2e32747638b532c122b846478b550be24fcc19e93530276015c36f8aa714c62c6c8cf80d506d642b44b0896b180e2174454890914120b1c09f814100ce4a7c0f9888504ba42da7cbca0d2d9e36367cb8b4e941b36343098ec700ae04b43038b1b26a63e9c02b812d163604ec5708ec716a6181c5aa90ad12d6242400c8b63141a2d3c073cfab01cd28363038b5500ae04b43988ec7141a2d4a763c0572b822d64a5280191d8d529602b94a52b522d7aae0c72f196956a63068c62a8530e4c1279428a90f55cc8fc881504460a1c105542986b631a496dc1d10255481e3068d532146484c0e490cb8a8251c209dc13b16a6183402b8c8d16b2318c5af92db00ae04ec5a9860d191a318c8cb4d8d98c6015a4c3c205045504ee09d8057025a166c5a889871aa6436c1ce85eb26a62804b248b591b1a2d8c401840116ba400e35a83b29b1b261c02b813b073a28040969196930f015c6c68607130e32345ac498780ae04ec0968b5f20062d8c31a898716ad400e02b812d1d8f481c5af4987901e261a6c6cb5116aa17b45a78057027604b45af8aff2c923634397942912e22b8476390031d7e36da801c05715fe1cbca148ae1008e237c1dd850109a2371c9cc4ec780ae1cbc76c49cf870e011c68a89cf1d8e36da6c6cb4f16b212dc02b813b025a2d7c57f82ef16aa17b42cd935308d62b8402383871b1a03e40828b35072631a4119824f04da27e480188d89b1b04eca438b550b364d4c2f684b700ae11ac5708047070e56740968b5f142e2a9c53194ef032636344b995a91b6e) (ReplayFast.packedGroup 6 0xe842c5804f2222031c2d58967185a11ac9a2449b9c7e205c04091f52e66162cae5942b249a17ec24d94a30be2436c3ac84b724622f348d1894122bd126e04085f11c7e205c8fa97330b1650aca72924c8103205c04093370f4e015c52c8ce925c2126c99995a9025a38fc40994a328565ccc180858b1812572c2fd836b01aa3b4c4b0896b11da24244cf883b0d9617c4a414c09902e020499b90a714b11e9e52c881701024cdc67492e109364ccc21387a7214e572a3d3c81701024cdc52c812d29460f6cad48e3f0e6233a4970907f191e48c224dca59102e020499b873110165ccc67495a9025a323c4068e3f2946467c9188a0d0c6a0f6c8538d7d2b960d944b4408181024cd21efc1e50fa6161486c40818102205c52c959b03f71a24acf408194b23f8c0408a59102e1e9c41b93330f465192040c8172b9a1054381924d102e048ca1587a703f6274460389d3123233a4970936b061230240408e790472566c5e1876f082a317c40b880b088e5ccc01085492be60f7cac941fb902e20dc3f993330bd617cc2ff93fd24624bc4ae5408197861dbc51b936b082a205c9708c5f14b206bc010845b10165ccc702816701020c244e989d1123224dc60383c1078e39e41a5881d07be07ec08381bd0c46188424d8f909813205c970936b0612105462f88372666202c2239733004215247b089d313a2302448c8937180e059c1a583c1078e06f440e87450c453d8652c8e058fe617ac2ff93fd0b06475cae54c098eb22afc5178a7b0ec20c244e989d112323b8c6038e79047208d40a38e9b07be0f023d3c8170f4e1114acd47a7902e566c52c82f70f4e50ac40b81230e0633a4970880b24f22034a0997330cca176434e8585246212242f98591079a490c3f994a3233e274c4eb89d112a61b8448c8d1510ba30246fc907b03f2514419196831f86173c2e88bc316b202b4683c4d7021a3eda674c817076a4cccabe8ce914b21cc42344ce9902e0ed46744c5f8eda1d7c5e143b5876a296440b8d07088611442279483002a3a043988f6118bd341e1da8a591c0a341c39896370fad341ea158d072462205c99b85f31c0a199440597330b220ed492681230e561fcc4e8885d0b9e13447d093fc9c0b0ed441a4d07876a205ca4f8d070bb24cca683d49f1c0a296440b95ad14820d8c68387312af956b640b81272b59527e70284eb102e4a44a41949f00421144628549f9c0a4a44a418817089e3142702c3b514b2527c70292a386b21c02702ce050bd2179434092a305a60052a4fca59076a205c2ec933318ca55f21dac81714b21e8c999957d14b24144a4f9231024e0ed2a4fc81714b21e8c99985c1293e32945328a592b521cc440b85f11d6a1d64091938ca93f205c52c87a3293d4cd642294829d03211499b4cffacd25a4a554c7d91a761efa2f8ca590be21cc474045f1902e37244e195cb155238fc8fa97332b1617c4a5180d519fe588c47689611b9a3b4a67fcaa92ada33fa2f8caa923ea562c40b97331c7e270cae58bc11b922f0c3b08abf145e29ec86d92312856136c2f892e119fe1c0c6e345f18be218d40828e2d269a25bc1858f9f998601aa554c9c32b962f046e4881720aa1834970924d047a2aa486d972b24621c0c082942b2ca217d426d87e721352aa640b8f9f2666270c926812320aa4b84ae58bc11786528cb118aa924624d44a154aa9847a1834633970b0e065c4c6e880f915513e7e306924d102e415497089c32b962f0491b94a328564d445d2868323665c2cb8b90151d2319547034cff9c7e205c8fa97330c6a562c4e195cb1782372452c83972856373467f9333266a2b545d290db2946048c92680d521fe011c2d38a0d12d634444548f9e99ff0e5c71f95cb14b257944068cff2946570402b4df197823724ac588172e6604c471f8bc30ebe1d8455f8a2f14f62964422883716de4ccc6f892111d2234e497095e529453a462fe83790fe6274c6618953142a3b4c2d283090616034c74888610a1a57426f8ce3f0bfa562c0988a59102e1c4c69c94a32bca4b841bc8df112d957961c787eeaba322c487654fd808e45d29c1c96511de0c2c03549c38fd6270a628c83b2665270e40b93370c262f045e189c30dc231441b283a107320e7c9c194a32c460c8c9ce89c5018e4ccc40597332b1616445d285bb0b72151480a93169387205c99b8c51134224345e08dc914b20e841cc956d138653f499a880d1419314640b8c51266d453617c91f898271b841ed83031e1e304c1914fe3a0a245347f155cd901a566a740ce811d6a32d4ae5942b1c7e296409694a301aa48c440b8123249a011cae08a0d101a204c9999733145a18d48628dad01f24b841cb8d10ab83205c091923107b60c0c40c89689d03296440b93691d0213ac7f195c10bba57343fb9336ab9b296474084eb1fc64da440b959f2b35570640b8a592b3e4cccad6c3b52af9567e2239278aafb20dc99b4e81902e29649b491b3266e3a042f453698d021a147f14e8194b23a040e986811fc53a0652c963314b23a047f1d0512bf60082740ca59102e074493c959a9a0f13a427581271a0e03da6f8ce3f19862f0c3b08abf145e29ec40b97332b1618d4035864d86165bba2c0c4e909d655f2131c14717861dbcaf941478ec21d64af841238b02098c9268fe3266e0ddc97093690c9a))) (q (q (ReplayFast.packedGroup 6 0x18d46118cc3138a4be4188830f24c5381e40488230c0e183415486130bd6202c5bf8ba317222ba45d48e07174e1aec71280871c7e2eac39987f906ca203402b90ff16462b046e38b0716d62cf4740c23d06cd38fe3038809245238963038e049c0f20243038e050c0e2dfc043880d00ae184c3038ae90c1a2e444058ba30bd628041b290ff164604b41ce9397175538164008bae98bf27347ef8b3c94b30e6412894931f41252e4a5857c9387011c4d090b8922f0f94a1548978b2219ac08185d08a9f008499a44cf8d0a41d21f2c0212906205c0438e8085931bac16486e684c70e4484e4087810e48c43038817099e4b840109483122e5ccc1ef8a59249a098c3f38c5f07ca153c999880d141a387420b81651f09098e0439231099e270c1318897010218c46ffce0721465c5cb8997152365317e4e195cb249a011c040956d102e133c970802129060dc448b9733010e48c41ef8dc914b21f9c2cb859918be4ccc4068a0d2a3a134498b4c5f902e4b841ef924d047a0084a418c5f273a43943ac891115062b1c68a8d19806209aa44bc817099e4b841ef924d047a0084a4189c32b960dc40408dc914b2225c68c8a0d2d4a39ba44bc081249a205c26792e1122e5ccc04392310042520c1ef8dc9112e29643ac8a7b157e4e74999880d141a502c70e83d5061254742ab93f71a49098e4e195cb249a011c40b84cf25c20084a41837107be245cb9980811b92225c62f8e3f0b1618d42fd8c231bfe2f0c53d8abf0ec25b0c43a8d2b0956098c71289a084c7205c48b97331c7e18d41ef84cf25c2225c2c589c32b96317c92680470042520c1b885fb184637fc55f80811b9229ec5e18761270625f4ab691ef13324c0c26c873d04c6187c0dc86249a5717ec695901e9bff17ec3ac876f096e56045418ac710ea34ae2d2830b061a259c42789452295270e04392310c16270c21a94a293870f7c04089c30e12021c918860b102e133c97080212906372469584a9096e1b3c71f8d690b76241492680c71a2a316427a8d549a570084a4183e307be02044e18709102e133c9708dc929d2086492644cf810e48c40408dff1a56133c628cee520b22ff2267c021290637fc04392311a56020452c88171d3e133c702868318a13a7e03785850a8a0722702d23f094224b26ffc0870c0e48c2695ce9f1a06528c40b89172e66021c918802129060204ae5970b06fa38fc06a85fb1b46015c68cc83b101a4cca532c60307320e4cb854087902e021cb9989178042520c40b8d2a810f205c04392e107be136c0109483010237242c8924d23de43d44d095cb12a60c047f6454f80422992043c08729460e4c70283df09b6170401094830102372462f881708d6340cae5924d024655b430680471c7e47d471b8ac52e660834611854f0cce19ac131823b122d153e31a80811b920f7c3ef889713ba52bc3168bc3157e25bc11b87611f3d021e70283df0042520c0408dc914b21f0440b924d024655b42a7803b047608dc04395cb008e346455f883b2666202cb998591273e254c1818df1901a015a68cc0470042520c1f183df09b602046e4889714b21d6410c8ac7182223644a089a104de140c6ff84fc810f02042e089c31d420204ab6924d1b92205c71f91f51c6e3464043454f810255b41898e0507be136c6e486eb134226546f8854f2b963a844e18e3f096e4cfa2a7c0812ada205c091924d07be136c6e486eb135223847ff83132d06269c1dd8d450042520c52c87c1008e425c0da826d0a9e0ba44bc4df19be238162fa80692b9537c6040956d102e0f7c6e48021290618b42c897331a57202c628468f8c06354a2f8cd532e15126e346868e87bf02049d6414ba07647e2010c0811b92296440b849b266e20dc999880b2e66052ca5181232422008417c82f727fa50ac1ef95cb19d238fc83383030be133a68fc901c87bf50ac40b849b266e20dc9998a5900420bdc9fe82f905ca02049088123249a052ca51880b103217fc02387f313a6275c49b8d15151a09b410c8233178237c411e91f925c2110ca3287d306b6120435640218936020452c80210e6e1f82010c81709364cdc52c8081106e4ccc6748d230042111ca3293fd2422048c0a594a310165ccc6e483df26d650ac18190671c7e2ffc91886010bc2463c4e54bff8b2217cc5ff4ce98f561cdc3ec47a78c02272c2f0414ba49a205c24d9337106e4ccc52c87a725c2110c1c78d59294a1fbc1ad80710b0a54bc0448fa702963d023d3c81709364cdc41b933319d21e9c0408bc1047a2f0c90888170246202cb998dc91a5648c42c88953121a26844e9834d0dd617143f94d2b847a34ac4a993b5134210544cc87770bb134ae341880b1a56562a674c81709364cdc0409211024620dc999880b2e6637243ac8bcd047a33a470289530b16164471f92310d0634ae679860101f217841a684d11a562442702c0810eb22f3411e9211102e048c6e4890d1342274c1a68c29133234b43f984150eee17142ec923099d3205c24d9337106e4ccc3d3c3090be320349b5449b89361e9c2f84c098e160c0410c8321120a23fc6188c071332209c61445f18c1a493440b905525c202042f88759179a08f409195cb246e50aca51804726a20864918936702711e9e74c849b9032020440b8e3f23ea5ccc24d89c328561d645e68709096e) (ReplayFast.packedGroup 6 0x202c5c28b971686377425b8309203e20246e447058c0e203402b83df082a208c30682a90c2617ac4058705170a2e5c5778b43096e041418487c5121a0d2c1ba8b0c8f8b2e5c66194ab25f2200c6ee47058c0e184c30688230552203402b8e410d663c9c1848953101a015c40585eb0c0e183430988230552390438287c51e4e0c2484086b307be105448689411342542c46a8f61143e2df45c08ae50cd60414478934d06a2334c26e92b7180a032cb974f61a30e20246534f278ec64b9c4018b4a8f8b1acc30685eb12e625146188f2716762ce425b84db0f8a4eaa793c96f101a015c41186070c1a0aa4a884e41979e2d1c71286b3061254f271fc0d515dd3896a2c8baa87bf20341ef4db1964a2e041818db10f82568a709cb291c262ed2703ce071b621bf45948e13972e43fc57746fd8dfa55046534db1976a55045db4cd99c262b741ba8b188dc71b6404a80911b611b6676192fc87bf1b8c36c83df00ae202430686130bd6202c3a98cd89c0f2e0458f8b7d21fe2b926b9d1b128c933665db8b9915e22cac587838121fd1b8e37186d907be381c404860d0c2617ac4058cd90ea625bc6618973179a2edc5c38b9915e218d45878da7096e2f0c500872f073a273c5b94cd98dc61b6470388091046181c30682a90c2617ac4058cd91c4a330c6b98bcd176e2e1c5cc8af1168a18d47168da709a212dc5e1872f12e24e62712c6130dc61b641ef88091c4a2bc457788470eb22b8c576839d1401389648685eb0c1a184c41186070552381c66c86e307be1f0402b88091ae62f345a2945d1b1619945b98835073a1ed43d982fd002935ce36c875307bd0bf60f2848709160ff417e4cd9a0ee0e4c68d80f922e217441028665152220d450091388dc71b641ef80571c0e202441186070c1a0aa4309880b0dc61bf43a98ca7970e2bc48808b4480d718d403546fd92de25cc61886fd230e55944e246fd92e630c44b78cc315062b1c51b8bb7170e2e64578863509b61c3cae1876b00d51b8e70386df0db20f7c3e088091046181c30682a90c2617ac83b83931a3603e48b882052512095404a82df106a199437185d112e630c442393c48db30f7c3e080571c0e202441186070c1a0aa42f586d90dfa20049f88bdb171a26844d389c509b623cc18183090ba62cc48bb8b4a94b32cac35d8cd88dfb1b6437bc80117a51b661ef87c100ae381c40488230c0e183415486130bd620045c68b9f15ee296441a87b31ae62d2c184810505261fe41b28e252cea1bdc37e84d1275238b436c896f12ee083437089152bd2362c65346f78ff20d9457b8b4b020a2e7c5c682330dee0d344868913198623cc71694951662347406a84f5223138963f4934d122a13447204d739ae61fe4379835a9ae72bdc5cf80570bd6202c1b287f507260e5c7128abd1662219418180d5079e273c482832294b3184c4008af707be1f0402b8e071012208c303860d055217ac332868927fa1a1c4168e3f1ae62d2c52c91289c7f59d41498db1ad1a5a62653c39d16f10f7e02b8e071012208c303860d0552184c2f5880b07be329c5e792b317122bcc5cd8057010228043978db106ca1f946908dc7073a25c45a3944123f644146154db195e62e6c02b8a010e5e0d946908dc712e22d1c8fd8309020a13449a64ca790122f5c35d8e0717122b2c51d8a870c262bcc4058bb90c1a2e6c4118607055217ac65385cd2565329e5c486df12de26846a08665106a1ddcad184fc8b9b18d47b043df80ae381c40486130c1a17ac4058019194e0f7c5ed8bcd176e2e1c5cc8af1122e1ccc3fc836521fe2cac5608dc7161e2dcc87a8b4487bf329c02b86130c1a17ac40585cd176a3c9c59483df06122d0c6e383931c7d0f7e65385eb0c0e18343098e0700ae202c5da8f27165200645e9880910460aa47c28b7107aa0f7c3998dc71b62508448689192d7e254a7c2c01917a62b041ef4f2795de2e5c00c8bd321fe0e045864ca78f46519441a87310d3249da2e6c01900ae381c41186070c1a0aa430985eb10161b7c35d85cd067a3c9c653836507260e5c4328f850606536c1e788ff127e0c8c83a8f9f0e2e3fb45c64f9f8dbe542c7cf9059171941d657580d5172541667cf8fed96fa5b5c5724f9f8d76231c618930311e223cc46a8fe912a6136c6a089c3269a19ac05696969f0b296c5078a9f164a2cc45908add163e18d438b89c31ec3330c4e2830f0ec201aa653c6df1c0e181c30686131012173400c882305521fe43998f6120ee346c6538ac49ec3245c7b14f278032015c70386131046181c30682a90bd6202c7128019162a2c1456d926d1e4e536ca394f2795f61fe471fcac520ee346c3998ca69c4b0d941c9839710ca2bec58a965b16122c14b6b8ada8b9b1aec41182a90bd6173471288f111e62bf456d91011605389602b830915f9173635d86df0032015c41182a910161734712823d061223c446388f31862420433288350eee1fe4381935c9c4b00645a58b3915be2a8c52f8b3f16761c5c31a89c319864be425b87f90e662d022e6c6bb0dbe015c41182a910160d94712839d233e23b447888c70fd225844798c31122a4204a8b8665106a1ddc2e68b4b16323c9c8a18b3e8b9b08f42e686ee9c4b1aec36f93131c4a2cdc18496569c4b1aec7408b3915be2a8c5098a5f167e2cec38b80471386)) (q (ReplayFast.packedGroup 6 0x204341883523663244a7f85e3025a3642439c62909dd02062e480491a06020440083b516950f7e4ad857c8103172402487fb06ca1fdc681846b1aa6203402b83df1016278c4398809025a3244332808116ce2db45718b6b16e617d486a408187be203402485c91aa611ac68187f70ff6202c1b289e310e62024096888b0b9211ac0408abd101a015c0248d031aa60f7c3fb87fb10160d944f18873025a32443328801171a427c57b4abd901620045d7859117790206024880d0b92340c6a9846b07be1fdc3fd880b06ca278c040887380ae0c244058bb5174e2dc457785911b1621cc48649e380ae0c2438186df0d661cd4b2b8019082e220c4f183d5082e1acc36f8309047a31bc740890d1222364c48c8d1517462dfc55b8a7315d21db41e085970b32011c0b28d1893c72c2456d8b07118f164489047f5900256622e4c7f50b9201243fb8735003256622e4c0490ff60d943fb89e3157a1fd4406805707be202c3598ac322061cd400c85c91012176466392e1118e00845d748c78d66364c61e88c711da23cc61888ff19aa2c0c5028b8c99ab136c7169594998f2c6458f8add1d3a2bea561c3df0d6601244f1880d00ae2b0c58c8b1f163a2beca8e84d109b64c5c5914c91906a4efc6484ac387be01243fd87f713c62af43fa880d0e6a0e8c00c8ac3101252ac48689172b492b0e405880d00ae331c02487fb06ca162c2c88ac30d06176467885e129fe10540a48cfb0b76546caaf8b3b16d229445be4cc797022cfc5848b6d14a23872561cb7f28922dac59e8a51160d278e55e87f5101a0f7c024880b101220043fb8cab00d22b0c22788350cca1a0ca1297330b22372493d8cab00ae278c47891270bea23cc6a04ac3a7fa5194228801524c2160c39a4abd90020f7c404880d00ae0c0c8d047f5900220240248c6326391f160f280148e0b2024b2245c9888a111c00a93fd0092160c2e4461b922e2f22040c80901010f7e4008bc9076b202448b404990020f7c0248809076a04b498e43df80920ed440683df0c0e28043978393073a52549df968c876b012440483df0c261834303861b089e114400a87b310020ed45008353198d0ed641182a9076a3d8a30dc61b0092203402b83df082a208c303860d0552184c38287a30e6235f437d836504661f1456f8aed1d9639ba3e2c61b1046181c30682a90f8a2cec59c8b1915fa53945a047c587be186c406919f1012015c20a88230c0e183415486130bd6202c3f587c51d251c1630d880d233e202402b83df082a208c303860d0552184c2f5880b0fd658bc7498705238e1f163e2837506d62bea3e2ccf7020a4e346159121121a244c7a986b50d82330c3708025172a2afc53d8b0b215a35ac94f8feb0c663da2382c8090c264c8a30dc04907be181c3098a0107461cbc22286d8810f1acc25b8cd5187901263038049101a021c3098ae90c1a2e444058ba316fe0f7c20a88230552381459e8057174e29cc5138ab7160e011c38b8375047a312c737890d12221afc6618d1500d609ac14e826c810f181c024861315d218345c8880b17462dfc406805707be105441182a90bd6110c4048b6b1752186c6e38801175e021c399923c8c3729cc5138ab716464c3406a83cf203623fc4838ca91266334c9e183bf0b4e16a430c861b04ea09e495c45cd86060f3c1be8968809320040244411972e2df45c9935916420c0c5fb404987be01242278451002a4ff44048443101a208c303860d0552184c2f5880b0b9a160c3d487d70e061ccc3fa8dc9122e2e7c5c68af717922af41d98cdb0821173602b88230552202cad18e4b0b9a2f4c5bc8b8d15ee2f6c5f093f1162a136ca9b89a905de2cc447092051a7d17363828cc31a52539c3e2925f108e2ee45798a87159617345eb47c596ce2b8c5b68a6716e62aac2e64705ab4625044d0950b278a211c37ed5a3179e2ee45798a8717122f5c4e18b10809320341ef84151046181c30682a90c2617ac0248705121a25044b789a110021f1441182a90dfa2c0c56d910116191bf602b830910460aa44058c6f06ca29741ba8cd90ff220245608aef18162b9457b87030df91f16840880b16762ce459f8adf1546284c5a184db0cd6199c2e980ff15fa1c5c023850109563b7c37586bb15851c16303880d00ae208c30682a90c261c1459d8b3915be2d0c3e28ac390122d123e2c80b167e297c5098aa30b9a4b02382c9190c0e203402b83df082a208c30682a90c2617ac1848705170a2e5c577895310122f3478786c3161a04144058bb5158628cc53f8309008e0dd461589131a8a23cc0a18141083604fc0c680cb1f6e214c40088b917a60f540ef4705901a015c1ef84151046181c30682a90c2620240dec30912a61aec6538af112ee041448a834b06ea2c3a024c607101a015c411860d0552184c0248b8317822d0457684db061238b4439896e8093181c406805707be1054411860d0552184c2f5880b0e0a00643e286b30092330c0de8e4116762cfc5a584b7227939062f586070c1a184c1ef8415101a015c38287c50092208c154830910e72024a5541bdaa222ce2024c0190f82208c154890d128225bc4d08809194e01245728b39061230ac1ba8b0280933fa484086b309b61c242e982c92a1623540de8885299e21cc97184db06124af471680488f8b006402b88230552) (q (ReplayFast.packedGroup 6 0x262e3d8884890e718346558b75196a195c38188070b6e015c58884a91981211e2fa8064905b180c397970a8f870e342ff804704f51eee19b822914920cd23d8c81702991e0e333866b11091df626d85f518411dae3be86618cc2101c3b5477d8f061df47c386da8f0716f43bec4c525091dae33082290672198411485b50db5117e4228b30802300445978b1d108a2cc4400883f166500460088b33163a262c00c95ea834b089420681a48277065c303813b23661794342876b05fe117c748476b827646cc3428681002a319cb2f87350abe195c3d88fa08def029c56894328abf065c30390a321424784358930128e104ee30381970092161c2af965f099e478409d90092145161e30390168abf181c3fd836518ce1c0c2af81970092031c2c384a921e64054b8b806f00e24c042a084eb0de21bd42e481c90cca1a149c7848108fa0054171882104e21bdc37ec81126391bde8cf80571de24dcc37b883917922cc4a0e94150f851bde8cf8bc5168e2cb4b3b84270432419491745878c0e1fec633855f032e0124b8595730b6e293c27586f109d219548fc865715a20e8c290943f1dba312400a82f32ce220522afc1970c0e012463387fb240e340c32a91f90cae1cd417f901509d21bd42dd808b065e525ca4342ff8c0e46cc2f2868508be18a426485ba834b0bfc40a41978c0e10d479283450102065c0d2884116de06f64019454834b01245e580492e05065e792814d80924c9a09bc84116dd020630387f70e5e181c02780491e4a02042f185e50d0233ec277801f026e053434b86db14320acc4109326829b01240ac86b10352007409dc657264d04deaff85868103181c3fd814d010219942a186af0ac646ca040c0f900d23c9439783450092020440393268103012430387fb06ca015c79f9327100628d49fa882b13d2155c759851a8093012404090c70ff6004409b8cf1029a077209bc049010232343fd80110742431c1a28069027604dc0cb81a503790f862bc877d09ae142c333855e834b1aec40087532a3d065e0408807026e01248638011068a32349688081100e04dc02490c700220d1423592cb010204dc09d801100d2012486383450fee1c0c405819716062c2457e84db0b22522a0cbc13700920204863880702760044034834510161d4c5c68b4b177a0c0496241378276020400880690092323440490c7068a11ac3fd83a10fee1c0c4058bb7161e2f345b98b2b026e201c0cb4137968a08f41808b8709b62dcc51b8ac71506015cb5283cf1c3a547448689110d7a1afc370891918620f8470c83bf285e1e0c4728167026d04ee4048ba9010200440348b3d00922c1c6468ba70ff60e84863834506ca1d4c5fa8baf1352201c48a94488023012404090c70fee00440ee813b1956354c4068809100211743fd8703191a202c0d241dd8d06178488985428023203409d88090092020465588011aa611743fb87030ff63234863880b08ee07940088835034a17842f1857110e506968cf81a517b62e345d78b1517a62d2c57b86bb2ca1069692981a518162c445c48bcf168e4d4459641a5a33e06948ff4011809202043fd813b03b232ac6a9880d233e015c404880108ba0d943fb8703191a431c40588230cca1a0c34b9381220e1bdc2dc80c72452364c0d28b8515de2d0c2fa8011205236ba0d2c1dd170e2c3c0d28af083bb1de40ee46f7a20e467c15491ed0dee2ea45d38c5f160d1bde6778e0683bb1aec6c9957b16063f7c76641a5968a4d44595413b901202040248c8d218e04ec341880d034a32443dd8c9e834b1a0c0408049218e133c8d981a50ac6498209dc0490102323409d8bcd0092020464690c7179e06f63a986f6827704ec04080490fee1c0c64690c7101606f45ba8b6716da2dac9e28b7315c62c043bc84db0b22269c02385f51b3e23cc84a86651c5a15dc59b926101221eec2289464837b020402490c7037a2c445878753203106f60408049218e06f45d48bab0ea638120dec0810092431c0de81dd17121d4c4008b8c83bb37c426d813b037a020402487f70e063234863880b2a3a077455e86fd0ed6340c40093128ed7200459846fd837a136ca8e880b009202048638c8d0fee1c0c0ee95370092020486392b283bb136c0ee8753165a340c5a341dd860607743a98bb883bb16448c689c515961bf20dec0810092431c5eb8801032f211c5ed413b8276065c35d880117b5065e09d80490102323437b413b809202043fd8c8d218e202c0cb880d0275065e3f28365037a0e4c9c891830d761af435f8a83158e28dc5db8bd717522dcc5788b2b10fe217c42788eb0ed21dac74d887528ae0774068863b1952065a0dec1bd23522f3a0dec3ad0d762dccb528ba90d762d143f18ca7037a25ba040c82d0102202409696448b9301cc8fc86a70a8216da040c82d00921fdc6818d530b92020439a80190f3a37244068917110520b62e48081009220344048801105a1fdc56189e30f561ea43e787d1002a1a9c35781e303ca30d420692fb04aa082410282b523f2245cb0849e393c62b0e02487fb0fee020441687a30f6a1ecc3798543002a4bec0f181e50745278e02496068b9301240408c8f0b921a0c4f187b50f6633c49ff801493c701240408c8f0e6a172634187ab0f521f3c00a86af038a178a040c049101a17246a9846b1a06) (ReplayFast.packedGroup 6 0x2ec42fa8c5f0fc628d63f396508abf183474c8d5315f24d4459941a592d22f2c3e5860d191a2f543e0803310062e3c58b8729032e1fec57c8365008e06945a69099047a436c599970b06025c4c07c834d122234543e6826c834b319c233860d0ff632344018cab14ca340c40884cf098656342af81a523f11f2e4b48bcb0f96181c64691f5177e1fec1b287c100662e3c5d08a3515f217ec4018be92132436c5998cd5a1fe321e40880568f971f040198803264e0aa45d88b8f174228d457c85fb162e011c3e0803312d22f2c4018be90e52321c23483970e5e2f548fa84db177e327c5998dc321f203e42e98973128a1f2c2814c9f8c6a0e5c1c090ff215a015c4b08d1110ba35da643c2a917622e3c5d08a3515f217ec4b48bcb162e1ca462f8bd50e5e4c2a62fcbb1169a041426d823d1c5a426c4bb87e5122a330251ac7c10066200c3098e8b213125a63e080330ec6200c5f447ad90ae1e0a124c1e521b105ee32a81c882a30c04476403397ba2f8c94b8033174218349eb8807191a05ec6818d5302a105ee0198ba127ae195c306824900d232ac7f885b7098a20840d3817b039109260198ba10c1a4f5c58b8807024232345ea8b8f17ba2f8c5a6815117ea269c74c88f315f2594c57c8b3307022f545d08bb1190e319c6558b4d17ea26844d48ffd122a2f2cb7f882d01f25c4a022c10301fe300a019c59b17c6044c9e08cdb17d22efca27824900664a943818b7b0b362f74403872f00ae2f5458b8a35171e0bbc0348af9008a0e4c6818ac50c0e08345d88d3f187e37d2022cb1715f2011c1c385fb15ae291c5498b3302420f3c06a940d120a23fc4838d151952334c6a28db70b4e16a40a2820f042a18cc255846525d900ce2cd944f177e4a9440380570b36092464793cd17622e3c5bd8bdd17c61fe4b04836515f201143d68b4d1e7e362c082912112261aec4798bd50ba6134437c961f292a159c0198b328f5b2be456b8a471526371c5998b17079e25a443f956105de1ca4a0686370c6612ac4828f692df5011602b8309008a0482124cbdd17c609246478bb10f5a4a5a124cbdd17c64a5c3d6872f17622f5486d965f2921044e0898c5f00922f743a98cd5022601245d88c9f04921ddc66d8be91a9a582465a8d791a322d346e396211d564bf436a824f094259326bccba1193a1eb4b104d198092044c5f48c9f171e09243fb85eb2c122be466a8bb118be2dec4038057254a2c5c6c589cf1221336e405880517d1103e7d8840f12dd33065d895391699327e62f81130092327a62fc11318bd233e48c91248ef72f3c35d8e808227044c3bd8cd517560a4c5f08805119e19a42c88c0b19822d1c08285d112ee245412487f906ca3acc8444cd58492323a089c249022533063bd829317c2302c1a288230492371c23487f91ea23cac1b28cb5191e58b4b0e8bab100e324602b83cf060655fa149c77b10460924149961d19223d449bb882508d2208c40b83451982503c4099677191e4f62660cb471046302c31a8dad191e5532648c249183732749bb48738cca46ca3bdc77b10e633045ed487399b62014467877b04921fe423487f7074217ac149961d10e6323c5d448738b1619a46bc4293996a09266488823183609244398f2b1d320a4c8d58c0a8527324460d8249052621cc7958805119e589c66a877b1a322ea433485f520aa2ea474c8d79900e5a0268ccc91183609249fa872f0275335664893f51836092414988731e56201446796270e5e2c4482a813b100e2d1c5d580570cd217d4a9a48739836092414988051922233c9fa962710461cbc7968cd50ef61ad46058b110c1a04ec4038bab00ae19a42fa9535168e21cc6818f5099e340ac8a74cd5992221045eb4c1b8526201464888cf27ea1cbc2c585912c3a306c09d8ba8983732441498805119e162cb0e859127ea1cbc3bd813b1755233e5dc877b176d0926648961d1046306c66a8f5119e2092468c8af084933244b0e8c1b0526208c66a8f51100e015c18783090fca4fd43978f2d2c4e12dc36f88050e061dec3c78a3b1596302c5dc8b11168e17ec02383930766303c200852b1e560e1c6118d2911b22504508895912be017c467824922c134a64ca8cc31af21b4268ccc9110464fd43978f2d170e2c3c5eb87e505261c0c2fd94e51ea2201c02b8309168a0e4c1d9840119b5306e648961d10464fd43978f2d0526201466a8f5119e234645eb8a83146e2b1c5db8b8715e212dc2fd8c1b1986254c3b385a90d6e1ae406588570b4a034c3198878983732449fa8b0f170e33c457880470bf6208c3978f2d096e2f5c381894118353466648961d10464fd43978f2d05262014381877b0d6a28ec5658c0b17722c445c489530bf6011c25b89410eba1d6c80f8a110c6e3f82678cc91068a51f466d4cd59922587441193f50e5e3cb466a877b161e2e1ca728af1192221043098e8b1e55336e4208f2a99ab0d14b154017802e2e22648c0491921070608181c099232f8c5ee8c9f0e5e1d44796429385263242660c83900922f72653c0f91ab1327eaba8bd49923324462491ff009255d2648d3f518bf01245f14c4997a62f843bc8bda8ffb183423387fc987b55e45e94c3787b62ae2561d3ef2252005255ec443249d292638a89c512d92866221839503da54bc24382b121e1278e2008c370665))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c4078b729a4f35f485383651a4e2b8a2d0c83b0b424e145b68b690f62381c41d8a1b14ce1b2a2d0c5a10dc20f6c1818e1d220637e41b28c5b041a38ac4198e189c570f6c181832318b60c4c5028ef7296d37e62d08e1d07b60c0c5008e190ec635f45cd8df914762a1c3654e199c322e5270ec6e11c3a0e8475a8a010e625b9a70ecb9307b60c0c72045a190761b841ed83030b4238745c98bb316da38ac720caeb1f7a2c22715ceb50e6620e45dc4e1d8b4220ec3708e1d16d22e54ac887331efa2cec75a8ae706d6316c1068eba9c3b20ec41186e1198618d441c8e070f62302c61b90ad168e597caa64e0787b6162c31a83031c0e2dbc70cc6e1198638645a08b831616013c7de8aed0c263c948218ba5018e17b47694e1995722bb41d0804f161644441b48e449c0f0f6c3708cc30e661b5436b84a9041a16946eb85eb06ca1ffa2d0c5a114662e5c53f8bb52c261b2e3ac876d0ede1dc448c86e107b60c0c74690790d6e1b2c74d94571ebe474a2d0c83b07b60c0c3598953270a37e45c9955f0dc2265410c870b0b420c9a6fcce370dc20f6c18183130b1652dc5828dd7064e0da41c080c71676056c5734dad86ca39123f8cb9b2036302a3b8c771159e1fc467ecaab136b20ec4ff47f18fe22acc3b88acf0dc233f44da8c5b041a2a6c10c8ebb157d33f63b88acf182b2b2c525c83913ff012456b49b59d32390454b47718dc20154028807700f2014c03a87712be2543c54d47718ee238624d9c4db0f0e42523b8c77110862b2a3b8c771108a2aaa3b8c7710b222adc3f88ab30c021b841ed83031366031c85085bb23f20be441b8ad719e61a0c69195230bc2464cacf8cfa936726cc19149b1955e2adc2f986d71e221c0c3f9825f2a151dc618189530d8e292c03c807700ea01544ff805100a6246437083db10862b2c4d98c5b041a07e47888eef1dc227143b889b111c6305442749b387062a6a3f8c3db060638744da8acf106e210c897858b12a61fc455f8cfd157e162c4a98acb149601e403b807500aa27fc028805319861cb45578eef0bf23b844e286bf1eba1dc442b89b28fe31b8487187f11bf133f64da8acf1c3a0f6c37086d70daa08342548dd70fe2381a4daccfd1576162c70e807900ee01d402a805100a60c0c0248ad7107620e45558acb1c963bbc4e289530d662afc3b887331efa26d46478eb5154638ac6d68ab69c97012456b8839159620ec55586e107b60c0c3988eb5152e3ef454d4cfd8b361b8430b91f5225e20ec41c8aab159633f439880d51d6a2a5a70ec59b0dc218d455d8e1d159e47d467e80c701aa2a5c3098e4b191a2afa725c6e1153628144f28365241e2aaa67ec59b23ea01e403b807500aa014402983db06060c8c19383651c822a5c3098cfd2be2086454d4e4187022a6a70ec6351c3320dc8974e079986169441b858b225d125e24a84969c0b011c78985351421221e13c88869be3328c89d8ed69b231cac5c74d7981ce2c5c1c18be69aef039c5f34d51969a0ddc58b4d198e5a02a266dc6b9193f0c3c476449390c221e44588857092643b262fc11f06c6094462f8014877b44a41de835c98bf18242674c11831e06440a24a658566069c0394a03962a2f845988bdb291e2d2a4b4cb1115e62d1ca9a8baa8f97293454845f18e2e29921f1c2bb0eda1dbc43c887d11fa0bc41f1906b1406215a2afc0ed0f7505260a4971282a3180c63185f081cf2c5c5c7803317c600645f480e72b5218345ea871702a2340c5a6812f15f2299434790c716f6484c5e586b302f60bfc268951d0f9505ee2c2817a82a32e3c58b803317c6039cad48bd50e2e00645f48b33196a1ccc5e5821902a22ec426d896915f201a45a6855f14d22dec4d086e11ad125a65f195a917aa2ec426d8cb50e662f2c359821900322fa438b8ad7148e2a4c02385f514ca0e0482a8b7b07c624042549573177e28341908305182226844b44a0d89b624143708c3112d30b249cf49018e2e35447c54151962e2ccc0198be301ce32d43998bcb043200645f495a917aa18343fd836502a25c2c2548f8b133a242450287cb941a0696408891682a3039c0198be32b522f5465a873317961acc58b8219171e1c5c306801917d23a640348b7b169a0f8c7fe94e911b226846aa84f514d1039e0198be301ce318c0d28b3323ea513c0198be317aa039c58b90c7179655a4b1082190d663e2c4c9806902a22d320d2cba100662f8c00c8be923ea2efc31a944f17aa039c5c78b1715ae291c5498d03169a06941a190db218e337457c8b7b179655a402385fb0d66308c695876d1f6906960198be301ce340c5d0801917d247d45df8635289e2e3c58b8bd50e2e2ec49e68a6509b62be448087332ad236f453440e7974200cc5f1801917d22e3c58b85eb0c0e184c5d882a915f2039c5ea91f50e2e29945df8635034a2ccc6e383930e662b145e59569041a1acc66541a597c600645f4863509b61c5c0238ad71526327c8568b7b12c2330cb6b8c55273e1f9416440e7962e2e3c3098af9008e181c1548bb10bd62e840198be300322fa4398812d1666590406a8381034a1b544b584a9121253bc0828b4d08d2039c5bd41a597624c6c59940338f8200cc40187cb0c1a430c4b48bcb0f9618346468bd5034a2ec43e0803310062c5c993855f969a157c5c74a65969a) (ReplayFast.packedGroup 6 0x2fee12b83db0ea628ec543880b17721b8462d83031dc61dc43af89c112a616442cc858b17562e6c30081dd03da2bcc6b58f6916212fb6afc93fc93831b0c3b08cac85ab0b5454548a3812207eca328451048d114e34c919684af202c16083030626270412b87a308a62f4468389c510162eec3d487ab002a4ff43d1858b173a33cc08e87a688a7211412b87a90f5600543d189c10e76202c1818bed08a6228c5fd82471b5b180426748a38f564ff43d480151146300e304918e91471eac9fe87a90f46202c370881706261e9c451838518b60834237891697db095c3d189c10e761b841ed881706060c4c4e294ab24e211bc1068e411bad11be3d593fd0f52391400a4453908a095c3d189c110160b0471584530f521eac00a81e527fa06bc40588230ee21b841ed830317da30cc1b6905d08dd2fb63d593fd0eee202c66e8c0306063b8c2cc859117d9300e6d68ba288df0aa43bb873b06da0c8c059846f0c1e300c2c88dad97022bac389966d1be9300e5398a2705521f8c3078ae916fe1c4c6ad89d718621b9c71e95b72de92fb651387a90f5600543f181af27fa1ddc3b88cdd15d22dfc3898d5b13ae30c437386e909b23b7c583446f8d5e1f3c36b891684af2704405882305821b841ed830304ae11bc5f6883528ca17646018d071c3227141548dad1c5725fc2c88b6a9c33202c1ed881706060c4c938941305ee1a5434c8b0d2a5e4f2c1c183231ef6384a683ce2b1775300e22e88451c5625fa5f6c80b05821dc448c8cc306061054221844f08a220c4a6a8855002a09dc13c82750a92160c4bf816702d22fb4add92610bd618045fd8845151628fc5c58c17173a3b444284bfb96e24e144e24bed902e3b8c530884524e238645b54a61951628fc601497f977621145b6446f84ae270423787d70df635cc2c192de88df1cec76542d5908a299a12bc9c10e76095c2378ecb0d06176440582c10dc2205c1818313075a1f5c3ec898322d60b5400a81fb03a22fb467985e32632182436a897f14c111be4e0891904ae176420a94d504ea09e442a868310160b043b8830317f6211423782470fae548c22385832bd92fee5458a3f17763b8c3af8e9a88df095c2ec868305821b841898845048e548c22395ed1a46160c23c86af0e6e39ec356860108de2fea12bc9c10e76202c160877112321b841ed830304ae27144a986c10d863b34a558bd11a0e2e9a766c9c10e763b34765c72d122d095e40582571d963b363eb87d90df61be42c182d509da007c1294ecb85821b843968e9d0b222eb4583950f17493a7616086e117762c24a878bb284af208c154880b0dc20f6c18182571b5a114e5d385911769095e41182a913821cec40582c112321b841ed881706060c4c1d6840d17da316c191820d018e3b2c41a841529aa2154138816304ae3a742dc4257a3f2114c9a5891703a21b6c261825704160312765c8230552202c9fe8e9d0b721a548e691f89d3b1f8c30796571b2621145d64dad9d264ff4a0986950d321a742dc8dad2bf13a4e41a803f1a46160c17c847923f21ab2683cb43146629fc1b68c5b0646083436b870327962e143f989d110ba341c3328835082a21545da866b0cce529a683c5cf1f02341c2e849c1858227044048e81ad922f624e0c9c10769392e0fd8fe293830b0437083db138208346eb880906262f64720c383080527064e08447088a00549fe8d230b061ea417c84790d5a1abc8fc86db08df11bc9ee84a10ae9270640b8e412a46514c41a87a91382391636d86d703ca56d440587d10f9e3eac35686af0b5e5ada720cf110d064ff43d5941305ee1a5434c869d09161f641b287030db6202c16084a910122f645db8ba9179a2e1c2c885f32255305e1608a3f15161dc448c94d510aa09dc0b28c169c572eb45e88e198b22271266ec3950886548c41a87a927f532b648c8ee30e863a6c1e24a55ac72485a160c2c10b4301240734587985208f4ad542c18b42161c82a860d19ba323437083db0606295419180c72026316c65682c110461dc448c88171d321fdc3818e191072503c8418215041e302c5438b4717123b848358e2f084e08f40238e9b10ae535461488e7122234543af826d057240c266eca5505821b8441c9311178929562d0860d19b9161e3d882c18b4220ec16085871d5e2dba2c3c5a110760b0430686e1160228141c083691d4e2cda160c5a12b5218343b889190dc20f6c181831320aa3a646fc8c5b0646083406390131c3228147578bb30b0e29ec52a8e2f084e0b04a6a45879dc23aec5e042c18dc2415474c8df9064602bc0c3820f018e08346568f6910ae14ac473875f20620b0416283490aae27a44158ebb0c1a404c82a8e99145a161c17f4e198dc20f6c1818df90646316c656877112322bf456d8a57161a2c24717842701923b84a6a829903ea3a6c42788c90eda087a6fcc31319b22bf41b58ada9a4f2db47be8b3e8b43349c2d091f51bf238645ca8e1d8e5e11a464786e29c3337e469385a123ea1b843b18b9b0e623ad4703cae71c560e045824df99a4e16848fa8e070ec61b846fc830307b61fe43988c0b1f7a2c42703cd270b4247d43708df91402381c39895de9c0f28041ed83031d6a578c5764df987b60c0c1b283a118b60c8c715820d01aa20cc5764d278b4220ec5b491f50dc20f6c1818d2716ea)) (q (ReplayFast.packedGroup 6 0x57c41178231040a01c468c8acb0f364a0437f453d8a7a1b52702c9df1c0a158436a4e0590062b4c2b0853d1596210c5258ace8a7b1e6c407874f0a7a47a4786467d959e202441b8ad68ac3158456787311596014c02a807500ee01e4028867d2be234663b18d0790062b4a60bcaab1827012442080e693f72adc4e0c5f3155d239e54b88e58bfe2aba462c5f70bde1b2a458c83d15951b2e55980ed152d19f63978acf0ac320244018ad709c320dc56942c3977a39545d7427197d24e8cb3d41f59f9608dc696855b09c105b60f286a329a1056e1cd91ea806b0f6c18186e112321dc41608cad1c32056c1068029006a2f9c5498be3162e35e4a87820f06462f2c063816d03ea35ac78e8187019a2be45d083c1286a36440f6860f0586404c5c7804f1e222efc0ac904317aa03e45a68ee12dfe08f4212885712225bd44738c311eea1baa0fac16d0dc20f6c1818cad006a0b045f38b172a1e2f2c0ad820f1e0e38645f18a93005208343b88cc303ea09c443c8ef312a6270470742718c2e35e419180c70a7218e429a875f17ba09c45d0944f0b4a0a1e2fc8b8e84e335e458b8d91171e013c36d8f110986085457c81ed0c1e056482180f92dfe24544ed87f30be62ec4a7c811d24ae0a1c3d082f90cfa1f742b089fa842b17fca358db883eb32b401a86e105822f9c58b950f179638645f18bbf1a323afc0ad416d858232b47234035995a0b0472382c1106e00d4589407f8c1e1824a5f40358582386441b8a8b03ea056c014877112321b8466183db06060854107803506ca0e541918b49018e38bc2138187015e53545c582710bd6183c3048b9d175a1624428886110fa21d47b488b111d6304c24b903111ca01fc31a816c84e30f6c49b8771058238640ad820d005207d441b8219042a1b84181803506ca0c8c0638919072a2d247178187084e53540278b8b04e202bc5ef8bc7041e07b40988cc302b223145ec86cb0b36203c5dd90931c1e14bc295858b10a2187c2f68665175a04743d092810bc11b2e54580db236a22445dd86cb109d23160638bdf15161d7c3a188c51e02254a472c20f042a2f7c5458029198623142f685ac806b0b040ad81f5106e07b43b889190dc2330c1ed8303006a2d2471783690646031c0c380af1d9a03e4759891311e63b3407c8a8b00522e2c02781610bd6183c3048b9d175a162483688511ed100d6160815b03ea386441b8bdf102e08645e3820f042a2a2c0148771126e24641ed830306260eb415c8bad1c0a38ac3968bbb009e2f4468385910cd200d477088e50a923e5460b88550c3e14bc74d4e0587b607d41608e19106e2f7c40b815b03da0ae4014877106060c4c1d6804f006a160c69d8f2b05f2183c885403583da4bfc9f780352a5e121c08d82f920c6055a15cc04f1fdd07d665682c1102e4dfc0ad82c103ea20dc15c820d04321b5c5e349b38e2e1aec4d948c5973a08645e38215151600a41068f690d962eec79c8bad1e1e383a365cee11f590ae61608837162507d641b81f505822bd458982c102b638ac5dd87030ee21b841ed830304320e045e38e5b20d61cb43658b8b17a214e402385350a5e0ae426c866d0f22231449f84fe85730b040ad8e2b0dc20c0c1ed8219178e2eec3b883811cb641ac365820d0ebe2f6436d89fb042a00a4545820f0e5a2f44770885711ce2464a2b8167109e25644298b8b008e14e43818e191f2a3b7c53094d5056e0ae43c98271002a09b43a781e511ae237c3e78cbb077620ac70286650bd61aba715cd19295a2f1a60bc2c11516056c014877112320f6c181863b0c72305c1e0943505323aa260bc6390c760b040ad8771060605a458986cb951600a410c8f69178e1cb47708bd083eb160c365883705822bd454587030a92024c0ad80290ee21b841ed8303103238ac5dd81f502ce05a40b28c170ebe1db45ec8bc70f421cb43ee903b16262e2c5e882e507023ef40238ee106462e7476f80c723f209b485088d7175a028c42e806483eb056c0148771126e24641ed8303078250d4414842b085207d4b768620982f056c15282c1151600a470c87711d52305ca568e0e9c57346440789168d9720dc16086e107b60c0c57a86cb2b8a2e72365c2c102b6160c1068b1304322f1c77b85831a761b7417c84c523f253ec039415b85821b841ed8dd71c82056ca238af482b71b2c65682c106060f6c3708dd7064e031c7158e4117ce2a2c723802706ca1dc449b8cc303da2c4c76683691692056c97f811b175a00d42a48ecb173a16244a98f2b1a321cb45dd909317162f4468386690c3e17b435e86bf0a5e3a0c2884f2b975a2e742c489530b062a2c6618d3b05f22e2c2f688511e4e326ca028bbb13821f5c3cf8bd89e4f160c77bc5730fad3b2e307804f20851b2e16083db0dc2375c72086cb16920da458946cb86060b0465683db0dc2375c19380c71c5639045e38be71516391c013836519862c4c1c08af503da056c97f8ecd023600d42c18ecb0eb22f643d0903b0d953b3602781568d9750148fc8bbb173a38dc3654ecb83da1ac435685eb0c1e19ec5ce96d11c6e424c2d24e4186263902722c9a30ddd38ae65682c12551386665682c1102e1f049bf4cad8582205c12b88490582095c5fd8bdf0ea60b045fd880917b12fee12b8bfb102e2024aa24bfb84ae1d4c5fd83831621) (ReplayFast.packedGroup 6 0x1d403b805300f2014402a81191dde1c542bf83951546158446c825784ae2034553457f8bd6051c5678845155607b40cc8acb15ae57e49fe91d7155e013c2c185f302be530c08e8ab6813f051c5678845155606645658ad700ea01dc029807900a2015408c8eef0e2a027c04d826915460ddc11e826d1a2a275c3f9867d152e0e6c2bf467d91ca2b3a2bfc147159e2b5c0cc8acb108a2aac1348aa306ee01d403b805300f2014402a81191dde1c5404f823d013609b468a89d70fe617ac0f68aaf009e1b2c0b04269871e1fbc66e93f327f90666419814783322b4c00c8acb182e012456b819915a62abc03a807700a601e4028805502323bbc04d80a1028e17ac40186072be626cc55b414799562a8c0a38d53153d051e08c814723ea2aec03a807700a601e402880551dde2acc2c5819915a6006456583011fbe200c563414780ea01dc029807900a2015408c8eef03322b4c00c8acb0e2201243068ad70f02051c6558803246e2a8caf98a9f047a158461f935c828f06645698019028d06660cc8c14845f03542fd8c98833326d4555807500ee014c03c805100aa0464777809d03322a7c1178aaf0e2e09a4825950b09523c940a88a97156647d406a8abb193245e4769426980ea01dc029807900a2015408c8eef136a2aac0cc8a9f155e1c5c4a08949006a2384553856115460e5c7be843706b657c411982688ac301d403b805300f2014402a81191dde027c04d83692d5908be03a807700a601e4028805502323bbc2f58cab154608f454f830106d2027c04d8aaf0e2e09b446b8c55180e0d3407c822f156e17943fb84d10e6634b4af8422f954601d403b805300f2014402a81191dde4d442f68a971d322aca0ccc9b5155606642f58d52833326d45558ac100ea01dc029807900a2015408c8eef2be21acc3858199154608f44da8aab155e436c1174199936a2aac40b807500ee014c03c805100aa046477784691efa32ac38195f10bd62abc3598561086e110c56b90db156e4bdc11784db127e08cc42e8c691caa03e455d85d50cca06622b0c07500ee014c03c805100aa04647778f7d2be21acc2348aaf195617ac381839d20ee346c119822f125e1a3c3e5422f956e4bdc26d857f127d051e55589ff15950466029807900aa01dc0288075045e57cc08c95f10ac21dc4569805300aa01d403b807900a20464af8867d159e1c840a3820d045e2afc54f838311ce3fea55fc77115a6014c02a807500ee01e402881192be219f45678721028e083468c8aab08022afc79b8d1513ae383c41095d30cae462255fcd1915560e34ae98a968ee3014c02a807500ee01e402881192be208bcafa467d845e014c02a807500ee01e402881192be2014c03c805500ee014403a95f30eb22b4c00c85618ea22b2a08cc147041a2abc08c8acf0ac22b2c394867d1e6e0d94500467d8e5e237c1dd8c8d0daa17ac33e456182322b3c00c804315a62a7c3b88cfc823315845658abf0ac22b2c557872b028e083479b8d1513ae36cc559904d1c56046456b4e2b907e20dc5558ad31a17195c95541198e5a1fcc2f585ff0be62a5c55b868302312afe396814707060ddc1c4838d153e2a8c5558a97045239cc92390511a161f5a525cd35118b554c1154833959e1586421883d04631584569414780a601e402a807700a201d411795f3028e2b4c3ac8abf00a601e402a807700a201d411795f3028e23145694147828e2b3c1188a9f10662b2c1c1805300f2015403b805100ea08bc78895f104321c8479b88e791b234544eb8e0f0bd6201c029807900aa01dc02880752be61ad44ca86d109521b8455383031e0a0c947748ab2906720f42b0414780a601e402a807700a201d411795f3028e2b4c00c88e6828f014c03c805500ee014403a822f028e57ca3b8ca4b15965c1c5258acb0e62026c04e8eb52b522a5c5578ab301aa17ec0a288a119861dc47698aa710262aea0a3c07900ee01d402a80511066051a118c231159e04b45658a4b15a659ac60b49ff908227fa473cacb0ea220cc55f4231845e08c4569891704622b4c029807900aa01dc0288075045e57cc462c6d70e5a239a118c8c5018e08c404d809d1c0a3464555840106660e6c54b81451142351466189d91c1e2afc4028abb1c322acc3f9858b0e063d1a70cc6611041383e39087f29c0b0d941c4833308022aaa462cd191556231487b8ad2918b346455588c5152e0e34118805300f2015403b805100ea08bcaf9883710862b5c8978acb03f641444068aa7066e443c7a0838f0bb21f645518ab70e5a0c242c88fdb2be123164628aab1a33211468c8ad2918b0e6c19b4231918a08c2473c75315951b2e2fc85ff0d9523164628ab70bd6239c56988371086211456b8acb155607ec341952325261782473cd1915561004199839b11cd08c61188ad3067210045558d19907e15864008ad6846317ac3f58843108a2b2c555833706724f4c1cd83fd08fa41148fc9188845f15844018231045d19f6254904a84632b4c1188aab131621140968ace8463327433e422f90062b4c03c807700ea0154028805304622b2c11787632be108be11785610dad08c611782311e222afa118ca9f10062b4c118823304d223643b88811154d09a610c809f013609a43918aae8463158482f422f8ac201e403b807500aa014402989df1c0a))) (q (q (ReplayFast.packedGroup 6 0x10ce0198a7300f60d0c529891511c200ec01b803906ea0d341a7826b06120834419407d93522454470803314e601ec36f803b006e00e403e8a5b14ae10cc135820d09fe297c1a6834f061220ce02b8e2114ce10844068a9289ff0d0c1c98d05158910ce0198a7300f60d0c5298a57070e436c533407d935224544d38d4500fa29bc2198a5f183a0da452b443380f600cc5398a6b006e00e479d8a5314ae03542fd93bc80fb2454470807b006629cc01d803718ce34143998365150e295c60e8dbb072e299a03dca8b006629cc27f8a9310661f044568a5311be11744048a830d76239c4da8a5f14ae01f401d803700f600e438a8aa51352238448a826d04d60a7417888f512520d3c1a68309086526d61ca84431dad239e0198a7314ae0ddc1c18a5f1542296a46fca8b09fe0b5454948ad951613fc54988ad05ab0b543f748ad89fe2a4c41988ad101629dc0198a73007600e44048a830d761a0c4068a6311be1054221803f14be20042c1834f1cde2a3c486858b006a29bca938a5a91bf00cc539880d14c6202454186bb007600e401e85d910021ddc54786ef134226a401a891514b609a47358a5e8d1b1a349c448ad871a295a419c4ff15262a1c42187ef90022a3a3efc60903da077227fc771115a297c27f8a5306f2295c41987ee89ff22b452f84ff0fbe239c46f49b186ee295a473c03b006e00f468a8c310dda1ddc3ee82e514ae0ddc13644ff806629cc4568a5f007600dc01e857714d61c4c4738d15128a30c428184ff1a5a17e42548a7b14de4bac36d8a5b041a0db41358a5691cf297c46fc03b007224448de8a63106e201c54748ad806629cc45688df14ae013c3f783891fde299a472c68125b1237e45685eb006629cc36f8a6b0bf229bc7738de50d0233ec2db86570f9522b64568a569163195c6a747ef8e2a00ec01b803d0fdd22b6529838d0e2a00ec01b803d115a1fbe3f989d71a2a2514618826d0fde1bb41728a870eee1f7453585770a0522b652988338bfe29aa347c38d06ee1a3a3f7c03b007a1c3466f468f94a624bc52f40338d1e00cc0248a928d1f2a2c3ef868e80671a3c0198a8b0fbf1c4c535457f83123e42019c03d007615fc53b8591007219a42eb8973186234f454180330dde1f7c3f74033807a00ec2bf8a770b2200e433485d712e630c469e8a830d1e00cc3bb8781150e0b3c53d870b14ad0b3e6b78ebb10220b3a3efc03d007615fc53b8591007219a42eb8977122a00cc3f286b314f620e441d8a8714ce3df452f88ad06991a3e2bf8a770b2200cc01d8037007200f43ef8a8b0d1e175c4b98945186234b43768a7b0eee1b54254804915261e0454387d70aee13fc53547ef90062a3a3efca6b0afe29dc2c88033006e00e401e85f31b8a1f7c4b986b3128a29ec76c85008f9720dc547457f8afe20145474771907a2a1a2bfc57f1516202c388c837152515fe01986df0afd1b2e4208a668aff32d48fa40338dbe00ec01e87030afe2a2c0198a7b1a5a269c4798a6b0cfa29bc365957714ed1b2e2bf8a8b007a00ec381803314f634b44d388f3007216442eb868f8cd21682019c57f151629ac3998a870e0600ec01c803d009200cc3c086ed134e23cc33e8a6f08ce29dc2c886690bad19f62e085ed2289198653d86b30e0600ec01b8a6b14ae4c247ff83810432314c7b8457f8cc215fc52d86df0fd602a453b85910e0615841c18a568aff15fc330c5f314d515fe36f87eb015229dc2c88703007600e401e909b0ac21aec5418803151e210c41b82d5150e2a4c1348a5706ee297a2b0c7f31b6a3fa2270c30b2765095e59690a9165106669ef8b7f0bf22e420a3cbb900322eea09ecf79175d046624d92f08143160c00a409f8caa411204ec60f2911026e33085bd098a303c19c407981f253c203bc6351b4d01d62b793ee80ab1c7c3f9405180a22a6a029d37908b501460a38acf013a2adc4e0809d156e027c03a807700a601e4028805502323bbc04d80a1027a57cc4d98aae827b051c567809f106e341a04ec147159e02741c68a9706ee2a8c1c18a9f06ca027c08c8ca31be2081470284e0813b027c0a38acf027a0274270413d813e051c4588ace813b027c0a38acf013a20fc555409d813e014c03c805500ee014403a8199153e200caf98147159e04647778807154e004c5518787100a2aec38a809b013a56e41c78231018e083479b88d711be32ec62a8d4514ea08cc1ad835f082a03e4415813d0cca19a454b92d9156d08c62009354833301d403b805300f2014402a81191dde051c5678715062606644eb8d15128a3cdcb418561041a2a8c118807500ee014c03c805100aa04647778147159e1c54797904a8463051c56789fb028e2b3c4728a970bd6046462886da8333051c5678313013e01d403b805300f2014402a81191dde1c5405087f3107e17ac55588051006201c55d95f3154e0c0c0098aa303323cdcb41820d0db612a4557804f136208547f78a968333027c03a807700a601e4028805502323bbc0a38acf0e2a026c04e88d911ae237c4e28c551a8a16442c58d9b156e2acc26891851b1a17940638a9701f204f204fc23100ea01dc029807900a2015408c8eef028e2b3c38a809f153e0e0c0cc87f30cfa15fc54b4199813e2a7c0cc8acb15ae095c4e9457f828e2b3c04f8a9f108a2aac0cc8acb15ae) (ReplayFast.packedGroup 6 0x146c024822308664c9c3b880e7041a1c441a186070ff6340c1b2832f2c161f2c3f78ddd1e8620ec58a8bc9171a2bdc5cf823d008e5cb409c47ef9b9255b448b8bbd17922e3457b8b9f0b165cb42fd8cca8f9747e48504711803e089c28d8049044610cc993877101ce081434787108ee347d46a495730c1a1c7674f84c88e23576c6e4956d0e2204bc38d883b17a62ef45c693a315aa2e7a38dcb7116de2de4b078b668e23576c6e4956d1b264c4c41d95d516da2dc45b9921b15c51a3e634907700d24b6a219ca290032265c219451b8092039c111812d08d64c9cb0188071452015c402851b0c0e265c3fd451bac0a50a428d86cb10822db4580868f15c51b2e6058b1117721a3e2fa867d8b22175633495348ac32a045b044338e6a1fe2210d0c9287d0d36aa88baa85ab1fac3f9871d1622383c5e2407d977218d45cd4043975e30e45cf403d973e20dc5d0403b8d021a1400a40398612407a01bc6311a9d00ce0218a8b006e2a3c4218a87007629ec5358043151600dc54782d514ce00e401e88371526202c40688090066295c53b8a63150629cc2c886b50be64d4c9a68a5f060609a452d403380fa0b54533803314fe07ec13dc683216e548c00a403b806629fc3968037151e0b54533804315163f8c0fd8710806f01f432b8821006e01f40198a7f05aa299c4008a9300862a2c510904d0ee100de52b82d514ce01f432b880714c629ec4018a830d6a108452980371a9e296a01bc04315160e3453d872100fa00ec01b830304320d3413d88d90bd63782210ca7b00862a2c390807d100e298c4018a830d6a183c2108a5b07060c0c10c834d1bc22362210c07d0cae0b546a78a66869b29ec0218a8b0e423ffa16ac4211526117402182d480fb295c03e804315161cac535407d80fa2a4c537804315160d3453985ef0b12158441e8837107e0e341c18a87151e299c52995d314b50d360218a8b006629fc1a68377071a0e0c1c48a5f14a6296c533811f252a328c04a84eb049e29e21a6ca6f00862a2c219803b006e275c68a826b041a0d3452d8fff006629fc03e8a9300862a2c41e8f11150d0d361a68a5f006e00ec4eb8d1504d6083403e8a9300862a2c2ea8a6704621f2a2eac07d15261086021883f15150d3601b803b13ae3454135826d05ca27646a289d1180e01f45498043007246f4504834f14c6296c20a842114ce0fac1a69189073644d21a6c20d14c6299c1f5803700720ce483980c70282294a03eca6f00862a2c01d8037101629dc2c58a57069a01f452f83770cfa29aa03eca6b00fa29cc52b85d514b61b2c0218a8b0d1e0e242218a668d9729bc1a68a57101629dc2c58043151600ec01b867d9b6617e439589d304f6330c10685a5095212dc36d8a7a8bab295c537804315160e0c400880d151e298c65689d3086736cc535434d901629dc31a87ee80fb29bc0218a8b069a297c4d8807c869b29bc0218a8b0bde202c53b858b069a158438182d5006629fc0218a8b088620046b98a8f0f46210c543434d94de0d942e08043151617bc8a2896f006629fc1a68a6708862004406925106ba2a3c53193fd157a2fec93c82fd14b50d360218a8b0712295a03ec5c100862a2c2f7914512ee245401d8039069a0c244068a6280f709a450c404394d601f40248a9300f629cc21985f5008510ce03e8049152610cc021ca5300863a64365443380922a4c021807b14e600dc01c803d086619a453b95731f8e12a406385d50a022524454814106ca1ff22eac07d0e52295a219c07b14e600e401e85d512e6345433e8a5b00fa010c01d8037246e299c52b8387086519f601e807b14e600e42ea89731a2a01f4021803b006e394452f905514ce0df452b84338e5236ea03ec043006629fcad48a86808701ec5398037007a29bc2f6804314f612dc33e8973128a14043918a568087010c529807b00664a2c53f4043806629fc0218365140229ec53784b700860d9403d8a730bda16240198a7f006e00f4219404380f629cc53785ed0b1200cc53f8037007200f40218a6700fa29ec25b94ef01aa296c1ce84339afa2a1c38d8501086624fa03eca6f00f629cc0198a7f0e5e20cc64e8a5a808701ec5398a6f0bda16240198a7f00fa29ec397883314b6010c5438a57139e25cc7f448338b1200dc01c80d50282227c219c85d1fd101f603d8a7314de17b42c48037007212dca7780d514b6295c53784b700f629cc2f6803314fe00ec01b803d0e4614044a488e11b7604b4543407b806629fc01d8037007a01ec53d8a6b00fa294c2198a6714ae1c8c1c3883314de17ec25b8501129223846dd8c65150d20ce0198a7f00f619863018c63027510ce52b860714d601ec53d872300fa294c6a98a5b07023ffc46c89950866297c1cb8d0514de13fe2fd80d5219d10ce03d8a6b14f61c8c03e8a5307023ffc46b8c07007600e4504407d806629fc535807b14f600ec01b803924320d0c52f8a5b0602295c1b487230432242a03dc0331f2e29fa019c03314d61c5c52b4033806629cc03d803b007a10cc35d86b3150629ec03e86ed10122a4c3c08e11150d10ce03d803314e600ec01b8aa5134226a44ca88e100fa29ec2198a570cc23ffc984838114ce3ecc529443380f6296c552807d14f626844ca89a9006629cc36f8a570866297c1c984ff1a0a08345378c5314d5)) (q (ReplayFast.packedGroup 6 0x1bd4378943b25022054964883107521814a7c85e2833b03140ce816f06721b4cb124c17844e41ca60ac9d110ba275c61895050ba5301642b888098032c8c2c88b2497f739345cb4be7882a2982559cb23163e2a9c56e48279566568c413413398aa301c0994ad784d609b414e8a6e95a721040a34abd957a2db2567c83b01cd2b2e4278832958f1db44194abf960a2b9c5c88b7d154f1c5c5534abd90762ef255dcbc500322f2255bcc53054a2a023bec87d106507de5838ce715f62b6c58181f71b961df2559caa51629211e5918b2515ba211c58f4aaf8fca1f9c1808b23164a2b7458f8afb297a19a4555c71721492a9e26d823d020a17d41ba8e2d213625dc3f2910c954b2ebc5c68af726a22cc2551c0c910ad209e073940f2106138411e80e72a9a20e4334859118162e2499485f52802209c4bd4a619bb60262270cb1110722c52019c03309c101460288a60892700cc02884928f0700cc0288782941b01440198a0c808b00cc0288044938700cc02889c2954300cc6954a9f806601447db40a580a200cc05240b78066014405b40598066014402c441f8066014420f4a9b8066014460f4a97806632ca1e8c05107a12a4e0288c26800f01440034a8f80a200cc78c4a8b80a200cc7b44a8780660144b7a449d8066014424e406b806601440354347806601441a3478580a200cc3c24a8380660144855492780a2249a4bcc03300a225e2540c05124fd29fe01980512d4d29ee02896c294ef0144b4b477380a21dca539c03325e91906028864094df00cc9f0467580a200cc33a4a6b80a200cca6745ad80a200cc2d64a6780a200cc9824a638066014474d4a5f8066434a52dc03300a243a214fc05100660a7a52bc0331de5294e0288033215d00c60198051006127fe01980511d0927f6028909093f7014483749cf80663d224e0c0331df926d60288fae936300cc7a5499780a200cc7b54929806601447ca48e780a200cc754489b8066014444d485f8066217a006c0330019216e019885a90a700cc42948df80a200cc69248ad8066014476848578066215a427c033109d22160198051180122060198051110921f602880331101218e019805110c521ee019805110f5020e019805101052186028886090f3014443e405f80a2017a43bc05110f121d602888769067014443a47fd80a23b7a3f7c05118091dc61d0815c87c70144019866909b61acc57e8219142637e456f80470bea283448092c3215e455c25688d707c609ba388c83901cd15a626d85ed11b90d9e38b84fc865f598c7758b0a83471d645e48b9f2cea5cb436840f18e9e14fc94040978446089c00f832f012e0d9c8f98849101203c43d681a30f4615a439b95e08ad31a0c34f851b89de17820d1c205012e0cbc1b391f31092088c00f8809044e03c43d68711101a48048fc86830bb2146c26585770d3e16142f185e100e6074426884ef0352589419a870306ca4cdc4228771173e17e45c640f1812e0cbc1b391f30d0621241118205044e08342b485770b0a160c039871101e21aac0f481a303420ea419a40f1a3e620342f5860901e255b499b927114ba1fcc4e88c07266a5692388d2bb26de00542e3c7ab0bb103c630486010bd647cc40588490f461bec38085d90e0613442e3851b14ba1c443b88bbb178e2f945ce90932da203c23b8c7f3108a275c5e48b9f171a25148ee4711acea21147d44569abc21cdc3d185d909971f749bc82fa86cf0cbc38882231452200c04b8205044e007c40283670ad2201c4108c0f21f616142a39185099515a629485690f4a1c021b3c32f04460d9a2a7c95914210d0ea4d86a6812f1dc4197809723e6088c1a18367844e1cdc94343438ee2088c1a180950b061e9499843438ee2025c19791f3100a088c51488030686007c2948205044e007c265932109da1c043e788210a8e303a04bc7710446081400f83671002202c406834310460aa41978227041a07c440493371b924844938854f00a200cc5bc8bbd162a290c5e48b9f175e54345b18bdb07123f6c707831113a6275c4ca89371a2a30c43ae967d0eb6025c25890ab10ae3a6c31b87830c411eb604a87a90b064cc23b8c32f10921c46400940886870d0c4018805044647e41978205044e20044038f6f0146208419587110e3b0d7c96d835a8e23146c3888bbb175a2d245b08af517ce1c6e2c8926a8e2320fc5a68d4d16ca2f2c5ee862da6a62c5a28dc24716ed10ce38e85b686870cbc42491f30446081400f834306cf1e8c38084ed24b24d1a1a1c32f044e47cc4049337065e47cc1138343086649c44228b8d175e17cc1b344339626211458a436780a200cc4058809044e3724406956d044647e410681f106ce4cdc65e88450fe62ef45e48b6313a6275c4e8859117fe265468a8c3110ba0c448a880970f5a50c21b3c387071251dc57a434396f22024a41432f84460814113801f0092039c28d8433264e55b402787710e220cbcaed868f2c160d0c4fe8d93262620ec5b68b7116de2b8c85e8b670cd21acc41390a48687576cab68e370e3620ec5e98b1517922e3409e8b9f047a1acc2f6862c865f0124219956d01ce08341a186070ff6340c1b2832f2c161f2c408805706ce2dc45b78ae316ce4e145b48f430d6617ec705436790762f4c5de8b1517922e7c11e86b30b160d9a388c01f044e) (q (ReplayFast.packedGroup 6 0x65c5d78b8d173e47d440985ed0e5e327475a8b150ff211a459892fd15ee0d945a5919f105b08cc0829596832f38443038c8d0c0e065c6a9814c832f065c57b8b8d162a011c0248bd3105a2e7c2fd860716620e0406a890b01f2050444f8c07264e32acb7e8b4a921720b45cf8607032e2bdc5c685fb009247d40a3858b162a011c598838101aa242c61e8bd317d2178c2f2866509a23bcc4f5882b264e32ac501881128393bce58a8b8d17c22f4c3878049187a065c68a8c310dda08f45a586db2cbe08342184cc58bf633142d4490b895253bc07c905b0bc520b65f08b8d00922fa45218603029a2c5439490db196a41540cb8b31105a1cbc2338b4b19b22bdc76e84c32e262f4c61e8147047a0c0402380f90252242c50480ab041e24442ab8d15186227a413693e90dda0bac4088a87283a3bbe337882a9db3431c0a642d785ae5aba768c20504a93b2e27390d69d77409c24344a389461b5274ec0cf01ae2b2a74dc2e51db13a1617287d8868f1c541a387f29c73139471c4db18c0a437c3a88ba90bee2bc2693cb67107e2e3a25dc7e5060a0c1c368800d09752db65dd8b6d12fe20fc5de8ad390022efa55ec049028f3aec07387eb15a6051c5de8d2715a62ee455e8781176636c45c98e85164a436c6a9839d025a38dc2f58bb517021acc1d94e8595a636c45c98bb916121e045d98e85176a1cc47658eb5120a2e045758c2d09ff0e0427f4e859da2015c3f58ad3028e2ef41ed830316121e045d98db11726039c76f8b3f17023d641c08aeb0c2632aa6d8c7eb028e2ef45dc8ed100ae039c5848781176656a491b9055176a2c9459f83db1dbd2b4e3c08bb30ec61d446d88bbc957b1e045d98ad3177a5b943c08bb3157a3a1491b8b93170212dc6a985eb21b638dc5d18c9d0e0611ac575839d161204b45da86b322be34a44a04e8595a62ef455e8ed100ae2c243c08bb3164a086474e8303121a3a6c5dc8e85120a30b47778aeb07023bcc5c984ff17013bce768805701ce2c2482a95a91f353bbe75d878117663a6475a8b930e622e047a68bb49d0b2b4c5de8ed100ae0c0c58487811766086455e83cd18b60c9c1b28381018e483c5754ad38f022ecc3f58e85028d2af607387eb16da2b4c55e4eeb872604b447d94069dbf1acc604c369181109263ee85830b0a092400a4ed98e624382768c811100e1e04b994ecb96121e045d982192b521cc45c08b931d6a2bac1c095dd133d3aee584878117661c8c5c04ea98eb22eca74dc78125612af655e80e68b4320ec2d04e858ea236c64018bb68f030124073878116da1fac6d88ad3177936c602480e70f02349e41d8b6c98c321f416c48d3909e0b623c0c04918c22ee439987f907422bac64e8b2508ba349c4698bb516121fac5c0878126a2319c5d14c618fd61e0491b8b250fd61f043c08e9911a62ed40738b0918c22cfc18083691b62015c2138e9a9b632c945848aeb0702234c5da8c61167e08f43f58b810f024d443068ba32e165c4c07c881114125a745db4c618fd641543c0cbbb0f022ed4469c72f1402323464e846906ca0e842f588d28f032e045dd91030f02436c560839d1b862bac36f8b091c6e2e8c5538b3f251243e48f1943f18c2503a3c0cb2517022eec58487170dbe2e4c073845d15d641d41c080470bf63a1471b8ba309b64d4459f8d27072e2ee43c08db1243e344411980f91e061bb26d8cbb900ae36c4401940e9d0b2c945dd8b0915d60e047428b2500ae0c0c0738b092cbe323c59f8733084e2ee474dcdb51fee503a742cbbb100e323c399940e91a72c9459f830115d61cbc5848cb5191e2e0483a97312181091644088d304893a0e9ae932e822b078c08a81589cf702543da922a8a7b1cb429e4e5186ea30a2726cf450e9e1bcc89c4e4791ce20aa715c06f098a57fc56885bc811f05040a1887d031a023a710d375276138168268d0a9be3136c4ea4dafa3c6022a0e2d1e1038e07141ae4ce78bea041441187fb06ca4e1c4898d4511e605046d7804719cd37862138db499a3334488c443188622bda030c3930452018249cc05f1271377607b90f89bb75c3cb894dbb8a8a405417f46118c220e7c2af494d929a14426dad46f17e9364e04585b89a9b0254048964e9a930cc42de4d3d898a2882696c27914c534966928b00929b25344424d2b96fe1c5c5d34d2596ce1ca45ba4553a0a61f6a2a5c5530a96140a68cc89310ed2726b7c9356889f113c4e448d18c022342683ca63078d33f642b878299c717cc2ff8baf25d62bda66fc2331cd132ce077924b00e532b62f28c6981f23aca632d0fb0db5318e4c1905123620052628c4c50a8d30fe07581ac984f017ca5a4c1f84ee09e40224c1d8c022eba5f3c5e109d6150a046c11301191eee5238a330f0e28da378d4cb04e118ae57785f7174d181657685f7174902360468bd887930d7c1ae823317cd0ea62b088ec85b31d843af8832833b39ec589953f1691026e27584e90136022c3029232813713ac27482d90de25894397809b01ee53e42ee87bb0b760ea426286d327a5026e27482d90de203141e4809b0b7a067c315818081370b6427584e9098a067404d46f1a37e4e9216cc4eb05b207440ea8ce28c0b022c2d982d903a207542f142d9802a216416c9224813701cc11484e9066e0ce47e8809b27a60ab491a91b50e5e) (ReplayFast.packedGroup 6 0x16a466283b32192258426986b9015624cc42b89ff129e12620e5c13903422c540cb8ca5190201241618b8d053e051c5f08393173e2bdc2fd858b2e5a2fa46ca83371ee645c406381a72656094468d85a9198a10544b0896709a232ec4a28a791e2604f43e3882a8343012414f814717d22e341618b9f15ee17ec5e98139032e2f2438483932e5a162c3598d2912de01941a08bae82bb0b0c5cf8049053e051c2c58139032e2e345e4834f16c60da45e9815d15ee3d8c2fd83930396506456283f3012e08b20aec2c3173e065cb3a8049053e051c5e48b8d162a1c8c1b48bd317d24e8c56a8baf009e04e41a78b630732182c08f8ed71bf643e41af815d089206847688e891dd62a721b4c2c3173e012414f81470b1604e40cb83691ec60f7c90c8bae87bf2e341618b9f0bda04e41cc819717922c54391804f17b6012414f81470b165cb45f494150346264c4cd861306e32174669914f268616a21b4c1970272329498e434f80920a7c1d68814853f04e45c682c3173e065c5e491f51026015c14f8b3106062c54a0a8723101e2f6c0d1899d12120d3c90c900f15ed0d3e9d38434853f04e416191f5194a065c4078e88827304e4309819717922e3458a81390bd601245f48b4b05862e7c57b90b51662181c5d793a7154e2f4c0968be1053e04f468f875110222f6a14fc2c3173e2bdc5a58b1506ea04e430393a70bd6065cb968b8d008e2ebc08294ef01a601245f48aa717a656745e490b51662290c409889f00ae507468f845d06123acc8908673122626c46a288b903be050a09ccb15053e04e45a5819705862e7cb968b8d17921c8c027834f060208641b883df16f210d40a6873120be08cc1b4443597922f6cb3a900103450da60cb8bc904320da4180804917d24394486891112a63454b3a8e9b04cd0f7e745813886e3065c5e4821906d20c040248be905862e7c3f1858b2a061b445de890d133a204c4848057064a279475980c716f203e43b8434f869e04e214fc1391696065c1618b9f2e5a01245e48be917a647d40a3858b162a0a7c1a7c43516610a7e11e86b306d2421c14f41399696065c1618b9f2e5a2e345e4804915ee17ec1a78b7928060dc42318bd323ea1acc38481470b160f7c1868b15008e08f409c88fb184600c431985a512ce14d4a3348fba296135449f8c5523dd0f7e0cb82c3173e5cb45c685fb11f601248fa81470b162f245e987090d660dc45f48a4307be254cac088ed01a62434319899321ca39441208ab691f70b0c5cf80d506020f7a231cb4b15ee0d3c2318b31113f04b40a6446396962bdc5c682c3173e065c5e490b516290f7e02482c3173e065c5e48bd323ea1acc0a3858b20410d3e5c6819717920b0c5cf8d53162a42d459842c3832e2e3423182c300920f7c44f890b1bfe054432a82ff09a2500c5e98bc90e122d2c3598af717d22c541ba823d11f60c245b1881123de4e8c4d48a61122a199477a834e82a336ec0a848fb87be2d2c4858bd3047a0b0c57b8375171a118c6ff819717921acc0248be916f2439432a891105fe30c426891ee88c70f7c5a581971792242c5e986b305862bdc5d78b15146a2a9a1efc1971792242c5e986b30092227c3e082c315ee2fa452188fb166250545c68c7b162a011c2318baf299617d448084a9095a12d4ab98147027a16445298e01214a24fc18283070f22140c42983de88c7227c58a81971792242c63d8b8d20aa2de447d941516621834161804917d22f4c57b970b09523a7c7c59015132626742f08cbb11c224243328d3f13ca2d8c40893a308c620aa485d5a9113f0b0c57b8197179201245f48a4317c24c9c3069055246e1fec5a58b3106ca0c0458a9415113e2ebc0828b8d008e17d47b680c7019203447e381470b22453c4b7895314be2a4a44fc197027520b60ef887b1179119602f895e85873a8416144558ade0d7c0ea8858859f47e42df42c39d320b0c0978b79162a2d2c5e9823d00922fa40cb8bc916622ad45288b8c85873a6494187310299065e41682cf105a05345c68197175e2e7c2f682c30e5e20b45bc812d214e2cc457b8455162a1b542548d1d12d622a4232822e88ab0b0c5008365214e2bdc0968b31173e1cbc4168b79032e2ebc22a88131921115616190a7025a2e340cb8baf173e17b4024872f105a2fa40a3890f25fa093c36a964d0952128468e8eab12c21ddc65d9734858720b45bc81970586227c8638eaf0c264e9cab742c3905a0b0c167ceaf02990b0e485804917d220b422a9417032e2f4ca658baf171a2e7c8fa85ed028e0b0c492932713d21ccc16787772e69242e0248be917a6065c5d78b8d17b64e8c35d889f0e663abc74393a723ea2bdc58a813d1555227e416814c88ab20b422a85eb1db111560cb804910262fa45e994cb105a0b0c4b79327198601a43998eaf1b8e115468e46d99a9a1b62416c82d17a601240cb889f12161ccc5018b9f20aa3a6491b88271695280e416804912161ccc61e8b8d17a62c5438b81972996227c5f4813d175e52bc4b98925186227a441586ed082a08cc11e8b4b072e01a483b836115ee2cc402380d5070203e4862490b962a20b45e98197193a3ad42348aa5169520b60cb8baf171a1cbc4858b4b162a32d464e8eb5173e2cc497e8cd915ee507c180882c92171cbc234489f913e119e2338cb4913f))))) (q (q (q (ReplayFast.packedGroup 6 0x334c9e183bf0b52059c0b48619040212ac4158853001a0b143a488850f221b1209dc0170092039c4208017004a015c1e783030092039c20e81391006012400c8bc501ce044c4028bd7028e1ad409b813b1756164433491ae826f2e6c3f8858b1a1d00964038138802f04e4403813900d20124073801900ae04dc40188050226051c00b815d004a323c303965f0e061fec8cf8365036e2c9c5768b83145e2d0409d8b0b084e2e546e6958b008e0dc406a837b09a203e407e8cc50bc612ac259813c836f181c3fd836500ae0574b2f919f191e1c0c0348049100a051c40180e700321cbc0e5834f036e085c5a38b4516322b7c59c8afd1686271406a85fb008e46344508dec842f044c02480e7084e095c1b884d1042e2f5c5e78b11257a2e2210bc37109a2181c02480e7042e03541b48a33170a2c342fd8047198a12ac259837b01f203f42f1813d8cca20ac4f4813d12062a2c94f437b869635ec0a043718c0e012407391b30bca199407c88a710550da63038369161e2e1c0238587047a17ec66843698092039c35d918d235e1344439434f8b162e6459d91472abe584c6da8b9a839701a432b8dfe804b04e402b8137002e05740248805028e200c03480e7003200943f385911c6e2e9465a90550e5e072a012c13900ae04dc00b815d009220140a3806901ce00948cf834f164e2bb45c18ba516820dac9c381050bea3f9a1a7c049100a051c00c88030226039c03480a5039619a48838369084e20ac4f489a3069e37e49b14369968a2b7c59c8ac916850d3e02480e7100a051c33480690aae249484085eb19de545c1a0c6570587263469e85b683972c8c5d48bab167a2c1c5d38df91bc1029639786e2804b04e402b8137002e05740248805100601a400c8cab072e11a482a85eb0e06072c397802516fe2c8c5d48bab261a2ba45c88b07174e011c06a83810d7646344e288ed09b222844d088ff045e05049818f1d036220b2012c72f0e06051c08980e70cd2104499680a50606009450f8b871d6e2b9458186bb231a27149d791af09be25bc4d084291e3e3f2c0224025858600945788df115dd029652c8b28804b1fac1818381004a0292161cb0f1be22c32052c669014a20ac4f682c301fe3faa052c0d50cd21054214842b06ba03e48a790c51ae225bc02383d707b20ebc1d88b0f014a3efa161c0d513d204f44b28903124a3f4c9f584b31535072e82a8139195617ac0ae8049100a051c00c88030226039c0348b2715da2aec5c18a2f174a28b45e18b950606035458580470702431407f81cb064a3b5478e83410d821d5454541cb91fe241c4848cbb10ba536c66983e1105632843618a971251005e00b815d9aa60e7400c8d6313c5005e3638049100a051c40180e700ae01a400c815d0276195c3069055233e16e406380170032044c402888b0b2219a40cb86b5168a339c57841978d8e065c8d7415d8d8e00644019325100601a400c94f50d8e00644018017009220140a3858b0d8e0064401806902ba323cb2f87352236473c85a8ef082bb1b1c2c5962f239e53948024137900a01a45718b6700ae01240738019028e072c4018b73026e2dbc3b58d2516024e145b485fb0586297459b8f3f02ba1cbc64785d516d50b0e02480e71a06371c3038ef91be22daa14fc929110a19bc8d74137900604dc5b941cb8092051c034801916ea2d9c401811316e60a7c3a88b730032044c02b8b1d060601240a38ae31436039c5b7898d270a2da406a85fb03960f5c1ec82c3191e1fe45b583650cd20d0436086c3069e32ec42e89331056106c4ff842901490d3e4b088ff1d910d06334830329b649248d7896109ae508c47342c396e6044c58e830315c62dd402480e70e063be48c68c7516021aec5fb89c509a2011cb0288a10282181c6f4429f80ae2c74181806915c62d9c02480e700320f3409b8b6f03962da48248cb50c1a3d943818ef90e5e30d42db85b90d76069c5688bf72b1a58120e5cb6f00ae2c741818a1b0092039c2c585fb034223fc65d885d2d2a1aec36086c316e23be45008c8f06ca2dac43f8669225a06f64298929105506867de8b00826f006453e40698032184c1a287fb074201a409b81bd0032304c1a240698c261fec1d0836500d2012400c834501ce201c646880300ae3cfc420815c826f184c3fd83a1009200641a2813701cd065e21392ee82bb2dcc5ba8b3716e22c041848db4827b279c49b89e912ca18dc2d381870c4104e609c846b027904e609c8b31027a065c5e4804f282a057479d8baf171a0b0c5cf85ed027204f41cc8049053e051c0cb972d17d2184c0d087ff0e62575a0aec19717922e3458a8723009e04e409e839905862e7c024829f028e162cb968be914862f84309815d24322ebc2f681a10eca1b448a887670d723a7466685a906f625845bc885d03da53cc8a741a18b16264c1b8899a82bb04f40cb81390e6a3a1a09ec2c3173e012414f81470b16065c7b18b8d05862e7c57b85fb00920a7c0a3858b0272065cb968bc914860e4c0d08ca517c2320458a80470396083409e965f16f210c41c38c2311b226546618d2922a216a435c8a930196213a09ec1cb027205740d08b15032e32946408393171a0b0c5cf8af70bf61cec024829f028e162cb968bc917d2290c5d7813d285227e41168811018e0cc414a806d00ae) (ReplayFast.packedGroup 6 0x2152034cb671602183475380470ff60d947578b6f04321acc3e0804901ce245c3b7881100ae0b04214842b11b22684137806714dd016602480e70b422dc40198b3716021ec47578b6f10363b7a019c04901ce555c012c033122e00cc02480e71072166c40b80250c0e431c3fd87f7191a4ddc1498bd7291a0e5c1ce870323ea1aec5a38b2d09c22af44cc83010b1627144d0402580660124073883b102e166c012937716ce286c5b995db218e1ccc2c485ed0c261fe4571836500d204b458e80d516020e8c97e8047067a08cc36a824f095259347e994ef2b3a123c250896112ce25ac0818eab197621744998d1511521ddc8968c9900fa0eb44098abd1e8619a4b9a861f207e01642848185057a2a2c132407d804a0124073883b26ee205c5b3803316e6576c863861315c601a40968b1d0e661b542548fd312d6242402b8a8506060682034c5ed0b12166c8fa8b71157a37c438b8b00804b00cc02480e70b3638748fa8abd2dc601a48638ac11efa17ac309802516462e9c5838ba9167a556c35d8d2b1a010096b718669210225bc4b98cc318623b4c012808700fa38fc594407d89b601f2043cb2b01aa2bc203ecd9b138a1c5c5578afc80d3166c8fa96e30092039c41c83452a9a4a6402480e7107200cc5eb859b23ea5234ad1932913aa2af2019c04901ce20e440b873b0066203c55e858b0c6a01f4034846b010e4a641be8ac115e62e2451d948d09c2568caa68047265219a40328a5311ba103c4b78973127e032c25984ab126e30c430f95c30a96144442b894e86fb01a42358087253200cc02480e7107601f44078abd0c6a205c9bb8b672bb62dc46b7866909b612a4207408780d200cc02480e70c0e436c863937680d300cc407804901ce20e40438733068a2bcc4088068810f00cc03e859b101e2af431a804901ce1fe43fb86d50dae0d942f586130c0e12a410692f912c225ac42e89091022015c7098c5b108d01f62cd8033101e0124073883b102e1cbc5008c8d06ca17ac309807d1c3a2044432407d8092039c0968c1a80671cec02480e71072205c2cd808708d600cc6a990db193a17ac381837d025a2bcc5c48bc509c2203caa6935b096e2af403e866925f2103c4b0896709a6135c49989450c3e3c4c296894b0a210df601990db1aa60e74235804901ce166c8fa8abd2dc618d41be8b8315da2f045858ce1145a2a9c2b48b41018e4ee4526871c86fb166c8fa8abd0066436cb718049193a1cd43818d530bd60e7423580e706fa287c5728b851606335c31a88170ede1db41cc89612e5e169406380cb01a62a0c0f889f8873319a43598c5510ba24cc5298c0d227e45cc30f84dd12990df62cd91f5157a18d486d96e30092354c2f5839d08d6039c25b92f912c2259c42e8c2d073246941be8b0687332af402480e7174e411c8a7908101f232bc775437d896e32743818d530bd6436c1ce804901ce469435995811f160ecc10683eb1dd62732019c46b0092039c41d8839102e166c9bb8b6714362dbc5808ae306fa04b425b8723008e47d45b893851e861acc665901f234608343b689411dd628448a58b3700662572043c04901ce20ec41c88170b360e841cc91f52ada2af42c580870262184c1d8910316ce2dbc5808b71234a1acc10c8b6b18a6264c47683011e46582a1d8ce8b1639021e2cd88170092039c41c83a1073247d455e86350b1655b441d8d57010e283c58f8b1d164e54ac56e8afb234a12dc2fd804719ee468cb2f876d1282446c5088aa112b1021e02480e7102e20e41d083990b3647d455e858b1aae021c6e68aed16160e0466a40878b3647d455e858b0d66021c5728b03070208641d88d0f133d021e359859b23ea2af42c584b7010e2b6c10c8f8b132623b41d8c303190d021e2cd91f5157a162c06a85fb010e321a1d0cb2d068a2bcc5c48bc509c258ac06a85fb04320e043f38eff219d0e666be804901ce20e440b839907420e5c1d88b2d15e62e245e28b47216a13821d8c3990f361cc4b0b86f9072e417c16b928087330124073883b0b364ddc58e8b6716de2c04398905f04321c8c11983b1073258c457187e715990ec685383a2875f02b41a5437d95c617ec5b3437180e25c9a1b4c1a90d610d3e0f1811b02bd0b1600a85830d0251fa14fd0512c76005212bc32511fe241c4768cd30d9216aa10bc219253d080602487108397059406c81b790b622520cbc933207d057649c84bc828f479c24d413d89d604ee95185e8826f205c4c54069965a34841c08b10804b2c7c06a8ae4802f005c60981370092039c00b802500ae107409c80191476302c5968b891006044c4028bd7028e01a45cd858b0bf604ec64786070ff6340c1b28b471622011c611813d15761cbc3bd413d8612162c35a81971cde1d743ad866d047221d414f413b8032302c2fd8805028e162c5eb811301ce10745d58669285a20ac5a389e70726371c3819155178a12dc35a8d2880d3201400c8b8900d2012407386570c1a481c6818bab0d962d1a09bc02500ae005c22e813900d20124073801906260c0c1e7813b0d8e20143c08c1318162e241be8137196a195c3068803131a1c0c39785b7186a3d945eb85b916222f3c06381a7008e1aec1918ad1141a56345d5413798160df451d83cf060610745cd87f1026e162c06a85fb11fe241c6648cbb1952)) (q (ReplayFast.packedGroup 6 0x2af45dd883d15a5097655e8bbb04062c942318abd17760b4c5df847504ba11142c382d30baa2efa222c2d3177e105455e8bbb088a4fbc59f84471442161427044478baa2ee44c68b9304062c941808abd17762e042fc91c110421c0c31887f313a627444ca8cc3180e111c5da8c291611111e55e8bbb0bf21cb45d98b0904323cd221cc43922fd111655e8bbb0b061382169c25d088e111400a8801177a348c2b4425d957a2eec169825d0c16111c00a85830c272ee440088431779182e5df825d157a2eec2fd87d5238211d22fdcbb90bab2af441e8bba84bb09745dc8abd177617545de883d2419175612e85698a5a2ee212ec25d05a64ff45df8471157a2eec41b8bbd0a9f470c4104475906e2ef212ecb0908f211d455e8bbb04062c9435786ad0bd626ec5de825d087b20dc5df425d882a2af45dd8c7f087a2cfc5ab8e09006a24344e985d51852383c1198bb523be2eca101cabd177609742a78bb9106e2efc13485fb176a20243d18bb7040611142b4847508e20ccc43391df1d5115a62fd8bb5157a2eec12e8837177e153c5dc81fb0b423572101c54f17722af45dd825d106e2efc1348b3f0bf62ed44068b57061207ec2d08809176e1e8c2528a2b24f251942ec866505ee32e43058ba32e6215a43968b8115d6028c5848bb30fe64d4c10189d10b261654603885d10a60d2c61084d714cd17ee2a78bb9157a2eec12e8837177e09a459f84a50bf61ddc3d5879d0f524ff45db80150d7607945848715133230c44eb87f30bd61abc2c287d324863eaa2fdc54f17722af45dd825d106e2efc1348b3f094a17ec22384450b424ff430985d5122a276c328847916121abc38a85eb0fe5194655e8bbb04ba20dc5df854f1772111c2d087dc8c27153c5dc8abd1776097441b8bbf04d2184c59f4619982a1fca2fdc54f17722af45dd825d106e2efc1348b3f094a20d4a3285d90cca0bdc5d185690c162bac2fb87f313a2301c42e85fb0c2708f4584460b873607b4afc45fb97462cfc55e8bbb15d65cc472b8e708bab105421e8e7916ad16862c18585002a490ca91844505ee51a22c3c7dd177115a6381854f0fb22ee22a7c25d0a5b2af44218bba836706cc0ef425d977a200c5db852d17661d445de85a104622cfc4018bb70a5a2ecc35a8abd08022ee4ae98aeb1612161c2b48211241a201c5ab8abd17761c841bc8a2b26a6383c4eb89d1128a301c6f5825d131a2e4c5c089c10eb612dc2a74587957a2eec3908aeb06f2161a2d0cbbd0a5a2ecc4018bb70802208481b8a29055e088c3a88bb92ba6168459f838f01522a4481d87e106be1bcc87c45a1841a200c5db852d17661ad42008abd1776574c575837916121c842c3c98d172646245c0915d1c1d15a64c691888a5b200c5db920d0a5a152e11495ce8a5b201c5ab8abd177608c459f8b0900262ed478884e1907a2ee226ccc6b1b2512f60f6860f009e37f2252c497157a2eec421883712fe2ee45df8269167e0ddc58444998c62151a24bcb25157a2eec231c383161111261d68e1e8863216c45e441b8d7e215a208c3cb07c758d4147425f887e1222122c06f0c0212920fec85d1eae315404189bd0f321c4c26d86eb11da07f41228db904be25e21efc7131be90ec67ab877f11090e8e4228b3682a3104400b83b108622d0c20d881725d22ce41d1891716821d8c57e870b07be48dc58c880f167e054459e8c3307c505460a88dfe883710d45a583a308363abc5a34435902e005a218c017004a2cecad48b47083720e4208c04916990f8618380ff01923db21efc3a31d320ec659b80170092563a1d1cb3b0743009400b4399a7a216e21cbc73b0d763ea4b598bd087171d74531437d9e221cb41149286868b2e742c589c482bb4944b21801480130e2cb604001801200040ae42c198e6295a15ed16307950a4e1c68f1684cb07b41c883eb086e121a0d0c5a1002d052e22284470296005423c8d228297111422380150b061ea49fe86ad02962c340248bd108862d0c1bb8b97088a111c00a858327fa1abc2f586ad0f5210f45ad880b176a1f743eb933b08e21c0c4dd87f317a6274c0d08cc316523b4c063833483432e5c01a89d31b662e120c2c2f921b104b628486330c3d02a61c785850b064fbca524069a7ea1ddc41180191eee02a431880690c9e07b403e91c1145221bcafb949d0e060a5417c836507360e5450e8489030a476c5a18db3082a0c0409640a9a5564fd40f680a9208906169fa80191eee208c0f680a9143a36cc4e88c07030a4114955418583da4fd43c3865b145221bc51082f907360e5424491db168a10544ba412d90461eec4e989d1180e04b45cb8bb50bf2040c833412d8f0e30a45a2410399861f8c9ac85a50b4e125c2598e9d0d861afc5e640a9a7ea1ddc0548a290d3e40ea054c6090bd64fd403e81ed00323ddc41187bb0eee4aac2958585104247046a786ad079a0fc438180a923b61994a6e8e37293a0c0c1c187f313a627443708e8d10ba375c1918f0703f24d64a5886c11d3901f60f686570c1e027c9bd92410b7101a605496890ca101664d485e3122a4852019c04901ce4ddc02c85a116e2286c019860d1d5e2dbc7538b0116ce55b40238069290618343fd836504321acc02480e7101e204455e805705820c0c50288d9134223fc1358067181a32a44768237115a) (ReplayFast.packedGroup 6 0x19548f784d105fd008630185b9214605246ff40119026005c408891700920084008801701ca32d440b87332105004600b8811122e008400b80a501ca32d40898817009201840a8831300221ccc41340e58226005c012802100c2054400880e48227029400b8025004200cc024806102a20c0400888111d323ad44098e3726b257dc5cb8b050e0633aa052c02100c200444088151014a440c0898b2b16521aec6638afb0fce2aca089c017004a0084030801102a248dc072c8131c6e2afc5cb40a5834200840308011102205445b58b7316e22c7435d846b16ce2c0457196570fce2a9a040c2070555004640880110102201c00886fc8103006407240118022204400b8607004a431c71d40118022130c052861101021b52052c0110986180c52785bb014e3d9492591f8802300840308011014a04bc08981290126074c277923e8227180cb8440a58022180c0108061014a5c2cb898ddb0251029600880a5044a1b5c040c73301010296052860324c90296008802100c2180c0368a4f2e26376c09480eb0f95004630180a5287e16e432c80a5287e3a4403993e5014a50fc74886030b7653e407c802118ce1c0c39986d3100e203409c811300660042089c02100c2039c09c8811022605445128d0500760d9491f84d123aa06943a98bcd161e08f455841a597ae2f3c5888aad1b350296301970900430294010872f00c23c2c2618c670db1029640381a5027100861d086e500422df40528019027220443038c8d07c91c4647c8fe4814b20445cc8b9b100e1d4c09c402180c220445cc80a5172a1d445cd8021003204e2372c1a116d111d62c8953d0ba110d629f874e81cb245c09c40618092005c030843520aa205cad4814c80c310d482a860d00661b94863806110224752030c435072601848fc80e5044e11d4199406180e20182372c43520aa1b949ce80e68dcb2b3c21a90550c1a340c58e80332b52460221ac81108691b8e6be9590886b203421a81390dc6039c012883b2cbe2da2371c0e7086a04e40128b991026080c71b8b91107620e45b48b9b08d232ac38187310bd62df46f88b968d93009c01483288d8b015c5b046518a1a142456543af86be293487c40b181620eba309c391181e5334a1345fb849e27e468480de8bab1b942e945ad860e215a2c3c87b131115a63aa88328a5b214c53344a5871e0d6a24bc9571e2111d685884c51a921b6a231c60124c9112630783910abd111e2ff8c92888b1bdc8504383a8c20cd2101c203157a2db2169c0ed279e0e4413182b306b6157c044420385a62efc1018abd0c262eea169c2030bf509761ca83bc84072e041018b25157a2eec1698bb30e3e0e0c5de825d176a1acc2228b090432111c32b8b9318a630ec6d9444784062c941698bb31612086412e8abd0e6e0e0c5de844517761c7c41092ab079a0fc42c28b570fc2375c23f86e123a24112222c203092d09761018b25157a2eec231825d0f362edc82881e505a60e0c5de8abd17762ecc38f8203164a111441092ab079a0fc48228b570bd62c243f9821922dd111655e8bbb0e3e28ac318865714522e4c14a85f9096e1fcc4e98cc32aaa1d6c2d6443d9cc64aaa1c1cabd17762ecc38f843d04ba1e8c2228bb485a72af45dd856905a62edc55e8bbb04062c942238bbd1002201c5df8b5707062ed42248d5b15d601f45c985f908c61fca224c6bb04ba1ddc1018b25157a2eec4eb89d113b230c46038d451bea4d746cd80671746134426a844906da0e1459f8d8d15d511261198203164a0c0c12e8abd177628ac2248aeb0bfe11d459f84a501f22c240238141018e461483a44a58bd20d8c170803a88eb3acc21780fd0fdd11263048d8d0bca31a459f438384062c944038b570606097455e8bbb0e5a3c4470290510daa2c241068b93070636cc4e986e11bae0c941e69075104239cc0bf8cec888f097455e8bbb088a2ed43d1843c888b129412e8203164a2af45dd84450fe620dc6ad85f3177e2bac5d186830f561ea46018014888b2af45dd8203164a274c01a8b57106e1122169c25d157a2eec401879d087a2ef212ec25d161211145de8abd177611d45da871505a617545c042d384ba0b4c5dc8447088a2ef41018b25157a2eec4e9803516ae20dc5df883528ca504c34e859c88eb0b4c5dc8475088a2ef422e8abd17761cb47f188a3087911d65d9844705a62ee42228bbd04ba080c5928b090a5a274c01a875916ae2edc2c38475177d182e061836288eb2af45dd844508e9161e41a8c1928c914b62238445177a12941698bb904ba2af45dd8e0f106e2efc2ec946517460bdc2fb852d0911111e2228bbd05a62ee412e8203164a111c2c28b81244e2d5c01a89d30b0e17562528abd17761fcc41b85f3177e17645d1458797022af45dd85698e562c22296c1ed15d5111e1698bb9088a2ef412e8abd17761f7417b9465087911161698bb904ba13842228bb31fee201c8e08b570e5a2e042238a21103e16143ee847b08fe0bdc358920d00762e8c5da8b090cca2af45dd8013167e27843078e3722d9111612e82d3177214b4222852d05a6153c5dc452d85a62ee455e8bbb04062c941e683f114422d5c32d85850fae1f74381847f16121ac41c182190bd631e2270c4471442196c2c286ad08fe1f72223c54f088b16148e092ab0faa52e2169c52d177a))) (q (q (ReplayFast.packedGroup 6 0x26f622191f093771ea463f436f97e2119c1b7860688ab047c5fe84551dc926962f59462933b0c0cad94997814a201430a498b99460b7449749898b122a6a24ec7e50939001e385800691a30e3c8e54003860a000a05cc7e70171107e26d841e8d2356ec46841db8b165cba0e0c1db0381185e30b8690902b185c40a46638c2e198a4bfc61728b503d630b80f48a4f185c29345258c2e1492290c6170a4114a630b85288303185c0c04203a87a080a0bbc1770405147628e820282e705cc10145178a2e080a345c68b040519fe33f82028cf719ec10146798cf2080a325c64b0405192632482028c8f191c10146458c8a080a28ac5150405201640282029027204c101480f901e080a364c01f09d247ea249c027092507d638b89c280171b244cb4007801607d2001c003000d0d1e1bb834688df200423742fd81220bf24bac7231c19255e2c58c22883f17cc20f494fa1ae13c2002c005183d070633581c0929b16446f8404380860e82229c56508a505ee037817a88c30e54230494b8b22275249cc4a12dd5243eb5583a0921759e41d0462b8c56517a480c7bb2a0123eea8c839c917b52c423448ada5ba119a24dc49b24e5229e0a3927c91471e5c534412d8b1604b2149c72b0525111e1c68446913f338c1d0489d804e3a7210ac72b0429011600280448f871cac3e1489580522a2a445c02b150521ee0148a8084bb4fbc12e44bd873612f2439c5ff1b7121961c794e290b7183cb6248498f46477a302c6050349211e693839e8c5718ac0fb48398d0a300a416d19907c9209eb9482aa90175b4c23547ffacca0e823fdd50d07411fe6aa386c48fef550c0fb47f1aa8a11a23f5c9a50d891eeea6f86c48f634e2c234479da79607da1bfc37f1aed1e6685f83a08f2f2a246bb478189424c6208bc1170c0d091e123846a838f071c93444038806181a3bfc9f70c051dee65e86028c5f18bc10147718bd2158c2774767854a1dca008c0111eed0e0e0088382872f00441cb434580220d123b2c01117dd0676008819c875300441d4456180221582028c01100a101fe008807e8ec700447404753802250223a4c0111f5106fe00881be8e730044a2140f3802203ca39bc01124cd1cd60088fce81470044051473380224622007c011001d1cc600896d08e5f0044b5047118022544a37ec0112a651b9600894b282fb00440be46e380222122365c01119351a3e008937e8cc300449f146198022378a30ac01123e518460088fd68c1b004468943ab80220eaa303c0111625180e0088a3e88d700445bb446980222f621d2c01107490e9e00883a688cf00445a443e580222f7a1d0c01117c90e7e0088b8a873b00445d643938022185217fc01117390aae0088b2e840f004457a420180221ce20fbc01117a106960088bc68347004439b41a180222faa05cc61f0c4a06e405c41518116364c76385ba829b216c44e4149802249c45e84139908a2d3a089c84516cd039e0b2883281cb17cc26d861880af215c47c404980224cda019c011204900963cb8863137d00862ec868d0f56005200cc5fd0b4a169c0698a82802f004451f8b6117b205a40b28650802300cc00c9237006600641ce81130022015c024801721b651f4073802517222b9c582802102a2541c1848e4306ea0d2c48988f32ca61b8c5cb4021802e009400c8033073a00846be8a011c6100860108019002e0094019804901ce51f464e839d075e2a44399959080430064019947d21b60e74526868e8033005c07280250092039cac880210066387407280190272009401980210e623ad45738113160a011c59083810022015c01a88d9172a52dc703872304d624141198c2d20be068c5cc40e588ce0394ad4802081cb00cc07281130022015c024801720aa039caa6815110721b2a097cebb091503960108661006600843978c6708d20392010c02108ce47d2010c12f074205240108b968293181c01983a1004205345cd90c7220655b40a4414d8402005a0a4c3a115ce004402b8017164200d446c83db0606012407380330406044c22e8b9b218e2fec5ca8b051c0e52dc02383811dbe23fc135815111da08dc7bf82c10e21008600b804901ce181c019801100ae341474c8c6720aa00841b2970b02a2467c32a8dbb09865c4c21393e701f20d2c41c890d006a2cb2097c3a10406044c019801100ae0124073812f16462c845948c01220619a482a8add02a217d4213953503ed04be02480e7002e0e8410181130066004402b803512de04bc2c8866902922e5c74c905515de17d484041498406012407383a1025e004402b8017006a25bc089803300ca0524881941e8293044c02480e70022015c00b803512de080c1d0812f00ca17ac486830300663a6482a87fb02a20d942138c6f03ed04be0088057002e00d4486804901ce00cc5c88e9920aa2ba40a8842706d6312a089c11307422df2089c04901ce044c5bf80330022015c00b905521b63a640a8919f163e2b942138035121a2c0c7288839170a56a45c441138066004402b8049002e415474c92370c1a039c0a887fb15ca467c58f842706ca00d488f40e58daa130c36c40a59016080a030c167078500ce00880570092005c40b8025034205345b495a91d5e18340198b7116de2c045b387fb163a1acc1b2839f0726054479f83091852595c4888dff1862) (ReplayFast.packedGroup 6 0x1804307839d040e041407183cd244e490c3628561055600d41b5890d12de4e1c6158e6b20da35dc21280a5152e164443f81f7027e1fba071c4670c1e081c300839d0b6613141cf80e31e224f4c0fb82ab26a2181a071c60f040e18041ce85af0b6617ac2628d0b0742119c30186d3039a0be4303807306ea011c0c181eb035a21d445c80e31aee029454b8591154e07da071c1830da6119c08284c51a160e8422e80e31fc606bc0b981df19e1073608285eb1a761f643f08e030d321a94244848d0dfa10e417083651aee1b1400a9387039a244c767862e822b0214262891f022a35dc29b8d231f560d0c00a86d30f561f6229bc2f905ee47e403993fd03d61aaa1a1cd231f561bf400a846f091214dc41a4115898a342c1d0811503ee0e7c23384690022038c3038717047a37444d48c31122a27ac36b8267140201cc15a83430b6a4f4c155819d060230a420a8489090a07b41d343438dfe07940f6820706ea37ac3628281049200543e78342940307ac32c86ff89121aac20a8d4284cf0be43ea91f9115607ac35840e38da6083441181f7098a130c23384690c0e1c5c11e8dd11352238407187d915520b84244848503d607b491a83a681c70b9417c826700e60d94071819c822b130c3968f111fc6079437f865923f216d491a82f92cce013c2468115074d1bfe7f181e501221aac3588f1b26d21f4c92c88670dfd247e2348085098a342c1d0875f0ec2119c30183cd244e1b142b08a8b14021f8c36086c30e861d0453183c5123e24d440c86249517131468583a124860aac91386c5006a279c23480a50c8a35dc2dc8a651e2207dc9d886650d4e40742c18f9d1c0618ba500c4c51a16489c2b083a1073e119c5008d77152e07dc5458683073a4b143034a8b898a342c1d08a9703ee490c15592270d8a00d44b7839f1516081c54985e1073a16448804a978e5a392a549c1f719f61ea47494a8b9f4e33a42c182b30dfa11bc41a4a01898a342c1d092430556489c3628035121a15841e684670c0628043328669073a3a5c233819d1d652806213875f0ec227dc40c8a00810b119c0248749127a200432b898d100e35dc40286c50ac2109c042807d25561004103858505560dac463839d0c0255742db86a70ade00eca088cfa810b201c3628805100235dc4c6865708ce11ac54480850b6d2a262f586010c1e0e7438d8206810b201c32b85b9018e02140768a8582f6303a042c6c5079a119c15587651c5202144ce84c911fe16442508c07195a0e72541c44f106927b6a9189bb002a4aec09389ec9503059453ec16718c129e66f2946d1dcd29a6020836282ff1cb40bf86d494c347ecb0d812710c91a2e3648ce50d16318a52cc4c12bfd2946431805112a2513251fc4271c2d28d6826872d25a628d451f4a4da4b21f5a51fc72d0daa3c4451f93a92dee47ea51fc0950f4a219c37d4a35a44e3c4439684371a9a3b0404083cb024a05d4828964f00e65acc2b18552945b08f4a9c4a2b873a1c0c4a64a2588d60e1c3034a1f901a1b122b4c7570ad12836381872d141928762628d491155065e0cb8960941b37440fb45fb872224bc4c58ca3023e389c2fd488984f209044444a038702081a500c78d0e7e188c9e483c5077e059447349f7905646bc4f3859712320f0469683be810b0aac2338765010926fe52b887690630aac3bec6110c0d188e3c6878f0e7a188c0b381650ef9018639f806114b5005e362830f002d16c649b85b10a1a187a2d8c93712a640fc1878a62828f051c09e88a6828f051c72f85b0905f028c22481988b63117c4048801028e16c498e87a3105d16c622f814710621ed400a85b1100226fc25286e2937f1ed437986d724ba1b8c1c791531ab126f68178b110e562e22418c45f028e20be4178fa128c920be417801504a244a41b1839123c920be04894648b631e8c474414790022024227882f028e0e8402485b10065051e227883108a220bc22188011012117c0a386e30b635acc3968eca828f029498e891717922ebc5c68b15024617cc70789d319861eb42c187dd2ace0ac415780c726c2076c35686af0b622e7a09ec44f0f66051c09e493d88d20f943a881a488bf114c58e82ab1002117a2e8c6bb0f1224f205cc9370c9a271418686510171114e404845310024c7a229c453088626f42e880910d1207ec4df812722b227b686e89c3803e09524dfc4530886174404894650eee2bec1558e7329a62b740fd8b29137e20245958b230bee1fcc4eb8b1f18620f7a2e8c9bf08a6110c4de8afb101a2c6c4048b2b0556283c0528021002a2c8c15b95230f560bdc2c886652a5e2b74a6985f70fe6274c4e8885d112e17442e780ff09a23e8459489c5061e27f24dfcafb05561cac58f445385562c7c0ce8afb0e56114a3c2c9d10d7a217462a878488a726fc58c8afb1386274c4eb89d11862301c229880d233d114e052880916562bec4f6841513ee2c8c2c88953138a3d4c594872d0f4607ec93c918b28ca49dc36a84530f0127de4048b2b0d06176493c877729822ca24f6c0a510120d241a58c29046603e459488491ea6254c2c58591164233cc59149c385561fcc15585eb1632270c59689ed164617cc58f49ed90122cac40686830bc62c6c2f080f909a22754594927909d647224eac23d2a764cf24e1c8010f82209a4dfc801104d)) (q (ReplayFast.packedGroup 6 0x181c51f8365033a0dd4199820724861614a3f413583ee19e43628d77084e0bfc23486d707ea07b4103829b0c8e3434317847f0902066c09a833505550a6e21380730c0e0a6c72843f5ab6a01cc17c95530fb20b8455443f38e5a37cc7f181e52b6a1b242634383810a0bfc2c4839d0cf21f8c05583a1009203740be85610d8a11a4301818303d6192c16c86ab138218241c1872d1be63f8c9ee83a982e618ba1c1c46904f2119c6bb842703ee004412083830c5e058c83883c70bd2246c2688e448707141c9ee874d0db626b4106888c85372434488803518620aac506939a826b1b140b1919510aa178c48d8609120630dc10340ab81ba05f42b086c5010a0bfc2338469015606943a488050536162c09a429b884e0a6a09ac7e912421d743ad88170f8211743018135078e0efc0c4887513e2213209ac8170f82117409a829b900235da09ac73f070502ae40b80dd02fa1f0422e85610d8a021417f846708d2180c3638801100a35dc2c58427078204d410381ed05360dec295853b0a724aac437839b055602ac3a18383a35e19bc33683828157109c2c583f3078e05a430183a9109a26b405589ee87e7246c48e8965135e16ac06783a885370a54153829b14520efc21e89190cca46b209ac6c508ce03744008d77084e05f440b88050d8e1f042b0808505fe11a4301813506f60a54153829b14520efc6a7891b0556240c55c413581ba05f41e086c508ce20046bb8427010a0bfc40b88050b161f0422e856108d214ec29c860706ea0fcc4f489650aae16ac2d2813506950fce1ba84270b16180c415866f0cda21344f789f510fa08e473c8e6f121a1b043618cc310be032c2d543c1900235dc3bb80110e5a47021d4c6031e2a213436086c3109e27ba1c1c27710fa27bc426437b8b16309c31b8165039a246c4be83c70e8a18920bec0dd127a00cc1d0817d1a9e1004514865b04524f4c36d8333073643ca0bec6c508ce00cc1d088011aee109c046808505fe20142c5846907ca1d543ab85610c060aac11f88ff033a05f2167c6c3113908fe65494db0d821b0c3a18d0682fb109c3aa87571e3a15a40be83cd104218c40e6891b135a27a441587cd0cde19b443e8277078e22cc30e823f0e9a1b0453141cd8b163c8447786c30e861d0453195a682fb162c19180cf01c602ae79080ab11dd038e48d89e901c503760e680dd0eca0aac362846b010a0bfc234817d00920e8430a80a50b1600d448687610d8e0f3c23384170c063694119884903ee1c4435d824129b6267447f80d70b5e35a20bec805010a0bfc2c586c508d6037415583cf08ce105c2b084690c0e05f416781f71e2208346b088ff19525afca6d42cf8d76561a0bec60705fe162c362846b079e119c0d28749251d037623386c508d6105c2b0808505fe11a430180dd009206943a48801100a1d6c3ae8d770b1623bc476891b13d2264c4b080e3079a2084318860702fa083477d839e82fb162c19c80c70e5e16aa071c3c1077e059c0b2873f04ee20cc415866d10f903760e686070d8a021417f846901ba119c23581f70d76561c2c5899681bb02140bf8df30e5a313a055c6c3109d021623384690c06166c1cf808501c611ac167836b074205f418983a9209a1cb478892d3246a4e6c113860706de022c0c180ab0f960e0c92b8a7b073a028c8588207112604143628561008e037420b837a875305f4071846b010a0e7c23381f70752158430383f30452089c8fc9477040e43d41ce86011eca364a1f9c61907e60fd445543a988d2119c04280e3059e0dac1d0846b073e0ea436283d508ce105c0fb860706de1c4438b823d121a233c70a43a983ee11ac1cf84670c0e0dbc38b823d101a07dc23384691aee1b940088e1482fb11a4233808501c60b3c1b583a108d60aac0be8301107635dc052880d0d8a105c01a890d075235a41068f110e22181a1d4c6c50c0623fc65483c1077e05943a1827914f6295c1d445f5895237ca2d7c21f119629ea1b5c46b1002195c4c688071aee20143628a890b6e3fc426290fb181e3c4436b82ab0c0e07dc38194c6859f038c0e6c03307420456400875281c7021407180330742195c95588210802101426285b70b7a183c56895fe81c7021408a80e300de01c493240e3822a11a404280e31a160e843af81cd0db60acc53282ce839b37cc23481f70d760e7c23381cd040e12f436d86d50556181c0ce820d0e060d0c1ce84db1dd231621a1c301041a07b476d90b323f2031caa98325082a23fc6038c28839b37cc0fb8469026207341ce85bb149e031c659903d055633cc180836b1aee1b6c36a820d0e06181c1928c571ba107366f9839f0bea16bc0e64115810a038c6f9839f08ce11a42f586010c1e0e741038115131a0e843af81cd068616ba34cc6bb09b64d322d7c98d07421f9c2c885930b2a19142de80c70b5e32cc15545af820a0e7c1b585af120e35140a080470c0d16be72d8325112a181a08ac60f040e18041ce81150b2202944028d7707420d0c91392430d8a0aac2138035278d0d0e3f387e30c1e081c300839d209a07dcb288606822b183c1038601073a045482681cd83ee2a9c30341158c1e081c300839d1a16489c92183a10d8a0aac01a836b121a25bc9c38e2d1aee136c54b81f681c702141cf846708d2180c2628d0b07421d843af81150bd6) (q (ReplayFast.packedGroup 6 0x26841b281f721fe181c1cf86bb06ce0bfc300839c82e31f040f28489090e1ab40eb8607071e1f4c093835705560e7c8ef839d006a07d40fb40638d8a018c0c081e502e212243568d770fa651920c0c0150302160ca7d417190420e840f28489090e1ab435582f906ca0e3c3ea85eb00e60aac1cf90ff006a0bfc4b7860125a60e7492c816f00ca24c40fb406380c607940b9904080c700542c194fb00e64654031903b0f4a44c200dc01b102503062c2835d06c611ec23e820902e21ab200dc807074202144068d77030e012400d92270b0a201c05582ab0742081c3038381018203d4104803b0d5a1a9c0ec85eb0c020e7c17f804701aa5c72104c2f705be1f7207ad2270b0a10dc90f836308fa41142ed86ac8183489c2c2880d1aee081c234839d0b2219a406082f7282234340fb87030d7603d2060c0ab0556081c3038381244e1614403880d1aee0e8423482090d5a07640f2847d08fe03040958d108413489c21b817108f634444f081d3039f1cb47f141718b0a34343ee949b0e5a1efa07ad0a5073d006e0428807009202ac155880d1aee10dc10384690036122424281eb03ca0d9430380f512fe0f2c14282890412011c1cf40f5886e12143038365091207940f581d9018205c43ee858500e60a041e582e301ea08cc1ab869d0fb215dc39681f7073e1aec84b8771073905c604a90ef05b60d8c1e580c381ea030a060c607100e0e8421b8249002a1e942b385731a7607dc12a86a70e060d8c2f5839f01f22534023839d0286180445082ff1986450a00dc085100e012405583a1101a35dc0c3843708d2180c17c82f70182060c53d801b04560a3c36b8f1107961f5412a94fb06c600ec8b1401b818207ac17b80ab086e081c234860303e2295c0e7801502e20f2c0d6808100361b5c36d85b304cd073e2c194fb0cca482c01d85730ade07dc1ce87d7072e0e7c38190a4818302ac15582070c0e0e0417b82f9086e01cc2c2839f008e030410483cb12fe073ca4c4209840e020410488ab0db60d8c17f8733095203e406a858b29dd0306115828f1e221b6c1e582550982182a055c437071e0fac2418947090e121419a8229044e079417b828f0796204c07a80c0810b02ac042881284f3011c1ba826c8373160c33d86ac82fb19e4355416b8d820b3a09ac83b08d502e639691f6810b02ac04288070741021604282ff0b1602ac1d6846708d2180c48b80330ec218d409a8d770c0e05f413c82d91a660a6c0b581e51fc602e20b5c46908ce021405583ad05fe162c48b80330ec218d409a8d770c0e09e430182d91a660a6c0be81b91fc606bc1f98cc3126e193424082070b5e0e7433486210c3e05ac3a08a148b5f20e47f1448185fe180c035839e87e709e40be845d08d21d7c301876110ea22e40198467010a02ac1d682ff0b16245c31a81351aee181c16c8d330536061c0dc8fe3035e077c21d88a112de279c1cf83f3073a1b249b48839040e1ccc1ba8047045e050c15580f912e20fd609281d687e7162c33485ed105644b4216887c837311a423383ad0b1618d46bb86070c0602e60fb823d017226840dc8a748537180c3968a0d03ee02e44d04279826a35dc0be81870066181c04282ff0c6a11a43b08917102e162c05584670c06060c13c81f70d760a6c039858507e60fd43818a0d19d60e7c4d0830106162b5466182ab073a01ac1f582070b3a00eca3f43f58b0a11a40fb86bb0c0e35dc2c586030fc21f5c17b95b1002a15cc1cf871715aa33ac6e8839d06162684a3f8cc300d6081a1f9c60707e60bfa14dc18305fe162c03882f90cc60a6c1f9c1d903da081c1ba80d30707081c17f839f0e6653f214dd34f21b22aa412480150f9e526c3564279830600cc0be891701561cb47f181e504f20614039427982fa00cc48b872d1fc607940488f111be6219c26095b526d23ac20c3c033122e11a4301877700221cb47f187d90fae06bc17c858514b601cc0c182d882fb04d440b8614826b203405540dda15a0aaa055c08505fe119c23486030d8a158406e817d015601241d08135014a2a5c2c581f70d7623c449a818705fe02942c5860719d606e638b839e830f1e243c5873d1502491209ac46901560e843af87610ac21b1404282ff08ce180c6bb8427026a18d40e6881b01c504d66bb80ab074201240be80dd0ac21b14042846708d204d40dc872d1fc6061c36086c30e861cb47f1867f03ca1d7c3b082ff04f2246c40c89650536031c44e82ab27361b54ada924300e6192c0b981ac85370bfc2fa85aa830f109c3f4892104f21cfc0c391ae84f3109c40d83be830f23bc4f487e9124223b44b0867f0ebe1d8417f86030e7e09e413b881b103238bc14d839f06a2407c2d384ab030e02bc46943518bd6463c39941b9826a1b142338d77084e11a405583a10ebe1d842b0808503ee004435d89c5235e23b43f4881b103226844f38961124238bc1df81b904ee0a6c2e086750ab21bbc11e860685370bfc301839d0ce22a3c43a81870b4e066e2f6839e826b35dc05583a1009203740be85610d8a021417f846708d216241ce867907060fcc0fb8011026a16242c787e3084e180c36d86d5041a1c0c303823d141a28fc71089a113520dd440d8919122a22247178351139e06e484641359aee19e41f9801103ee1584362846708d24f7409a87030da6) (ReplayFast.packedGroup 6 0x1ab467a845719ca16144629060837f159c1f882cf030202142b981bf087e11c455441bf8ace021416781bf0fae1f642c182f708f6120651c8014837f02142cd82cf07e2128c1898607030215cc6bb801103ee159c1e695b109020bdc16f952f1a1a03d410392ab0d8a03541c0839f07420c0c1918717006a23fc23089e7195206fca754481859e0604042801515b2006c2404573888620d4010952308de15be76891588acf0fc416783cd0b36060404287030e5a181c027839f1fde081c00d8733008e1b1424093ef09460c0c06a83811f7a241c6a28523845e05040d884618c0e0c0c7de8905135e30c423481f70d760e7c230858b0b1e16344f685d1260635dc0088a5089470aac1c780a91fba12941048ed089031b14103846903ee1aec30383cd1376160ca7d86ad038e11f423f835d0fba46542b6862f0b16118415584011029118606a838113390fc60c08049144210f42c281e503da071c23f84e10fc241440d142cf8b36060416785830d9606042cd82cf0b060fc404289bb1aee0e740d583f303ee0044230828f9a760be4303828f00e511862c487030c0e0e7c1b38ad51342191c91392430d8a3a3415543f38b061e948e187d70e5a01221f8c4690e921aec365839703ed0b3e2cd8181010a11a401187490d7607dc167839783561cb478895a12b050b3e39686cb0b0a4aac1d08fe303ca39cc39a4023873a0b3c2c48022859f0bfc167840124860ffc1fe80490caa2872167c2ff072e1b14234808503020e741338d7705560b3c32b91f900923f5414d42cf85560bfc1cb86c508d202140c0839d04ce35dc16792ab00920a6c1e0c72d1e223b04159822a859f4fbc2c2930f0d5a138416781e520a10e5e0c0922707da1954674801a859f4fbc22e84e1144241243df8585087a082423e835a853700440fb83a1006a0e7c4d083670c0d099e9f787c1014a20044068cdd04d249e41d086c5040e0aac0fb839f006a07d43034023810a008c40682690d8a099c15540238b360e740c080851aee008c15584010152490c02483a1030e1b2c14d85eb23ae198214dcd7708d2191c2a286691be605c468687d705ee1efa011cd770b360e741e68181010a11a413386c5244e0fc402483a1030e181c14d82070cc2006c06a83810c62191c2a290ad0cd225ac0b8890900450a6e2c2825d03da07dc356828f873e1c5c56a864684cf0c4c1e6808527de06041d6830329b623fc1478267040e07b41ca952f25fe0be400a84130236399c0eb428f879a28842c2865b0d5a07b410382679f7a181a0c0c085030201243a482668513579c9f74285a7de1222133c267007610fc17b8285255616143f094110345099e4008267040e201c3628805034a0e742c8828927de185c30381e503a634d41ae82ab06ca0c0ca6d821911fe0c844cf83cd131a0bfa144c207100e1b142c185732386181c6a7882105560f34a6d821907025852133c8070d8a201433295d303da0e5473982ab10de4bfc18192ab00760054822839d2bce17ac1ae80f908e90606332808508d2060440083c1100a0e7c060839d04ce164403e8e7305fe185c2f681711e4d0306400803b087e0bdc14292ab1042161406082090bb60d6c23e9044850b1a5c40f848884cf20141ce8591078220043328469014605c48e08f270daa1b5c9f7861727520794ad88931149506063e0808508d20e840c087030e5a07dc303804f073e099c048843f05ee54bc1038285014a203413480210d8a0aac1ce803503e90a1604283a103021c0c39681f7009e099c21f82f72a5e181c142867905121ccc147801b10290a261d081810e061cb40fb8607009e099c14286791aee021421f82f72a5e081c1cf866505360824054869505560e04144429b810a0e840c087030e5a07dc303804f04ce0a1433c8d77073e10fc17b952f040e011c33284a505560e041448631051e0bfc06a858b0b4e4abc4b5428f8cf20bcc40a42898556061c10384690d761d7c3b0860300361b141ed8035060643fc4d089f705fe366c2e8860109a2239c85085e5030640f2142cd77030e0e7c042843f05ee54bc10380470122025423486bb0cca0e7430b80a306ce4e844d9899113420bfc2bb80f90c8a082400d83610d8a0e3c01a82aa84cf11a435d839f0cca02149fe803b1aee0e740c393a105fe099c00a85830cf615cc81d894d23f20a062f58e6d0145099e33f894d0bd6028c1ca834e83030e840428469030207dc79393ef04ce1ddc3c387d91aee0bdca324267810a3c9c9f78469074206040fb86bb0ebe1d84332860304ce005417b952f0fc21f6410380a90d2a1a743d5839f0556006c97f84891aee1b143038365079a00d438b89a113ce4d741b38d9b0ba220ac1ce84d50856239c33c87fd01a216644ce426788d207dc04980910d1219fc3428d77073a181c1cf8717129a118405141819fc629540f281d319ea115c46286d682e31c0c39681f71d7a0e7a031c82107421b14234860300c6105422193ef1aee160ca7d86ad0d4e272403981d908f217ac155903b1a7600d43d28703114226844f381f726ba366c303839f10563f2c11d8381008e32640da80c9150d018e362846900c605c43178181002a148c0f284890d5a1f5425141818b0615b4a7d937c82e320841d08171002a160ca7d86a7139201cc2f582ab05f240ec01a84850f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195c32c91f90092018c77386011fe6133c0a281738e5a318a0a2c4ef19f62fe42dd8229014d02ae22785c680c70e7c1d0846b08d20e74011806308920aac41d8d77101a113c3628835006a1e8c4d0860703ee1c5c6fa4063873a0e7c1d08207014618543e0880d089e1b1441a87a303ee181c35d84db008e07d41b38717006a269c15583bb04523cbc28040238eee23a40088a831aed006e0428469030202ac17f801b0cae47e402483a105f2008ca97806302e60e740a28267030e35da0b9c6590caa272430085e31fe6133c81e81cf1f71051603180ab05fe006c8fc82f9010a008ca978657009219140c08469073a028c2c882671aee19a40b880dd05661b5a031c0ab05fe006c8fc82f9010a008ca97839f0c8a060423489bb0b060fcc69d8d77207607dc38185711fe60e74051894c804702ac17f801b0cae01241cf80850cb219544e482ab08d20e843af91f905f20a543228603082a110c21b93ef1aee1b141f98d3b030e00d41ed830303ee1c0c4d080e30d7627dc30386e71f964c0c477866f0b322a1a00dc0ab05fe0604042901d040e006c0a28023087e4fbc23984790b0626343ee80490eee15b46288062804705140f281eb01560bfc0c0839f08d2008c40092ab26f620842708d77100a161423f90510b921f840fb85eb0c0228aa0b1c94d0739008e0a281e501560bfc0c080490742073c01186010bc21a9c7b2858309dd008e0118469009205140f283a1039e07dc35d80ab05fe060480e801b0d8a02141ce8163002a099c17b8d77090a0a6c1c782aa82c70e740118469009205140f283a1039e07dc35d80ab05fe060480e801b0d8a021404a89bb1aee0a6c155838f26aa442476882271b5e0d82011c469009205140f283a1039e07dc35d81eb01560bfc0c0901d00361b141cf847f00461a9c3f087dd0c021c0c3bb839d09fa268401a82ab24860ff450e402388d201240a281e50742073c0fb86bb01560bfc0c085830d4a008c7b2851a828b02ac17f8181203a006c04284690d5a1aac21e80a90b06180402483a127de0e741338d77030e051401186bb03ee1cb47888ec111890516356858327de161480e820709120bdc03140ab830202142cd81ab015620841d081450d5a1aac05485850b0617ac15593ef0912121c17c82f706ca0e540398015040e006c39a86c5024e43fc0b981d6828b06ac055882100920e842cd8181010a07ac0f281ed040e006c36281cf028a110c21f93ef08f211dc55485830fba1c0c353856d0e660e4c0df82ab066641a44e441458b36051415580a909461b2a0a2c1ed040e076441083a1006a2284303822f073d02ae0d5859b010a11a431880ab0c9228a432d865d0b160be40a281d903da1a8c103854f02c612141b2838f0c0e0aac0dac0d50705058e0f2905103ee1aec400877703da081c6bb859b082a10dc21f93ef08ee310c3628163055656e411889c926563b44548835e82c7162c18180d529b646bc4b086690b4e26941ce4145815628a417c86490b16021431881ab030211a42448d8f091a10dc9f782ab072a1b142c183f3040e1abc0fb80d50bd61aeca6d958881bb1f8469d86a3050902ae31881ab0b3606040428049074202ac1f9872d152e3f8c9f78d7703ca122424382f906ca0e541c7828f040e0aac06a80dd073a198433490ad21fe23744b086c509a224cc498903f02c6104206ec1e50e5a049c672845719da231436e40ab874201240d58181010a0e7c06e8573028a02ac3f08aa90d46097a055cd77073e07dc318859b05ca0be4303804f051e1c5c7f782070e6602aa0a2cd770c62166c381804f1fde081c399814505ca0be414780ab836a0aac0558814836b162c303839f008e11a40fb86bb074203541c081bf0d8a10dc769917512c2259c0ec88ed1a2a121c137831908e10516303839f009e3fbc10380470b361ccc38181f708d206d406a8381037e1b1421b848903b21a840a29117114906fe303838101aa0e7c02383a1006a0f6c4508522836b0aac1c78d8f0666089c88486a1017d037623481f70d7618c41ce85ed037e06d43818607059e1ddc3e883671342330c06e8443086e35dc362894d006a191c32589c905550376a978485040e0e3c06e42cf98fe40ec6bb894d051f191c3258072837f16142c186a327de122430382f90fa61c5c0398c7f0c9625346bb41b583ee0e7426d85ed0b1211a435d86310fc21f5c17b87770c0e1c5c1b389a1134e330c4798da70ba612a407c86dd1da206d44dd8d77051e253432541b5a7de0d8a0d5c181010a0b3c0df864f00920e5c30385731aee00440fb864f07420f342cd839f009e1c5c7f782070e66011c0d583ed07fa1b14155803508c20e0445089e7085606d441541ab8b3606ac0278fef0e66081c0fb8607073e1c5c2b98d770022193c1d08631079a11a4039864707e211c456282ab0826035490f8ed30466258462a935c88e3162c02387170c060d941c782ab01aa3b4c664917512c225ac183830518aa22a49818d9b028206c454343f18b36013c7f78733040e0e841e6820d07e211c41b2838f055603546588ed288e3162c2b98471086e2052238c607073e013c7f78207008e166c39984a3091603541c081d922e90fc617b847b08e23b44252921f08250e5e3278397009106fe04282cf0b3606041f88567037e318c22081e5024e) (ReplayFast.packedGroup 6 0xac682891b1002a160ca8a87da83ab0554788804883871cb482692d31e220acc53280730f965bdc6a6947b05f6005482885830fb5055604280170036200441080bf02aa0bfc40388050352070c0ea8c0f080e16140bd904d03ea097c19685bd097e4ea4142826706e10a1600a90511f41099e048923b05f61f74379820b277629a212fc337038a1ab48db861683eb101c19580890e3a08b20eac15505fe2014042801b002e208405f880703520e742c888011aee11ac362841d079a0f040d5c2ab060611a430181a50e921d6c3ae81aa8387055417f8805010a006c00b8821017e201c0d4839d0b2220046bb846b0d8a107423483cd0c063cc407680eb21f60aac2058f1106060a540d287490eb606ae47780e2835318042db84cf002a41440b982511f424ad42199015131638a20aac155030f162c4024155802e208400d815507f20acc20386c51e220aac0d287490c0e250c23541558b36005c00d882108d20f340aa8585073e0fec60786c505560c0c3038611202206943968f111be6261c6a54155802e02140aa87dd0fc2414437992fb0d5a07548bd41558036005c41080bf010a2004af082fb0fa202449bc825102aa360c9638fa082ab1ab4353927502aa153205fc0950b061e94030ccb70fb9005e00d80850c6201842c180bf1aee06a432b86491452196c32e82ff052a162c0d587a5030e1f740d287490e620e7c15882af0c0e070c1ce86690bda407c6d38961126640fc30f8807002d070e17f858b012a00ec73084eb0a4e4ad447285e9040e43241ab94e506760aaa0d5c08500c206a40fb84690d7602fc6bb8649003611ac3188a290cae0bfc00881ab0cd20e7440386c5073e19bc2c58295102e1f0430181c30c0e239438b82070e660e1c0238957184e14d429c89630a09070e1cf82ff0a92180c25b870911ca1ccc2d2901f12c20c4462a86e70dd213543fe860683571aec14a860303c2162c20e882b13ce24dc09685b0835302fc0c14187812a1e9439687db0aa60bea0c0c669295d02fe0308583012a006c04280a510024ff43d4804928ca1f743eb872d099601c414282af0d222fe427885270ae9018600d80610d2a02fc32b91f90c2a070c9fe40e78d06185205fc0610d2a1a4c3328631003611ac04284690c060bfc07386790d0600ec342858b1aee4de40c18a290cb60a5417a87dd0eee414416d82df03ee1aec1b1835b023e02fc0d2875b030102fe0c383ab017e06aa0c1c01b0c29039e03080850306039c40093fd0f46012412891de81cf11a4042801b08d6018433281a905fe0e742c486310c0635dc30b81af03aa097c51480e7052a06943a4875b03ea201c362841d06060c4418785b1055625bc4f3966f105619843c7878d00a23f0c1cf417182e211aa0c1c0610d2a18c400d846b030606a6052864902e235da0c1c46903ee1aec17f839d00c635dc30b80112b621f5c3818ad5073d060640386c5083a16c48d6406388d21aec17f85890cca180c400880d07421b143b0875f0b620e7c4b785ed1a81018600d808500c6060403080e704ce35dc052880d089e20d43d187ab002a0a1414881830a8a14fc36d84f31da2129c1b1835b0082046c0c3418380c6060403080e704ce35dc042880d00360294142920108d2113c41a87a303ee1aec3d580150d8a0e8417f839d0b1218c4235860300e614940c1819f03520b6491c82070cc21734155913328f6123c14d89611b4e12a4a64429b993e29ca142c07100da198a133c06303020184073825f8742006c09a417190760e82073c6c705fe0e742c48631003611ac3e0808508d2180c40b88010c9228a432d88071aee0a543628669083a039c15583cf06060dec0fa812d0e86260449083be81cf20046bb82ff073a16242348613045219841be86d7002205c2030c06305fe06041ce85890c62006c23584690c0601240d28749100219243ad875d1aee19a40fa88070d8a10742d8830306220c3c4f3882b0e7e1e3c3c6862312fa26044b2892104be0f0c03080e684bf16241e983d110ee222c44288930b56070406c41f591de25f430f873d235e10740f0c8070d8906060318085030201244008d7703c200443a481f5099e56c434f81a30fad07d696c82ff0c92162c31880150e6607d43988dbc83eb07dc0d2839f0e1228a417a86e709a2178434f81a30fc1078617f86490b1628a40d28631073e1cc496c81e1040e1ccc00a90510b4a0bd44b387dd0fb225142bb87031e26181a0f0c127073e0bfc31892d90bd20d4410384d10b4a259c4a28607037f1c8c7d2418180c602140c081bf03c21cb46f98ce519d9078600a8127145220043df81e10fba1a7c26741e1855e4f5436d41bf810a20046bb801b08d202440b981f700221aec400809102e607dc15b8d770cb628a4324863125b211ac40386c5083a0a5417f858b102e1b1c3e08603073e1ccc0df882b0cda19bc43189b70eea14bc29c901f0b4a0c441878967150e127c02841bf85fe27a44f389651d1a169c15580c70357303cafe4181810a006c0c08015015618520c3d22507550606042801b00c6060414783a108d6024409381870356198c2a28615089e15bc36d41ab83c2067c0eb8451107635da0c3c085024e018c00d818703c2067c0eb813d0c29061e3968181051e5684331418180e201b433180a50c29018e00d80850c8a)) (q (ReplayFast.packedGroup 6 0x1b5c36a917d041a497411988070d8a0884155822b06061d4c038806d159a131c103801d2a5e07b41ca83591d9908869cd81839452092a0b8c603100e1b143348e55081e249431b89e91c8d053e1ce839f0bda11a40fb88011aee461c4d388f300ca2012011c60708d2021400b893d00660e84011814f0d02166c1f28755073e20040b881830952061c13682ab05a203e408f8207008e088406a873329dd0b4634085e884db2004125cd4f0ea508861c3838108d6353c1554183900235dc1cf86070b360f9436d820d0bd203e408f8207008e1ccc0c182ab0403353c0f0c84108d5060e1c080d51eda0c0c0f04171873e181c340859b145205c436d820d04520aac6c688070bd2081c39986c501f2011c1c080d506063db20b8c6490b16196c514863107ca0e7c39486810a9217042cd860309524f74263848f1b1a201c2f082070e6643cc362869f0b4a15d44b3896b0f6e251448486df1f4a138c49d89b5055608a49164155803e353c52c92aa82a718c48758648829f0f9426884eb03ee20041cf870f0ea6201c40286c50b1654dc031c2ab00c3152c118402388d2005c1f287550eae24f401983a1010a0184031814f04021c0c26886c707ca13a437a860706c60d6c62f85df0bba03dc402858b02a611ac1d582ef246612a40114153840e0d942cd838f0a860aac0ec847d01aa20843188382829f0e7c268859b2ce61b5c36a8607041a12a43948c5f040e1ccc4028fa50b1604d44a48cc511c203546db82ab071e11aa09ad1290901018e0308017010a00cc1d08801127a1d4c0278607073e166c4028fef100e162c10387330d8a011c031813501f2049c00a8251225212941b282ab01aa0c0ca778f091ed904d62f4836304a200ea031c607073e011c402858b07ca1ca410086d70daa0834031886506c60aac11983031599018e25480f9024e00540318365071e53bc06a82aa80c7092c1ad8ddd05a21304510848480c3005c0428033074220049f7875280470d94303839f08d6166c30182070e660eac0238fa50626252445488e11e9e34fc136887703e6088200bc0850036005c0aa81830046018496c80630356113c01081270bd2113c27780ab13860d8a073d2d90c0242842678f650bc2478427785830d51018e0aa80850036005c0c180110c29018600880e68047021400d801702aa060c00883a108d207dc35d8603073a008c332806105fe0e7c26d80631aee0294406868727fa1644362844f056e181c38b81350e7a1e240a786eb04660d8c07c85d712de24dc30f86270c7629f20a7c39d1342269c01a88f30556394ca3b80a2826b0e7c38b839d09b60d9c4d08d9f006a17ac05182d30555018e008817080c3021400d801702aa060c00886150b36008c0aa839d010a006c00b818300220e840fb80a50c6a018a011c0850036005c0aa818300220e84234814f02a61b1409a8d77073a02942c8846b07aa07dc35d860700460aac181861129b61fa447f89210642083436b8703073e2fdc3bb873f106a1054a6a40238c0e02941ce81f708d61f04234806105fe0e7c131820701460b3c01181ab8126160c3d681ab0d590b3e1c380470e2e136c2c886bb06ce42944d389a9134619ac33383bb11c225e413b8fc105d208ec45941ab80da07ba0a9c01102a5053e008814f0d8a054e4068614829f0e74008846903ee1aec23587c1075a10340a782ff28ee0e7c30382070146136c38b8a25008e1854052859102a620d43bb83671b3e269c4d4866b0cce0eec4708a6b04ee3f0445f4153889e071c64a414f80220eb42068061873a16242cd846903ee1aec303839f0bda136c38b80610aee160c0118367212a269c02383bb11e6081c27d85d3072212a407c957080c31ab435383930722054c0a790f8802311a40fb86bb08d6200441088071aee1b140088805083a06ac16782ff00c20e74334882b13d224940c0839e80c3201423481f70d76208440388011aee00440d582cf05fe162c36283cd08d64b6410382f500c21ab42c28c0f05560c0cad7406190021a9493a80912b62018217ad2d9099e49d435542cf900235dc23588070d8a10740fb82cf0c02075496c8f6512590b3e1cf839d0cd220ac4f489251346019427e80a30e0602720d5c8011aee11ac40386c5083a20140fb86bb0cca20ac4f489e7124a268c0d5839f03920e7427e80650e0617ac1cc80a283931a0416741ab900a201c36288011aee208417f834506060aac60784090b0a0dc41cf8703030229d41ce82330076328c9bc8dcf0391060e00d801702aa01240c182f50556160c4008d77002220841e68469034a1d743ad81f70d7611ac3018807100a1b1420e8303035627dc2c585910cca0bfc1ce86010d4d0bd641082db981e068c1b8418382aa012400b88210036060c39881a503ee11ac30381a306e20fec60786c5209e0aaa0c1c085009206940aa81f7002e006c16781830e120e7a167c8210c0216dc67d81d5a30a069c30085e51b1a2a1481e4183809220046bb801b08d6201c362841d100a0554008801710420f3423481f70d760e742c8866903560e7ca3b90a5040d055600d8155009207540c1872d00e202141588017059e024c6f989390942133c27642cf8036055402496b30f461852092c203024a20520c1c0850036055402481d5059e1e8c0c142cf8e5a0ac404882fb0fb1) (ReplayFast.packedGroup 6 0x2d942f7862c85a320fc12342919fb62c020eacb990d6a2e520e4c6790bc1070e35b889c836b265466189531afe314a0d4c89d0c823cf2073c67f002902762c584b91fb10046255850d09a62302002c80310021d4c423865703522634002846906d6119c0e18010800b195c3a98805131a201c002809d163a39f45b98b4f048e0c0c0e18b710e261aec5ff80e716d502760028753100e26341e68657100a20fc599837f17ba048404e8bd50e261aec5ff8bb1230a031c19188ff180e4a34073c1c901cd02763a98807107e2d940028b33131a3c4439681c3041a43ec04e8d65230a33e414841a9802e06a46e480050ea6201c32b884719fe06d458e8e7d169e0c0c4c68805048e2ffc5b5860103920bd20dac847035233fc6e480050ea6201c32b883f16660dfc5b28121079e2634714880517fe2ec48c28601018e069c2db83230992128447f80a718ba075460380f91b122d320d4c017000a1d4c4038657108e263405f880505a239f458e8b6f16e62d3c123871f0d6a0c0c0d481b485a31d4c402898d017e0f3432b8005100e211c41f8b3306fe2f2c5ee81210e3e1ad45ff8bb10c0206a42db8b4d095241f4a7441b597fe2daa041c88101065a7c0da4267860a16b212fc809002d07d62c3867683df064419041c596562c7c5918b290b2219a48b6417b960e596c5ff4097963e17fc56e402382162a7a002c80106560b440e288030ea6211c402898d181e05ec00284691aee069404b81f70e12008a04bc32b038a1d4c4c68c0f05a60b440bd8585080e0c6440288070cae200c05f825f065a16f494384bf2752099c14240058ea60cac4c68c0f0b0a14ac18c82d1014610241e68805100e1f0442381c50cae200c04b800514362dbc5bd8ae3169e2dac5b9871f0cd2253435a87f316e22ffc4eb89d103ea02fc188830f128a217412f8fc3065a215c2de8b0112ba12a48b240058ea61f0419e877b107e2f2c57c8b6517ba2ec438f87f30d6a16444e989d113b62ffc66d89191356217443581c1000a10640fe82fa800b2f7457c81ef0d5a19947298e7f1f86135c002838b078507be0ec81ef08da4bec17287dd0fc21bccad8432b9002071440180970ea6211c7b78807100a0c6412380a306560cca0e2c657038a3862199c4671aee081c362871b07390cae41f8bcb16ca2f745a68bb10e3e1ad41848bfe86333dbc3008a8513190bee18883b7188214342858c0485df135c3338e5285d32f145af8bd715e62d1c5d583090d6a231a148cb7b15f22d345b28d8b176108b652b8880838b303c1fb84c518ca16f208acb7b07122c5a04bc365131a303c203865f022a0cdc04b85bd098a08b208ac115131a0cc40768c0f0cbe265c1488365100216140bd81c50c0216cc356825f0ad6151a169c657012e136430081f505a3195c90482630c1e025c26c8c0e8587145c04542919ede2972136c36f17e611aa125c1ed0c1e027a124c24f0e39073632b8817002e28dc40392ab10422d7429583cd039a2e1c578824904961b844e98873161d092e6eb8d6b0ecd092641e8016848720045ee402f95e2021c1c2802e847f08a4115c6db21e60ce203acee71dae01d46f241cd8cbe07b40e6422590c22612110c53f0a4d082e1f583cb12fe204a100c073248e0cd41c9836883f3191c147924305f205b424641e1adbe09220e6c60f260216da0dace3d03061af442b41839c7a1ba43738243150d05c671e8a870dd90596304816380765b620a7c6570c1e0b0a095c635037103661f683ef24c902362338843107a28f45a540858c122f9a00ec80d16c5005e00b893d00660e8400e82ff100235dc32b83e5010a20046bb86570c1e0234420846b1c564aaa046c8011aee195c10040858b6e131495581e080c7022c909922504fe4992011c5eb0c02058a00ec469002e0f943aa8757127a00cc1d080850c06008c1ce801d03ee20046bb8807100a1b143a987c900c619a43bc86bb0b120c0ca9b88ef235e137c4be88e70c6e059481f401d802e00cc1d08801002e00cc1d08805002e00cc1d081710cb601c46bb808d0046021449e801d0c0e0e741cf85ed0b1211a41f2814f02561b6c25480d882571d4c9f781552b9e261c115922b06b60d8c3de8395012204aa0b8c01700460e74042893d00660e8400e858902e21b6c3a993ef255628843188a2904520abc11281b482e3005c6bb808d00460e74042893d00660e8400e839f0bda16241f2846909524ea4b0f86070da620140a780d9900e0364362414f8cd2142c26b8579225a2494461408190ae257202dc84f0ad1007600b8033074220040428017127a00cc04a83e50742008c0a7839d0b3611a46bb808d003a05c400f9365049e201c040820b00b60894514408181020a44b2586da80b7082c369875300b64aaa0b8c8071aee02542c483e50eaa1d5c30186c502e21b6c92e88050cd2060c15595ff06061d4c9558a210c6206d420a882b039a27a20dac2ab0c0e166c462952f090a076410383650369060e114818282e31b146bb8607073e15241f284a90da603662f685890eaa1d5c30188050cd205c4269819710ee239c449882b044227a4155896511b6249411885a9229e11ac06380ad0672036442b83cd1b6e07e418789f6832f18dc0b281970b490886181823f235e25840b585a8803b0e7c1f28095029e181c394859b1d82))) (q (q (ReplayFast.packedGroup 6 0x195c403919f033a46140638c810fe620844e983cd184906866a78004809b2014403835103421dac0a7819d233e0d8441e8b4d17622ccc57c8bd5171e1644082804c83430d444028803100e06846e48357033a467c3f989d312a616445d8883d17550d5e458800485d32d1c8ad82e886a32014401880706ae1dac0ce919f029e0d841a8835906d2164441e8bb086d30674046883d148e2ec45998b8f15f21c9408287f317fe274c4e886c10d86301c42e82c72b8e1e0c42b80c9254d0d865f18b4716be2eac5798427200d053e0a7800486af2014403880306ae0d841ac8351033a20f45d88bcb1666164435a871929b631f21b0d19f033a2f8c5e28bd7168e2d7c5d58b2d0d6a109c33485912d36536c73791af09a2274411987772d761fca1abc805000a200c403840126722a54174835106ae0d6641e8bdc86af023441e830917622f2c58b85911fb50d4641e8b6485d32f8c5a38b5f084e0ba21a2c58b1986169c2d28f5d126e0d142578492868b162c66189371eba169c42b8651115e43b219dc4170602162c3708919126e3b8c32689531ac20efc42b82990e9609dc3c189fe8633512c5e742d39dc2106c4a9414d9006005a087c6250e960f1a002c801000900ae3cd91de8053053408740258aba0092013c02b004e00a468b8a0e822b1dfc513404b820e21f2002c803002e200c002804b17420a1c002804b174220142c5880717ba04541bf812105a62f545248b1685a7012c3a98319100e2d945bd811516660dfc788820d1aca1b844e987f304db364458b4115800a012c5d08753063220142c5880716ca2f745bd8a4704da0df4a848bd5022a2c5c38186bb0fe629245c789d313ae27444ec8311198634544a28c3110ba0ccc5d882d315f20cdc17682a51a7d0cde2c5804712ae0cec10a85a5229614cc19b433b896612ac19bc29b10650cce2e886bb0b16136c00894af267a19ac3fe432d8eba1c1c3ad858b0d6a0cb436885a90b4a064c35a80310ca21374460432d8962222c42b8a630c6e1e0c81f432b8eb61d7478e89c110650c660258bdd17961ad40028ba116f6291c13687530f821e5c08a8b17050e1fcc4e989d719861b844a2875b100e2d943ae89e5166620142c58b8f2ad234a42d283910c6e2be443a9166817f08642c586b50fe63f6c4e98305060e2654661875d0da20b44445404b800a20fc5b4804b0bf22d9a025c83f0ea6012c4038805000a2da42c5826d017e2dc45b98319169e2c741818e7d14922c0218cc805000a2da42c58807169e286ca848b010e062d9c2fc894d16d60b6c3f9800905a7182416942db8f0e274c4eb89d1138a30c465d830f06224c0c6cd8a8708563bba05fc807000a3c443968df306fa083415884a9100a39f405f883f16d22dcc5a78b1d0b160c0c16d8b6b10722b8ca9880d520190b6e58e8df30952083433482db13a62c046d98b6685b7162c66186e1126e3a342d48dd7025a0f5c0b541bd8fe647f44e986310dc23a9205fc5eb099e0662025c26d0ea61f0400280bf1b922014403883f14362da45b98b6f16e22d3c2c58707037a2c7473e96950606235c47f89d120ce1d6c3ae8f1d0fe621d42fe887111ee012c58082191fc906f60028b69037a17ac40585fd05a62b8a0dec31316e22dcc0028b690b162dbc50d8dc9037a2dac18c8b7116de56f41b28707000a2da46e48b6705b60eca18cc7070f0e162c50d89d313ae274417d89951986254c6188cdb0cca1d6c1888d9b25b22b8c3ae8b670032314c26a8637006221ea0dec7070f0e19a44a584df09ba0becade8365079203e48a78475124a0c3c18889e903790bee4e989d11356254c65d8cdb105610a421582fa85a724bc1c8845485a3162c31b95be852319ec3df40bf800a201c40280bf107e2da45b98b6f163a2d3c73e8b670d6a0c0cb7840bf84da1d4c05f8805100e1f04002832f0bf6002439987f313a6275c4ec8cc3128a3514503883f16d22dcc5b78b6716022b8c2c5809d096e16a48b2875d04eb034c23240bf900a201c00280bf107e2da45b98b6f163a2d3c73e880b0b160c0c14840bf8ea609b44028807000a20fc50d8b6916e62dbc5a78b6b10162c042c586b50cd21c8413a841505a20d9400483bd017e0ecca3c42d1885610a42c58e0f1fb6274c18783b9126e26ac313873d05f509d65b7826d16021c8433486b5000a2da42c58b4f14360cf413a8365071a0b44694896f13ce173c8a7882b09a203e43bb878d0f1e1c046ce835d13f2116442c8b67018e06bc1d985a914ee0f344b2875d0eb60c4407142d1896e2d9a13ac7210cd21ad42c58e0f1fb6274c4ec8311132a1d6c5b384b70022314c0cb803084db200c00b8803000a201c136880505a22dec5d08b4d17ba2d945ea858b05a509b64038f3f04da1d4c002880505a22dec5d08b4d17ba2d942c5837306120cac5e58f110e5a37cc1be820d130612a45998d65079e0c6413a432b86120dcc35a895313a62e3c02ac5f900a90c662f587331bce058c3c0927684db200c002880704da0b445bd82a9169a2f745b28bd505a71aecaf7426d8ea60b4c4038f3f000a3c446f9820d09522014123826d033220fc5d082a9169a2f745b2830906fa2ccc1e78d6504eb421447f8907195223b466983bf0d861b042d2827505eb18cc44e42d3800a201c1688ba117960aa45d88b4d17ba) (ReplayFast.packedGroup 6 0xe21a8cafd168a29245a141e78736079c07481608683130c0bb4251870a40b2042d3ef026901d69f783bc80c32e9c2c8862a807300e42f58061010a01d4087c2871741021640192a500c300e42f58061021e01d61a0800480c3200c030800500ea021415c803900ea20f44164085810a00e203ac061007217ac0028657100a09440f6839500ea4074358856527de185c048812e84a30d5c00286571b6246141288358869b534c2014061900600e4030810f907a2e6c2fc8b8881e70e6c0f689e280c3018401c85eb0cae46142db80c709520d5c41e819d19022f145a38bd716222cb435a82190da232fc19f4085907a0d32030c83d00722eac2f98b88809b1ad4751899c8073013401c8803100e201404280f317422f8c5ee8b6517aa162c38686bb021e018459994db13a20d42087cb4d27b62c5a079c039100602144028807009a03cc030883d17362f5c5e78b5f165a2c442c583031c822922084c669229e452441540f39006021440380f3107a2d1c5eb8bcf00262c42079c83d16bd02160028805100e013422e80f3148e2e845b2858b02120db459980851af22c5c4de804f171e36cc7f789d313b22be43708d4501aa34e40238d6b045e05043198107836226d48054085800a201c079836d02422ccc0848805009a2e842c58b6510062f745f18a47169a06745c7872520ce1fcc36086c313a6275c4e88cc30dc2246449b8945180e0b4458b8f07010a0df40b38425021e53c43198107159502165c78be3148e142c2bc89ff0cca1564281804715f207b4042437d80b60df40b4827708460f1a1b6c005007201340798ba117c62c5c0308727169a0ddc3f989d306da573a16ac3090b1605a407e80cb0179042601c8805009a03cc5d0858b100e2d944018bdd17c6291c5d882d5162e01843938b33024235e43f989d313a2330c370893712a621741688f0702120dfc5c741098cd604b473f816b021226221bfc58b0e4e1fcc4e989530d861b847838cc305a23c3c49b8a4706fe1d2c13b89ff0cce0df21bfc58b0e4e1fcc4e989530d861b8466182d113b235147878919148e001422e805b019e05a4a7b8361078e2be420a8ff886fb2204442885710ea18cc7ae42d581e62ec44038b6510062f745f1804d1742291c4028b4d05aa0674599837b0fe61c9c58b437b8612162c4e989d919863c3c32682d100b6042c7f542d5807203cc5a6804d17422f8c58b872706ee1fcc4e982d506db0014402858b0452353c318895485ab573c00240f3800a00e44028807009a03cc16a8061107a013c7f789bd08ba28ec5cd8b5f165a2e247208b1115e6162c3f980d51a72011c4e989d90c6618dc3708d45136a3fd411742d581e6013441e8805100e200c5cd8b4717ae2d7c5c4858b06122c441bb8db313a6275c4e8893712a6251465d8c07137a109c18f8eb301f237ac11c82330612170416a882b0eee1d1c380862709a2059c0b4897911350b56332866f0bd2178c268860912f22bca079c039100a201c401804d05d203cc16a806106da20f47208a3b17562f5c5af8b1106de274c1b9c9bd0fe50dbe181866919861b8448c89371d1a3c3c1688f07025a1b0c4ff887514c6142c3a58929078d0db641e8b2c80c3018400242d5809a00e4401880501e60ba4403883d14762d1c5d58bd716be0b54213866906da0dac3f9870306de27a441587770df21bec26882331caa372cb23436f8aae24946f58c8b1ca90dae1b68669084e0c044e989d11986246449b864d1e1e32ec603885d05a204b4415941b048a29fc3c683d7153d0b560028805100e2eac5968b5f0cd210046a78a2912d208a49fc40f3907a2e6a01cc803254a0dac41e836f007201345eb86b5173628ec40b80f3165a390416a858b0cf24b645798c81171203543f989d319861b843ad875d1b820dcc9b640f3800a2014adc838f0b16031c07988ed12c2054c6a7436f86de4a921b9c1950c810dbe41e836e86e3330c002840112a600dc617436f978a2d1c5eb804d173620142c5880716be4d4c58840398072200c95242d5965a0b545eb403986de00e441e8e4116590dbe1b5804d007220f49ad8b2d260e0b5634d82d486d720f45e243698d9e36ac41042e98b16399216acfdb16210916085914e807300144018401009a00e41c78245107a4a6a122cc8117362f145eb935b20062e2201cc0051006100402681a10c6219244038245107a2e845ee8b65169a0aa45e595690d6a00e2122cc8117362f145eb935b05d22e2435a839b076501360028657009a0b54300824526f6499216ac005009a053c3b588051006195c403845d137a0b5441e8a471d2a2d940908bb116662e3c57c8b171af221cc5ff89d313a2276436086c30dc221746a28d6b1e0e225c1b080c7019216f442b84a910ee15ec10a4361808e111c0a081df01fe10c216ac9bd17c62f5c5af8bab165a2bcc5c48b110cd21644720830317fe21cc36086c313a232ec42e914f225a01143c784291055013602680050cae0b548c2825106ae0d6630085b7048a432c35386b10d0207b467d86f684a300149a493ef0c02133c00a825125ae12948c28245207a0d8a16ac2d5107a5c1216ac357100a200c4038bc517ae2d7c5d58b2d0d6a0c0c2c888ed13a2390416a43519c821fca026c657000a013430085b7255a0134401835706a220f49524351965a)) (q (ReplayFast.packedGroup 6 0xb5400c40979c1e27646a28a0713a6330c7ed935306220d62044cd4f00fb197400295d3011256e41c780a927de4cac864956b23861e9487c404d834200460a680050022195c01c807d009a2c2c576832f012e18040cb85b709522e0caae85ff10e613446414097802200e4197804d000a01f41a686050fe60044002803900fa0d340268b270cae201c5ac8303100620145d285910c0a20045e5866915da2f0c5858a2f13a627443708ee31d1a21747838d6b0d8639fc07f885710ee14ac955404d8022001401c807d069a201440088030cae201c04b80fb214218040cb80c70b6e467c254818b161e282c57f8adb065e01340e189d30fe617fc58141c38dc21d746b583871041062e00288030e4208641928905185a1b4435a81cd1d2903ee04b8011000a00e403e834d100a200c40380fb160e2c3cb2d8adb0b221ad44a985f713a60cbc3f940fb800a00e403e834d04321c84002807d0cae201c40180fb16ba2b845aa86b50bee383c4e989950dc21b4425485bd1042031c1e68dbe81f70c0c10c80050cae208495583cd0b0a0c84370828101f5025e0088005007201f41a6880510021f04401880708ba2ccc5078afb1ea62cac58d8add0e42062c58c919f163e025c023887307863f6a0c5c005007201f456e88071636200c5958afb10022ccc1a6880503862c8c2c8818a838700e40cbc657000a18042db90a126f601f441092ab080a027c2e486f708fa071c3408a4519f5062e50785f70cd2383c7ed89d105f60c3c42e878f0f1a394c73f804509a62c7a008c80306da200c00840b18606274c4e886e1180e375c19283d90162036c4488a5f1d1902fe2c193ee809705b42444011802e004440240318d6a1fcc4e986e12aaa0cac74640118022012c0188801162d012e008919a80630044013803104860c047208231031500c60138e410316090c3908027017e17f4711880704e9009e22f8b32802300440138b0b161e2bec58286b52de62c0a013c011067a06740138b271786588c5ca804b006105ee21c801503ca121a025ca2f065e2e0c2fc90670d861b0421387f313a6274466186e105ea32ec60382d11e0e12cc18f8deb1d6621dc41982390096215a013c80700220cf40ce919f004e2e645958b5d0f6208642c587211c1e274c66186e12aaa3a3404e8f0703860c92013c33d233e001401381ed02621c840ce87c108ba1ad40bd82190462288c5a981970bd6013c5be81bd03fe23644868deb1d6608d407c82c102b223e4063833f120a30b43ae86d109f23f920ffc2190d6a2654370875d0da2375c19284b507b23464a7641bd92a623b448688ff1d6607fc19241978432383c7ed89d313a20ba43708c070c120c94759804f03fd05ee5908b1b0b160bc49a9402782f6201c013417b867a06745cc8b2b15e2085c2fe86e101f7274c7074027867a467c0ce87c101f608c40138ae681f72c8456e8b1b0b1617f49a94011800a03ec0088b0b161e2bf420186b5009e0cbc5818fef100e05ea008c00501f600445178b2717862d045ca8e410b16013c5c18fef0bf236cc5d289d306de00c64038b588023201c390800501f600445cc8b2b168a2d7472082190606013c5c387b11fde12dc83381bd1e510046390800501f607b435a827506ca067472092ff10de283c5908b1b06d2162c0278b1f1fde12dc5918669032e00441c580f9087a0a241ae4011896e162c00286b503da04c41888e73002a160c356856b0062264c4cd8cd3002216a414d91a680631ad4002875b0da200c4955848f232109d600281ed04ea17ac1b4839916760e5497f886f0d5600ec0cc4399846217e41818b5086d32c84178c5f9163d09d635a8721000a07b470789d3132a1b8413a8219017e1b4459d8b53072a0c0c437836884eb383c4e98cc3132a276435a800516322c8458d858b0eb63f6c188804f163e3fbc25b8efb164616940088637006103ee1a680fb16162c3c57d8b0515b61ad42c585fd01aa36a436640fb869a201c07d8bc317322cac5ae8af10e4217f410c83030fe631dc4cf40fb900e0d3407d8ae715ba2bb45708303046103ee403834d000a117413a8a2f164e2e545ac832f00030c0c06a85fd0b1634e43f986370c66274c4ec8cc30dc23b8c6a285a91e0e0c944da889511723fac00080fb03be08ba13ac7c1004f1c841a687331c1e274c4eb899519861b844a2875d004e0bc45908b1f0b161d6c25b8047142209d42d442f18e42383c4e989950eba275c68a86e10d6a001422e8219017e0bc43688b7d1ad612d41cc42f18e42383c4e989950eba275c68a86e10d6a001422e8817017e08643688b7d0f862a3425a84ad05760bc4493826711f10f0e21389d713a2345465d8c070eba0c7c2cb859906120f041a4834b047208d4080822c878310942118a6714de3a3c42943bd8bea2c321ddcb3316562c6457d8b1b00262ca21dccb5d15fe29245ad42f58b16330c370864d1dc616a42d28f0705e908c62c582190e421ad42d180be811300141c782310802129424282f901110ede2c58a4887671aec38a8a490fe616642cb89d713a230c465d8fcb0dce4c0c2e88853150e24a4777439990f2011c47e8fe4872f05a40b38050871719a423a4387800a0f3451083210a56084c4df438383ca1104245437f887212221bec80306db00e400b43599676006456f40399002) (q (ReplayFast.packedGroup 6 0x1435b86b907420c043b782190eda227412b40ff8c0e00141cf82ab034a0e8400b80ff0b16203a07fc76f0432333408d86b90d6e03fa08dd0011df503ee002804f1fde185206ec03d01ba0bfc0cd839c81e70f6c50284271206127206ec03d05fe0e7415581a50062037439880f3033a119c1808607000a0e7c17f8589034a0e8466680fb0d721adc3b780ff8eda227207dc005073e069417f8589074225d440e8dd281e700141cf873b073a16246bb83a10c06181c10c8723005e03cc06385a912c2259c4b5876f0eda21744998c2d1212203c8968c5322a218d433487e50d72188430f83271ece15fa079c04f0b1207b41ca92ff02ae03e408d801501e616944b0885d229e203a079c6310255037601e801680f3536c47f8a04807b0014018803d014a117c404880d0f4639040608b7d172a2e7c0ea8b530e3e0c0c01a8bff121a2e44add86830c12176459d85e3082a01e2060c03d08be39044068809014a162c1da8005179259d45b18b8d29b6274402a403d800a00f400280c10bf22e3441b8b8e818300e4720832f0fe6274c06080490072390419787f313a603043708cc3132a20dc5c78b170432314c79a881d20f5030600286e1198626545e48b8d2aaa001458a9415219e314c79a915120f614ec153889c812f19e42f140318062202400b80310e66202404b80a5101a202422f858b122e00145e4967515ee2d8c1c280d506061b32018c03105fe081c0608005073e0aac0d283a11022181c362838129ca0c0c1ed87e31ba503060188016812f00149664031800a1ccc01c803d00620d3419787f313a62044002809716b200d45e44097932a025c01a919d15fe2b845a8950329c9025e0028af7171a13fc58a4031800a186c48b800514862f6c57b8b8d070a035438f80550062274c5b18cc303b6204a044c3ef06fd01a641b8b9e80a72f24024c837179500e60028b31006f20dc599402f800a1852013c005009100469998005800a009c01780f3002200140138401006e08fc5144037800a353c013402f800a009c20080111a9e28a417c822902b608aa013c005004e195c9558011004e053c32b8e2a804f0df44018017002220144038803004e06748cf802f16a61eec2c583b902fe00dc03e8038805f00bc0088807004e467c0ce880510062004034807d0776014c5878b0516062c3438986bb20cd014e008807d1006200402987b101f617e45c78b3900262e12029c011000a01f4403880103da193c51482f909124dc420a88051006014c304816526f20b8434a91c10bc61c0c07c87f313a2301ca788b3b0b160d4203ec17f19da37ca034c005005e07b40088807004e467c0ce8805100620040aa92ab087a411433285eb0c120ba401b83bb06a2014c5878b03160e51145864053800a2014174880306a220040298a3717ba2ea45e68069068d014e1748a4901f62e9c5ea8a33170a01361b58db2806f1cb436c402f800a201c013919f033a201440188010e660e9c0298821255600dc01c802f16a6162c1dc402f8022009c1d3805310420f343998807233e06744028803009a2c3c57d8b0515b6162c06a802e80a7001440388010c9e28a443782f903ca1a8c0298484809b00140088807004e467c0ce880510062004363845d10424aac1e6803700720eec0268b9917ba021c5a28bcd064633e44c7404d8e6603ec2c58a4915de28cc5c2872b000100e6002801125561614410872d28221f8401d847f0879009e0088005009e20144038803004e07b41ca8fef1ce64bfc43782e90332005421e95e71e4e19941ae87030e5a03e401c8e410fe6274442e88bd12024fac73f830314922e9a013c805100e0d34399802716362d4c57f8ae116a2162c06a872b1b6634e44e986310c6e18cc66186e1104216a41e684ab065241ac44a402780220014399834d100a201c4018027161e2bec582965b15b6162c06a802f079a20843188a291a720be438180dc805f267484286bb0779009e00880050e660d34401802f0c62193c514829505f20374381872d0fe6274c66180271732021c0a940278e660d343f989d91a8a281c40288031002009c3f3858b17422df45cb95f70765009e399834d0fe627646a28a0713a2274c4028803009a009c58f82db1651013618194db1492040c5c24039900a200c0e28026805f00440028733069a2014401880110424aac1e68585006e030421e847d03ca071c23f817306b613843f0823305be3b443bb87030db61fcc25489d313ae1b8461880390dd24d749ac8b2b030e00ba01ccb29172e2bbc1818fbc806f16141c986cb208a079423f949b0c2d004640180170022201400288030072201c40095d306ae00dc5e18b9517962d64576807d009a2d0203ec5fd16160e342c58a2f0612109c19787f313a6274432682d51dc632ec6038857063e37ac2178239110100de0028011100600e440395d3100a0cbc0268a95006e2c3c5828aff15b62bf435a858b0bfa4712026c089000900de0088039000a200c40395d3100a01345ae8b53142e2b8435a858b0bfa383c4e98cc306e21d741c78b350c9a285401b8018809b004401c832f000a200cae988010f82201422e804d0c6228a403e82950e66383c04b858b14462e645d08ae716763e0c1e140fb97422cec0098b96812f383c4e989d113b2330c66d8d45140e025c5cc8af1168a) (ReplayFast.packedGroup 6 0x145ed8be927462c545e99211175e02c40028a430b362654370875b124e017461889d72b7a02ee2f98b8c80bb1acc1b38e350975015e0028bdb17d22f4c58a8a432422004c5a5805d00ae26844e9827109a2379457b80b390e62e3202bc3030d6626543708e8d1f161d746eb8325092a1d6c1ec80b300ad01760028bdb17a6290c5d7805d01632684378405d86061acc3708f0f1d1a1d746eb85950eb60f6402bc877111e215a008c00500222f245938837108a210c5e58b6f178a20341978b5916162e0c01a89d30fe621cc2f585f315da2e9408c86832a450046008880900620cbc0278057106e2ccc58b8b8f00ba202441b80af90222d9202ec005101220dc523861508ba1a3c3e0873b006a274c70788730bd617cc57c8bb103da37549a48b4d02ca0adc02e87e30d7202bc3228679203902be4048219140a2414616915111fe24cc6548a4710321dbc3b68a6310aa188431284250aaa07d202ec219140a2414616915111fe32a401a88d907b60c0c36888ed0ede13e41358fe5046a23d4471884f0176515a02bc005002220240188b31282a00143cc8b150d1e18545f487c1171a013c06d934900ae2d8c407805d10e62bdc12580ae80bb274c4eb89950dc224dc68a9151000a2d8c22e8a43025601744934057800a18049a4879b0606015c2ff8af703da092c6ea81651696024417b80b1121a1b846eb8325079a031c244967f0b7502c69a48165012218043cd8deb1d6608cc07c92b5012e056429080e105161d3a02bc005075a180422e87c11486166c70789d313ae26543708d1522a23c1c06887e30d72015c57b81ed1baa2d2ca0e80b080af011c6a380571fc9036e0028b8d08ba1cec2cd8baf0be6383c4e989d713a226543708d1510ba4544071811b0fca41ec192880f000a06442f987e3225a1ae45218669229e3e0452f88911246036c1f48a8d05ce011208dc5f31c1e274442e89d71a2a274c4ca86d101a20a84407826f09ea3952071c005171a2ebc2f98e0f13a221744eb8d1513a61b8422e87c114861b7c1818f07064a031c071864501a21f8c08d8af70c1e07b4125901d208616fc0ac867f2dc2132208dc5f3225a1f0c5469173057629ba068ce0f13a62654368853901a1038e2f98e0f13a2217465d89d71a2a19a42c88bff1f0244b44d88929137220ac79987948023038c42188450022117c01895632902046c4e9880d014a07ec19787f3023e09ec910411f8b2217cc5818b8716a21ad403c411b806a1d640c340e3800a59d4008845f00621e6498e8005162a02944068b630606038c5bc89e5171a23fc3708bff180e274c5d7887319e62bdc07c811f153222b2071c0050f4602945c68bff175e4d24a9285d88023038c41b8010815f489c05740e3800a59d45ed800517d22cc430a868f006250543cc8005162a290c2cd875b0eba2e3402780d10fe621cc2f585f315ee2ebc0f6824b26923fbc0b18b4b05ee4d3c1808b63283a06f40ff890d1bd63acc11a80f9012e056452b80c710ee0c941ec890301c503460028a4308ba1f042cd89d313ae27444ec86e11a2a351408d814d03122d2c0a7864501a203fc2ff8af683130c040f7833e82ff00140bf4187901220345ae417f93a2536c00e417d8cd221a20aac0052639054ea548b6682570014521845d0602099c5a588f922822bdc0238a8d05423f92068c0050c8a03fc0688af71b7e011c60840af83da16740b2405d80ba14e429d852f0da2345c3f186b90d6e43b431288af015e215a08dc005148604ac08d414f800a27646a289d3126e1b840688329064a06240c787e70c42111c334903881a3001406380d115ee183c821414d800a1b844ca859b0ee621e443b86b511fa3f945c69151008e099c49381ff11d904ae0c981950651046e1128642811307ac04440ff872a07b430792ff03720d3c00a40dd85ee005206bc20303ad01fe2c582d2806300140188ec5000a00c43474069901e245a018c06905560bfc03f8031033a0e7c39985ed073a0ae43be403180d2097c002807f00d2069401887310c2a0bfc1cf85ed073a07dc39982ab01ae0c0c18086c52282119a06bc6070d6608647c590d11326167c476407f80d2069401881f70d660bfc155839f0e621c2407f825f00fe067418e85890b160e7433c92d901f501fe00281f70e121acc1d086030f8235dc08d807f01ae084c095821b01b904ae1f3863f2199035e77f8c5280ff00143e08603074235dc08d858b0b120e7433c858d0b1e1c2406a820700fe3b9423380d501ae1dbc3b68875113a2264aaa8241121a28241a481bb0221046e38486b3036a560406088ed204225044d0863d13261dbc067806718a6084c02f40ff8e121acc17f812b023603fc6bb412b8fce0c5418b8cce82371c2435982ff0fce06d44d0806712821f0408d8ccd0c0d046e0028307060a1f9c38486b305fe0e8430180d70636382c31e876f00bd03fe1818a1e81f7081c1c0860681bb270456340c187ce18fc06b8cc880bf017c419895f109e15f425684d509f501a600280c1173e01a41da8ba080d30014034403d87061e82018c03d04be00f417f82ab0062037407d819d08ce0c0407f81a501f6119c180839f0c0e0864095811b0fc6167c77f8efa8237046c0d2412b800a1cda08dc005073e0c043038219023618241d081ed025618c431a817c8257))))) (q (q (q (ReplayFast.packedGroup 6 0x1824268877720a2029c08f882b035e1cac023823929ae29aa06bc72d130619e40b993ef0d160794093845701ad0a662f58733052f379c2c0809684ab19e4322901d0c0242847aa80970d5650fc0f58ad0834f1cb429e87b9092d015e21b81ed072a4b5497f8157090e09540d38a9c8087204c02b804317aa2ccc5b28ba11aee036c01a89d3052b2e3c13ec7130bf21fca021c043005e203c00d41a988ce109c61486068087015c13e8199106e061c09580e30236033405e821700a609c438987f313a6275c4e88cc30dc22464746894510ba35d478e86bd0d7e52bc41481a907ae190444e804283533c7418181871bae06a414c83be84fb00bc13e8285906e04aa13ec45d0cf2015c41b818701c6046c06680530e2617e43f989d313ae27444ec86e1128a301c6a28f1d009e029c783898f02c63fbc08f822f008e094407c81b10bd2077c26888b91f4a12cc43a405780ae00ba135c0e3019a02f40cd83df02c903fe38a87131605015e02b881301fe1b140a782ab1aee07dc1cf839d006a136c4d086070e2e366c407846881ff204c02b86450f8209ac0c380db0256038c06680bd00a609c438985f30fe6274c4eb89d10dc2251460380a7009e263c783816301fe047c0238a531ad63e9428186710a6211942be426b9026015c41b8bd5166608d65c78bb116ca1c4c2f9803512d9086600d80f38a7a277c788404b8006012c4048026816b180434186911fe63b9c2b189ca8097012c00181a50c0e1c8c1cf404b809600ba050c0a11f2501468fc81ed0496489c039885b262a30fa025c0031aee065c135804b00a203da03cc43703da092c1ca8a7080a3000c05a839d0b2219a415581a5029e180c0188035121a014423393871d66081c07c810b0496181c03c804f01e6297c42d86390c7601cc14a883280a3000c0a782ab006a25bc46c81a50062181c10c8079009e183435c86b700a2183c0f6824b20860e54075834f25fe04460398d37002902d600180b501ef1b14068c811002d02d601893490c02170400182ab034a053c3018303006a0f6c46c890d0c0e0864502839f120a23fc6168ca90eb2454423480d108ce109c7598deb1c5e0efc05a82350472059c429885f113223ac088827d008e0a5c13740d1899e4fbc142801509d2290417b836320ae03da025c003002e000c0d281f70d6635dc0cb826b029e0aac018860700960e742c8807910221b12025c60101a21b140d180bb03ca1a1421d804b0d5503463008607034a07dc359814f07b6302423384cf01a109ae0018125901e005a028c39f073a081c0518047225a45cc135826f07c20aec028404ba3f20be41f6804a800b001409242a7800a2052150c0050cc50a26002925a850300149ca427b800a227a13ac005183909c600294ca84af00141384043800a010a091c0050245090e0029202847f00146244231800a1ce2115c005104d0896002972483b700140ed421b800a5cb210bc005274d084e0028df68407001448741ff800a59d20fac0051a5d07be002890a829300140a441d5800a575a0e6c0051105071e00295a4838b00143ff41c3800a1fea0dec0050ff106ee00287f6836b00143f841a1800a1b8a0cdc0052745065e002868e832b0014a184191800a4fa20c7c0051d11062e002941c8313001470d4187800a290a0b2c00517b5058e0028b4a829f00141d0414d800a2de2095c0051661047e0028af6823700145cf40f5800a2f82071c00517a5036e0028be8819b00145c640bd800a2eba059c0051791029e0028b1480a700145b14003800a000c5e483b500a5015e322860100ba19e435586a7203a07ac2c18cfb09de029c2df4053800a014c001c05700061c1200ec00506060072001c0571012245c00140b1889e160c34840038006015c01880110fea00145bc880917b6290c359870708be029458a80b10fce16442cb8baf183a1a0c40685e116c6134477689e5079e268447f875b0eba359c654888714c61cfc1e240b1800a2c545bc845f14620072001c0571012245c002805710122f6c018801108be1fd43838b15282a000c4d089d32b7a17ac0588baf0d0633cc40685e101f22d8c26889d52cf62d2c3bb8c7e8007001458a880917b6290c22e87c10fea1acc38380a51046166c4ca86e10eba1d6c5c69151016656f46ad85f31096000c5d789ef13e227cc679880d109e21d41338a5701f22d8c0b480cd017902ce0028bdb148602944e8817f0fce0c8449383d9110e26fa057c5f300c9017630081c880af0014008805700ba02cc30a883717aa2c5c05788d91342274cade80db1762013c5c78d5b15f23fbc5a688a309ee355206dc5f3171d02be41b8035015d03460d180bb8f421f5c3ec858301b902ce01b805680bb245c02bc00500222cc45e9941517d2185441e805700ba00144088b6280bb001439d8b1500ba24344e9898f2b7a2d2c0588baf000a013c5c68fef1ab62bda058c005017501760028a43132a1b847c58f071bae14e41ec877280af00145f4883d107e1854347941500222f4c598921100624e8c02b8b6300ba180405889a113ce09c49f4809909a2450411985e100760bcc17b80f514021112058c00500ae01745b18bdb162a290c908859b132a1b843ad892706022d2c8a08af70162275c05940b1800a2f6c5e9875b1f16290c68a8c3104e2124409584ba80bb) (ReplayFast.packedGroup 6 0x2514618885d192e37146a080f90cd602fc5d086351872572406381ed1d9a2c5c1ca841f169902fe5ea8bb1171e136c3e080cf15f22c5c044c979008e08ec15f86ec80cb00b459980db17aa00dc0218b8f0e26019421d809f02422e8457c863521cd01960168bd50096010c01b8b8f0e262ccc06d8065174218d42c5827d0bf234e44e98af919861b848a081ed058a0b444288f5d0b4a2d3458b859d09560c041e68895064101965ea8b8f0e262ccc300806501b247e407882f917ba022435d8af9017e356c34b86a313ae40ec61887771c9e1b9a016c285008600b414b405183ca01e4125818500a1033e307807903da092c027922700a2167417c81e1002900b622e80370086012c36380cf035e10ec04f8121106e047c0c380e3019a029c08d8d5b01aa1c4c2c589d313b234e401686e11a8a18dc2558f9902b208ba090c68503ca182408e947f0d56075c2c2819f0541027e34281e50c02027c355914d21b1033e22e80370086012c3638837030e038c0668713019e046c2c5827d0bf2274c4eb89d919861b846188d4505a2048408f80d5005a12ac053822f008e3e6412881b102b3077c0ac8267117504868a0810790220642067c0e3019a1c4c2e0827501b2019440891f902ca0be4044811f017e356c34b89d71862393c6cd40bf891a122421b83a6811307b48f5859d0912005401d835480cb180406c8c451eca16e400a843909de0bdcb4280890ded00de01780bf0d8a053c155803512de243418181f71aee00dc02181e5073e033c1ce86690b22136c03285d70bd6028c07c8106819f053c01a890d060607dc6bb812103ee35dc30084cf035102fe01780370126012c05f8bd501b62ccc5b2803513a62e3c389827d1ab61fcc5d08af90bd617cc5d88685023a133c2f38b4d09de33ec5fc8343162d02fe142803708ba06bc021804b0d8e033c18180bf106e061c071811b0b160334389822d04fa17e483380bd13a61afc66182d102b220e408f415984fa27646a289d30dc20354016899f064612cc151887510f222e446681df045e087a05fc1e50b3620dc07180cd045a02f413a8685099e1aac0b191f905f202fc1e686530bc502fe066822d017a013c0538159131e047c48a89db1ab500de01b86c5005e010c155839f029e00d44b7890d060607dc6bb80bf05fe06041ce81218242181c0278eb91fde119a090c2ff029e081c39990fe817f010c155839f029e00d44b7890d060607dc6bb80bf073a19a42c884db00ca175c2f580a301f207b4083c607009e057c1ca8eb908cd02fe0258043017e005c078d1f90c021e8481d85830d2a005414180f10bc102fe30090a10b6e3d9462284c509de14841028016806f010c0838631006e036c09580e300a603341818713045a02f405f811b0b1609f42fc906713a61af435f8cc30dc216942d384b3113a3c1c05340bf8096010c083803701b604ac01791f905f2014c18180cd01c6061c090804f014e05a41e681b7023e356c2ff89d1180e263c0b180bf03360ecc0b240bf85f21e840b6903b017e12220dbc1ed1fde12240b1845b26961b4c1a14169814e18042cd80530606036c0ac811f1ab6274c3708323018e16ec2548215054e15dc3d0903a82b30c0c0c381311fde058c4c7890d0dc224647708dd7064638bc1078169036e408a090d1f905f24b4c3f08d3b0d2a13bc7f94037806e041c025883717aa2d940908b8f006a1c4c48689d3108a1fcc6ad827d16f617ac2f98af9174207b45d891f9009e2c5c6ea96ff169a03e46148159082a16d4aa986da846b2d6c3898b50820f010c0838039052e2f5411a80da852f20dc12ac0e3017a0334116c7130be624ac0324107805e00e4021804b020e2f5406d8a4716ca04845c7803507b61c4c48689a113a61fcc6ad827d0bd62be45d08f65188a29e412590a109de148400a8b4d28ea031c10282b7162e07c45ee8c290d7626742e884250459041e22e8043009620dc0c380e300a6033412a811b0b1609f42fc89d313a2276466186e1180e3514168804f014e263c0b18fef023e03540168047088e12cc083825084ab038c0668303030e180485085b71eca311467d84c50a4208140cd816504aa047c2ff83b3014d09563008f6501c629e40b18013014d08163d0874f051650ca067c83700a5010e40980cf0096010c01781a70035033e409802f019e036c5998b65006a274c10280cf0096010c06d8b3316ca00d44e9825517422e3c6d98b16840b2e3c57c8873162d033e1428043019e00ba06bc609052d033e025845d034e035c41b8187017a014c0b282050236085c0e180cd019e047c05380d5060621cc39589d313a2276469c86e11e1e21746a28e591f3245cc1b040cf906e012c06b80bd034e014c102811b019a070c10b830302ca061c0538db313a6274466186e11e1e3a34603885d1e3a3c1c361912d058218c432084b3057616a40b180cf1d6637ac429810d04722212160cda11b4e12cc0b542bb872a07b40dc8074840b012c102811f019a1cb497e80a704663afc3e142058c8a1cb40f6901d2b0a51d40dc867f1e2213b410291f684ab1914396901d0cfe3f8a06bc04b106e014c06b818b04a90a664e982c084ab012c06b8163019a1cb412a811b05320aec160cdb3014d0aee06686790f82275c4e889451976301c7598deb01f208cc04b85e923be)) (q (ReplayFast.packedGroup 6 0x3fc35d830317fd02d64228152810f002c016845f00962034043814d003a014c1e780b50f461cb442489830bb208cc42c813d107207440c4811f19e62434aa5811a816b002c22f80871012059405280e30d7602d408d858b02fe04b613e80cc816b021c071800b101a014c40481650d0600b46798601016a178406680f902c6134438989d5014d021e005880d005a117c052804b010e1e8c39688491306176442c81d1107233cc0ac408780162034341802d08be0294043812d29fe056400586830f4d04b6005880d08be029409681598e6621145b48b4f21fe2b8a096c0b50015021e005802d2b7600fe4228246805b002c12f8087005a002c22f804b007e02f409691bb01c504b6052801d10120594081c6bb019a01463898bfe807f002c0258a97010e00b4005845f007e0294404805114662f345d38b9716862c342f7863506022e146d9872b13a6419c3b0810280a302941748051033203fc3f989d313ae27444ec89c518622174183830114262cf4078cb3b16720ccc57e4051901202fa01fc087005a002c22f8809014a1f0405f803f014601445198ba716862e145778b0d06020414439872b008e2ffc4e889d90d861b04603885d1a8a0b1c030814115461e0a028c0a30d7603fc3f989d313ae274468a894518622174028859111aa271484083010cd62b7c59c8afd019f136c0444051814603fc3f989d91a8a281c4e88c0713ae30c44e98b7f167a2ba458385d1060256dc11e8a491ca2011c77187c30b323e341078c04807f012c043802d0016117c028919f007e2d6c3ce8b85161a00d4a1c403f8c1e3e9c12585371a4607b40288809017e029435d80ff007e12241e692cf00e6554c156846f106a519434a82e30b7251d411980c703e20c8c48288ff1862301c47686eb1d0616442cc85970ab6289c59e8b550a5a23ea05fcbcd146e2ea45a28b871c662c3c2f9841f0fe5021e0058809002e02fc005845f1012029406780870236059407180cd0b161aec0bf827c819f002c02581fb019d021e00580a51012117c40680bf0d06548c021808701e600b44118c8501e200d44e987f301fe2e145cb8db3161903c65ad86bb01e103ce341952300861cca043cb9915e217f404340f196a22d4c11a9066810f2d745cc80871b4503063468835002a1ddc0d78182817f012c0058683017e1804a9185e10086272c3d4868d1d26052a021c839058900b60058809002e00b4005804b00861e8c39696b30daa1e043eb404380160294016804305d22024406845f0182038c02981c302ca0c0c52480a6818302941748809101a01f433080c10606035487f8b971732292458240d595de2b6c5248af081832d6c5a98ae122462bfa03eccdd072a07b45f640438016110c453868313d900b60058809002e002c22f802d01822024052807d01c602f40b285910d7605fc02180a7019a21cc08f40c18096002c22187a30e5a49e4b5996392d1901f6005845f005a2024406833d014a208c3e08043014601f43f980ff15de2e144398b0c80fb028c4e989d713a200d4618885d16b62d445ae8ae116aa08d457f83df112e1aec2c8930303f9010e221860f049614dca97402d8886006e6d68020801700bc00d80db1666010c03e80f105d205645a68301174235dc5d885ef018218d4523800b075a012c01680f3162e2f745c7872b1b66419c4e986c30ec20d1200dc159008601f4078802d009603cc00d82e9106e061c09580bd0386046c0b180a702ca0c0433480cd0e5636cc83389d313ae274436086c319861b8449b8c0710ba0b44096941b048a44b44c4816b10a6221472e8239085a392413982cc8017002c017404d906e0352005c04b005a069c0ac804300fa03c400580db1aee2ccc5d08b1716ca00d44e98db3171d002e8cf82e9009a053c30182ab073e181c36282ff073a119c23483db084e18d42f6866911be05e4060896512063c84428800a809b0ba40cc8837030e04ac02980cd017a046c0538163009a05920acc02f00fa012c01681590882079439692fd049e231478841598e5a41448d896b3002a139c526412183da0e5497f812101260972090c72d20a244da06cc04f01b103c6078802e81b30364826872d20a2183c88e81e90dae01cc15787d881c31cb430792d31e223b04a6c82b101c2078c95040f18096010c016807d01e628d415340d981221cb4a508f1081ab036c0c58837017a047c803816280fb00bc025802d0432012c021802d017e033c03e80d501b62ccc5d08b8f0c6a162c57c8d390e562c5a06ac2850096033c34281e5012202fc396898301aa10e40908ce501e614a406c83a702f6489c2c295b5093220dc066811b014e047c2c5872b1a710366093845707e9035602580cf0e5a02fc41b80cd023617e42c58053060601f408f829901aa330c37096b10b5101f634281e50e5a260c30481210d564fbc03e40cf8e5a260c14f40bf8e5a260c14f86010e5a079434286ab0bc647e436b81d12aa501e6283861e80a3033c0278050806f2044234402d806e0344016802e80cb095406d4057824e112c1ae402d806e010c3e0802d17aa291c59980651762164405f81af162e1c545c7804f09b617cc3f989d713a2107c68a8945186221745a68c971b8a03e40448af900f2015a05fcbb10b22291c06d8bd5171e1c4c2f987f313a6275c4e88cc31a2a) (q (ReplayFast.packedGroup 6 0x220428881670c4d012600080e3017a1acc89f818710a600344a881c3042e016c0fc80490329016e0cd8165151e09dc287405989ba38d44128fb08097000400e80b301c61c1c3598007017a036c02984bd023e17dc3f989d713a230c442e913f0096164472a914f19b613740228c0d014d012e407826a804b0c242fb81050fe6274c4eb89d112a630c4603885d0b2a164c6158e6b058e109412087ef13fa1b9c61087890049007641b8bcb17aa1c1c0038bb1003a0aa45d085ef0fe6274cab491a2803b00040cb883717962f543838007176212f457c85f70fe6275c4e88d15128a30c442e801d00d1012633286ca803b00045d884bd15f217dc44b8c97000212f457c87c117622c5c0678b8e800f001c00e804901c6014c08d812d02c6038c06d89d1180e263c0534049800e20dc5ea8ba1052a000c41b8b65003a2d341848bcb17aa1c1c3598a47000e2e840cb89d313a226544a98c07009239e412089c111922e3c629876f23b101264eb8c31128a2f2c5ea86b31742274c50a8707148e1f042128423171e060c3ac929d010500d6108914b0102459200ec007003a038c02980db0166046c383802f107a0ae408f85fd0fe6275c618894513a6330c4ca89d10572047c05980e30d66036c0c380350b16027466d8953062203340ed81d500ce034c152805e806b000c15c811f0166038c35980db030e033410d81d5054a203c0cd825702ca026426a875b03e629cc464895922ca087200ec02f0092001c908883705722e845238b6515f217f43f989d313a2330c3b780690bfa162c31a8ed319b6032c00c400b800202a41c7838329a2245a003c001000e038c02980db0166029c0058163131e245401789db097a56f408f85ff0199002e0178011032d001e00092110b8200bc0cb8845106e210c00584bd16ca2c5c57c8011000e21cc5c74007969a0c245ea8bcb0d662c5c52389d313ae274477089531a2a30c4603876f0b32228c4cc8c290596156c21283c1110a2204023885318da001a008c0010c02484c267801127de10fc3408c45276e172432a822326ad004600080a9071e180490984a5294a01c42e482090075002e30086450b6e065c6228cfb00b9000e189800180160684000800b029e00cc404801c800300742298e41003a000c40684531012029422e800b00221b1c0da81bd006a061c07a804b0236016405e81c3014e1c9c00087f3023e0dec50c808c80b300d4025811b030e0074001880d001606f440481b500221b1c22980a508ba029c4de80010fbe047a025c00b006a03d40c3801d08a6000c40681bd060620240da8011014a117406680310e4a02f45ff85f30d821b0c3f989d313a227643708937180e21746a2804a806b0074421800b00b22eac40681bd08a600d44e98b890be60dca02cc01d0006203400581bd08a600d44e9884300622e245cd8db31621012e0538f070096047c44b8d6b06c2032402d404b814a02f42c8880d00a620240b2818703da183c0258a190c62058c02c86650c42187c2848a6280b31abc2a18563012a1ecca328701082a3762025d01d28ea56149fe824d1cf500c634186012692178476e8015188e548200ec00b032d000e0058031030e04ac07180f5032e00740528003017a3904025816300720332025c031014e04ac720800b032e029400180bd0b2200740718231143206d408f85f7149100e638685f300a21e143f940038016065c018812b01ea038c3868683101206d435d8003033a058c01c87f30bd6029c5fa823d00b100e634180a50256002c4eb817f1862162c1098e4f0235000e01880e30016065c40481b5101a06f434180a5025603d4386818708ba110cadd8835023e0e1400186c7014e000408d86010bc215c44e540318016065c421822b037600c401c89d3006a20340de403980162bcc6ad8b888063002c4218197014a06ec1158031175616447208b1114322d1c1808039007f202418c4039847a002c115871510862eac0cb890d1342274c50487f30b8a4cf49a04031801606ec1158843032e1824add8683101a06745a381bd006a2434588823d1d2e2822016c67925b1002e005802d1062002c73e802d8016100c01694d314060aaa016c00b033a00b41b2812103da00c497f860f0496013c0b0834f01d64144088402d801600b440480391cfa005a01cc02d08be002c0ce807d08063904501402d801600e415580fb005e00b401c839d03ee35dc155814f001606741b287c108060e7c027803f05fe012c01a80f6809716242f6871709b625044b789a11f6244b433988250dda08ec1308a6a807f07b497f860f04960d3c0b0801501d6160cb6f937c807300e4720800a805b002c01682ab0efa0aac005819d057203ea016c039001639f40ce82b9070a35e441b811e801700b412f800a805b00b400580a50096021c08187a30e5a2124b59823309a200fc06680bd0b22036408f815902c642ec0f740d98016117c0168087020600fc0a6880d00a60f3c4048165017a061c02588490466029406c81530236058c140818902f20cec48641598f4635cc1d5894f08a2057201fc00b009600fc0a9c7a32d661cb4070cd73129e590c22740d9809603841d280d88207021c005845f101202940a980bd02ca007408180e281cb1c4c0724153810e002c016845f10120294406884502921d8c5b58b4f16ce) (ReplayFast.packedGroup 6 0xa43e080a50292028c3f989d110ba275c6188945108a028c5b98b0116d62d9c571930309b6325c44b897880c3000402880290156001c34180610c02178400d921329fe05149324061800e00a40288809014a04e40a487330fe627646a28a0713a6330c4e88763108a1aec5b4822516ce2b8c2c585a70192169200dc0b1003501460148007101201f403080bf029204c400380a50d76020c05a87f313ae27446188c0710ba5124266859109b6325c6a0805101ca3714164866b062229da030c07d0052001c404808d0272052400380a501321fcc4e88c072a5a553c35d858b00c223b204cd54f0bf2044a03ec001000e00a40558809014a1124add8139029206643f989d3198601f44e8885d13ae30c44ec82e92a9e21143b18b0116d62d9c4e28311066501fe00083912412098c0768227048643e42de84c329b1018618483a28053016400080ab08ba001c40480a5005228cc5ad8bcd161a01fc577826916860c245c285ff10e6011c4e989d113b2301c42e8d4501022e5c00e8ba718de018408288970846199c04740819986162c326876100d501fe000839b03da052cafc848b294a4ff4a3295b50fa21b52014c00108ba001c40487c1014a208c040826900fe028c05f87f30d76275c4e889d9010634544a28c31180e21746a28a07005217440568099004a56dc47d8b07084a08f40238ad681332bf404c8b3c815b2b6c56f85cb15d101fe000800704d202040558809014a007434180f32a461fcc4e989d713a227646618d151862301c6a28a07017602b4067830900fe1aec4e2858b0b322df4a8d8415018101fe1848cc3161e2e1c5cc823d0c6a162c2d382d510a201fc3e1829301a60a7443b40cf96762d1459c86350b1616942d386bb019312ac069829b05b102b6573858b015902ee49b8cc3166a2d745708b5115fe2d4c35d823d0c6a162c2d285a7142a21443e182930c9a034c14e8492815b2b7c18480d481030004003880904d212f40218199017e1fcc35d89d313ae27444ec8cc3186201f404040ab876a001a050d3030659026644b80ce811b0004044860f0d064bac2f094ff19f5022600080ed2412098c159925681072cd45aa8b510b22039202ec6830c0233cc2f0805d125a0744272862901560282040c00110ba001c1348809014a010c17480bf11da27340408309062203c2040cb3501ca2d42021c001073607b4afc804280431804000921304d212f43418cf30b920ff417c8fab0b4200846af812927da27e2037c2690001017634186010bb237bc2f0402996722dfc0128ae4800f001c017401385da0a941374007832e00a406d805301c6029c037811b00ba00a4009800700de036c025825480df00040148007014e004c071801d097a019c05e80cd023e058c02dc591154d004e0cb802901b6014c0718007014e004c08d805b00bb058c4c7891513b604b202dc001000e00a402980130236038c054805d005a03344e48199017a085c037401381c6029c06d805b02c6004c4078164805300a40cb4063800218d488480c71da636842fe8bb105722be2014c063106e2d945238bd5000e2c5c38a8081174218d40148b4d011a2c5c5a6823d1742162c5c7804f04fa17e44e989d11986301c2d28e6b09521b6c07c820d010e1f0c57c402980c620dc0408ba10b1618d45ea8007162e1c543e08a47067a012c5d88b8f279a47f461c827d09b612ac4e989d713a234544a28c3110ba570c64b8e53298a19ac0568089005102060008837000e2c5c5238bd501022d3400e8bb1097a2e3c57c841f10e50206033800680c7065c41b8b65148e2f540038b170e2a02045a680631742020c046cbb10bde1fcc20f8b8e81072c5c11e83090e2a1f04523845d171e013c13e85f913ae274468a89451862301c6148e6b0846109407c808715f2020c3e14087800207b41cd860902bd020e14980fd008e0a7453781710ab615442814081800220dc0038bd500b62e8401680a900ba2ec41548b8f279a2724037c27d0c8e27448b486ca80db0004037806d03d60ffc100407d822a288a020c00101520e3c36585470a3215ac9f786170122010481a406780020e3c0548d811392131432a92330b7a151c04585130db64fbc1988487090a079406e4063800219144078063001a48cc11384c51156313492182f9056a09fc0338583002a19fc8dc4067a0760a44353400d80c6017c0338001098a130c369800c80cf000432286db0b7a32cc04585850a2e41a2031c0010c8a07ac1ff80ef035a16f4899834080bf48d4000405d80020e3c03781eb0c9652940dc93ee80b70004054838f1b0219144e484c52466151c16185bc80b303fc5c2872b1619012e000838f01520ae46e183af158a377409382a701761e8436987dd1c720372016c0010cf20e3c01680a9075e2b146e18ddd04520a3ca7d89c9232a00ee28b862e803b0004300921324ca01c44e483fd04520be45fc82b504b24f4c0318cb3007616d462287c50d55003604593d2800f00bc0008007003a038c02980db016602f43598707001a058c024811f097a085c07280cc809317dc4369386801b000400e80b301c61c1c3598007017a036c0298187071e012c08d821703861fcc4e989d713a2330c49b89ab12a630c465d885d19b60c4489f819701520164006885710a6254449480490cd2027441587930f0e)))) (q (q (ReplayFast.packedGroup 6 0x6fc268808103b6027406980c48103000404081c90c8e0a3c350924305f2363a06ac3b10197221453382eb047209dc45a409180021e8c2f585ff04f6047c97981190bb24d2432a80912cfd02fe3968029001a0a3c05f40c58436033405987c1030e047c06580a722ca25644ad8a5f10ea0a9477d406181f207640dc8864804b001c0308025005e04dc422872d0f465acc12380ad01c1030600181472375003e00085eb222a003a01fc177018a55643179639286e074cb274025800e009401f8197037a210c11881b5019e28ec5cd8003014a162c0a380c11f9a1d8418489bd0fe6274c49b864d1dc6254c53190fc819f1ccc3ef819881430284000403f8002000c03080c9000e003c01289bd0fe627646a28a0713a22174603803f032e06f442182310062051c5c48bd716222bcc06082891f9a1d840238869020a164418481410286174c6cb82c7031a27ea064c0010736183c2af403f804a00fa060c7690ebe2f5a012c001000e018439689710042009405ac83704d90096000800700c21cb405a8971004220dc58b8b8f174236cc2fc89d31986009405cc58b0171009639686d527ba009205cc8191b0d00863968849004202e205fc081011102ee0e98864804b1cb436a8029039e19fc0f280252b6a01ca05ac001000e01843968029209a013c921807301de442489980b10fe620dc4e88c0710ba02d442480b9ac7a094a05ac001001a4134921872d005201cc077913322122d945c78b17169a12f48fc87cb03d60c2457c85bd176206b466084c30b2238b40b7823309a202e2058c0010bd6079c007400d80024134921872d005201cc0779133001900ae39680290a7a3d14015406180c2245a056c7a3027a1762055c00103f609a43d186830bb2010ca91849b002a04a427592e50e0102861c784431cd20bf4937409980020e3c1af8cf50bd21104520408d80020e6c0ad81ed05ee0be40dc8487002a074433f81570d9603a4a70408980020e3c05486cb0cfe19ec5614081800219e41c780a90d5a07948288081026a529428a908e81034a4409d406180c22024017406184620184404880f0102066419787f313a6330c041c83700ef2e84ab48077176102060008061101211744078081106e12f45b28b8f162e2ec45a68af9014621cc2c88309020a011c4e889d9180e21746a282c7112e04fc0474081800e018403ec001071e36043cd84bd01520924a08903b27720a34039808b0a321d3a030c0611012203c41b8ba1171e2c5cab4858b1b6618d42fc8c7080c3001c008805180020144030865524850186000879b0c0201448fc82f920763e2434a815109d21782028c0010f3618049a490a10b6e3f243a782d70e024ad480a808b0a823e8c145403f814a065a01cc003028d00a69cd8000804b0a3c33f83a8804300043d1838f1ab231fc92881d326be462a009c00113062982003c0210052009405e80070026014c0d0811f0bee02942c880f501c61c3401c8163020a0c243f989d313a201444a94039800203d4071870d1cd22024119823f1912080a012c0210052047c0098053000e068400080cd0bfe03d4071870d014a202411f8165004a202406686830c0233cc2f080f903ba13440ec8213134e35147c780a6804b1fcc01289d7061230c40b18cdf040500a6009802101c6014c00381a101ea061c0528a190fbe03340b18029017900860098137007200840098007007e5a2c39987f313a627444ec885d1a8a281c421806080bb01740004061800202945e78b9b15e62e242c580611756389465394c480c300045cd80a510122f5c0408b4700bb0e3c73b8e6880a3301c42e85d4807f210c0038013143200840528bcf16be2e6c5a38b890b1609f4184803f13a500e6003880900260552010c013004204da014c309007100860008013000e06ec4218e7500362e2457985ff0fe627444ec8c071a8a00841c784431ab2234407c8d3103b2050c0238b108043006c5e78b5f168e2bcc5888309047a28b47358fbb1755006e25e80008027001c05288090052038c02981650d7600840a680a70e2a014408f80cd0026006c0e381cd122230c402e401b823e033402385ff01c61c540a6880902ca1f04052801b017a09c416787770f161e24030893f14d607044bb889680c3029405e859101c609c408f80cd0bfe1c5440481650d76315442e86eb032a371411982370cca03e40228363091e113c27885830aea08840d54013808e17fc38a86bb030e046c43989d313ae27446618d15128a004c19b40518052029c003802101c620240b286bb00a6029403080cd00fa058c0e68309011a01442fc811a80fb00040668715030e029422495bb105e046c05e80510fe60c444eb89d113b230c442e833280c300a407180a700420534003880902ca1aec02980a500c2058cac3858b0b22046c04680bc80c302cc38a880902ca061c05280892b76046c0e180bd2b7a01444e989d713b20c3c1888995198624dc61880a0804b046c3f9858b0fd90086000802901c6001c40481650d76014c052826902c60c24030811f014e008406685ff2ca2014400e80bc80430004053871504d2058c1848061023e20240b286bb030e1f040528823004a02f401080f300a10186000880902ca029425e8043014e070c028c3b7023500a6014805102921c544228b0080a3014403080071012) (ReplayFast.packedGroup 6 0x1b6579838d1621002e00580071aa220dc020402d82c60de408f400b805e0004005800706ca02a403c8081005a1cb4014806d00e656843eb86cb0f4a02ec828402d8102002c003836500f2022406d8bb1004a0aa45d08075005a0a1c3d2807712c22174536808d049e36746ef835e811b0004003836500ea1e94054808d01f2536481984e70a3e19942ba408d800201d43d281ed01520d7c76680df09ce023437c4089800e022441b804481130004040800b000e0d9403c80a900ea07b401681990f4a20dc08d80bd0cd202244b78fb1229e134407c86f91b3a1c0476680df0246023628f903b1c990226000811b0436001c1b28079017a00b417480750f4a025402781990152330c04485a91b4e031c31886cb26be36749dc408593a62744661885d0b860222040c00b000e0d9403c806700fa048a03cc0010572004404280930f4a13ac34081731b3a2a4404c400b801600ba030cb0d07122dc202ed21d0bde202c029c389160900f60a68389014d002e003800b007a011608f838d014d00f60058007007a01060b18377014d00f6000800b01c6001c1b280cd0e26036c25e81ed01520ae401680c502364bfc05e8217015e25344b7897302ca26546618c31014e011403689c900e2014c36a923300820a3421a87d10079014e00084a9098216a40638ecd24aa5362020c00124660102022c0cd01c6075412d81f48063000c661893712a6368481f8311061e072a005c007003e001c018800101520114005800706ca04c425e81ed05d24bfc02c819900a601b44e480710a5620dc5ea8a4716ca2c5c5d88b8f174218d402e85452b4248cc36d828d00c21f4421a8bdd0d7601bc03183311d9a01a63b0806880df258466180b711d901a635d84db01f25364a62909b269a123c4b7823b046e0c4467e85b080c3000425e8ba103da02a41c191eb0fba0cc43bb87a11d9a2f7407c83df1b32531202ec4db0d5a1994a57840f12de12a449b80790a8d014e0cc8059034620dc5ea8bb117962e3c5d080771eb6330c05b4045800e011400f4049800212f417b82f900460a3c04695490d9501160038365005a00c641b8024805b000405481ed25fe008c3568647051e490c17c815a804719ec073400b800e002c00fc8371aa1002e000800701520044011804b0346048c00587d705ee1e7c00f4025962e0e3457c4023802200b4034401f800257644324007800e00940298023014a00c405e801f0342117406685f30142058c18480a7008a047c0238873020a27444ec8c0710ba351416382ef112e023a022c001101203342f98045014e02840b1830901ea1c940b280a50b22061c1cd81ed0192046c3f98bff13a21b0c3608c0710ba0bbca0d80490216214c06a4049869640cc20a8665025e1ed441a4045814a16440ff81c50fe6274c4a983090142058a00fc023014a009401880bd0b22001c02987a3019a17cc022804910921cb4b59823309a201340c4891311e6394c33294ff106a13b400f92e4809b1e8c6b9894f08a20d4c0ae40498006202405280b303fe1c7c5ff8309028e058a022c0a7008a2124010824f23750116404816501664d4c03781628063001c01180a5004a014c0c3880902ca01140d080f508ba1a0c06680310fbe1c9408d80cf023e1fcc2c589d313ae27444ec8945180e35143a880b300ba058c18482d50c9a3b8c4278853116e029c023804901f204042f484d10a061f1c2bc80ca809305040a180d30365011601180071012009402987a3019a01140a680ad0bb20124424872d05ba3b0a024c0ad02c60c2405280b303fe1c7c02487f313a627444a98c070b162a647dd811a809317e4048811a808b001c0558023800200940298187000e065c01780db010202f406685f3008a00ac0b280a70e5601840b1818b0612008c0268669097a046c3f98bff13a21b0c3608cbb180e217418f882b048a506c72e8c0480470c2406680a70e56013c3968029017a17cc0c3800d051e085c3f9804913a6274408f89191e1e1934603885d011a3acc89683cd021a008a030c007032e0094029802f01b60204022802b054e02fa022c001000602f406685f3030e02cc38f87f313a627446618c07008a058c18480491d66047c08584bd0236085c10d89531b4e16a452f8193234d011600080bd019a17cc059871f0fe6274442e8cbb13ae34544e98cc3071e029c02780610212164433482ef229e336c7e180f90112047c02382bf0089022600084bd03da046c0ab80c703b5018600080a7071e02f406685f301661c7c3f989d91a8a274c6618089097a191408f8249008e27e4063844700c20502044c0bd0236022410d86311b4d020601280db005e065c02980070102058c0c5809d00560a9c00080cd014e1cac39680c501ae25c436b811f0fe6004c106804713ae134468a89450a064e4c137409d819a031418487c101b6061c059871f0fe6274c4eb89d11986251465d8c071bd63acc07c80d9014e013c11c8087023e10bc07e804701ba046c10d858b013a254c8b289b112b5037630085e30bca1994268882b0a06154453540d9816603342e08679012e17a413a860909a2046c08f821b037e029a062c0010bf217fc08d84bd023d020600080cd00220e3c08d80a70e5636cc4e989d7132a330c4a280810e5a260c04240818572029c0088733023e046c06680b30436)) (q (ReplayFast.packedGroup 6 0x40fcae183968017001400180110c0e004c00a82ff0c6a162c3628d7703ee007402584670ac20e7c0278427047a1c5c00082070e66011c1ba8e510266243446b8d8512a90006001800505fe18d42c581ed0c12000400586650d5651fc2c282a0803b000c00480050022181c009801505fe18d42c586c51aee07dc02584670ac20e7c0278427047a2094005820706ea3944737890d0aae1afc24e8cc307ba01aa005c009084e002c0f6808701f204748de82c5121a155c17b8953091a0f3424e4015805e000c008801303ee00541ce859100060e7c30380c900ce081c5538466802b0074008c02f000603440018005002607dc0d28d7700220bfc31a8015073a19a44ee839e802b000c303801300220bfc2c586c503ee06943598d77002a119c2b08427047a254c737890d06ea46f410380f9009e021a00ac003000a00240fb81a50c0e1c2c17f858b0c6a1acc3e082b9073e1cc43998207002a382c7e2831112ce1db44a28034802b000c17f839f0e665602008c0030d8a004c0fb81a50d6635dc00d820700220e742c886690c0e005423385612115005600181f7034a181c385801b073a081c3598089073e068c75690a48023000c00d82070d8a07dc0d286b31aee00442338561084e181c385823d1ca2244468a8c3113321ddc1cf81a31d0a09e2009c003024900260018602800b053c001c0050006029c39580cc80070014001880d0169001e01e805e800b000c4068197000e009408f8013023617f4018802d0fe6274442e89d71a2a0054022802f0e5a00a40038163023e036c001801f1022029c004817d017a260c36484390dae0334024820d08222a3400282e520a21f62022c007004a047c009811b0bfa00c401687f313ae30c406d8107000500c6009801500a600ba009c02f002a00c40cb80031022004a018c02f004a038c003811f002a000c053819700ce00740b180cd017a016c4094025802a001c41b802f032e00940228ba1021e1fcc4e98cc300622f5439680b9001100c641b8007002a000c0178025032e011408787f313a6330c5d08b17003e2be40048ed300c6031c5a68031047a08343e18b8e808b000c58b800715f20154408804480ab2e3c0338bd5003a17c2029c003003e001c0208053010601642108d10808b000c009ca35003e1cb4014904d00e600f4040805300261b241f1808502ea01b200cc60100ea118a00ac003101a00bc048808f031e0244047816500aa001c08f8015023617f405980030012162c05380451c1e3f6c4e989d7198625143ad875d0032058c04980411a22092403440198122005408d858b0f82001c08f85fd0166061c185830d003218dc445887522ce033202ac003003e0054003819700ae010421b805300f601bc0388d6d00a9015e04880e3011e036c00a811b000e00b409689d71862064200ac003101a065c001880d005e00240328091000e047c001880d01b6029c022805702c6033443980c513a2276442e8d45002a05f405e4015808e000c00f8601013e4d2400a859d03b2050c22380f9018e178c17990a080af000c02b807e80cb000c032880d005d0196001880d001202440478007023e036c0538065032230c44eb88730199019600380450022019203fc0070006007c020807f086e34444e382bc80af007c029804100fe10dc6888057138e0f2c04680c28127010403c4091922e023e40880028003079c000408d84160002045c4a5000102260548000810b026c0004083a2120002040d133000101fe9aa800080f7529400040778116000203ad213000101be19a800080db5c7c000406995220002030d3b900010176921800080b3370c0004055958a0002029c483000101264b88000808733d40004041871e000201ec0ef000100c619c8000803f0fac000400b87360002003c003101a00bc001880d032e000400580db0006001c1cd922307d60cd460b80df098237cc00481ed04ca121c2ce804108760b1412a400b832e0004003839b0006488c1f58335182e037c26080c7290a37cc02c81ed04ca16142ce848702f610ec28982c50a8e20dc3188bb11742354461c40099026000a003c003000e20340cb40078002000c003800904ca0102004c001000620340038265003d001e0008003290a0e6c1f5880d0012036c059811b009e0334003805503da056c2ce848708760b1405e8085009100260008003101a52141cd83eb009e0cbc00387f313a6330c0f6815b0b3a121c21d82c501060122003c001000652141f5819903da021c2ce811d0589000e0038031001200c40d08003000e00c40058bf3007a051c02c403d8002002c40480070062010c1b2808917e601b402e921d014a00f402986350b1604c409c8845022e1d8c50d8b6702a6018435d806f1da62144063925500d243e2036c44d0001010e001800700622fcc044800b028e01fa018c0010016001c0188045152a09a4421806c806300040058007011a001c03d8031108601d2018c1ed000e023c03d8077010217e400580a50c6a162c3f5808902620d9440480432376016408b837714262cf45a28b430d76136c0378ed30b4a031c2558ecd01f21a6484d8311016e0c3c11d88570f0600c203dc00100f6002a047c0c90111023603d80408113002c00388090245002e005819680a7014c5b4408196060ddc59c4077a9762c1203ad6cb168d) (q (ReplayFast.packedGroup 4 0x1400180410016001c17f80110c6a162c01380390f3635dc1cf873100f202241ce87d7207619a42f68da7081e2584268885d12663674380914f0c3e03e42838d111c99001e001800b00261cb48268029000e01cc006846b003247e41ce80150b22006c3d18849101a5acc362804d08ce495c03a800f0b7a081ca1689390cca53fa00dc00d005d0056009800b0e5a00a48fc904d00e6001c00a85bd0986012401f40158016004c408802a801b000c0058013209a1cb40148073000e003402e8607009e020404180b10042119c6bb80c9003247e40f58207073a16f40d6867d098605d436240138006097c0028003002606943ac8036802700bc00186070d8a35dc0098207002a119c00d839d014619f4008401b802a004c00d82a700a2002a00dc6010cf2191404b90a12a521aaa00ac0130016010403c824900c201dc00a807d054d0056044800b0c8a005421f93ef00461e94273851d0ae90056005804100f2010c03d916323c6074c01d40138006097c00d802e8023000c40780268017000c12f8003002e20440178003002635dc005839d0cd2181c00a82ff0b161b140fb8011073e17b40c0871709b624944bd89e9046608f44158467082a022a008c005000619a431a858b0f221e4c1cf85ed03021c5c26d896f12e6103c49b8c310956) (ReplayFast.packedGroup 3 0x8005000600cc40481970003002c00080c1005e000c00b8001001620440d340018006097c01780050006003400382ff002218d42c5800b004e20243cd8d77073e1cc4000839d0bda19a47e2840f12c21344499861f0a0e1d3c16b87008003001400180091036001c0138731001a20246bb81a50eda1dbc23382ff002218d42c588110d8a158400087331f8a407c4b086b70d7232a45318e2e8003000c006802700161e6c40885610d8a013c4048d7708ce004400380870002047411982c50f5e1c0495f941105161614940400d801a002c01c802e801b))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462271 : (runProg 6 (evenMask 217) (s2462271,get4 s2462271 0) p2462271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h54 h58 h59 h64 h84 h100 h112 h122 h123 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462271 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u125 (R u121 Z3132 121) 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z3900,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1520,(R u112 Z2250 112)⟩,⟨⟨(R u7 Z296 7),Z3382,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z3968,Z1032,Z1032⟩,Z1630,(R u112 Z2413 112)⟩,⟨⟨Z480,Z3564,Z480,Z480⟩,⟨(R u57 Z1220 57),(R Z4035 u84 84),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1823,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z630 u69 69),Z3741,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1389,(R Z4104 u100 100),Z1389,Z1389⟩,Z2040,Z2811⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3210 u118 118) u122 122) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z870,(R Z3916 u100 100),Z870,Z870⟩,Z1541,(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3433,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3984,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u65 Z1670 65),(R u112 Z2474 112)⟩,⟨⟨Z512,Z3596,Z512,Z512⟩,⟨(R Z1291 u58 58),Z4052,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1900 u69 69),Z2662⟩,⟨⟨(R u70 Z670 70),Z3786,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1420,Z4122,Z1420,Z1420⟩,Z2126,Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3273 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z3934,Z913,Z913⟩,Z1566,(R Z2353 u48 48)⟩,⟨⟨(R u65 Z399 65),Z3479,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z4002,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1725,(R u57 Z2505 57)⟩,⟨⟨Z551,Z3653,Z551,Z551⟩,⟨Z1330,Z4070,Z1330,Z1330⟩,(R u70 Z1944 70),(R u54 Z2706 54)⟩,⟨⟨Z709,Z3830,Z709,Z709⟩,⟨(R Z1451 u61 61),Z4147,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2170,Z2859⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3327,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z959,Z3950,Z959,Z959⟩,Z1595,Z2374⟩,⟨⟨Z451,Z3515,Z451,Z451⟩,⟨(R u71 Z1156 71),Z4018,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1768,Z2597⟩,⟨⟨Z579,Z3707,Z579,Z579⟩,⟨(R Z1373 u123 123),Z4087,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1988 71),(R u54 Z2762 54)⟩,⟨⟨(R u112 Z769 112),Z3875,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1492,Z4163,Z1492,Z1492⟩,(R (R Z2217 u105 105) u123 123),(R (R Z2911 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3142 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3904,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,(R u112 Z2256 112)⟩,⟨⟨(R u71 Z303 71),Z3388,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z3972,Z1041,Z1041⟩,(R Z1637 u128 128),(R u112 Z2418 112)⟩,⟨⟨Z487,Z3570,Z487,Z487⟩,⟨(R u57 Z1229 57),(R Z4039 u84 84),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,Z2650⟩,⟨⟨(R u6 Z641 6),Z3754,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1393,(R Z4109 u100 100),Z1393,Z1393⟩,(R u57 Z2067 57),Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u64 Z3221 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3920,Z889,Z889⟩,Z1549,(R u125 Z2305 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3439,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z3988,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,(R u112 Z2483 112)⟩,⟨⟨Z521,Z3606,Z521,Z521⟩,⟨(R Z1295 u58 58),Z4057,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1904 u69 69),Z2666⟩,⟨⟨(R u70 Z677 70),Z3792,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1426 u84 84),Z4127,(R Z1426 u84 84),(R Z1426 u84 84)⟩,(R Z2141 u58 58),Z2840⟩⟩,⟨⟨⟨Z162,(R u64 Z3282 64),Z162,Z162⟩,⟨Z924,Z3938,Z924,Z924⟩,Z1571,(R u112 Z2358 112)⟩,⟨⟨Z424,Z3488,Z424,Z424⟩,⟨(R u7 Z1129 7),Z4006,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1742 u100 100),(R u54 Z2547 54)⟩,⟨⟨Z556,Z3660,Z556,Z556⟩,⟨(R Z1344 u59 59),Z4074,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1958,Z2713⟩,⟨⟨(R u71 Z721 71),Z3839,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u125 Z1470 125),Z4151,(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2183,(R u64 (R u54 Z2870 54) 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3337,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z974,Z3954,Z974,Z974⟩,(R u64 Z1603 64),Z2394⟩,⟨⟨Z459,Z3522,Z459,Z459⟩,⟨Z1168,Z4022,Z1168,Z1168⟩,Z1786,(R Z2616 u59 59)⟩,⟨⟨Z599,Z3713,Z599,Z599⟩,⟨Z1377,Z4091,Z1377,Z1377⟩,(R u71 Z1997 71),(R u54 Z2767 54)⟩,⟨⟨(R u112 Z778 112),Z3883,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1505,Z4167,Z1505,Z1505⟩,(R (R Z2222 u105 105) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3908,Z849,Z849⟩,Z1531,Z2265⟩,⟨⟨(R u71 Z311 71),Z3412,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z3976,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1644 1),Z2434⟩,⟨⟨Z496,Z3577,Z496,Z496⟩,⟨(R u57 Z1235 57),(R Z4044 u84 84),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),Z2654⟩,⟨⟨(R u6 Z650 6),Z3774,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1404,Z4113,Z1404,Z1404⟩,(R u57 Z2076 57),Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 Z3253 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z897 u84 84),Z3926,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1555,Z2329⟩,⟨⟨(R u1 Z376 1),Z3446,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),(R Z3992 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1701,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z527,Z3619,Z527,Z527⟩,⟨Z1312,Z4061,Z1312,Z1312⟩,(R u6 Z1918 6),Z2678⟩,⟨⟨(R u7 Z691 7),Z3810,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1431,Z4131,Z1431,Z1431⟩,Z2156,Z2845⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3318,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z942,Z3942,Z942,Z942⟩,Z1579,Z2363⟩,⟨⟨Z433,Z3500,Z433,Z433⟩,⟨(R u71 Z1142 71),Z4010,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,(R Z2565 u58 58)⟩,⟨⟨Z565,Z3670,Z565,Z565⟩,⟨(R Z1348 u59 59),(R Z4078 u100 100),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1968 7),(R u54 Z2754 54)⟩,⟨⟨(R u71 Z729 71),Z3858,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1483,Z4155,Z1483,Z1483⟩,(R Z2193 u59 59),Z2892⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3352,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z3958,Z1004,Z1004⟩,Z1615,Z2399⟩,⟨⟨Z468,Z3540,Z468,Z468⟩,⟨Z1187,Z4027,Z1187,Z1187⟩,(R Z1796 u100 100),Z2626⟩,⟨⟨Z609,Z3719,Z609,Z609⟩,⟨Z1381,Z4096,Z1381,Z1381⟩,(R u71 Z2003 71),(R u54 Z2776 54)⟩,⟨⟨Z792,Z3888,Z792,Z792⟩,Z1511,Z2227,(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R u54 Z3172 54) 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3912,Z860,Z860⟩,Z1536,Z2280⟩,⟨⟨Z315,Z3424,Z315,Z315⟩,⟨(R u6 Z1063 6),Z3980,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),(R u112 Z2466 112)⟩,⟨⟨Z504,Z3591,Z504,Z504⟩,⟨Z1274,Z4048,Z1274,Z1274⟩,Z1884,Z2658⟩,⟨⟨(R u70 Z661 70),Z3780,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1411,Z4118,Z1411,Z1411⟩,(R u57 Z2083 57),Z2831⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u64 Z3266 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z3930,Z903,Z903⟩,Z1562,Z2337⟩,⟨⟨(R u1 Z385 1),Z3470,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1113 7),Z3996,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1710,(R u57 Z2497 57)⟩,⟨⟨Z534,Z3641,Z534,Z534⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4065 u100 100),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u54 (R u6 Z1924 6) 54),(R (R Z2698 u84 84) u100 100)⟩,⟨⟨(R u7 Z701 7),Z3820,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1440,Z4136,Z1440,Z1440⟩,(R (R Z2166 u105 105) u122 122),Z2854⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3322,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z950,(R Z3946 u84 84),Z950,Z950⟩,Z1584,(R u112 Z2368 112)⟩,⟨⟨Z442,Z3509,Z442,Z442⟩,⟨(R u71 Z1150 71),Z4014,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z575,Z3689,Z575,Z575⟩,⟨Z1365,Z4083,Z1365,Z1365⟩,(R u7 Z1976 7),(R u54 Z2758 54)⟩,⟨⟨Z739,Z3863,Z739,Z739⟩,⟨Z1487,Z4159,Z1487,Z1487⟩,Z2201,(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3375,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,Z3962,Z1022,Z1022⟩,Z1621,(R u112 Z2409 112)⟩,⟨⟨Z474,Z3547,Z474,Z474⟩,⟨Z1204,Z4031,Z1204,Z1204⟩,Z1814,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z618,Z3733,Z618,Z618⟩,⟨Z1385,Z4100,Z1385,Z1385⟩,Z2017,Z2807⟩,⟨⟨(R u1 Z802 1),Z3896,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1516,Z2237,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z814,Z3901,Z814,Z814⟩,Z1522,Z2252⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3384,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z3969,Z1034,Z1034⟩,Z1634,(R u112 Z2414 112)⟩,⟨⟨Z481,Z3566,Z481,Z481⟩,⟨(R u57 Z1223 57),(R (R Z4036 u84 84) u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1824,Z2647⟩,⟨⟨Z633,Z3743,Z633,Z633⟩,⟨Z1390,(R Z4106 u100 100),Z1390,Z1390⟩,(R u112 Z2045 112),Z2812⟩⟩,⟨⟨⟨Z35,Z3211,Z35,Z35⟩,⟨Z876,Z3917,Z876,Z876⟩,Z1545,(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3434,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z3985,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),(R u112 Z2476 112)⟩,⟨⟨Z513,Z3598,Z513,Z513⟩,⟨(R Z1292 u58 58),Z4053,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1901 u69 69),Z2663⟩,⟨⟨(R u70 Z673 70),Z3787,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1422 u84 84),Z4123,(R Z1422 u84 84),(R Z1422 u84 84)⟩,Z2132,Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u64 Z3275 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z3935,Z916,Z916⟩,Z1567,(R Z2355 u48 48)⟩,⟨⟨(R u65 Z405 65),Z3481,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z4003,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1727,(R u57 Z2506 57)⟩,⟨⟨Z552,Z3654,Z552,Z552⟩,⟨Z1334,Z4071,Z1334,Z1334⟩,(R u70 Z1946 70),(R u54 Z2707 54)⟩,⟨⟨(R u71 Z714 71),Z3833,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1452 u61 61),Z4148,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2177,(R u64 (R u54 Z2861 54) 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3328,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z965,Z3951,Z965,Z965⟩,(R u64 Z1596 64),Z2380⟩,⟨⟨Z453,Z3517,Z453,Z453⟩,⟨Z1158,Z4019,Z1158,Z1158⟩,Z1772,Z2607⟩,⟨⟨Z580,Z3708,Z580,Z580⟩,⟨(R (R Z1374 u89 89) u123 123),Z4088,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1991 71),(R u54 Z2764 54)⟩,⟨⟨(R u112 Z772 112),Z3880,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1494,Z4164,Z1494,Z1494⟩,(R (R Z2219 u105 105) u123 123),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3143 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z3905 u84 84),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1528,Z2259⟩,⟨⟨(R u71 Z308 71),Z3390,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z3973,Z1043,Z1043⟩,(R Z1638 u128 128),Z2421⟩,⟨⟨Z490,Z3572,Z490,Z490⟩,⟨(R u57 Z1231 57),(R Z4041 u84 84),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1866,Z2651⟩,⟨⟨(R u6 Z642 6),Z3756,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1394,(R Z4110 u100 100),Z1394,Z1394⟩,(R u57 Z2070 57),Z2819⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z892 u84 84),Z3921,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1550,(R u125 Z2312 125)⟩,⟨⟨Z368,Z3441,Z368,Z368⟩,⟨(R u70 Z1089 70),Z3989,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1695,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z522,Z3610,Z522,Z522⟩,⟨Z1306,Z4058,Z1306,Z1306⟩,Z1905,Z2667⟩,⟨⟨(R u70 Z679 70),Z3803,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1427 u84 84),Z4128,(R Z1427 u84 84),(R Z1427 u84 84)⟩,(R Z2142 u58 58),Z2841⟩⟩,⟨⟨⟨Z163,(R u64 (R Z3288 u48 48) 64),Z163,Z163⟩,⟨Z935,Z3939,Z935,Z935⟩,Z1572,(R u112 Z2359 112)⟩,⟨⟨Z425,Z3491,Z425,Z425⟩,⟨(R u7 Z1130 7),Z4007,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1743 u100 100),(R u54 Z2548 54)⟩,⟨⟨Z557,Z3661,Z557,Z557⟩,⟨(R Z1345 u59 59),Z4075,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1962 7),Z2719⟩,⟨⟨(R u71 Z723 71),Z3840,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1475 u89 89),Z4152,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2185,(R u64 (R u54 Z2873 54) 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3339,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z975,(R Z3955 u100 100),Z975,Z975⟩,(R u64 Z1607 64),Z2395⟩,⟨⟨Z460,Z3524,Z460,Z460⟩,⟨Z1170,Z4023,Z1170,Z1170⟩,Z1789,(R Z2618 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3715,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1378,Z4092,Z1378,Z1378⟩,(R u71 Z1999 71),(R u54 Z2768 54)⟩,⟨⟨(R u112 Z781 112),Z3884,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1508,Z2223,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3909,Z854,Z854⟩,Z1532,(R u112 Z2268 112)⟩,⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z3977,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1647 1),(R u112 Z2462 112)⟩,⟨⟨Z500,Z3578,Z500,Z500⟩,⟨Z1269,(R Z4045 u84 84),Z1269,Z1269⟩,Z1879,Z2655⟩,⟨⟨(R u6 Z651 6),Z3775,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1405,Z4114,Z1405,Z1405⟩,(R u57 Z2078 57),Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3257,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3927,Z898,Z898⟩,Z1558,Z2334⟩,⟨⟨(R u1 Z377 1),Z3451,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1100 70),Z3993,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1704,(R u57 Z2490 57)⟩,⟨⟨Z529,Z3620,Z529,Z529⟩,⟨(R (R Z1317 u89 89) u122 122),Z4062,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1920 6),Z2684⟩,⟨⟨(R u7 Z694 7),Z3813,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1434,Z4133,Z1434,Z1434⟩,Z2158,Z2849⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3319,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z945 u84 84),Z3943,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1581,Z2365⟩,⟨⟨Z434,Z3501,Z434,Z434⟩,⟨(R u71 Z1144 71),Z4011,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1748,Z2583⟩,⟨⟨Z566,Z3680,Z566,Z566⟩,⟨Z1353,Z4079,Z1353,Z1353⟩,(R u7 Z1971 7),(R u54 Z2755 54)⟩,⟨⟨(R u71 Z730 71),Z3859,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1484,Z4156,Z1484,Z1484⟩,(R Z2194 u59 59),Z2895⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3353,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1008,Z3959,Z1008,Z1008⟩,Z1616,Z2401⟩,⟨⟨Z469,Z3543,Z469,Z469⟩,⟨Z1191,Z4028,Z1191,Z1191⟩,(R Z1797 u100 100),Z2627⟩,⟨⟨Z610,Z3721,Z610,Z610⟩,⟨Z1382,Z4097,Z1382,Z1382⟩,(R u71 Z2004 71),(R u54 Z2777 54)⟩,⟨⟨(R u1 Z795 1),Z3889,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2231,(R (R Z3076 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 (R u54 Z3173 54) 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3913,Z863,Z863⟩,Z1537,Z2285⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3425,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z3981 u84 84),(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u1 Z1658 1),(R u112 Z2468 112)⟩,⟨⟨Z506,Z3593,Z506,Z506⟩,⟨Z1277,Z4049,Z1277,Z1277⟩,Z1886,Z2659⟩,⟨⟨(R u70 Z664 70),Z3782,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1413,Z4119,Z1413,Z1413⟩,Z2117,Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u64 Z3268 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3931,Z905,Z905⟩,Z1563,Z2339⟩,⟨⟨(R u1 Z386 1),Z3471,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1116 7),Z3997,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1715,(R u57 Z2499 57)⟩,⟨⟨Z537,Z3644,Z537,Z537⟩,⟨(R Z1321 u122 122),Z4066,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u54 (R u6 Z1925 6) 54),Z2700⟩,⟨⟨(R u7 Z703 7),Z3823,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1442,Z4137,Z1442,Z1442⟩,(R (R Z2167 u105 105) u122 122),Z2855⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3323,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z953,Z3947,Z953,Z953⟩,Z1586,(R u112 Z2369 112)⟩,⟨⟨Z443,Z3510,Z443,Z443⟩,⟨(R u71 Z1152 71),(R Z4015 u84 84),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z576,Z3690,Z576,Z576⟩,⟨(R (R Z1370 u89 89) u123 123),Z4084,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1977 7),(R u54 Z2759 54)⟩,⟨⟨Z745,Z3864,Z745,Z745⟩,⟨Z1488,Z4160,Z1488,Z1488⟩,Z2203,(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3376,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1025 u5 5),Z3965,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1624,(R u112 Z2410 112)⟩,⟨⟨Z475,Z3548,Z475,Z475⟩,⟨(R Z1210 u84 84),(R Z4032 u84 84),(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1820,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z619,Z3735,Z619,Z619⟩,⟨Z1386,Z4101,Z1386,Z1386⟩,Z2023,Z2808⟩,⟨⟨(R u1 Z804 1),Z3897,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,Z2238,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z3902,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1523,Z2253⟩,⟨⟨(R u71 Z301 71),Z3385,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z3970,Z1035,Z1035⟩,(R Z1635 u128 128),(R u112 Z2415 112)⟩,⟨⟨Z484,Z3568,Z484,Z484⟩,⟨(R u57 Z1225 57),(R Z4037 u84 84),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1825,Z2648⟩,⟨⟨(R u6 Z635 6),Z3746,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1391,(R Z4107 u100 100),Z1391,Z1391⟩,(R u112 Z2051 112),Z2813⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3219 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3918,Z878,Z878⟩,Z1546,(R Z2301 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3436,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3986,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u65 Z1679 65),(R u112 Z2479 112)⟩,⟨⟨Z516,Z3599,Z516,Z516⟩,⟨(R Z1293 u58 58),Z4054,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1902 u69 69),Z2664⟩,⟨⟨(R u70 Z674 70),Z3789,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1423 u84 84),Z4125,(R Z1423 u84 84),(R Z1423 u84 84)⟩,(R Z2138 u58 58),Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u64 Z3277 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z3936,Z919,Z919⟩,Z1569,(R u112 Z2356 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3483,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1126 7),Z4004,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1736,Z2511⟩,⟨⟨Z553,Z3656,Z553,Z553⟩,⟨Z1336,Z4072,Z1336,Z1336⟩,(R u70 Z1949 70),(R u54 Z2710 54)⟩,⟨⟨(R u71 Z717 71),Z3835,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1453 u61 61),Z4149,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2179,(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3331,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z3952,Z972,Z972⟩,(R u64 Z1597 64),Z2382⟩,⟨⟨Z454,Z3519,Z454,Z454⟩,⟨Z1163,(R Z4020 u100 100),Z1163,Z1163⟩,Z1783,Z2610⟩,⟨⟨Z590,Z3710,Z590,Z590⟩,⟨Z1375,Z4089,Z1375,Z1375⟩,(R u71 Z1993 71),(R u54 Z2765 54)⟩,⟨⟨(R u112 Z775 112),Z3881,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1497,Z4165,Z1497,Z1497⟩,(R (R Z2220 u105 105) u123 123),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3144 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,(R Z3906 u84 84),Z845,Z845⟩,Z1529,(R u112 Z2261 112)⟩,⟨⟨(R u71 Z309 71),Z3403,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z3974,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1639 u128 128),Z2425⟩,⟨⟨Z493,Z3574,Z493,Z493⟩,⟨(R u57 Z1232 57),(R Z4042 u84 84),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1869,Z2652⟩,⟨⟨(R u6 Z644 6),Z3757,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1395,(R Z4111 u100 100),Z1395,Z1395⟩,(R u57 Z2072 57),Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 Z3251 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z894 u84 84),Z3922,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1552,(R u125 Z2316 125)⟩,⟨⟨(R u1 Z370 1),Z3443,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z3990,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1696,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z524,Z3613,Z524,Z524⟩,⟨Z1307,Z4059,Z1307,Z1307⟩,(R u6 Z1909 6),Z2674⟩,⟨⟨Z682,Z3805,Z682,Z682⟩,⟨Z1428,Z4129,Z1428,Z1428⟩,(R Z2143 u58 58),Z2843⟩⟩,⟨⟨⟨Z164,(R u64 (R Z3290 u48 48) 64),Z164,Z164⟩,⟨Z937,Z3940,Z937,Z937⟩,Z1573,Z2360⟩,⟨⟨Z427,Z3495,Z427,Z427⟩,⟨Z1132,Z4008,Z1132,Z1132⟩,Z1744,Z2557⟩,⟨⟨Z559,Z3663,Z559,Z559⟩,⟨(R Z1346 u59 59),Z4076,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1965 7),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3841,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1481,Z4153,Z1481,Z1481⟩,Z2188,(R u64 (R u54 Z2874 54) 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3341,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z976,(R Z3956 u100 100),Z976,Z976⟩,Z1608,Z2396⟩,⟨⟨Z463,Z3536,Z463,Z463⟩,⟨Z1174,Z4025,Z1174,Z1174⟩,(R Z1794 u100 100),(R Z2619 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3716,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1379,Z4093,Z1379,Z1379⟩,(R u71 Z2000 71),(R u54 Z2770 54)⟩,⟨⟨(R u112 Z784 112),Z3885,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1509,Z2225,(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 Z3155 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3910,Z856,Z856⟩,Z1534,(R Z2273 u100 100)⟩,⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z3978,Z1057,Z1057⟩,(R u1 Z1649 1),(R u112 Z2463 112)⟩,⟨⟨Z501,Z3579,Z501,Z501⟩,⟨Z1271,(R Z4046 u84 84),Z1271,Z1271⟩,Z1880,Z2656⟩,⟨⟨(R u6 Z653 6),Z3776,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1407,Z4116,Z1407,Z1407⟩,(R u57 Z2080 57),Z2829⟩⟩,⟨⟨⟨Z88,(R (R Z3262 u123 123) u128 128),Z88,Z88⟩,⟨Z900,Z3928,Z900,Z900⟩,Z1559,Z2335⟩,⟨⟨(R u1 Z379 1),Z3467,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1105 u118 118),Z3994,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1705,(R u57 Z2493 57)⟩,⟨⟨Z531,Z3627,Z531,Z531⟩,⟨(R (R Z1318 u89 89) u122 122),Z4063,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2696 u84 84) u100 100)⟩,⟨⟨(R u7 Z695 7),Z3816,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1436,Z4134,Z1436,Z1436⟩,Z2161,Z2850⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3320,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z947 u84 84),Z3944,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1582,(R u112 Z2366 112)⟩,⟨⟨Z437,Z3503,Z437,Z437⟩,⟨(R u71 Z1146 71),Z4012,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1749,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z572,Z3683,Z572,Z572⟩,⟨Z1354,Z4080,Z1354,Z1354⟩,(R u7 Z1973 7),(R u54 Z2756 54)⟩,⟨⟨(R u71 Z732 71),Z3861,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1485,Z4157,Z1485,Z1485⟩,(R Z2195 u59 59),Z2904⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3372,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z3960,Z1013,Z1013⟩,Z1618,(R Z2404 u48 48)⟩,⟨⟨Z471,Z3545,Z471,Z471⟩,⟨Z1193,Z4029,Z1193,Z1193⟩,Z1803,Z2630⟩,⟨⟨Z612,Z3722,Z612,Z612⟩,⟨Z1383,Z4098,Z1383,Z1383⟩,Z2005,(R u54 Z2779 54)⟩,⟨⟨(R u1 Z798 1),Z3891,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2232,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u54 Z3178 54),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3914,Z866,Z866⟩,Z1538,Z2291⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3427,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),(R Z3982 u84 84),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1659 1),(R u112 Z2470 112)⟩,⟨⟨Z507,Z3594,Z507,Z507⟩,⟨Z1283,Z4050,Z1283,Z1283⟩,Z1889,Z2660⟩,⟨⟨(R u70 Z667 70),Z3783,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1414,Z4120,Z1414,Z1414⟩,Z2118,Z2834⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3269 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z3932,Z907,Z907⟩,Z1564,Z2346⟩,⟨⟨Z391,Z3472,Z391,Z391⟩,⟨(R u7 Z1118 7),Z3998,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1716,(R u57 Z2502 57)⟩,⟨⟨Z548,Z3645,Z548,Z548⟩,⟨Z1322,Z4067,Z1322,Z1322⟩,(R u70 Z1938 70),(R u54 Z2703 54)⟩,⟨⟨(R u7 Z704 7),Z3824,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1445,Z4138,Z1445,Z1445⟩,(R (R Z2168 u105 105) u122 122),Z2856⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3324,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z954,Z3948,Z954,Z954⟩,Z1587,(R u112 Z2371 112)⟩,⟨⟨Z446,Z3512,Z446,Z446⟩,⟨(R u71 Z1153 71),Z4016,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1760,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z577,Z3691,Z577,Z577⟩,⟨(R (R Z1371 u89 89) u123 123),Z4085,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1978 7),(R u54 Z2760 54)⟩,⟨⟨Z751,Z3866,Z751,Z751⟩,⟨Z1490,Z4161,Z1490,Z1490⟩,Z2205,(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3378,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1027 u5 5),Z3966,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1625,(R u112 Z2411 112)⟩,⟨⟨Z477,Z3550,Z477,Z477⟩,⟨(R Z1212 u84 84),(R Z4033 u84 84),(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1821,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3737,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1387,(R Z4102 u100 100),Z1387,Z1387⟩,(R Z2035 u48 48),Z2809⟩,⟨⟨(R u1 Z806 1),Z3898,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1518,Z2239,(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3903,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,(R u112 Z2255 112)⟩,⟨⟨(R u71 Z302 71),Z3386,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z3971,Z1037,Z1037⟩,(R Z1636 u128 128),(R u112 Z2416 112)⟩,⟨⟨Z486,Z3569,Z486,Z486⟩,⟨(R u57 Z1226 57),(R Z4038 u84 84),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1852,Z2649⟩,⟨⟨(R u6 Z638 6),Z3749,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1392,(R Z4108 u100 100),Z1392,Z1392⟩,(R Z2060 u100 100),Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u64 Z3220 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z3919,Z880,Z880⟩,Z1547,(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3437,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3987,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R (R Z1687 u105 105) u113 113),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z519,Z3602,Z519,Z519⟩,⟨(R Z1294 u58 58),Z4056,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1903 u69 69),Z2665⟩,⟨⟨(R u70 Z676 70),Z3791,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1425 u84 84),Z4126,(R Z1425 u84 84),(R Z1425 u84 84)⟩,(R Z2140 u58 58),Z2839⟩⟩,⟨⟨⟨Z161,(R u64 Z3279 64),Z161,Z161⟩,⟨Z921,Z3937,Z921,Z921⟩,Z1570,(R u112 Z2357 112)⟩,⟨⟨Z421,Z3486,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4005,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1741 u100 100),Z2541⟩,⟨⟨Z554,Z3658,Z554,Z554⟩,⟨Z1339,Z4073,Z1339,Z1339⟩,(R Z1952 u118 118),Z2712⟩,⟨⟨(R u71 Z720 71),Z3837,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1454 u61 61),Z4150,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2181,(R u64 Z2867 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3335,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z973,Z3953,Z973,Z973⟩,Z1601,Z2393⟩,⟨⟨Z457,Z3521,Z457,Z457⟩,⟨Z1164,Z4021,Z1164,Z1164⟩,Z1784,(R Z2615 u59 59)⟩,⟨⟨Z596,Z3712,Z596,Z596⟩,⟨Z1376,(R Z4090 u100 100),Z1376,Z1376⟩,(R u71 Z1994 71),(R u54 Z2766 54)⟩,⟨⟨Z777,Z3882,Z777,Z777⟩,⟨Z1500,Z4166,Z1500,Z1500⟩,(R Z2221 u123 123),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3907,Z847,Z847⟩,Z1530,(R u112 Z2262 112)⟩,⟨⟨(R u71 Z310 71),Z3408,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z3975,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,Z2427⟩,⟨⟨Z495,Z3575,Z495,Z495⟩,⟨(R u57 Z1234 57),(R Z4043 u84 84),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),Z2653⟩,⟨⟨(R u6 Z647 6),Z3763,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1402,(R Z4112 u100 100),Z1402,Z1402⟩,(R u57 Z2074 57),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 Z3252 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z895 u84 84),Z3925,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1553,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z373 1),Z3445,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),(R Z3991 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z526,Z3615,Z526,Z526⟩,⟨Z1309,Z4060,Z1309,Z1309⟩,(R u54 (R u6 Z1915 6) 54),Z2675⟩,⟨⟨Z686,Z3806,Z686,Z686⟩,⟨Z1430,Z4130,Z1430,Z1430⟩,Z2154,Z2844⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3317,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z939,Z3941,Z939,Z939⟩,Z1578,Z2362⟩,⟨⟨Z431,Z3498,Z431,Z431⟩,⟨(R u71 Z1139 71),Z4009,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1745 u100 100),(R u54 Z2560 54)⟩,⟨⟨Z560,Z3665,Z560,Z560⟩,⟨(R Z1347 u59 59),Z4077,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1967 7),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R u71 Z727 71),Z3854,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1482,Z4154,Z1482,Z1482⟩,(R Z2191 u59 59),Z2891⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3351,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z977,Z3957,Z977,Z977⟩,Z1614,Z2398⟩,⟨⟨Z466,Z3539,Z466,Z466⟩,⟨Z1181,Z4026,Z1181,Z1181⟩,(R Z1795 u100 100),(R Z2620 u59 59)⟩,⟨⟨Z607,Z3718,Z607,Z607⟩,⟨Z1380,Z4095,Z1380,Z1380⟩,(R u71 Z2002 71),(R u54 Z2771 54)⟩,⟨⟨Z786,Z3887,Z786,Z786⟩,Z1510,Z2226,(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3911,Z858,Z858⟩,Z1535,Z2276⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z3979,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1650 1),(R u112 Z2465 112)⟩,⟨⟨Z503,Z3589,Z503,Z503⟩,⟨Z1272,(R Z4047 u84 84),Z1272,Z1272⟩,Z1883,Z2657⟩,⟨⟨Z656,Z3778,Z656,Z656⟩,⟨Z1408,Z4117,Z1408,Z1408⟩,(R u57 Z2081 57),Z2830⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 Z3265 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3929,Z902,Z902⟩,Z1561,Z2336⟩,⟨⟨(R u1 Z382 1),Z3469,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1110,Z3995,Z1110,Z1110⟩,Z1707,(R u57 Z2496 57)⟩,⟨⟨Z533,Z3629,Z533,Z533⟩,⟨(R (R Z1319 u89 89) u122 122),Z4064,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1923 6),(R (R Z2697 u84 84) u100 100)⟩,⟨⟨(R u7 Z697 7),Z3817,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1439,Z4135,Z1439,Z1439⟩,(R (R Z2164 u105 105) u122 122),Z2853⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3321,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z949 u84 84),(R Z3945 u84 84),(R Z949 u84 84),(R Z949 u84 84)⟩,Z1583,(R u112 Z2367 112)⟩,⟨⟨Z440,Z3508,Z440,Z440⟩,⟨(R u71 Z1148 71),Z4013,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1751,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z574,Z3688,Z574,Z574⟩,⟨Z1356,Z4081,Z1356,Z1356⟩,(R u7 Z1974 7),(R u54 Z2757 54)⟩,⟨⟨Z735,Z3862,Z735,Z735⟩,⟨Z1486,Z4158,Z1486,Z1486⟩,(R Z2196 u59 59),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3373,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1019,Z3961,Z1019,Z1019⟩,Z1619,(R Z2407 u48 48)⟩,⟨⟨Z472,Z3546,Z472,Z472⟩,⟨Z1198,Z4030,Z1198,Z1198⟩,Z1808,Z2639⟩,⟨⟨Z613,Z3724,Z613,Z613⟩,⟨Z1384,Z4099,Z1384,Z1384⟩,Z2011,Z2806⟩,⟨⟨(R u1 Z800 1),Z3895,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,Z2233,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u125 Z3194 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,(R Z3915 u100 100),Z868,Z868⟩,Z1540,(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3432,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z3983,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1661,(R u112 Z2472 112)⟩,⟨⟨Z510,Z3595,Z510,Z510⟩,⟨Z1290,(R Z4051 u100 100),Z1290,Z1290⟩,Z1890,Z2661⟩,⟨⟨(R u70 Z668 70),Z3784,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1417,Z4121,Z1417,Z1417⟩,Z2121,Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3271 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z3933,Z909,Z909⟩,Z1565,Z2348⟩,⟨⟨(R u65 Z396 65),Z3477,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z4001,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1724,(R u57 Z2503 57)⟩,⟨⟨Z550,Z3652,Z550,Z550⟩,⟨Z1328,Z4068,Z1328,Z1328⟩,(R u70 Z1940 70),(R u54 Z2704 54)⟩,⟨⟨(R u7 Z706 7),Z3825,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1450 u61 61),Z4139,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2169 u122 122),Z2858⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3325,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z958,Z3949,Z958,Z958⟩,Z1589,Z2372⟩,⟨⟨Z450,Z3514,Z450,Z450⟩,⟨(R u71 Z1155 71),Z4017,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,Z2594⟩,⟨⟨Z578,Z3696,Z578,Z578⟩,⟨(R (R Z1372 u89 89) u123 123),Z4086,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1979,(R u54 Z2761 54)⟩,⟨⟨(R Z763 u48 48),Z3868,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1491,Z4162,Z1491,Z1491⟩,Z2214,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3380,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1031,Z3967,Z1031,Z1031⟩,Z1627,(R u112 Z2412 112)⟩,⟨⟨Z478,Z3563,Z478,Z478⟩,⟨(R Z1214 u84 84),(R Z4034 u84 84),(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1822,(R Z2645 u123 123)⟩,⟨⟨(R Z628 u69 69),Z3739,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1388,(R Z4103 u100 100),Z1388,Z1388⟩,(R u112 Z2039 112),Z2810⟩,⟨⟨(R u1 Z808 1),Z3899,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1519,Z2243,(R (R Z3104 u122 122) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462271 ok2462271)
