import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2438090 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12482723845) (lf 286739) (lf 286739)) (lf 12550758563) (lf 14027432133) (lf 16040878251)) (node (node (lf 1543675923) (lf 15033171985) (lf 1543675923) (lf 1543675923)) (lf 3557187605) (lf 12544200348022960848916) (lf 132507057660081)) (node (node (lf 972865490711134356) (lf 131953878499386) (lf 972865490711134356) (lf 972865490711134356)) (lf 12685058221) (lf 68725718556701) (lf 3260675)) (node (lf 15100813471) (lf 55531042021443) (lf 141302345490649) (lf 3260747))) (node (node (node (lf 1122437) (lf 17046741118) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 14027448519) (lf 16175177901)) (node (node (lf 7748434236364146507923) (lf 116558433779736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579116744491030) (lf 122609976631447) (lf 8523849851)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 12819325103) (lf 139103053717661) (lf 3211535)) (node (lf 15235113123) (lf 12027736546106338197510) (lf 6913024035) (lf 3440987))) (node (node (node (lf 630813) (lf 14362001415) (lf 630813) (lf 630813)) (lf 16040452263) (lf 15101206735) (lf 69826572574799)) (node (node (lf 117110136316053) (lf 125355600674856) (lf 117110136316053) (lf 117110136316053)) (lf 1531963) (lf 14564368537) (lf 139104060407996)) (node (node (lf 14832345243) (lf 139653278580836) (lf 14832345243) (lf 14832345243)) (lf 12819341489) (lf 69825364418639) (lf 3178785)) (node (lf 8412526040113556504708) (lf 14564335813) (lf 7315693605) (lf 3482023))) (node (node (node (lf 1695889) (lf 10200743953) (lf 1695889) (lf 1695889)) (lf 3557187619) (lf 6107586627) (lf 16040911023)) (node (node (lf 100615985488019) (lf 102266795671606) (lf 100615985488019) (lf 100615985488019)) (lf 33539064504349) (lf 999920078253867162) (lf 140203706269886)) (node (lf 6375858207) (lf 5033730115) (lf 140202699579599) (lf 3391803)) (node (lf 97318121824421) (lf 13893198019) (lf 1071983720075411622) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 14362001413) (lf 1335429) (lf 1335429)) (lf 3020251173) (lf 15906480325) (lf 130857723052202)) (node (node (lf 1812127763) (lf 15435874321) (lf 1812127763) (lf 1812127763)) (lf 103915996995749) (lf 121510330671253) (lf 9445818464107209818288)) (node (node (lf 1269787) (lf 119860995244116) (lf 1269787) (lf 1269787)) (lf 16980091037) (lf 123709890977949) (lf 3350935)) (node (lf 8264866511433774596240) (lf 14295802051) (lf 141302345474265) (lf 3375445))) (node (node (node (lf 188423) (lf 10200743943) (lf 188423) (lf 188423)) (lf 1433647) (lf 14966972619) (lf 16980484301)) (node (node (lf 46732801155093) (lf 125354526933016) (lf 46732801155093) (lf 46732801155093)) (lf 104465887019158) (lf 999917878962176150) (lf 8523833403)) (node (node (lf 981871590655615122) (lf 126458467762266) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819292319) (lf 9298167940976408625308) (lf 3178773)) (node (lf 88255274378863047984037892) (lf 14430101703) (lf 15369789603) (lf 3375457))) (node (node (node (lf 1679505) (lf 15033171975) (lf 1679505) (lf 1679505)) (lf 132503030849709) (lf 16174948557) (lf 13503521126143398363182)) (node (node (lf 7822230220957683957892) (lf 139649252048936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 94905178115550791936065562) (lf 52233044189211) (lf 1720444884832075870)) (node (node (lf 12684861589) (lf 138554572243056) (lf 12684861589) (lf 12684861589)) (lf 17248542881) (lf 140202833862875) (lf 3227941)) (node (lf 127004935774371) (lf 118760544960648) (lf 125909249589412) (lf 3506547))) (node (node (node (lf 1433759) (lf 12080021521) (lf 1433759) (lf 1433759)) (lf 12282405043) (lf 14295916739) (lf 140203773452463)) (node (node (lf 7895918115861830975622) (lf 123157516910646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570810925) (lf 1810525) (lf 141304358904033)) (node (lf 14966595743) (lf 6644392003) (lf 9371954918371161194654) (lf 3277119)) (node (lf 92919873962120) (lf 1679437) (lf 843877) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 15301640197) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 5436465227) (lf 68727060930661)) (node (node (lf 10403094675) (lf 16912449553) (lf 10403094675) (lf 10403094675)) (lf 103366241173668) (lf 990909030104334484) (lf 811091)) (node (node (lf 10404224882845128286226) (lf 131955623329876) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1564735) (lf 139103053766861) (lf 3383707)) (node (lf 6644129827) (lf 125908377182403) (lf 9445746397716005126304) (lf 3359063))) (node (node (node (lf 1237127) (lf 12080021511) (lf 1237127) (lf 1237127)) (lf 11879702699) (lf 16040845519) (lf 132507057823917)) (node (node (lf 86321931657363) (lf 139648178307096) (lf 86321931657363) (lf 86321931657363)) (lf 3691421721) (lf 123709622509781) (lf 1711436586065690684)) (node (node (lf 6241361947) (lf 125359358771296) (lf 6241361947) (lf 6241361947)) (lf 105015911309487) (lf 53332690001999) (lf 3162391)) (node (lf 99517413499043) (lf 127007486173379) (lf 1859779) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 15435874311) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686313) (lf 1728595) (lf 16175194287)) (node (node (lf 47832447049751) (lf 117659824472116) (lf 47832447049751) (lf 47832447049751)) (lf 105015911211163) (lf 122610379350219) (lf 141304358887647)) (node (lf 1302559) (lf 104466222547104) (lf 123710025162911) (lf 3309867)) (node (lf 100617059360931) (lf 1486230763086635074) (lf 7449927779) (lf 3219847))) (node (node (node (lf 1187857) (lf 12482723857) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 14430134419) (lf 7584211025)) (node (node (lf 1677910037) (lf 138550679928886) (lf 1677910037) (lf 1677910037)) (lf 12685107373) (lf 68725718605901) (lf 17249050849)) (node (lf 12819095703) (lf 15235326147) (lf 1843297) (lf 3178821)) (node (lf 1342097980676988962) (lf 7315529805) (lf 827433) (lf 1187973)))) (node (node (node (node (lf 873787397950718084) (lf 16107044869) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218155) (lf 5302214727) (lf 13429734148748914294828)) (node (node (lf 12013723795) (lf 92369177608216) (lf 12013723795) (lf 12013723795)) (lf 103366241058964) (lf 1540282755446358038) (lf 1859795)) (node (node (lf 102814874558611) (lf 123159664394326) (lf 102814874558611) (lf 102814874558611)) (lf 69823216672815) (lf 123709890928797) (lf 3260685)) (node (lf 11476983971) (lf 125908377247941) (lf 6913040483) (lf 3490135))) (node (node (node (lf 6198790635083801870468) (lf 12482723847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745452199) (lf 12396644407632502292496) (lf 139104127590573)) (node (node (lf 117108525670547) (lf 116559507521576) (lf 117108525670547) (lf 117108525670547)) (lf 434217) (lf 123709622509721) (lf 139104127525053)) (node (node (lf 6241361941) (lf 139653010145376) (lf 6241361941) (lf 6241361941)) (lf 140200551866527) (lf 52232909938767) (lf 3162395)) (node (lf 125906229469349) (lf 14027382981) (lf 6778806341) (lf 3342701))) (node (node (node (lf 385055) (lf 16912449543) (lf 385055) (lf 385055)) (lf 8855234388183685070992) (lf 5704933395) (lf 140203907735759)) (node (node (lf 118207768879251) (lf 126455917625396) (lf 118207768879251) (lf 118207768879251)) (lf 855787295844155546) (lf 121510733373595) (lf 140754603065566)) (node (lf 2080595991) (lf 140750240481440) (lf 140202699612375) (lf 3522869)) (node (lf 6715398561535624495238) (lf 120410282221763) (lf 127008828350631) (lf 3441021))) (node (node (node (lf 1319057) (lf 14362001425) (lf 1319057) (lf 1319057)) (lf 12550824083) (lf 51132995624981) (lf 132507192107185)) (node (node (lf 119307817394327) (lf 119859250413626) (lf 119307817394327) (lf 119307817394327)) (lf 103916399665309) (lf 53332555767837) (lf 3187075)) (node (lf 10625473221738958618640) (lf 14161633475) (lf 1585320401457250336) (lf 3162439)) (node (lf 11611234467) (lf 14027432139) (lf 16040960171) (lf 11275378728))))) (node (node (node (node (node (lf 548883) (lf 12483338298) (lf 548883) (lf 548883)) (lf 837765199746654370) (lf 14832771277) (lf 16040681643)) (node (node (lf 1812111379) (lf 15033573472) (lf 1812111379) (lf 1812111379)) (lf 33538661834773) (lf 1531274456545656852) (lf 1153054011731837136)) (node (node (lf 972861642219094152) (lf 138550948364346) (lf 972861642219094152) (lf 972861642219094152)) (lf 12685058205) (lf 105180088500219139439820828) (lf 3285391)) (node (lf 10805813401) (lf 55531042086981) (lf 123710025179297) (lf 3178833))) (node (node (node (lf 1220741) (lf 139271) (lf 1220741) (lf 1220741)) (lf 15906218149) (lf 14966989007) (lf 16980484325)) (node (node (lf 1220629) (lf 117657945423896) (lf 1220629) (lf 1220629)) (lf 105015642841239) (lf 118211661586583) (lf 8389615707)) (node (node (lf 120409073901723) (lf 139652339056726) (lf 120409073901723) (lf 120409073901723)) (lf 12819325087) (lf 8265136760400524181660) (lf 3260687)) (node (lf 8338730055520019054755) (lf 13893165251) (lf 15504023779) (lf 3490139))) (node (node (node (lf 9887797121271134814212) (lf 14362402902) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040583343) (lf 16174948559) (lf 69826572574767)) (node (node (lf 117110136348821) (lf 126455112319016) (lf 117110136348821) (lf 117110136348821)) (lf 33539064487963) (lf 15101272217) (lf 1153060608667254972)) (node (node (lf 10805813397) (lf 131956831289446) (lf 10805813397) (lf 10805813397)) (lf 12819341473) (lf 69825364418591) (lf 3211553)) (node (lf 1368103) (lf 118761216065732) (lf 130307497435301) (lf 3359091))) (node (node (node (lf 1302663) (lf 10201735192) (lf 1302663) (lf 1302663)) (lf 3959873587) (lf 6107586579) (lf 17114718415)) (node (node (lf 118209782145171) (lf 116560447045686) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860085) (lf 999920078253801626) (lf 141304359002353)) (node (lf 10805829787) (lf 6644342851) (lf 140202699579551) (lf 3440955)) (node (lf 92919941079177) (lf 14698537163) (lf 127008761233574) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 14362386518) (lf 1597573) (lf 1597573)) (lf 7315234859) (lf 15906611405) (lf 129757540335786)) (node (node (lf 5570224147) (lf 15436226662) (lf 5570224147) (lf 5570224147)) (lf 103915996995733) (lf 990910679573217476) (lf 1153054011731607728)) (node (node (lf 50031738724379) (lf 123159530176596) (lf 50031738724379) (lf 50031738724379)) (lf 139100905971885) (lf 121510733455565) (lf 3416479)) (node (lf 1335331) (lf 15369543875) (lf 9445746397716005191888) (lf 3391829))) (node (node (node (lf 319495) (lf 10201653272) (lf 319495) (lf 319495)) (lf 4228243499) (lf 16040714443) (lf 16980484269)) (node (node (lf 46732801187861) (lf 126454038577176) (lf 46732801187861) (lf 46732801187861)) (lf 100617260679318) (lf 972895731106496662) (lf 8255135803)) (node (node (lf 1286173) (lf 131956025983066) (lf 1286173) (lf 1286173)) (lf 17114325175) (lf 1826911) (lf 3195157)) (node (lf 95119098552483) (lf 15503843527) (lf 1892579) (lf 3408225))) (node (node (node (lf 1417373) (lf 15033491552) (lf 1417373) (lf 1417373)) (lf 11879702697) (lf 132506252353741) (lf 16175194343)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 105016045559979) (lf 51133398278171) (lf 1720444884832075838)) (node (node (lf 14832345237) (lf 139654083887216) (lf 14832345237) (lf 14832345237)) (lf 12685025441) (lf 123710025195679) (lf 3309861)) (node (lf 100617059377319) (lf 118761216065672) (lf 1062975421309026468) (lf 3252619))) (node (node (node (lf 1695903) (lf 12080783412) (lf 1695903) (lf 1695903)) (lf 12550840499) (lf 14295916691) (lf 9372026984762097385646)) (node (node (lf 7896026205551489900678) (lf 125356540198966) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 68723570810909) (lf 53332555817045) (lf 17249067249)) (node (lf 10671579287) (lf 13356277955) (lf 9371954918371161129118) (lf 3309887)) (node (lf 96768366002312) (lf 5167996997) (lf 925799) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 15301910628) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 5436465223) (lf 68727060930637)) (node (node (lf 12013707411) (lf 16912621692) (lf 12013707411) (lf 12013707411)) (lf 103366241173652) (lf 990910679573102740) (lf 811059)) (node (node (lf 10404368998033204142098) (lf 138552693194836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705591) (lf 139103053766813) (lf 3178765)) (node (lf 11208532131) (lf 14295867589) (lf 9445746397715736690848) (lf 3408215))) (node (node (node (lf 1368199) (lf 12080701492) (lf 1368199) (lf 1368199)) (lf 11879702695) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 99516071190675) (lf 98967321215016) (lf 99516071190675) (lf 99516071190675)) (lf 450613) (lf 14564384981) (lf 1711436586065559612)) (node (node (lf 2214830101) (lf 126458870415456) (lf 2214830101) (lf 2214830101)) (lf 105015911309471) (lf 69825498701911) (lf 3211543)) (node (lf 125906229436579) (lf 127008023044291) (lf 1859747) (lf 3457383))) (node (node (node (lf 253969) (lf 15436144742) (lf 253969) (lf 253969)) (lf 132503030833321) (lf 5839167571) (lf 140203907735783)) (node (node (lf 84022336846697872777953286) (lf 119858847760436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 102816351084699) (lf 122610379350171) (lf 141304358887615)) (node (lf 2214846487) (lf 140750240579760) (lf 140202833862863) (lf 3375413)) (node (lf 127005338427555) (lf 113813212455107) (lf 6913024071) (lf 3375485))) (node (node (node (lf 270353) (lf 12483436602) (lf 270353) (lf 270353)) (lf 12282388643) (lf 14698569923) (lf 13577312605488510795824)) (node (node (lf 2214797333) (lf 139650191573046) (lf 2214797333) (lf 2214797333)) (lf 12685107357) (lf 68725718605853) (lf 17248952545)) (node (lf 14966579351) (lf 13624729795) (lf 1585320401457348688) (lf 3195205)) (node (lf 102816082665643) (lf 6241755205) (lf 925737) (lf 10200743941)))) (node (node (node (node (lf 172037) (lf 16107217008) (lf 172037) (lf 172037)) (lf 11879686309) (lf 7449731143) (lf 16175177957)) (node (node (lf 14161207443) (lf 98966247473176) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 1540278906820018198) (lf 1859763)) (node (node (lf 120407060603027) (lf 125358687682646) (lf 120407060603027) (lf 120407060603027)) (lf 69823216672799) (lf 139103322218701) (lf 3293453)) (node (lf 12013854883) (lf 8412670172895966150788) (lf 6778806339) (lf 3539287))) (node (node (node (lf 237585) (lf 12483354682) (lf 237585) (lf 237585)) (lf 12819226795) (lf 12396716465226540220432) (lf 9298240007367613317292)) (node (node (lf 117110136283283) (lf 117659019165736) (lf 117110136283283) (lf 117110136283283)) (lf 434201) (lf 14564384921) (lf 140754468831452)) (node (node (lf 10805813403) (lf 126459138850916) (lf 10805813403) (lf 10805813403)) (lf 140200551833775) (lf 69825364451415) (lf 3195163)) (node (lf 125906229502117) (lf 14564253893) (lf 59930162520133) (lf 3162479))) (node (node (node (lf 9961593105864873607174) (lf 16912539772) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1466419) (lf 6107619411) (lf 140203907735727)) (node (node (lf 100615985504407) (lf 131953475846196) (lf 100615985504407) (lf 100615985504407)) (lf 846779546229620890) (lf 122610245066955) (lf 140754603065534)) (node (lf 4228112411) (lf 140750106263712) (lf 122610245099679) (lf 3522871)) (node (lf 8486285992611741450374) (lf 13758980291) (lf 131407143297191) (lf 3473789))) (node (node (node (lf 1450129) (lf 14362484822) (lf 1450129) (lf 1450129)) (lf 6863008549520194945170) (lf 1531274456545771588) (lf 141303419363505)) (node (node (lf 119307817394325) (lf 123157785346106) (lf 119307817394325) (lf 119307817394325)) (lf 139100906021045) (lf 68725987057741) (lf 3195139)) (node (lf 10805829789) (lf 15235375299) (lf 1585320401323032608) (lf 3342663)) (node (lf 12550774955) (lf 13758980293) (lf 15906660555) (lf 12080021509))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 15906513101) (lf 130857723248842)) (node (node (lf 3422724115) (lf 15301640209) (lf 3422724115) (lf 3422724115)) (lf 4094074901) (lf 119311307530437) (lf 1153054011731837104)) (node (node (lf 972865490711134344) (lf 139650460008506) (lf 972865490711134344) (lf 972865490711134344)) (lf 16980091061) (lf 123709890978005) (lf 3293443)) (node (lf 15100813469) (lf 11953940561512599404548) (lf 123710025113761) (lf 3211601))) (node (node (node (lf 1351813) (lf 1187847) (lf 1351813) (lf 1351813)) (lf 15906349229) (lf 16040730831) (lf 15906676941)) (node (node (lf 46730922074131) (lf 119856968712216) (lf 46730922074131) (lf 46730922074131)) (lf 105015642742935) (lf 122609976533143) (lf 8389615675)) (node (node (lf 120409073868947) (lf 123159932829786) (lf 120409073868947) (lf 120409073868947)) (lf 17114325179) (lf 9298167940976811278492) (lf 3293455)) (node (lf 1351717) (lf 14430036163) (lf 1876195) (lf 3277149))) (node (node (node (lf 1286289) (lf 14630469639) (lf 1286289) (lf 1286289)) (lf 8781505959783715651750) (lf 132506252353743) (lf 69826438291535)) (node (node (lf 6641530511650192507012) (lf 131952670539816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 94905178124558541550665770) (lf 1008925627905638552) (lf 2089087)) (node (node (lf 12684894365) (lf 138553901154406) (lf 12684894365) (lf 12684894365)) (lf 17248542909) (lf 123710025195735) (lf 3277089)) (node (lf 96218610196643) (lf 972891882010476680) (lf 129757741859012) (lf 3391859))) (node (node (node (lf 1433735) (lf 11274616849) (lf 1433735) (lf 1433735)) (lf 3959840803) (lf 14430150867) (lf 17114718383)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860077) (lf 990912328639266970) (lf 141304359002337)) (node (lf 10805829783) (lf 5033746499) (lf 9371954918371161194702) (lf 3522875)) (node (lf 792726454291169416) (lf 14698504387) (lf 1071983720075411622) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 14630821978) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 8707854109071898132676) (lf 130857051963562)) (node (node (lf 5570256915) (lf 16107044881) (lf 5570256915) (lf 5570256915)) (lf 99517816152213) (lf 990910679573217428) (lf 1153054011597390000)) (node (node (lf 50031738740763) (lf 125358553464916) (lf 50031738740763) (lf 50031738740763)) (lf 139100905971869) (lf 139103053766869) (lf 3514795)) (node (lf 2885984291) (lf 117111747289283) (lf 8302034753247350751392) (lf 3424597))) (node (node (node (lf 581639) (lf 11274616839) (lf 581639) (lf 581639)) (lf 7449468971) (lf 14966972615) (lf 139104396091621)) (node (node (lf 83417800140907063963435012) (lf 131951596797976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 104465886920854) (lf 999917878962077846) (lf 2072701)) (node (node (lf 2214830107) (lf 138553095848026) (lf 2214830107) (lf 2214830107)) (lf 17114325167) (lf 53332690034775) (lf 3227925)) (node (lf 99517145063587) (lf 15503909063) (lf 15504007363) (lf 3440993))) (node (node (node (lf 1679517) (lf 15301640199) (lf 1679517) (lf 1679517)) (lf 132503030849705) (lf 16175079633) (lf 17114734831)) (node (node (lf 47832447000599) (lf 102266661453876) (lf 47832447000599) (lf 47832447000599)) (lf 103916399583387) (lf 104576584825608357357961290) (lf 1720444884831944766)) (node (node (lf 14832607389) (lf 139654889193596) (lf 14832607389) (lf 14832607389)) (lf 17248526513) (lf 123710025162959) (lf 3195179)) (node (lf 127005338443943) (lf 118761216049288) (lf 129757741613220) (lf 3449251))) (node (node (node (lf 1695919) (lf 12214255633) (lf 1695919) (lf 1695919)) (lf 12148170915) (lf 14698602707) (lf 1974385)) (node (node (lf 7896026205551422750854) (lf 126456051843126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11658617006051033448476) (lf 68725987057755) (lf 17249067233)) (node (lf 12819095707) (lf 13624713411) (lf 9371954918370892693662) (lf 3350935)) (node (lf 96768365985928) (lf 7315497035) (lf 843817) (lf 139269)))) (node (node (node (node (lf 1597587) (lf 15435874309) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 6376005711) (lf 68727060930605)) (node (node (lf 14161191059) (lf 17046683665) (lf 14161191059) (lf 14161191059)) (lf 99517749035156) (lf 1761367) (lf 679987)) (node (node (lf 102815008792731) (lf 139652204838996) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705583) (lf 123709890928845) (lf 3195149)) (node (lf 11476967587) (lf 15369609413) (lf 9445746396616225063072) (lf 3424599))) (node (node (node (lf 1630343) (lf 12214255623) (lf 1630343) (lf 1630343)) (lf 12819243183) (lf 1712209) (lf 139104396091565)) (node (node (lf 117108257235091) (lf 100066832859176) (lf 117108257235091) (lf 117108257235091)) (lf 450601) (lf 119311441764505) (lf 1711436585126035516)) (node (node (lf 4093911069) (lf 131956428636256) (lf 4093911069) (lf 4093911069)) (lf 140200551866551) (lf 69825498701903) (lf 3277079)) (node (lf 99517413531813) (lf 127008023109831) (lf 1876069) (lf 3178857))) (node (node (node (lf 385041) (lf 16107044871) (lf 385041) (lf 385041)) (lf 16174686381) (lf 6107603027) (lf 132507192058063)) (node (node (lf 87421443301523) (lf 123157382692916) (lf 87421443301523) (lf 87421443301523)) (lf 855787295844221098) (lf 121510733439179) (lf 141304358756543)) (node (lf 4228128799) (lf 140750240579744) (lf 140202833862815) (lf 3391797)) (node (lf 127005875298467) (lf 120410416455883) (lf 7449927751) (lf 3391869))) (node (node (node (lf 663569) (lf 14227767313) (lf 663569) (lf 663569)) (lf 12282388627) (lf 14698569875) (lf 141303419363565)) (node (node (lf 88520954929301) (lf 116560715481146) (lf 88520954929301) (lf 88520954929301)) (lf 16980091067) (lf 53332555767885) (lf 1157564759124345056)) (node (lf 14966841503) (lf 14161600707) (lf 1585320401457348640) (lf 3227973)) (node (lf 11745468587) (lf 7315497029) (lf 1621357445350457384) (lf 10201636888)))) (node (node (node (node (lf 303109) (lf 16912449541) (lf 303109) (lf 303109)) (lf 12685025453) (lf 7449862223) (lf 16980517101)) (node (node (lf 12013756563) (lf 100065759117336) (lf 12013756563) (lf 12013756563)) (lf 4228309015) (lf 1540282755446259734) (lf 1728691)) (node (node (lf 120409073885339) (lf 126458199326806) (lf 120409073885339) (lf 120409073885339)) (lf 11732412989545260630046) (lf 139103322218653) (lf 3326221)) (node (lf 15235080355) (lf 1630279) (lf 6778806307) (lf 3359067))) (node (node (node (lf 368657) (lf 14227767303) (lf 368657) (lf 368657)) (lf 16040452267) (lf 14027448525) (lf 1957999)) (node (node (lf 99516339658901) (lf 119858042454056) (lf 99516339658901) (lf 99516339658901)) (lf 335897) (lf 15101272277) (lf 140754468831420)) (node (node (lf 10537361557) (lf 131956697071716) (lf 10537361557) (lf 10537361557)) (lf 140200551833759) (lf 69825364451407) (lf 3244315)) (node (lf 6641602578041397330052) (lf 14564335815) (lf 59930162520101) (lf 3285391))) (node (node (node (lf 1302673) (lf 17046683655) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 5839151171) (lf 17114718439)) (node (node (lf 118208171548823) (lf 138550545711156) (lf 118208171548823) (lf 118208171548823)) (lf 855786745484361882) (lf 120410684874907) (lf 140754602934462)) (node (lf 6375596059) (lf 1597507) (lf 140202699612367) (lf 3178809)) (node (lf 8486322024707295297670) (lf 14698520779) (lf 130857387704518) (lf 3506557))) (node (node (node (lf 1712273) (lf 14630469649) (lf 1712273) (lf 1712273)) (lf 1482805) (lf 1531274456545771540) (lf 141303419347153)) (node (node (lf 119307280490633) (lf 125356808634426) (lf 119307280490633) (lf 119307280490633)) (lf 139100906021037) (lf 68725987057693) (lf 3219847)) (node (lf 123705863954589) (lf 8338874188302428700867) (lf 123710025212121) (lf 3195211)) (node (lf 11745452195) (lf 14832738507) (lf 15906660523) (lf 12080685108))))) (node (node (node (node (node (lf 1204357) (lf 14228168788) (lf 1204357) (lf 1204357)) (lf 3288703019) (lf 14832738501) (lf 130857723248810)) (node (node (lf 5570207763) (lf 15302008932) (lf 5570207763) (lf 5570207763)) (lf 11363464594523139899412) (lf 121510599237829) (lf 1085498367919390896)) (node (node (lf 972865490711117960) (lf 117661971955796) (lf 972865490711117960) (lf 972865490711117960)) (lf 16980091053) (lf 123709890977997) (lf 3326211)) (node (lf 15100813465) (lf 13758931139) (lf 141302345490593) (lf 3342673))) (node (node (node (lf 1613957) (lf 1187975) (lf 1613957) (lf 1613957)) (lf 8707709976289488486564) (lf 13893198023) (lf 15906676909)) (node (node (lf 46732801122323) (lf 123155503644696) (lf 46732801122323) (lf 46732801122323)) (lf 104465887019174) (lf 999917878962176198) (lf 8523833435)) (node (node (lf 837756402579759250) (lf 125358956118106) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819292335) (lf 9298154428528259072156) (lf 3326223)) (node (lf 55528894275619) (lf 15503777987) (lf 15369789635) (lf 3318163))) (node (node (node (lf 1417361) (lf 14630838362) (lf 1417361) (lf 1417361)) (lf 11879702701) (lf 15101206733) (lf 69826438291503)) (node (node (lf 7822122132367603810436) (lf 138549740404776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 94905178124558541550665754) (lf 1794139) (lf 69826438225983)) (node (node (lf 14832378013) (lf 139653412798566) (lf 14832378013) (lf 14832378013)) (lf 17248542897) (lf 123710025195727) (lf 3293473)) (node (lf 100616656707747) (lf 114362498449544) (lf 129757741858980) (lf 3424627))) (node (node (node (lf 1695879) (lf 11275477032) (lf 1695879) (lf 1695879)) (lf 3959840787) (lf 14698586323) (lf 140203773452495)) (node (node (lf 6715326495144419672198) (lf 119858981978166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723570860061) (lf 999919527894007962) (lf 17249067261)) (node (lf 12819112095) (lf 6644359235) (lf 8265145767599913156766) (lf 3277117)) (node (lf 96768366002340) (lf 981897982156300482) (lf 7584145509) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 15033475168) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 1695823) (lf 1941613)) (node (node (lf 10134659219) (lf 16107315312) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 972894631594852500) (lf 1007715)) (node (node (lf 50031738707987) (lf 126458065109076) (lf 50031738707987) (lf 50031738707987)) (lf 9298010295745849426076) (lf 121510733455517) (lf 3547567)) (node (lf 6644080675) (lf 125907840311491) (lf 9445746397716005191840) (lf 3490133))) (node (node (node (lf 1122439) (lf 11275395112) (lf 1122439) (lf 1122439)) (lf 7449600047) (lf 16040714439) (lf 132507057823949)) (node (node (lf 83418980732527781374738436) (lf 138548666662936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 855784546461073558) (lf 999917328870719638) (lf 1711436586065690716)) (node (node (lf 4093878299) (lf 139652607492186) (lf 4093878299) (lf 4093878299)) (lf 17114325151) (lf 69825498701915) (lf 3277077)) (node (lf 125905424130211) (lf 118211393151171) (lf 15504007331) (lf 3490145))) (node (node (node (lf 1679533) (lf 15301927012) (lf 1679533) (lf 1679533)) (lf 16174686383) (lf 8855446076609906966672) (lf 16175194319)) (node (node (lf 47832446984211) (lf 116560312827956) (lf 47832446984211) (lf 47832446984211)) (lf 105015911276715) (lf 104576584825608357357961242) (lf 1720444884026638398)) (node (lf 8117414157133615939732) (lf 17248526497) (lf 140202833862871) (lf 3244331)) (node (lf 127005875314855) (lf 1663051) (lf 1892455) (lf 3187075))) (node (node (node (lf 927837191354318982) (lf 12215001142) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170899) (lf 14430134467) (lf 7584211053)) (node (node (lf 1253401) (lf 131953610063926) (lf 1253401) (lf 1253401)) (lf 12685107381) (lf 68725718605909) (lf 17249050865)) (node (lf 14966579355) (lf 14161584323) (lf 9371950412022486253726) (lf 3547567)) (node (lf 1400875) (lf 5436448837) (lf 925797) (lf 1187845)))) (node (node (node (node (lf 1597603) (lf 15436128358) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 7449747535) (lf 68726792429613)) (node (node (lf 10403111059) (lf 17046839422) (lf 10403111059) (lf 10403111059)) (lf 846776247694688404) (lf 1540282755446358086) (lf 1666398938913718322)) (node (node (lf 120407194837147) (lf 119861129461846) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705567) (lf 139103322218709) (lf 3244301)) (node (lf 12013838499) (lf 15369674949) (lf 1859683) (lf 3473751))) (node (node (node (lf 11342651529) (lf 12214919222) (lf 11342651529) (lf 11342651529)) (lf 16040468655) (lf 62128917192781) (lf 139104127590605)) (node (node (lf 99516339626131) (lf 102265856147496) (lf 99516339626131) (lf 99516339626131)) (lf 450585) (lf 15101272279) (lf 141304224653533)) (node (node (lf 4093878293) (lf 138553498501216) (lf 4093878293) (lf 4093878293)) (lf 140200551866543) (lf 69825498701855) (lf 3293463)) (node (lf 125905692598437) (lf 8486466157489704943750) (lf 7315693667) (lf 3309933))) (node (node (node (lf 647185) (lf 16107233392) (lf 647185) (lf 647185)) (lf 16174686377) (lf 5704933443) (lf 132507192058031)) (node (node (lf 100615582834835) (lf 125356405981236) (lf 100615582834835) (lf 100615582834835)) (lf 855787295844221082) (lf 121510733439131) (lf 140203773386943)) (node (lf 6375612447) (lf 1153025970829394080) (lf 122610245099727) (lf 3424565)) (node (lf 127005875364007) (lf 13893214411) (lf 13208364209366475784230) (lf 3416479))) (node (node (node (lf 1187977) (lf 14228267092) (lf 1187977) (lf 1187977)) (lf 12550824099) (lf 1744981) (lf 132507192107217)) (node (node (lf 119307280507029) (lf 117660227125306) (lf 119307280507029) (lf 119307280507029)) (lf 103916399665325) (lf 68725987057749) (lf 3162371)) (node (lf 1318945) (lf 15235342531) (lf 12986944728738600452128) (lf 3342661)) (node (lf 102815948431523) (lf 7315628109) (lf 16040960203) (lf 11274616837)))) (node (node (node (node (lf 565253) (lf 16912523388) (lf 565253) (lf 565253)) (lf 15906250925) (lf 14027448523) (lf 16175177933)) (node (node (lf 14161240211) (lf 102264782405656) (lf 14161240211) (lf 14161240211)) (lf 34638307680279) (lf 12617996332616565440534) (lf 15168323762)) (node (node (lf 102815008776339) (lf 131955757547606) (lf 102815008776339) (lf 102815008776339)) (lf 12819325111) (lf 139103053717709) (lf 3162383)) (node (lf 12013887651) (lf 56630687948871) (lf 6913024067) (lf 3391835))) (node (node (node (lf 630801) (lf 14228185172) (lf 630801) (lf 630801)) (lf 12819226791) (lf 123709085573325) (lf 69826572574823)) (node (node (lf 117108525703317) (lf 123156577386536) (lf 117108525703317) (lf 117108525703317)) (lf 1405152774043533336) (lf 123709622493337) (lf 140754468700348)) (node (node (lf 12684861595) (lf 138553766936676) (lf 12684861595) (lf 12684861595)) (lf 9371806279240076607646) (lf 69825364451359) (lf 3277083)) (node (lf 8412490009117514285188) (lf 14027382921) (lf 7315693637) (lf 3457393))) (node (node (node (lf 1433745) (lf 17046757502) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 5839151123) (lf 16040911055)) (node (node (lf 118209782161559) (lf 139650057355316) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 999920078253867210) (lf 1153061708313116862)) (node (lf 4228112407) (lf 4765294659) (lf 140202699612319) (lf 3359035)) (node (lf 1384489) (lf 120410416439491) (lf 130857387704486) (lf 3539325))) (node (node (node (lf 1204243) (lf 14630920282) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 1531270608053633044) (lf 141303419347121)) (node (node (lf 720660063086346376) (lf 126456320278586) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021021) (lf 68725718556749) (lf 3227907)) (node (lf 10805829785) (lf 1613893) (lf 141302345490653) (lf 3244363)) (node (lf 12550791339) (lf 15906480331) (lf 15906463915) (lf 12214902838))))))
set_option maxRecDepth 524288 in
private def p2438090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27d63c786b30e1a1f724f9c5350af227c620b86c88eab1f5c3aa49ef8a8a12a231ac63500a127b61cb85c893d70e4c24547398f9e1ce220ec6cd083a1b2a39dc7d10e7527a613882f505ad279e24b841b0d91279612b835885f70bec16b49e384e20aa24eec01f003627724f0c6630db1277e1cc805093bb114c23f49db8aae0f8c27349d98c7201424ebc51f0d7527563eb87d4933f007c00d899e93a7119425549d1864a25d24e7c52f0d99273613482a89397156c25749c983720a424e3c25706b51d662338758938b193436c49c387ca139a4e0c3a712e51d6628284e08e1f1c3c3ac49bf84ae07aa4dec30700a126ee386878e93731f5c3c549b78372079a4dac7e30fc126ce2ac84ae936313b435949af8c96177a3afc7110ebd26b637386ba93570c4415649a9872e0f324d3c6230d7926963ca87cd0fcd268e1d685e293430e5c2e5453988b614e41cf8496933f115423f499d8ca61a2a4cdc30506b5266613482aa92f70ff44bd49978b92171c204863100a126162178984932b19a4217806e9327080430649918caa01ba4c7c64b0c192616121806e92ff16bc00c497d87fe13924bdc3ff0d751ece32c86e30db10bfe3e087b285fb028c23e42cf859e25f449c42cf85fe24dc16782fd03fe08040fd88831096203c353897f124a0f941f183dd12f600640378051024a09e4289896892fb0c9417e82cf05fe24dc301899685ff0b3c17e81ff040207ec441884b101e1a843518939124a0f941f183dd12f60064037805105fe049413c8339029a0b5a4b4c2d702ea138217fc2cf05fa07fc10088831096203c35086a3127224941f2898f00320b4e09284e0859f0bf4100884b101e0bfc167869d12f62494353893905a60c9416b4721930a1e42169c80f10960bf410082cf12f62494351893705a61a9c49c82d1132d0b4e407884b05fa0804167897b124a1a8c49b86a712720bfc4c942cf85fa07fc0fd88831096203c16782d312721a843538937124a048c092811d00de18ac31480510c0a144421884de85a70b3c17e81ff03f6220c425880f05a624dc35189250246049408e898f0e4218ac02884df0c03102c30242d385fe0b4c37386be85a70bf416782d312d2180434f49699106203c0a0862912d10b3e4ca82fd05fe25f427389250d4e24e43518937059e264435b83250dbd264617f897d09ce249435389390d46264449b499585fa0bfc4be84e7124a1a9c49c86a3126e264e2fc89918dce1af2167c2cf0d8217e437042cf859e1b042fe869e92fb0bfc17e81ff040207ec4be89250d4e1a8c49c8937132626544c889990daa1afa4ccc2fd03f608040ff897d124a1a8c49b82ff0d4e24e44ca89978dce1b6a4cac5f90da21af24c9c69b0bfa1af436a82d69323181435b86db059e1a7a4bec8831096203c272898f12721a8449b897d0a26014217fc2fd03fe0804441884b101e0b3417f893905ea24dc351892512f6139c4c7c55f0aba01ba4c6c5ab0d3d261e053847c930b1c443c442ff85fa0b3410081fb1106212c40786a10d4e24dc49282ff00a225f628884e512f711d4239801885fb220c407897b12fa1a6434d82db130a261c49c86a10d4e24dc49282ff05fa13944c5c51100a1261e4c2897b12fa1a6c16d82dd0d32220c425880f06720cdc390806f0c12263449b86a3124a1574273498592f625f434d82db05ba220c425880f12fe24e419c833700de0f5c1f1898492fb25ec441884b101e25f449c898f0e4218344c582db05b209dc13c89870031262e425888312fa24e44c787210c1a181c4bd880f131a262c49b86a3124a0f8c037833713020b724c7c97d127225ec441884b101e0ce416c82dd0d3a09dc13c80191316182c4c689370d4624942af84e6931b0bfc314498b9106203c1f283db130b2494351893705fe0bf4028497d92f6220c425880f0d421a9c49b892512fa0f944bf82db130309dc13c801892ff1a8449b82ff12fd25f6305862905fe144c16d869d09c925ee441884b101e25ec09f89810246049431589830e4224e4350897f126e18a44be49838c0e183411283ff00a126064c0897b92f6049413c892505aa1a9c192893892f7220c425880f0c56262c091811d12f6006413b82d51306181c306862907c624dc03786a11309262e407884b124a1a9c49c898b003209dc19282d493172634407884b0c56262c16a8983130e18324c6c9250d4e24e419c82d5131709c413588e913130acc46a497b9106212c4078123023a25e41f286290c1a24dc350897a930f220c42583e507c2249403786a7130b0cdc49c498382da220c425880f048601bc331842b127225f435086a7126e249408e86289303249435182f5126d25fe441880f0d421a9c49b892505fa0f74028497d9106212c407860b0c1216c42d98019024a047c49286a712f724e4390c6650cc601ba38ac7210dfb010c37e87148def1bdc00249798b620f94305462b8b6216cc00c46298c5618a4028497787c6157426f497584d60bbc16b49738d36257a4b8c3130d9525be1d684a692db0e8c1ef837c92d71c8402d49698c0a169449885ab12cf17a4499496586e20db430249638392178a4b0c0df0955257e0e785e292bb06b414a495b8182123a4acc39712af06e42e4495591b217ac46d4953921e25462f58910929f253c49d85eb1279253e2f485ef1285) (q (ReplayFast.packedGroup 6 0x1f403b89a88f7f1f043df4ac58b4a188c243807100fa01e40228049141a148c540c6f10b251c2e38584968b1309bc34f4487890e162425b887a92af168c4ab4589890e16240228049158a2b4c293887f0a762a0444b4ad3897a121a566c3eb07a12b165668897090e16245628aa7954e130c4314aa785762a9a562c4870b1213a45628892959b121c2c4804500922b3429384bf15a329dc4314acd8b122a065408aa7954e21aa4cdc65d0db1121e43f80450092148c29284c1090e225c431807b00f20aec43586e71335121e24384b3110614bc431887b08b62b443e687e715992b4603e80770f2a125c1ce83c6959b1a9c5664acf80b61c8c3de874502f12b3603d807913fe0aec188886b060a0d424fcc9f90ae929ee15e8a7b10cd2b2e3738a528f5f1ec43d7496f88ca25ba0d0c1a111151f8610082dc8343168c443407180e2223c0d0876990c601ec03b82b7057a1da2381c70310cd06863f081a100f201dc564c0c11587130408347e18fc221aa55ec6a505c61aca3f0c0710fab223c03d807705660ae43b4c86f10ce17ac381ca6b111501c603886eb0e0601c2315c07d00f618aa388c3350db51c2e51487a88e0701f403d807906b21b5c345462b8c9a1a2a038c0710342018402e856d0a0a15ba2bfc26b05ad01c60d0807110de122603c807705660adc4358863096a030408340718912225c55e88930d420684232852b09d201ec03c88270fe22b142bf888300e21acc16f8351063e21cc171886b04d20a4c561869e80e30a6c44986a1104a01ec03c8071104e011c02287f10fa61f54388870b0fc21eac36486cd0ae615d41178311082a05541a8805b0e461c0c3b4831d05820c3c13489cd0c561a7a563ca2f0d652b16350807b00f22b143e987110fc21b341888358958b01ec03c8a6d94da1aca315c0e30c552b0e05d862a958315d43598abf93aa1eaa55ec1a100c2017428685170ad5122602280490a9e15642928abd10de122415b886289130684259807d00f201dc0828107094a12241e24abd80f601e437389da957709c416a4ab981760a5a1bcc0df13a506861bc81a1156f223c559c61d00fa01ec377868c955706e40f6457d80fa01ec34586b70d0d068602480450afa148c26881a108da0de4555886f156617bc4434ab58b56222a559c05f008e188c2d2860b0d3e09c41398202955f0eb44454aab8bd6222c1d6807d00ee0adc1e584bb10c515f60d08aaf10d615f435c807900ee0aec5554ab18b561812557c57f154e0de2556c61d0d792aae4318aa981be0412553c07b00f2266a1bcc1a10092011429485450a4d0686030805d03420de42b641a1809201140d085290a92149a35cc2b310dd0686373807b00f20d641ad86d7064a1ae40d04aa58f261f5c3e24aa386ee0dc41e3497f904e1fc42d6897e86f315f41bc4aa184d22a762d1869e86f30de454e886300f601dc15d82bd10d6219c53d81ed111606e454fc5e9110d29de03d8079056e29da54ec07900ee04123c7c2df0d651c36386878f15291c863908a948f23041c431437990ee13a4295837886f7197436d4379819621ec22984990f221c443c4847b06fe01f403b83cc83431aec030805f008e0dec101819f03420de4302437b80c20124304860709a20dec1f34a9b8c7a1a1a54cc45308f52a5e23a8126952b114c23e4a7b80f601dc15b8a7a952707542f14a918dc61af2547c07b00ee17c40f68866951b14cc3644a8b84d20a42544c45d0ded2a1e136826f00312a1602287f105220a6413780c69507028c14a46fb8fa21bea38ac71500b52a0603d8079056629da4cec07d00f61b8c4ce47138e26010a53fc07b00f20acc1a8831f10dd29f6192835694f707ac0e7886e94f3114c054847c8df30dfc1e346f78df21bda53bc86f13b70cac1ac44d588da276a1bcc69f06f2298426a86ba94eb0db41fd839a94e7064c14a4a7188ce13824ebc6ef14e226f431989d694e31afc35e8521140d29be35086b30fa61c443f0897094db0b7c1ad4a098896282204cc09901cd29ae0e781ea937b0c244de4a69880a10042e24a678cae29960e985de94c7298c28d86370d75298e4ec86bb0d7a14744de4a6192f60f9a52fc6d90dba0cbc4c24a5d88de0ecc52d85dd095e195c32a80e500dd296e00b83b30bba178c32b81d894b3168c2e44a5788da139c26f84af012e144c093498b8a26262a52ac65908861a2a529c32b0db929462618592949f0c141494a4d875617724e9c4b513a5292e32585dc9323195c4c84635828e102c31a4a4984ae0d4a523c38b0b9129160d68a43838a07a2520c193052128fe0e382aa947b1a741544a3b830e041251cc60f0b8928de18989fe946b08840284a3386560aa2518c6af145f26d43e94a2d934a125a515c7cd0f291c86390849694531f8c3c84a2780b60c7439187bd0ed128960dc85c69447187435d4a218b4a1a7a50fc1b9143b169430d85c693e31cc43e78740882b10544f84a1b84960d4250cc26b05de0a42393c25706a11c2602d87090e4d285e17182c6942b1a6c30349ef88da27ba3c5c78b0fae1eaa509c62f00a1284618286be941f186c34346458c8a1b22506c3970b89282e319868c941318bc3464a078c6618d2502c32b1399280e18f89e29403073c2ef49ff8a661b324fec3ad0bb927ee36489f9936a1ea24fbc23f00dd) (ReplayFast.packedGroup 6 0x1c763f1871c8edf1f8c3ce47658ede1d923ccc7b10f451c963d887988d2f1f2434b47238f8e1a5a38ec7c30d2d016e392805a8e331c8c02d40438e3a010a38bc71700851c1e38c8042800b1c1c00247058e0a0012380c70100091bfe37f800496af17ac447881b0bda23140dc83970b921a642d388570b52006405d84910d360a5c0a685cd044a102c02849938b66264a52ec01114b9296e0088a5a94bf00d452f4b478b4a2d1a539c27314e528de3548a3693c70cd44f14af584e62bd217dc26b05f5299e2d78a66932b00d44ca498f8b56263a0bcc07302f102be00d80ae92e31aa44b841a9803a06a2069c02901a50e8601683a0870b007c1c2443980ea10e221dc075087502b600d80ac96ab1a8436543b7806a0eda227c07d089d031601180c4818f008c06340c98046032212cc07b04b100e60178038831301e40c44985806a2612073c03101cd03a601880e881d700c407541d980660762076c03101d9077601981dc83b700cc0ed439b804e0e6a0e0c025038106fe01281be837b00940de4b0b80f22c2a594c023165129d60138a7496a709c457c46358dde18d25a7c03702092cbe1f184de96470ed42f24b1f836a014231ac2f50c6a0d6a580c18306b5264621884230d15260634284250d1917862f08b01130221dc41f832313220c8403785ab14992c062f08981107e21dc190832300de2c0458ec5a307562c7a580c9110bde2432509c3e30b56197c30249818bc20c7c50947858bd2243a2f0cb4f1602178432589110bde243458085e1107e21dc40385a313021e1431385f90c4a197c58e82d89303090411e85e305aa0e9c4c04b03806e041a580cb031427238c48785e9164624323c2c5c50b8e2c041ca81b700a117865a78a13107e21dc403878504ae24444a985ef0bc2243258ec06f022a0142509c807107e2cbc509834d10ee2c72597ca1304ae254a580c5c50b8e0e2c0d7898116020062591c2b3165d284e58188e314261e123abc7cd0ead1e163c2883f10ee201c58ec5ab0bbe07345914785921e17a4486835112a620fc43b88070c3616943c286050d0e07fc0fd841f089201bc0bd80508bc32c74128824b05ae1784312805116a304ec1aa4b4f85de233c5818b4d8566238a59ac38b06f917862d5878504022cd42f081e10b8d2c8e2ef85dd16462cd61d583a71669284e1a78a12969718945a4c3950b992d1e312860507f617125a2c16f05ad2d0e22d89068c6b1af431a86be9683187c3108050967f18a435e4b3d83f60b5238fc71f00b52cee27e82eb0d650c6e18d85378a6e1b3259cc5ab0bc92cd60378981166a0b5a38dc0430f4e1c6a59bc14b0b192cd608f8018966713b44844b318d0a10143454b2f9622233a596c9d50f25285635086b08df71bec0024785942a0b523bac7cb0ee91dce3c287d10ee52cae1ce849c9653024409e80c8964f00dc07f4b2582ee0d42591c19b03320b52590c6a309da1aba58fc65f0bb92c7634d898116370e9c2ee4b198cba1b8258bc4470b192c5610082d496270e2c2e24b1183722862587c3a5094d2c362ac86e09617058c09d81889613116c4844b0785762282582c6f3089a1a2a581c271054e073c48781c70396280c41f8877100e254c2f4890d1606233c15d88a101ae00dc573801900de0e8c1c58443078d2c0e13882ef13912c0608c82d695ff014457ec3950b892bee16e82d5027e260a509c2b3119e0bbc1a846318c62284a3bcc7cf0ef12be60e782a695ef098c18982c695eb07541574af389be089409f897b00a12bc61d585e2826b1f643d684fd026a1aca577c31b0a861b32549c5af15252bb6290851f00a12bae28d851d00a114c629885790826125a574c295052205240634ae78652036c1544ae3804e17223e2c7c50d2d2b7e0d785c693ef00cc4fb4ad98cb60cdc36d4ac5849a196c345471f8f9e1c7a55bc0230292281a552c697154a125a557c65d064a1b823ddc7cf0f7515f64438a9f111617bc2be888e951b0e74546473580b6034c39187bd0e692a36065849a950f1a845464a578d421aba507c26905251c36054870d0fb925be03e807b0c96283a3c6c7cd0f19068634a847c813321ec03880450092295c04c85290342222c259896e813301c403e8079013212dc2c9409981322b6209ac1350ae9295e52b887a8eb71dbc3ad4a5781322ada2bec64b0af925fe37586d8834317a444384b30f81026604c84b3155d026604c85eb0bde068204cc48708da295c34f8071090e11b4257897f155e017441384bb0131295e1d68a5692ff25fc52bc5eb111525fe038848708da2a1c1d684af01c625fc02e87f1104e1a7c23684af01c609c41398a5707ca0062543caaf008a012425b8528950311b434f499d84e21a7a3cac7f1104e2a1c34f448780e201f403c80450092121c3ca85231502149a3cacac5110e2b74243807115c61e544b7887a8f2b2b7c28b888310fe14b422d8ae3090e01f403b857d133a18f444b86a70d921f9c3e68795092e0e741e54ae580fa01dc413806107960f341c483b695c7222c5628a9e95c30f9c3024adf958a221c243804500921494038807d00f2164c3798add8bde223a56dc07d00f6183c325868695b31bcc4474ad784d21a7a56ac63d0d952b4e18882a6958b121c5628049008a1f042934aaf80fa01dc2f58aaf079526a60dc886a8f83))) (q (ReplayFast.packedGroup 6 0x2e461bf847e90ff21fc5c2497b8c46172a43fc87f02222e4415c897a96ff12ac25483b3075e15ac03481da88af115c22c86f692f7097c46388b9117a1154275852f17561b2431e8b7f12f623025bfc52f0d9a0c4422a8b7e97571f9c3f4878d0f5e11f415d857501462dec44c817709762ea606f810088c7118c37f4ba79112214438a4ba588ca12d45d1c0df09512e862d2861b14192e7e2e485c5173b088c0de4b998c5a1a0a530c0df055118e6311863915da1aea31cc6390b4a1af411082170b96181c305839108562982088c11110fe2e6c5c9459988a61f9c3f4878d14561664391441988b61f9c3f4878d14561c8c3d78497005a0ae445c87f709d610624bdc5a50c46181435d86bd12f62e625cdc5a50c461aec35e85c5080e2e660a68522972f26943644b95817e124a088c5650582044443fc87f172723744cfc2b9118d21fe43f899e970f0c5c18a8714970b0ae44644b818d360aa243fc2b910fd2df606582a8933f21ac3fe851e90ff1fe4433851e8f3301d403985788a3f2e3c290851f06cb18a44de86bc82232e04188811106ca0e0645b82b911990d961b28b8507060e0429682b911751de6498891b0a5a249a1b2c3650d5622f415c88d28e4b21fc008800d001e1e8a1b2c365170d16663d7849708330d9c2b9436586ca22e415c88ce86cb0d9445d82b911a10d961c083650be222ca1b2c36507070ae445e436584be114c27583650e3a1a5c3d487250f3215d415d8499099e0acc4f8436585720d9436c4381917e0ae446a4005870a00143bb436786ce104c23e847b014e0fbc3bc43658b321974461411196ee04445c88b610d9a1f9c3f2878d14560e041c18b871726116c24b849906ca2df445c43658f3a267c275847d099a11ec040836507d610625c9cb7d11752e1e5be88c0883300b420c477f84be1e7a1c1cb7d11790e065be88be82232ddc47d88f5120a200441c88fd119a23e447b84eb16f21b341c184550fce26e43ce8a2b15322a5426784cd070202ac053849709322e1c0ac879f0222098437f873c870723d447d88f908aa2de4275887110721e4c3d587e5092e12642b985750d9a1b242098153045e1c2438c877b0f0e1cfc5c984cf0f421e3423d877f070618fc21d4b9382a6022409681108eff23d447c845511f613ac23d83810741106620c8b870f3e09943bf4b878b3216745c34b918d521aac4974b8f8d761afc18486288ef30e143b887790dee16841d04b8d862a1cd25c5c27303b52e2642f879f0fc927c60a9810b021e05e44f880d28f031c1c3a243d182f20f443c08744970f00b420c83a1000a1dea3bfc3d10dfe1dfa5c0c6dd17012e1646a8b8391a614b44684b8196c22ddc5c0413388aa13ac2b98575082a1c643a28179025a04cc267847d0f1a1e825c0cb79170222dc2f888fc97032df445f88c7118222e445988bb117a097c22d84eb16fe2e043f34b7f89d61fe443386c90c7a17bc4628b7f0f5a2e063c687230b7211ea5bfc5730aea10d40bb868306aa0c245034b7d857217c446b4b7b96f60ad415c88ca96f722cc15988b496f31aa435388f896ef2ddc5bc89250a7624625bcc52f0a66245a5bbc939124614b44974b7583ea18225b9c48f06d612aa5b8c5610ac600425b7c423085a0f2a5b6ca5d06ee12aa5b5c20115f52da62f4891c96cf0f043434b6581860c0c1494b6396c622d415e889c96c70adc15a889896c325042f888c896bf08f412081a296bb074c2f24b5b84022d043034b5996821812571c06d08522b86306880d0405298e216842906f9297601a80310955296e21683b693d30094571485f86261b3242dc4310cd6215e034856c80470094011829490a716cc2b4c26d0d3d15962b4806b0ac9213e35286a11209212e23485b10d3d211e0b980e8908716b42ee483f85260a6413681be905f24c42768926900720ac401882f0d5d20ee013839104f520de247814b0915206e038850b103520ce07182a8905f1ac417188d509da234a415c6a30d4a23e2413c36d071a207a13dc27b006200cc1564821806a00cc2f2481f8c0a203431d48078b4a201c30385cb10170654405481b89a2143c40680509007200c47c86a30d5d203e1f2837c901b181410c860c901708540de480792ca16941cc8ae0900723ec27688f88feb16b452e47f18de2298a3f1c5ad14b5006640d80188faf202c3eb47d1900e1f423e7c7ff0f9d1f3640f87cc8f97203c3e547c990421f223e3c7fd0f8d1f163fa87c48f87205c3e147bd90261ef23d8c7f90f611e9e40187a68f4720343d1476d863e27a2037c7f10ed900be010802e8073008401c4011802201ba007c00f00dd0036006806e8033215c00c47d7908600623e8c83f00311f3e41b80188f9b216c00c47cb909600623e4c85f00311f1e41980188f8b20ac00c47c390a600623dec84f00311ec641780188f4f20ec00c47a3908e00623b6c82700310196032801880c7018c00c4035806a0062019c033003100be017801880cf019c00c403180620062021c76d008500163b6800480b71e9c02d47058f4e1c123a3c7a70e8d1cde3d387368e331ef438c47078f7a1c1a380c7bd0e011e063de87808dff1f2c37f47498f961d22396c7cb0e591df63e8877c8e9b1f443a6472b8fa21caa398c7cf0e611c8e3e687228f3f1f5c3e2479d8fae1e7a3b0c7d70ec1) (q (ReplayFast.packedGroup 6 0x2e8a099c6a904be04340ac83830d9a1b2418b83150572231c432882d117a22e427586ef118a19045db877d0576115409987ad0f561e34391879d08f613341b18acc870714bc1c14159821a05645e082b9118e22e427c86ef118a0aec35486c90c7e230c2d5885f116a21943668315062e20b432087190e8a1fe4433863d06220b0444c817907a222ec22986710bba15e41ce870a9007188c360415996f60aec14d86a9021a0b0415c88c710ca219c3fc882d117222645e186cd0d920c4418b83150c7a1bbc46286410c7e1c7c46187410b560f440ac88bb0f1a28ac2298459171a126220bc6ef11890f4623680df05520ab457a827503ae09ec5df83b31395056612f87630f5a15d40bc812b05c204b43148bb9059104462368ba2821b0b04088884f02b2237c1e8810d119e22cc16084170fca2754401441791aa234c29784ed0d5a0b043668317062a2bfc3ee87af057a1b3418888691062105c46a4aff8582200e57f880297a30b94358820b05892ede18b831512d51e062ba857302f20fc43c043d182b20444160884f11be043446788b307a21f944ea8bb709d22f445f4c2bd11352f4623388b30be22f421e8c15902220b0442788df11660af41e849a18d9a0c5418b86b30d5e15cc5d882e507e21c521e8c10d119e119c434883111aa22cc35682c1113626843ee87af07a21b341888317062a105c2f884e917a3235c2608bd49343226c08688cf08ce21a441887fb0ffa23545f484e909f613f41e8885f0d9a1b244658311062e0c5431e8be311a22f4437e82e50d62183c30b88d70b4a181c40589a097d304344678bb791661abc57fc60f082317c42f688d717ca23621e8c52b0a6623445d28b7a821b2354459841111a6115429784f7057a2bfc3f387e50fd21e344ea879d0f5e1acc26784cd05ce043416183d10e452bfe29786cd062a0c5c434883102661eac4ea8afe8823235427b88690ff622cc5bd82bd11362fa45db87e70fca1fa43c68a2b13aa1ebc35986af0bda0b9417388d917ce2344299845308212ede44d88d513fe1b34468852b176d2fa644d84f710d220c435682c106220c5c18a8aff0fa61f744da87af082e17b429988d911a22f9e2368bc695ff0c4444d84f70d661abc16f860f06aa0d4c0c1886b0ffa17c42f685f311ae236446d85a304aa2bfa395c86b001a004400787c688232a6424c857507ea1c1c3a2815302f105660ac8b8487a30da42b9841107a105660ac82c10222213c35682b9117e22f4276872b157a0c4418b83150fa61f744da87af117e22f4297882d10ca0aec20b4b7f88ca037c15682a904e609d45bf827a87a311ec2ba857307de0f42599c4f716652f962d18a0c97bf1194247472b89da14bc55e8a2f0d9905663958b84811305640448112976b0e5c24747a5845607c2395c72b1759140e28187070f491cae5da825f02220b8c160884f0e560ae445c88650fee1d0c36687e70fca1d5c4ea8761157a2cec35882c7058a13ec10585c18e2e1cb43a482bb0b812f6e00787b08b83082c4f980af050e06342e049f38002020c14385c18b8206a23a1cb7b05762f7c44c472b976a0b04088884f05721caa398c7dd0f5e15d2104c18d041207c2395c2bb11720c4c45a889917be119c41687f910ca0c5418b83110d5a0b0404087d90fa61f7451589b50f5e1b2420b84e909f613f45f188bb0a6314c44f9841b02f2127424b874108be1cc40694531862a0c5c38c87090e8a1e1c0bc85790ce210ea040c8b9116a22645ef8467105a1fe43fb886504be0b8c55e8b3b0d6213a427d8bdb0d921f9c3f4875714561ebc5f188bb0a621cac37e820f010114c6399874312d605e42984be3896a274a5edc60f167622d444c8bdf105a1fe43fb886710ca18f45ed88bb17a21bf430b88c10b4a2f86303880b0b8d2f463998bd112d628ac20d808b893a125c04580d297bf14ac2998ba51175020614380af0102117c24c45318af214c4209845f01a612725eec2550d19274e06f82a913a60ab4139827509160dac0194bdb974a037c2ad855705520ab434d82730c0e08e45ce4bd9872e17325ebc39709212f561cb848a97a31f9c3d6874312d610540bc8578976b2e1408882c1109e2ed45d684f7157a1f4c4da8bc10d992f16055828697830ae45e28b7a930f029c089445988b2261a5dac2c10222213c5da49e78a82279a516c541145a19125dac31506260c5c18886ad05820ae445f8865105a22d427b8abd0fa61f744da87af057622645e084178aea1b242b98177082e0d541ac871f043a1d04187812b02f12ec629a8bb4822304445d88bd097a7236c31f88d897a32f4446e46fb8b3a166c37d4bd190d61ff41b24bcf8a662eca5e5c5a517952ec65d8899e979b06641014b8d862e2e325d8cbb102212f2e31185c69793114c4914bb185722ec25e3c0df17792f1615d8bc391322f062958533176e22ea5dfc46d17760754257855717392ef625d83ad09552eee0ea83b517392ede2368bb6977307bc3034bb781be12ec2544bb5882a15ca0fcc5b303f2181a5d9c45309312ec63fc886706c92ebe0b48356973b0044006803295e7177c2e485c503262e7243fc6bf0d762bcc2704365971e144428983648223044443f88b311ba17c446b85ed0be62dec46c88db0b460eb43168a930b8e1af411081bc90ff21fc5d6c2b9117d) (ReplayFast.packedGroup 6 0x29c0c38ba9022614ec45d41118a5620b43fb886505c61aa412f8abd0d620b9426484ff0a0222f4383871b0dfa1cfc3a581590eae2dec15d8899022222ec2a1854112d627643f28761058e27cc08941598d521d8c3f382c713b210740ae896a8113042c3fb886505c61aa412f86cd0fce1f9451589d50ec22af417282c709de13fc28088bd0e0e1cfc0448b7b057622645d9853e821722e43fb886505c61aa412f857102161b3429581590fa61d7c163810916f60aec44c8ba5117614ec3ac88bc82b320b43fb886505c61aa435884c90c2213ec45e410b85c6097c3f387e50eae27543b08abd0d620b9416282c70c26184409887070e36140c397874b09961c8c0c881a9050e0aec08540d381a613c4363852b062622d418a83170622231441687f710ca1aa412f8571057622640ac88bb0a8214ec38488bd0ef613f445c8453164a1f643c68a2b0e4617ac103845915322e341b183a10935081e59287d30ebe1f6c3df87d90eae0c5418b87090f0e2edc39d82e30d52097c27f850115fe10e430a8673041a081c1438987059113f646284fd0a7113ee27e88c081a7034c278c2bb09862262069c8c50d520aec27880d30fb21f4c51589b50d9218f431f88c30b5604cc27d40d3905a21943fb870f11320c4c45a831705c61aa412f8abd0d620b9459284ef09fe14043088641117a1bf438d86c90e661d2c3f380d30a7f22ec2a2811081a728ac22980d30e460a1c0c7c18f035113c646286a9117213c43e989b50d9218f431f88c30efa14e62f788c089e322e446282bb11320c4c45a83110ff20b8c35482c1157a1ac417284e90c1e1844460853f0eca22ec27886a90d921f9c515882d0fee219429c89ba8ecb11944e945398a722f9446144f1917213a4278453f89d20c4c45a8311105a1fdc43282c10c8226ec278c83b1179132629f853d05c61aa412f8abd05ca132427884f3058e1bf43b2896b0fd62762298c71b0a61034e22980a701a52c963548abd05ca2bfe28084ff170d26ee27884f3170d1f7e3b287de8217043c08580ae8d2f26ec34b4af388a622e237dc6fb12d52b36233850509191bee37d871c957f0ae4463810d0de21fe4433851d971e147456649d98d520c5432186ca8feb18dc4ec47818f02169455f40718fea01e403e80710b292b8e0c384b915512b365c78b3f060e2baa55fc025004e25ea3fac07900fa164a3f8c02d0052126a170c25f05c22f123c0c9a706121fc23bec3970b462bca3a9c4bd09fb14142338bd485cf13f417386b28cf709cc3be42e585ca106630a86b088230dfc54c410d957e1ab43a988df11aa043437a84110a5614bc29988d311a211b43fa8b7a8823106435486cd0fca1fa44ea87af10d21fec46a88b30bda236433d86750cae1954208872b119e054427b86b30d5e0af417282e70f0119ee45985ed11b217c446b85a30ffa2dec15e889b0bbe17740ea81d7074e0eac019867b0e55106646a831311961064295852f0a66234c468846d0feb21ac45985ed11b20eb43fa8a93095e038c3e3467b84ea2b9a20cc3110d52235445984190c7a19d433d86c908221f943f488cf13aa1ebc27b86b30aea0b7c59244198626232c45985ed11b217c446b85a306221ff42ef85dd03aa075c1d383ab1042106439540d381a6126255fc75311ba22cc08686ef0be6236a51ec5ab0c462f8238cc4e10e3212424e5cabf0aed267e55f857a8e631cc455e475381022e120f8c19103e11c3e17186a90ea61c3c4da87df0d922af4358864109fe140430a8b8690771694233848d09161a7c05a8273107513ee45d84fb0bb91ede232846716ed1d0e22e84968e172e9443c45c1957a2afc2b945318f6e186227dc39d09f3114c24b441984ea038415443d1879a17141e484050842113a1c1ca3d09bd027630d85c481032eb4086809d0d5a1bd433682b9057621944168081117213dc55e87d30fba26d43d783d10a5e2f0445e408185760ae44168865021a027435686f50cda1d0c04088bd09da2af43e987dd136a1062040c47705721fdc43282b305760b8c354825f07061f9c3f2875713aa1d8455e8b3b0d6213ec0408bd1058e1704162408188ee1aa41888317062a02021c1c2b90e860aec416886505662dec3368383157a1f7420cc7af07a31aa43668315062e2ec42b985750e3e1d043c18179008210ea1c1c6a90d9a0c5418b83110d92119c23b8899105a1fe443284e909f613f45f188bb01021f643ee8a2b0f5e14c204ecbad013a04341e88382815713e40558a948707267c3f382bb14561aa412f82b9117222645bd86ef118a17ac2f788c311821c2c1c188bd083211542758bab11751c2e2d18be7117614cc2298497073a2a4c5cf838b0f62105e23a82750d3d0f464cf82bb07a2043415c84170e16201e2f588c28e171fe443385ef118213041cb85a314b2171411186b70c6e2e5402843d18572226204ecbad013a267a099c5ab13f90276354870b0d9218f4366831110be04cc08682c1057222d437788c50c7e230c2d582bb11320f4404e85ef0bba23041d58623100d0f463fc83d1139615921e8c5ab0ff2219c233850d07a21a7c13a82730f622b8c1f2856d147b05bc272409d88ce143426f8a710d3e0f9404e82730f61272e25a8b7e8efb07441534719827a0244062470b82660ae43a1413382662eb20acc0df147a)))) (q (q (ReplayFast.packedGroup 6 0x218c15d82bd056e21ac433886f03720d14134883315d12a1643182bb057a21ac43381b915092a9e3788aa6980f0f9426f4aa7954e01c21b7c36f0d3d2ad603e80790b1a1514024887a953f2ad42d28a9e980b0a540478ae894231bbc508437786ee0eda601c0b301fd300609282da97ff03cc2ba4bfd824a139253ec07b00f229f25fcc107020a023c0764a3986fe28e4357496f92de223a3c8c623112501265fc87911116125403e807700920f2c1e6836b073601ec03c807700be01740308a7b10c60414083808f01da030403781d50e5607ac15c88668f232fe4445807d00f201dc3e083cb079a21dc1ce837f08a62ff43c989b908fe028c53d879097fb114c5fc888b00f201dc24d80cb020a2fee53d886297f312542e7807d00ee01842784bf781821232278c3cb09e20f325fac6f30bce223a5f9c625071e1814217837c97e30c7c149813d12e92fbe12b868493e70aac4f982a897db00540634beb8402182a5f0c295052205245f04be784d60a4417bc2f705f201425f1c26d0b520a5414885c70b9205242048be1844a0142264c88b0b4a171c2e4861b0992250c136826f07161cca5efc1ff05aa090c3034bc58b52172a231c40b029a0142230c46108c52f0e135853c978304ec0944bbf889a12f42c54bbb839a177a5dcc3a70bc52eb637386690b392eae437800f001a00443e74b9d8bd617cc476895711692cfe37782570d19211e22686f30b29204e04d88468f8b218c0078011001a1f1221bc43709ea2cfa3a1c69d102513f61e684fd07910d7e14a809515d10c2e1af8742800f001c185415d800e05723fac0070fe914fe003853e8a3f001c28f44c9800e132227dc00709f50836003820c90ff001c43f4b8f800e2f8a1b2c00706c92e360038bba96ff001c5ce4b6d800e2e3a31cc0070c712d6e0038b5a96d7001c5b54065800e01925acc00716b1206e003881a80c7001c0314031800e00c213dc00704f5019e00380668067001c0194a5d800e297201ac0070069208600388209683001c5b64635800e18d2576c00715d918c6003863095d7001c5754afb800e2bea58fc00716812ba60038ae8940f001c50349d7800e275a4dec0071379262e003898a932f001c4cb4051800e01424c1c007130518a600386288fa31a9c29d86c887f70fec1f347a38be617bc3d881b90f790bee0038033006226640038bab0dce2eb418280650f9e0bec5c687a30f96001c360801900ce1f4430583fd16fe0f9a3e8c00700ca019c037869b0b560a4c335814b0c120ad41fe8b1f0f611f2e10a82028f472eb4182801905221cce34d8007006600d42f585e30f850bee5d586e70f921bc43e58bad00320c141358a1905260bec3f3878d1772001c051826b00c601bc274814b16fe1e8c09482db042a2bb439987d096ff001c037898b03762dfa17dc00704d6018c0378b8d0d82052c17d8311177e27fc36586cd0fae18fc29787c30f4616ac5404bbf800e01bc35387a3131606d415a87b085f7001c13582fb05aa04a410a898a97732e34360435782860d5a5d6c6ef17570c145c686bc9753051c0c44b95860a1bbc4d34b8d8c461ef430e8b878bde00625bfc5ef0f791476003851c967f14cc2b9451d8de21472592c31f16a52bfe19582ac95c316ac3308764957f1b8c36d46778cee164240bc0e5055d1fe622d87f890270a9c155832901d11fe629d84988ecf05dc59340278d4e14ec366402588b614b424c402189ee2a62003c02710261d9c01080250bd2205c00387f9039e07a2556c4530935297e2cf85a10dfd292e26f8a49886218120abc6630aba1b820aac15502ae1b323ffc1db04821ffa51ac0df140527be06f84b913dd27ce11f81da93d3061c1a840238dd6277a003c0070572008a4efc32b0db525ee2d2897a819b03345d949d389de1a8c35949bb88aa13bc23e498789ee2af24b5c4b517bd20ee3a481a88fff08e4303441983fe0cdc16e42e985d21062013c027004a16942e447fd8dde2ab23f5c46709211f6e29786a70d9a133c188810905ad1f1e1d583c68efb1bbc52444ff89fe1aba3b3c77d0ffd0bb6383876705d91efe19786ed0aaa1b723c3c2f505a91df600382b30047008c3fe474d85de0b5211bc23704b114de35483170a6d1cce22a847c8017190429a86c88013072c19382ac800f002c00480070e66006434d85ef0e991d960ff86068b7727542dd86ae8ec7192c4fe45bb93721e7c2dd847a8e9b27a440947338012001c005874d0f8e008401282b90e651d5e0ba816f05b11d3613487ff0042009415a87338ff21c3e12b81ec8b3b0cb436d454f8b36167437b42e18d3a153c17046fd8bba178c33081d88ce71c743e9461782ee15d22a0c6650db514fe313862500a114f6060829289fb0dd421083b686170c2c186805089f71af435d85c7029a28d2278c36b076d085e16b821705b913260dc86270c4a0a4414a814900a110e6441800f001a1f2a20ec5ab14950d8e17486170d610b962ce82610f3d0b8652f84a681cf05ac073420d891a123c0a689de840f00dc1e441918d362b820aec00f002200c20acc53d0c8904463ec8abc8217023c06240d384aa1a22044c10d157e0ae446280d309e2042c416886505c61aa412f808902221f643e987570ebe26d416282c713b210740ae896b0e761d341048b7b05760a1c17088990146) (q (ReplayFast.packedGroup 6 0xdc0f64877806e07aa439c24100b921be07284a880bb011402e486b808a158c5b8800f001a2eac0198031055d0d9e348836681131b14044408184fa02021e9c5b107a520ce13a8832811309f404448678d4a2f42040c6c501010f4e1e98bf290c701cc567448786e2121a42fc46916e5209e40a8ba685cf1a94173482588ca2e3a3f7c69916811f563528c1282b31a9c0ac47cb8b5e2d723e1c6a910bd1f063548af6891316cc5f541f18cba2ce2073c20b03e1026611c8bcc80fb06543e5407b812e039a03cc3c908420f3203bc045001e003400887c280e32934030406f86561b9c1bd4061808a0034008800f1041017e02289f680bb003c5bf4045808a01c443b404580f2219c030805f00ba01bc395804511262acc3ea40498d1e1b22022c0450c1e012444184f708ee1224030805f00ba01bc395882500fa01ec03b87ef05660aec0f5886f10c6073c542888b097617ac43d888f08a61a3434386eb0c7a225c54386a10a661f9c2cc878d050211f203cc06100be017403782b90e5501be244888700de06cc3e0406f80f21224443806f0716026203cc82710ce0af443182b510de01e403b80d71805209e244888700f601dc555479584d228423c8c01303662ba2392c9b9153102662448887153e17142448099110d1ae61388335054d191624e89a513fd104613480df05550a8e06f8a6c818b004c06240998c1e01143c8404783261722022c07110ee012444184f700be017403080450132191443d82a3111e10443ec86af16421ad4352872505be21cc0238a9f064a0b5410088270d3d104624488870f1a2a642f5837f0be6222c4ab88668547191443d8049110601c443b8453013213dc03e807900ee104444b86eb14fa21cc35286af0fb21e345158a9908fa0dfc0518a770546218a208c049110601c443b864510f613dc03e807714ae2b443ec839d0f1a10441e3464580e221dc02488830132011427b8a9f0c8a1f643c6869f0912221c2288ac908fa06cc5414645808a01244418a9f00be01740308b2115021c9204cc06100be0174395807110ee012444184f700fa01e403b82bb10c62a1404c87d90f1a28ac25d887b08a62a5454c80a306fe0a8e07f8a8d078d0266024888300e221dc27b8abd0d6a21cc16f8a7e808f295c44b404580be017403086450e56011443982710d710116322809910c601c43568047008a0b04187806100be0174395807b00f201dc02282b310de09d41a880c9054603fa322c489110e01ec03b826910de0ad4555886681330aec4358269056e21ba038c05f00ba018404c872b00e20aec43145358a6a1912038c489110e01c44b787c1035e01bc05a87948f8325bc03d807703d91e5603c80771585121606082948133122444387c100e22a7c04c84850f290266244888712de06e454f85c880e330444b78489110e2a7c03d807700be011400a8017072211a44d484950132122c24884b5018a06e456b8070935312244438391182225bc54f85c915ca130443182bb1351304e17186b0982325bc244888700be017403087c1072e13044ab886305761caa4b7c489110e219c2f6888b0be625ba607c373032130360ca81be98171304246462b8402181a244c62b0912225c2f786eb111d18ae2f7862a936711b44d94bfb838e0a9a5fac01301912d5626080c1160518ae315888e94fb0bbc53e4add8c9a2b6e37583250db518ae244862b112d2b26238846f00dd2a3e009819315d129ee134898c94230cac15347038ca6177a2bec2f50d8112262be85b5008e17c44338489151d15f603c80770afa21dc2f4888b14f62b24431457d8afa224c024888309ee17bc44787030fca27542f48a5715b6222a381c57d112601ec03c870305de0d4402488830d422a7c1888b5513fe2842381cadd0e0621ba56ec049110621cc54f8971146e284631e887b0bd227f4445457d8b6a15f45088adc9717024c34f4b2d802a0312571cac70d952b5627b8a5695a314cc22984f7092e2cb452b448989120702381c07b00ee17c42f48702956b06fc1484aa784d20a9a413c47508e601ba244c07b00ee07b40c981ea868b07b40f58193038101c60ee81e4809301e41a2807d009221dc25e858d00e201dc02e8061104e2ad42b7846517aa221c244886f17ea2b8c5fd888a904f1bb403844878722209a038c04910ee12f40384345809221dc2828486809301241a2807d00f2017c02e806108a6115443d80990e4a12e42a2858c80930d1426180488ed31b340af849880931da444b8345154e224c03e807900ee017c02e806100e21bcc44780490132163455a852b0e4a13bc337847d0146041a337c6a10f121e344da87d90d9219bc52b45018a021aca542c07900ee01140838105011e03223b4c6ed0ed129b61548b8b05591da61a284c300e10f3e1e7860f0c090d161a28897150a2b4237cc5bb07090d163b4834500fa01e45428a6d0b2214ac22987e70f1a28ac24c8497073a114c431807d00ee03c437c847e94db2a9c44986a1150a01ec03c84e90ed21f944ea8a6c8ed32a143b4888f154e224c350807b00f20d64582831115a93026239869e950b218c15b886f0de62a1444743198c860c645aa4a8580f601dc2f585f30e05279e51489b513cd0b4e23a82d2868b218c1a288870bd229ec445434588ee2a1443d8345096e01c21a2c87b08ee) (ReplayFast.packedGroup 6 0x10a45244a1784be285a666c103020a050c0644ccb88a6332647282b311a1331e4888453123d3316626829099871bd41ad4cb5996a2432660c94d124214cc49b4cb7996e246a65fc9330a66247265ec94b123e14cc49a4cbb924624e401089149973071c0d14cb78a6624c265ac4f7126132ce02883dd16b132c613586070c3e2c7c5aec2f716b932be0b5809701d932b6026804f061d2b463798ad0980f11cc6034cab83720a62641c00f190532a61258ca7864e0d62652c98b060e0c7c1a94ca3870e0f1c1fc837c994301446268c50993f06b45464c9d880e3132528c44d14a11b4e25e86d284cf099c38e4c9b8d3e09b4137803499231a6c14a4c8f8b461772636c1b505310f3e1e784cc92d703044b54b7181b212ba591c5a30bbd277e53a83c6902f158c2b0805c8f97168c03846d38b462f52368c6d30ac615844ef86d50da20abc435869b00c10abe2b185611646075c157869b04e632442f242af83ae0abc40b84a50f952c8e13a800d03ae2f424efc65d13bd1b4e59186d314a52c8e0098c7f16460cec19e8c6c964731fc13a86e10bb62f42369c6d30dc22e3c6478af5192212bc5b8869d00660aba369c33b067a1b4c5918c6d185e019c2d68c95054a17923efc2e30faa1f7c1634c9984e6018a4d6c9ad0d7e0c243fa4c9781be0ab255fc65b157d325600883af16e130c63338c309927036c1564c91876600d2647c0e517d5205e40b82af17a22fac6318c8f0061205e19e8816990b3204642495f8b46257a63dc3b506520c9c63d4c8f87661792646c31f05ad322e4418af8991308d43444c8782860622642c1750862090c641c00d00221f22640c43102ea090c0074c7f81c611c42574c7d8652017c134832702ba0aaa63dc00f18d931e6330865f02b931de32a865702b931d621a868a98e71d2438b4c7187ca080a637c26915f131b61d983b518d7003401a4b2383aa16bc007866716451f5e008800d001e1f5a634c269189d2e360eb8b8d095d319e181818898cb17cc4614c638b5e16b40184c6193aa2c8262fc5df03ae01c262ec21b04b1316e0d9829498b3075c19d82a697d7199c334815c96e32dc423784ae866b0cd437049fb8a962faa2bbc9fb0aed315e137826d0f912a962298aa498ab08cc12c4c53865e1b6a56ccad90db619640ae4c51817a0a4a627c1cf05553136181830100a1312e27084df023a0f740284c498d321834620c80d01312bfe3a181c7006526560e7832b15fe0a9c06d869b12e6265450045198a322c7a539c9d5136127b60d6829092bb119434e869912ba23945398c4113da220c48e4a7388ca2574472846b08d21f5c34e82a7038e22ec15c82bd11a2228c0608a7292bb119423584690fae1a7415982b7056a234445188bb01822572623c039078931160fe800e8a3f1b9c28f4c4385e60bc402849ed88ca310448e846b08d21f5c34c8193039222ec2f889ed12353106232846b08d21f5c34c85ed0bd222ec48d8c3f835e27b261ec31f054d2f0e1778bc2987718a43604c3985a2304a61bc64f0ca200324d8c4c7105626c261acc35118217b449d4c358bd217c44614463927e17c44634045808a118a5f0c04517c12f9e0228be697c701145f1451d808a1472003c045000d1fd602287f48a7f011429f451f808a147a3c0c0450f010b8602282e089f7011427d420d808a083243fc04510fd0d960228364971b01145c64b6d808a2db231cc0450c712d6e0228b5a96d701145b54b59808a2d62007c045001d0036022800c802301140084b71808a2dc231ac0450c692bb60228aec8c6301143184aeb808a2baa57dc04515f52c7e0228b1e956f011455b4a07808a281a4ebc04513ad26f602289bc931701144c54995808a26524cbc045132d00e60228038930b01144c24051808a01424c1c045130518a6022862885db08441764c338caa30c61d58b38985f011402e800d0022003c01a8b38985b0114287850b00a130ae02281b9144a17242048be085ef011417b483f817a20fa614c5ad0b5e1ec2613c0450c52181a33bc6750ced2f6e022801117b5220e02282ab0bc6220c2ef44c983721322612c42b184711b427389b309be05044d44c2191da17ac4774b4582ea2d1260fc69b0bc6210c12081d8983b0054009839b009e070260dc0450a2a14640284c1998322534351892e98331a84353892c982f2524350894a8b3b19942ce42038c16181411e82028f4f0114007800d00221e9a60ac6050c1216cc609c23b040530462f78926980701143168afd09f52f56022839717aa17142e488370816088c0284bf3884e0dcc1f34beb808a0f740288509022e13825e8c0e3055d2f360d78b5e974f00540744b8f8cd21b824d4c16b13512dfe121823b0c0d2dce2778a5696bb047416d4b418bd22362599c3a9094d2bde15b88ca95cb1bcc5f74ad1830e164a567c32f065a1caa564c25506b52b0e0b880a085430c4c13182a0956703540314aab821a233254fc0450b0a061458f8688951b07240f44a8583ae177a541c42d00bd29fe296857294fb19cc3574a7789ce137c0a081269423012c29449f79202184447e49a9812e049a0aec045001a05724b7cb33121613bc4924897883e0fe4227489383960a9a2a0c33b0a81223e2b089e08f9b01140078011001a1f32445c3b7110f0f241e584010735220e0b8898490f7))) (q (q (ReplayFast.packedGroup 6 0x358a6f1c0830f4936ae2d28dab0c5a13ea6f0cbe30372377e0f681e9049607726eec1b915152a2622f8a8897c706cc5f14c57837230ac2e4838b18ad1c363868abc9bb3348c6ec4ddb873a10d41e1474384d211d4239874315e62ba209ec63d150d031e048813d018d1a5612d869505fa0a4a6ecc07d0c15375e08688fe8d2f1a5c23d4d379a6e252a6eac23f03b9374e205863a8ad316a42b443c5806a019c1e24d1f9a3e2502673c00f19cd1e4613687908f7b00343de4af3832600ca54bcaf3117521fe1348c7d03a10f56035804d0a0e0f5454b450d88ce143443f4dab8c6e36aa6e8c32d0dc1373e64c82a89b9b06e467543658dce0d926e5c42f08560df40334d7b8a7e17dc284811709c530962178c2498e30f946038d7b18e120361f1880c9b930cac3704dc787c6207a6e2c0db139904160b381710209370e0d682988c030f743004dc199320a9a6dfc25106a11f7e35287de9b7b01342058a969b1b0ce40318d7588ea36326b1c5a51ac535863528d748f7b003c00887bc89a7134c6b04dbb86761b6a6dcc33716d601926dbc46709c2333c2484d4f8b620f946a740c38096030a6c3c3251b0d203e239880e9873036401846d58daa30e42734db1817e36a2666c037097633324bcc1fb1b6225e43e44db59a1a1faa6d9c8cd0576227a6d8c1fb180136be67d88da8eff1aa43bf4dad8982122a6d5c5110d7536a62338c0a95ff11b457f43c5889e0f126d3c5e9128933ee15d88ac92d712ec4b58da7071233ea6d3c96b0dee327429e4aff88e611d457f4143828605141494b0f961e33ea5fbcda312811b0e37786c306b6060c50346f789822fda22bc2bb1161099e22b82670ded369630f8d669b4717a44a34da184ee0b6a206c42308192ebe0ba8bae9b3f08ec16b4a9f849e194454f4a9789be2a5c2714c478a1a288a2c1c583030e311a471c45311c510e6008843883cb06d40f24d3397f620cc6994d9d80ea01cc2bd4bfb84e62fea6cdc271063e36166218d849b331abc3ea8d3498e3005c2d88c709b2f1bcc4e34d958b620f944064d6787ba1222561c2791ace2b0c0064d9396ba0f743054b5d84d62d740284ca5931609546524b6b8b6609dc5b54d9189122c546c7c3dd1885363613c8d669b17076c1564d6b8b620f946b54d898c3e0f7422483930a1610325edc00d17b51e0e3c1843a9b0f0bdc1358d8585ae0b5408e8d84901f16c44074d8583f60142606c507081914064c58c4a85d70bac2804215842a3032528c6f3030e29426c1c44d096e162a5dfc505177d36061d280349aff31f41544d7d81761faa6bbcd7716c535ee27381410a7d256e260895a9af3035c0184d77817a0a624adc46712b52d365a688ce9adb169456b40c388ce030c6b6458988ea16226bac2e304be0b125f4c2b917d135ce45b82b511c135c66218c8c9adf0bc410c82d4991b09c46464a71985a29c2600c279180128c651886ca9adb30b42484d6b874a0df26b4c47309c2137c08e83d900a1359e09282d3042e0b5c2738c2d19fe05341fe852892db25b40334d5d901635740de47658ca21d9267fc50719fd359625c8ad09ac70f8c32786049abf31fc6af4d61842e30b2508c04f1421357e6ad84ae9abb088416c4d5b8b4e16a40184d5988e6004409184e6835707140d54d57806a00c42564d5598860b623c5c78b1531354e2a3854b0021354647484f711c509160e582448d13108c21886889a9f11cc1c18a4b1a46004258ac277162935166a284e48fc309dc3f04d4d806200cc15982ad0f9d352e09182dc9a9310b421885e49a7f34fc4884d4783ee01426a2c2cd0c15350e5e7891c90af01b442b41d783ae0a9a6a0cd25121d34fe4a484f71269349669289449a7b036c0ae4d3b88da151426f4d3980ba05741564d379202022446d4d35920623ec27b88f497932f2448a4a4b87c6292a113c1f5048e089a699c03100660ab2698c8fb0a6623da697c3e30a8e137a696c2c51a23056c08947a585921e941634b518d4a344209fc13f16a10d5e0a483569a5702dc6764d298f322202693c91909ee241a066c923122a23cc06688b0811f023c0184d2589ee24ca691c605047a182a690c2b30576227268fc8fd12e223aa5bac66516e9347647782b311b5346e6878064835706ac0d149f78d6a1acc35289f69a33240455e88da824304840314c9984ea326268bc1b50521345647585e711dd344e0c088469a230b8c1644a5d8956023c52e4d0f8b6631143034d0b822e048468580509a1b137c0b784e49a1707e403141d185520a9c01881d102b905be0b78cce9a1323ac15988d69a0f07ec3054d058c9a181a681c2b3175534063d882b50f9d33fe284805099fb244c229892099f709b41378a5c99f30aec45742978296053414b4cf380d633ca67bcc4d195533161348cc4970f2e1c3de485390a6018a67acc4d052532261218c8899e701b419f4b2f88ea2cbc0064cf182da018c23a84e099df23ac15b88a897fb11d45fe4ab984de2ae23efc25f0fbd33b6626829699d709a414a4ce991e60acc46f4ce7801a0062672c269149d338e2ae84df19c311cc23a8066999f02446674cdf812e01ec667810699bb11cc23a806499b705d40b68a7099b30cdc19c800e99af213c354890299ab1b343658cbd0c7e32fa669c6f30d1133460ba816d09c5333e09e81269493) (ReplayFast.packedGroup 6 0x916049864d0aba157c37582450a1e30b458f824984aa1a12122c09303e219340118bab08ce091439586f7056e1f12122c0930046340a0f8c0930dd636243268467049e0cb40f8868b0a1e0d5c3f583c1091907c658f805104921a120b1c5e9057622a2093c0371bd9030e12682448127024c2a48759097a030c0488acc8187024c2a487590ea61434233850512ee301c06181270126152428284bd0eb2058c376858e824f0174007803503e2253a061c0690cca049c03285b3103d024e061839701260f120d5c5f11189024e0d580c3072e024c4a7444f918e184446240938aba157c006866508ce16ac4c6881b012612341dd85dc8357030c1cb81ab078b253c23386e5163216ac4bb8cdb1c2d06ae06183970712253c2d5865d1c72299441040c3835630b472181ab01861b944a741e580d60f8c53b41ab8186119c60384df07ba06ac6be8d8710a636da093c0690832049a0d5c719018715742af80c3185a142c22781e512b60f14716800f001a00d40d543c592b61344616855d0ab219945ba881b008a088c2d585b106ee2ae40d541e5818607942ae80c30a16113c2688c2d0abe15645d483c50cca2dd440d80450b560ddc725832d14350f162af855d1ca5079628584670982123c05a83c50cca206c2d98e308187147c2ac846719b2394437b80c31afa1fac68683e507ba225c52d80510357157c2ae8e4b035601740078e2b03c906ae03281f50b6609b40d5481f809a012c40f863b07ca346a728c55f0aba119c24584c11ca2394e39582bb0f89394628f84670fd634341f28e510b4a1a7c0498065032e1722728ccd9129d2bde6908af7113533662d5865d1c72147c32e85ab08ce1fac4c68d0d01260f94032819b0bbd147e28f855f0aba106466c8e2d00ba003401a801903e237e62f580769b5b168c6fc471988ce36b438c4bc583662f121e2c55f0aba38b400783c49c7b38f447f4e49856623b2532ce4914c9296e1b98a5a87e70fcc1f785729c9f0e9c1be4e4d91b617bc46b4e4b80720f1a724c5ad0b5e0192723c23100f9391619686650dbd342e60384df09c20f7408b8b1f1a15390e2d28df88e33119c38c4e4195121e7a6e8c6651ba1344668882c884a7094c0da81ec953710d454d46dd8dd61b7271fc25303da088c3434e3d91b20b8c4a246e58cba2c642d58c2d101a1b9471dc32f00c12e3e4a485ef127d1b961968b8e8a1b1b942864c478dc6311a71cc55d0abe0182711c5ad1c4538de0bf83509c6b07345914e33874e0f0a718c4670916123c285881b016a16c41e24e2f86761b82716c55d0abe0042715c00d002200ba5ddc661177538a6330860c9c4f017401a81f09c4b0cdc5c74e238cce38861d885dc94cf299c0074ac78d422b1c3644e1f885a10c42ee4e1d87b2139211ec239047a177a158c8df11e60ac4458462183f618843034e1b8bb61a1a70cc3e30cbe264a70bce0d00be26142ef45859b3e161270ac033006a178a709c011001e37ba708c5ad0b5e37ba60fc3a7183d383e486891b128232dc27c4e0d8bc621cc2ee4e0b8cbe01c2704c3a70716203a703c63d15c530066cf8c0104ee0192702c5a70b52019a4b6c96d0716019a571c6a115c5380e11181c08ecb186c2d287649c031694626830107ba18941014dff8b4a07ec29f860a91c7238c4724a318d4228c26fec8ab115a179c4544c4b99fe312a6fdc04505b537e62e482230b8937de68a88ec9beb35640918d750fc2018a6acc06900d635626f9c3250db937c605482868e2b204442688850e2937be01a8031095d37b61268deb839607aa6cfcd9f05b537a6072815c9bcf09340f54de587960f24200844e86e30f241b888869b4b09c41988892947f037c51f4bdf84422f7a6c6c3e319c21392658c26b0b6608046c68cb10c9e003c09182db1b4a0bda390c4530e41363632881ff1961336620c800f19b236324bec63b1ba625f25fec62f15f9265e02581bb132d1f265fe87c897cf09ac17b8be7052606ec05e805096bb18945ae4dc18832055c6c6807684c3098400246d58c1a338436a4db984e20a9a6afca69089d10666af8279024a10626c6c1230fc201a42af8d8d1ab30f946ac4d5f8cca07fc6af85b107ca18326bdca111ba530262d88c0897131a94354894c94731aa41318b888f1f13dc4dc89d51472008204ec5a5013905a60b483508d2b26e44ea879f0f1e1a52678c1b91809337e379824f0c3619443424cd58cca1bac127861b0d092fc6202844e97a309440db887a95870e540284a0b8892282a54fc6c519a91d0e2368742855f0cec157483f860620fa516c26f19e1268613a8bd085f30be45f847998f3226822c2c12515850d9e0168366878b00bc1e2439f873e28b22c1c5850b0519a60b58cde855f19a4157486b8ac221aa41fc04b107d161e2c38a9e9aef152c6bd4d6b865237024b6cce112d934ae6bb8b7a99e301346954c2382ea33c24e7c6a7139d307e00b8c1e94ff13ac53f4b9b8ab2308a31cc63917352c3e34e8b0e92d711944b54d5f8cca36e20f2c25103c9335e2398d6a990b1a646af4b5184be2d4250bc6a5142d2f362d48bcc97e309a45f842e18dda0b825adc5b316b5316e1368c5a8f031bc43c04bc18d8a335a36bc6d71909204e0b18bc08943128440943fb86da0fea022c225008919ce12f84f70d4a19cc55e4d638c36)) (q (ReplayFast.packedGroup 6 0x208453580ed002a09bc527839b06b60f1c22186f492ff19ac01b809710a525de0e6895b849607aa40dc0cb01aa018c63183a719460f1c23984491035254607b866b006e327c07c82990e86057406a817100c6318c1a883a703c2178a429c3ab013710f41e3409781ee19ac4108245006e327c07c84bb0982130c1c38409080e00c4137855901ae026c04b8a4f052629d416f82ef10a607ac0e6833f06b21bd463b8b6690a7032c12b84e5103520864108cf6848b19ac07b8245053221ec1a0834d06f520861ca89569037206c5c742458cd600dc64f824504960784410424583d60734122832f02e62c6240dc81b0fb228ac42985ef125624d4012891e90a7249c4988025123509165f58244904330c40ae80d500c6318c5dc481f84de0a4a335c66b006e03dc3f580f9129e095c3758a5510ee2794197805e903725bc4fb466b806e03dc3f5866b129d1fae6e68de08cd703e407b803704ae21dc43d81930f7a3134181866b08922a8c0188559163e30dc343466b835a06e407b87eb00620e1c4a78037089219ac1e347eb837203dc01b80d7129e112433581ad03720f1c204894f04ae1a1c0f5824103b91f7e4b784eb12591ef63a181eb06a20a940ee474380da01a412581eb00be0d42386c03716060f2c1e4818308021b566268c6d00a119ae01b866b01b20ea41d280dd006229140ae466b806e19ac0f5887b03261b543098ae701ae072c0ae83a30d6d184e0ee806d00d2184a36ac26f04d2077403480ec8cd7095c125870d069a370c36a826f04d600d41b983a30cd60642386c0370daa09bc134826d1bbe03b4144817102fe0d5236ac2571856253a35bc03101da06b40e381e88c270edc2c7c01501d9156606a854982fe2c9a280c5a30b8910662f7894a8337066c34e869b15e2177c33085f70706003a1b2c5a31c190186030854906ca27841b2841900c215244e280610a9239143df82fc88330d9420c44ff8376171a20cc0610a92266c2ce87bf1bf10d96376806085fb004467341e582ba017420c41578c2613fa068c17f06b1024e32d8dba80c303440ab80610b1e309417e846d01260d9426a89770b4a079408d860086cb034403081570b1e309436c86eb161a0bf4236809307c625dc5088dd318290bf60ab806101a20f8c28083a91735055e030846d0ab203440ab86d5067a03944d983a51b9d055e0068e1280c301840ab832b01a2163c03086630ab21b640ab834707c60bf42d2880d0c1a01f404c8c1303ce2f8c5bd42fd80c2034417e86630db21bac4a742fd81a2163c1b2806107c6198c03585ab14261c64406860d1b7a02645918dc680c3024c1b2858f0ab2034435b86d500c20cac36e841312a61ef43e282470a0a34e43a184f708a617ac4aa8d190e1a1f64456878d05fa036c0bf8b2714d91ef622989451a8223fc03b89430d4a17cc46184c91c7a2364359870d0fb222ac3c680db02fe11f40518b268e8735b46e287428dab03442ac86b70b4a1b543de832f001e2eac71582b3056a2b3c6f08bda8f7b1adc06885590b4a1b543de86dd18421b742d282b30bd617b44aa88c5144a06e429f85c917c628b41c580188f8b17ac4a447bd91da0acc46c82b50992230a36acb190cba38ea35bc5590d6e1b5419780770bd21ef236ac6b701a21b744a746b78ab2034458c865d0b5638ea0ecc19903b1018658c865d0b560cf4030458f864a163a300c6010a51163e2c780d11aea37d42ac86d51b82055c3708011001e19342f580188a03198c28086d88b1f03442c7450187c6264c6708ce30a021adc0fd86088dab2c6432e85ab06721b6403083e31c32203436a47a790f6064c0ee475982260b2238cc65312fd1b960598dcc8cf724cc2f489308b1f1b9c6f9455f839e2c8a2aec02d00522ab442041ab8a7206ac49e45398be614e22acc0d11ba1147e13185ba8a1b225c4ef43c18cca38ba068c55f0aba03440078e2d001a0f042868bab10fe0cac6a6872a8a1b01dc007800d00ba17ac00c85e90f7a17b41598bdb0e56095c4db441993321caa1e0c0d10aba157c0078e2d001a389a1abc0290e690346332855906ae034401183c1082724741e2c5eb123d0f0633280d100460f0420c8357065a14ac22983c5082613dc4a785b50cf633746b689550a0a2af433985c10fb21e3451589dd06ce13e2209c36506ae0344332802309b50f163328023048f24cc2f5893481a315641ab80d1123a17ac48f8cd5045317a448d40d1878210641ab8365065a199429583c501a21bac1278b31028a1a12068c4530452136c27b85050d4a30844a782b3056e16944aa8be30f1e2d1c70087930f5613e45d987f10ae615d4068841302ee218c1a8812b048e0142282c9010bd623fa26dc94909a317ac4a243c586ae24cc2f585e9126a335449843c181260d5c487895101260d5c4878cd50bd224321abc5ab0cca2a142d586650abe15747068bbb047a2dec30684db07ca326a124c1530e6905161a98359188631341128145061d07c64858bb31231024e04981f10a921ba45df41f1812619340f8850f185a2c7c3758248848b16ac03841f183e209140498d890c9a119c4bb84e11a160d5c37b8b0b0dd6008c62689c717560ad45ed435788ce25dc0f88245012619346858c470f9a003c2708109165e301c39586eb00461b7c18883251a021e9c5f7860f0fbd) (ReplayFast.packedGroup 6 0x1f3421c87d705fa320c27b80210a6619ba019c05d013600ca17dc245006e176c4c281eb064609440f042458b4628044af83291309078601b80fb12ee0cfc0bf817101fe018c05881e100a108fe3f286cf19d107861ca853f0a0103b604b803712ee00d41a3834903d621ec02e810502e20c8c19784c3098203fc03e86f501da07042d180f901362bcc07dc3a707160f1a07cc0510fea2bf2076c04b036e032460e83c70bb2176c6134097806e25dc12b89bf10f601740bf8097044236fc082841d0bb60ef471f4097806e00d412b89bf10f6072404b817f00a2070404d8af3074e0e2c1e380ed01a20d6c0b8814901fd03b633e8500813702c42ac4097809a013c22481c1072a18c470d83c6806b00dc04b87bd006a25dc64f86b700a2026c12b89bf10f603b402e817f01fe02cc1b983a715e503b622488530caa1024343409b86ca13043de86b700a2025c01a803712ee130c04d826f016615640068821164e0eac429850d081203b40f580f905de02643048037006a25dc04d80b30ab2197c00640f9813602cc40f40ed86960a4a04dc7bd0d6e014401a8037193e03b44ab809b074e2e1a076c395070e2e1a04dc7bd0d6e014401a8037193e25dc04b8957170e026c2a4836501f61ef435b8051006e00d41e384050982130c4ab850d01da25dc2d6809b0bc603e414781e106a20d6c19786f481f31adc01a8037193e286410140ed8f7a1adc0288035006e327c4bb80f9048a02cc17d83a7070e0f1a01ac0350f7a00dc11f82510496014412280b301da0bec07c838715460f1c1ba869f04d20a346ef4245860a025c01b8a4f164e370c137817f01360bea11fc0350f7a00dc0f5823f19ca293c278869b0cd508fe3de887b036a01440d6803703d600d41828365016603ec57987430e1a026a07cc305080610143604035806a028c07c826f047e095c43b8343052508fe01b803501461fac4a740f9806a028c01b87eb01f206b411f824481370e1c04d8010847f025c01a80a3164e05fc3de86d5006e00cc1c3823f00be026e1d1809a847f0d942618097006a028c593817f01f207841a1823f0f7a1b544e6835309e21bd412084490c3e1a1a11fc3650976130c04b8a0509e201b4120823f0ace1b821a1c035014603e40f08097164e1ef436a80370fd60d0c1a789cd09e20904598894e81f3025c5938299069621ea01ac365097613042618097006e10041ce83bd006a1fac4a7825701f228143758ac509e103e607c82298452247207cc0f90b931e1448640f98cf6114c07c8793137211f46a084f7094717a449f40f99c1e13e42f48533128d00d61b28401077a0eec01b80b301f6128c2e480f9035a0a3c01a83a300220914386c1e10e1a077207cc0f910f517260dc8be30b922a8c01a44018f7a00dc3d384010fbe02cc44583650fbe03ec05987bd0f4e100403684c3012e00dc07c81eb09e221ec0c98a05051e0dcc66147df8f7a1e9c200806d012e00dc3f58b2701f213c44e6826906860a4a3dec097017a060c59347a7812e00dc3d38de104d20ca45c08c2a8f4f025c01b817f01fe01a407c887b09e20a3c386c3291c6d13c601b87a703d5100601b8401016600343f586d5049607ac439894f08921a1c20483c68947025c01b80ff04961d0c147887a880300dc3f7809706e6253c0dc8de110f6002454583411a710dce01b825300a200dc12b844910ee0f1c1c3803286cb025c01b81031476128c5a780b302fe1ef438687ef0fbe0dcc20083730e1a025c5a7817f006e040c060836512ee0044443440189e20f246f2840104a601421b9c097169e00dc08180b309461ef4386817f0fde1f7c01a83a706e60044004824b09e2377c0f581b510e608e402884050c111f7e25683a51aad1c363ef84a3006e0eac1e5843d0e191f7e04b8037020602cc3ef894f11173784702881b84d230aa3efc03704ae110c0f5887b0796064c1d180328f7b00dc5b78097169e05fc01b8103016628ec2b387ef1b0200dc04b8b4f02fe1fbc51d85670f7a1f7a3f7c1ad1486003a3efc037012e040c05980c10fde00cc4d184111bc2221a3dec56708de12aa2b3c56700c215b2386c0510d6f06d4128887a8cd7090411c8c268c27102c29144a3817a0dc60c18b0282d703dc3ef847c81ef1154229891681eb24d42f7893081db06b413680d5860a0a4204bc0d5012e00dc076806b01ba036c0bf8de116aa03d400b888a81eb025c076817f160602f406e80d501b600dc03584f102d605c404780f71bbe0f2414681b5051e0ddc1b98051080a0b5c6ec40ed81aa025c01b80ed0e1a1fac07a815d07520e8c35b801301ae0774122c1eb01f3095c4a740f5812e1c3406a8037049621ec0f581ad0396184c06c83a5094612946f740ed81aa025c01b80c1016602f407a80f9011e03dc1e483a3074a0574076824b1bd503e600b81ad17c6290c00786b70752221a07bc08f070e313402882510f79035604b8037193e25dc06a815d07561c341e583c9018202cc047842507160dc450089fd01d9035601b8c9f012e03540b8817f00c62c0c1d380bd07960f242008c4d1b7e014204bc037098603dc26084bb0cd6327c41080f900d6254416f830505de313404b881a81f300dc3358977048a03dc07c84bb0982130c0ae83ab12fe31344cc829903c2178c34d8cf4933331344bb815d0756))))) (q (q (q (ReplayFast.packedGroup 6 0x24204fc6e715962b9c4c786da812322f4296876d042605dc4098575013e024427484eb181622e212cc7d90f5a13b435185750d662af40bb82df042622da10eca2b01a72df4012408991662dec15d80d30de61bb44648089116e0d0444c8271030e084c1788c4305e62b9c50182a701ae0874094825904e230240e8425999fe10fc2a382378986163210ec2dd033208e40ed8d4d001a16ac63c8e20842709c41a8821d04260b5210ec27104b208c416a40d39132061c45980d306820d641aa8341043a08dc62a851b0db6232228dc341011236e445b434186560c7c4648089116d034e44c81870ca61b3c06984bf183609541ad8359008a0ca400684450d12164a069c899030e1b3c35f88c709d2194c45c851b001a11141a080cb01be22ec2ed804f00960954293835b06b2018416f80450622232470380d28bb71afc4638cff117a176c1aa82df029a274c18787d914561fe45d988c90a56196419a45db86220cac2ed88c88d7f1afc57543419132061c329851b001a111436784e91166231c1a0835506b60c44195831f04aa232445b8bc119fe2af445e87d3136a009c36688bb0a5635921a0c8c71132061c329851b001a111436784e905be01144bd831106560d044648e0719a525ee0a68899030e25ec1ac451b91321b3c0c3832901b6146c1aa8359029a25ee10e897a8d9f130c367497b94060c3a367c187108d1afe1838ac88a37061c19486cf0a3618cc35d4653849e329a1b6c55314a5008e01186530cb203d45364297830e130c2ca426d861a012c311880312f60a5c136836c8c271afc30986bc934323445c1853300c2237a1b7c0d71ab60dbc031499984da09bc0314555816e018a2a9c5530aa9263e2188566930b08fc148436d84d609bc101836d00c525fe1aa835b046a09622aac5550019067e6008d9f033e09e613c806292df10b40b9800c849b073c57c8c4f02e2220c63b85af039e2ce4619800d049a37b40f383bf1c061a1a4a8c709128d241e3418685088a0fec72386088d97193c328800c8cf327ec1c1467590fe2a720b3c64d0c96187430d85f70ca2193c006861f0d96059c33c867506b51b2e31e860f008a33441948c1905be0c4462186cb0d62222e6d3893e8d971f4c4da86cb1b46347a443c6070856182a43fc47108de018a40fc973189d1fbe331800c8fd70b5c6b7814100a11f7e05c806285a7301c16980628813168c52c85c708122f823edcc5506b106260a181888faf11cc4e147cf840236823e6c647062a1b2a196c32f065a00323e4c46b08d2018c34c8c3e87eb16b41d984a70a9a12ac1fa84a68f7b05942c647b98b461ec670f8e0c86bf1a741af47338e66249a386c5ab07fe2fcc386423b982608ec3d3c323001918ee026804b060602f4655863a8f4711d423980628ef733bc2f7877791de0adc45647338bde24aa395c5a318551c9645882b711e50bee12b81e680cb31f4637406380c60192033cb65189a0bea032c06700ca0032386c5f70bb91c2632585ab0daa23cc5268097056e22c237cc64b0b56187c34383f90c09045e08b84e48def061c2618b4e8dab073c335411188ee1ab449c843919761e3408846578cae19540064591889a1642367c6f1137a0d5235bc5ab0caa1bac4cd8add08523524620898e8cd716ac4d746198426096202ec4c3006e01722edc027134a1fe22afcc2d0ded0e862af83a1039e257c4c2817105560ecc64c45d980c2176430386051826013c5f945d980c218943138bf3182618322acc5630ac200322a4cc2d1b6908be364822f0d99143647987d111c913ee2d286230d76171420384fa86df0dbc2e243f3936a1dbc3ed42fd87e611ea0aec9cd021901de431857480bb11341e5402f84ae2c1200cc7f90a762e5a006c011001e0034017805d003201dc2f585ed05fa26fc3d840198022003c006802f02ba017428687b1137e07a400c87a30e661cac1598c4f0f9d1436008800f001a0ae415a872b10fe1f3a252c515162d10e648a84f71299101606e80d914ce00c2200c5dd0d322dc470843f5894a05cc70643ed88ca26321decbbd13fa037463b43a192be0ecc0e785a315e2157c4d08e1504e62bd45e68de8870f11542758bff08f90dd61348ca0850711a41c88491008a172a082cd4f0f91021603088e712561934011404390fa018444a400393aa26e4351845513a61abc23d8211026e0fd4389870700861cbc3bb87b9000602b414181050f3d000e00180850df10dce299852d11e6018447343658e4a1e4a1a5c42901e90d266a888f0868f14cc4ff89a509f10d0e5e4806101ef0d0c07b8906868703dc584433f8d42295c35983ed025e0bb217dcd1700a108fe0dd805083c3073c4d1416d92de24b449b84eb122504162a7861881eb05cc2b340ed8e121dec2298bb3092e1cd400183a0812b2f445614033806e25dc04a84c10976130c0194095879604141d38c6a806716ac01a81e1006e25dc0e0805d02e205fc07f80a302da05d419780ed039e0c4404b80950066052c1d388430a1a0f1c31e84e306fe2ddc5b680f5047e26e40b588cf047e26e41598b4d11c611fa04ac0c9012a2e2a0e0c1eb03d209440e041e18b4607841978e1683c32f44122803712ee0bec617832303c10bee5e88245006e03ec076809712ee0bec1e3837f072a014401981eb068207844d383230bc2) (q (ReplayFast.packedGroup 6 0x74c31380ed0b4a07f4007860d01322c8a007c1d30cbe35dc00741fd83fa38a20cfc19f001d07c623383e5072215220e9c62719fe074c0318c071aa616941f2823d1c51074e3138cff08ea34bc29f811b09ca17dc2d2811b19fe11d4270854b001a11d420b869f1c6a09bc5bd419f83a62c8a076c40101da152c2a3853f023a189c67f800d03e20f943128c43033d07c62c28cdd09c903b62b6840d0c46186c17b84010a7e18942ed80ed03e10b3e5928ce883e30184295860f083633a435086cd0fca275452b8ad513120d22076c61b0a7e188c03086f5023a0c4407682df05b20b5c2ff869d06de1392076c61b05ee1004295862300c210342b685db0c1e0b3c3e987dd136a1ebc07688db11be235435084f703e21b22167c6b1142a1ad421c82ce81db186c312853f05ee1004311840d0ada176c095860f01da0acc6cd8c2081db0c4429585cf0d4228543ec87d30fba28ac4da87af0d9218f407645cf80c20ae46748b53119103b615d86a10d9208bc0768855126a34fc2ba8bb102aa218a076cd290c8203b427b81f18ce215ca076c5cf05762124099891903e20acc0af80ec8bb724442f085f3117116163f08c81132515b629f811d0c4e15b2206c2f70c4614fc312840c8adb119c61684e507ca146e13c8a20881b103446e443f856623c220dc11d1ae1103608e82b31ae223c2200c53f023a18942008c430f9d100629f811d0fae09e4313862305a610040318045029611d42c242f78a7e0474313862505ee106c3e785ff081a139c3eb847500c5103629f811d0c4a0bdc3e7826b1b3e2d14206800c883716945ae8d92881b09ac6708a2088030b4c67083e309ce0504092805107a6018a1ffc45313cd09e613b827881af130c25d893501ae247a1c6c38b1c6508de0c3823686e7382c0064233854e08cc1b6436f88160d541a98147043e01421a0c4950ae214b41a08cbc833b1a6c155819d13e505ae1b789f281af13044888571092a03bc4a4838d00c224ac0b5852d0f262ecc065837311de281450180d711b50e362b884c11a7e0d344a48495198e2444077888d10aa252c65e86f506e60e343c487d30f5211f4359857501460a1416f817711b60d6c14c8355006a0fa611a8c5c871b26d451489e7150e1b3411784f9179e057c2ea80ec86e70ad415988c5006a236a1a6c9490d46305c1a0c06112550b560608cea81af035c48040778a661e244dc878d136a279c3d5813515de08bc03b42cd864a0d520b5c9111256252449a84ed111a215440c89b9000605aa06cc0d918c50a9663d83290bc61ec41528b8c854705d470b425991d20dcc47242498cc61994006421d956e0d6a0c5c00d01b60ca453640e1917a115445c40a18142018a018c0e100610546031800d0f960e2c6e540d3830e1bcc1ad4091946e1f0c45d852b075a1002044c09306d9016e5ca883f140d008e04488b3057622641598b7b0122016c45e80d3116e0434375832b004622ec04986d10545008e19588bf092a035c4638acb157e008a06bc45b0a5a1aac2768731157a1f643e98a2b0ede00944f884ce81a7016c45e8089117e22cc15d889916f609c418f8a61117614b422d80d70f0e231c27681510f26034a0a8c6a313aa1e7435984cf05be042416c40d796f60c7c45982bb113209c404880d702a2075c57382a7001a195c0ea8d4d0762210a0a8cb7b11660aec44c8271063e035c0ff820116f60c7c02d8091011222cc15d88991a9a22f41388a611176076c15686b90196036c4648565001a1a9c22183a3003218f41f0843280b7022445982bb11322dec030810d116e09c418f805b01af035c154405b811201845bd88b3021a22dc18f809104b2016c646811d163e087202dc259011222fc03088c916f622cc08688b7063e0aec44c827114c222ec299809105660b7c1798c4305ea231c124846700b6054450a87d30fba26d43d78a870af218f421a815307fe18c426f8383186a159c614842d0bb9054e343834d0d0505461ee860f08ce018426f84e5070615b421882cd0c11016e45982bb0566022445f806111922dec08688b7063e22641388a6111760b7c17a88c70492119c3508c4307d20bc412c85330fee2194416805b0fce1f9451589d5142a2cec30782d50e261c1c3a2817902a2054c24c8a89031635341ec8d69071a10342b642d585be01844648a150c1e1a841b188c107ba16946a2405b8d4214cc54389ff045e055418e876b0e6e1d1c02d8179083604d4515808a84931a8445d853310ca20b445c8a9709ee1acc3ec87d304921f7212cc089117e01844648b7b1166043445b831f057622641388a61117614cc04882b310ca20b42748259118e1a8416a82df18861acc28587d90fa61f7445c8a9704931e3451589b513ce1ebc22c8bb3045e09242ba42d58112018408688b716f609c418f827b191a0b5426b880b0682101c2e68c35185226721a0cb7b011201840868d9b116d09ee20580450fd509663778ca4843b2c546a78d4c812302245bd88b30576226404880610682043445b8271118a17ac46181d715ce280c153800d01ae075461485ef12da2302048c8b30682024406f8a611066280c34e827304f60e9425d8960812322cc1a088c501221a6c138827504e609ec2f788c107162e7a048c8bf117a22ec29688b3068208743d68259118e027c08688b705ea) (ReplayFast.packedGroup 6 0x6ec106848f05260e444cc4283852a0a0c14c45ff815e00046f1437584f22a72141c69b05062662062cb2d018a0dd22fcc4f30e2d176e2a08a608b9f16b4071400389de000a2c4c55110dd040e05a81028adb12ec01b83a1024e2aa443f817f17462dbc00645698de6095c226868c8ac7154c36c4561885a109c26f4235846a003215fc32b057e10e2253c06719ea052c29444058ab6155c00642fb835a0bea06cc4050956129c06e80d90f61101634c896310fd0ece1d983b50809157e32b86868a93037c40f8c4f076602ea2a1c5430ed115061938329001913261348d7e89731bcc626835506a6061412a8050895b1bb44ed448191060a9a23fcc4501c505c60c386f313c903a60b880e8837b064c0de447593321a7a238c81b1b9a11be5f185a700c511ae481813b00c220aa09bc137050a0bb221dc3850ee610ea21cc2570dd60cac502841b13ca0594633441b86560d4a20bc24515f1000e4dc80031375104647585ef11dd10362d685af011d10062598bd487eb0e1424042978dda0a5a1f4c0c90d3d0f063508798877714cc322410580c204121dcc06112f10e861398a3e86eb21fc52e436f84d231421b6c46f07e90cf6233855e857f09a453042758cba2ac20e8c9c10175032623481d0817709cc06440638176018a08cc11900c5047e08f806281c7038c03140b18162018a05ac0b500c502ce0598062824b049403141d188d6018a064c27500c501fe03f8062802b00540644129802a04a2009c013025103a600980e882a309a40e881510ac6158402f833c82a309a40e88151057e0cf615488331ab62b5a15fc33d00bd054615f879104d20744035806d0752321463f815115d206e40ed433b914222944e988ae85ef22f427788b8857f09a40e88a6101be104419e833b192a205c5c6856903b61b94031426f875212ec25641d18d3a28cc072847101be1284237869d06561b8433181d0847b01b403485670781074e31181d3128907c6376854106d9074e311861b0f89068e00b83b6833720ac357411b81461c8204dc35b07d20d52048c09b0b4a0244134811b154211d42398063036607540d185f91645046e30d853f0136169404886230c4a189c134823d0be630ac4034091812211b404d85a50b1215a4031838b19ad02de21c89388123024404d8be30b4a026c2c4800f01da0184313861b00c60f9408d8c0910b6215c0c840918336026c030861b0b4a02444a585f303a5024604d80ed012223846b982b7006a227a048c09b0c3616940f882b7056a026c00780ed0c4e16945f180b70fa626d44b887c30c7a14ac08d806304de30ac45f80911131046e2398c70816f026c030862301da04ec29f860f0d621abc16f84e9016e382403140b7823609bc05b8143029d07f601a886483e323bc2f98b9d17c622d41c5806304de30aa0cdc09b0c4623c415b82b5115e00d446340b9887e237204dc627013630b423381fd0172066c54e40b98c4e03b404d81f1185a119c29f806301722f5a0f2cbbb06e5026e0fe80610c46186c00780ed027614fc095860f0136236c46f88dd11aa233441888cf10d2043456a84f70fa61f744da87af13b214dc005871f0eba079415f88cb12e2218c338857a857f077c14d82be83cb38242d282b711962c740e78bbb1ad6079204dc061001e188c0fe80ed0276169404d894d126e244c5c9843f12be28045dd842f001a33e44af839d039e0e8449083470622324a04dc061001e188c30d86f503fa03b429f809b057236cc15988b703060dbc470409b80c2003c0fe85a5021a026c69081cf17760dcc7048d6a813707f40308623001e043417b860f01da04ec30d8d990fba1ebc3e989b50dea14fc159818306de23cc159818306de23a46a889d9176214dc15980ef0256060c1b78835163a00dc43189770e62003412c809b01ba33321b7c5a5048a073c6548c9306e50bde30d85a505760acc45688ef048a073c5788bbb192600320fec0610c46186c00780ed0276189c29f860f03fa0bdc42a888d1292252c49a89431202236c4888d3f1a6e1f5415987d90fa61f7415d88ef0f1a28ac4da87af115a060c06b803708b21f3429b8bb115521cd45e7891e85ef0bdc2f588ab0576236217bc13b0c1e03bc2f588ff121e25144a388511112349449988d91bae2b5415987d90fa623b43c68a2b136a060c22c89d9001614dc01b8735179e247425d8aa883fb30b40fe82f70bd6236217bcdb10bd60b6615d88aa83fb236c15d8db11159003e3a9800e80f733fc33c400f80f6018400786230c3603b409d86270a7e189430785a503fa25244a18901123e331c11e8d3711b61f5415d825f0fb222b45158723030a174c24d84c301962d3a11ec23d118a206c47782b70c7622b211ec2b5057a23bc1ba88ac83fb01ec00786230c3603b429f860f0bd623fc4878945123a114c2f988c3099225543ea82bb030a1f64455878d1456130c5a78b030196028c24d847f073a0dfc10341d398ae232203dc62719fe14fc2368d3b0a8a01ec27083e5033f046c031417d97c61554149413b9712213c481407b8c4e33fc076853f08da1514270813b02fa11b42a284e1033e01ec25c84a70b1a0efc334419f896e12a20bec5a504e62a02007c1d3001e0f8c2fb819f001e17dc0e9862719fe14fc2d2817d0a962c8c0c98a590bba0ee41dd858c801f))) (q (q (ReplayFast.packedGroup 6 0x24ec04185a10b3e1c04382873f0e5e1d4407389d3015d035e4ea86a505c61acc09c87d507ee006c1ae876104be0d8c17287070e361cfc39787510bfe1e9427787b0814f1d5412f82e3050e006c0c7835d0ec2275435288550faa1acc15d83f70272035c49e86150e0e1c6c389872f0ea217fc23c80a70a9d035e0c782e30eaa0aec45682b311de097c14389d50d4a07bc35686b309d20b0413e8d3701461d840d48d3f030e035c58141a99816066634c869d019206bc0cc8cb8831f0d743b0875513aa1a94171825f0faa1acc17483f70c2211dc0d484f3031e0a1c00d87070e361cbc3a887ee831f06a43b089d505c61a9417486b30faa0fdc1ae84f3003a1c6c3a8822b09961d2c12f879f0572063a308c805035327543ea86110d4a0ba417186b30ec21d6415c81a902622d44115818d10761d3a0d4c01d13aa1f5430886a505c61acc1fb82e906ba1d8412f87070e361fac39f874b0ea21e7c0d4822b011a063469647b193aa1a9417582e30d661f543b0825f08f2029c3cf811302b61ec23acc9d50d4a0b8c0f786b309d21f541fb860f05d20d743b0875504be09f414382b90576006c09c80230e0e1c6c38b873f0e5e1d442ff8479014e1e7c3d8831101ce21744978ce91a9e02ec57c8a5f128d039e18a831701ce1d623d8cd61142e1ec4073480593aa1a9417186b30faa0fdc174835d0ec21d5412f89d309e6201441e87070e361c5c39787510572118414387ef857617fa230c9d50d4a0b8c35984f30faa0fdc1ae876104be11843f7420984123582115c6a505c6097c1638b51045608223f7c7eb0f3d1676376859d0fdd158e376865d0ac507be0f788130fdf1bb42b187bf0fdd204e0f786ed0b391fb61a98cad02891f36374864d0ac5172e2d28d0487f710a41fd85ca83df07bc03089d50d4a0b8c359882f0faa183c03085a50d5a28340b64461899611840c68b5083df01843e686eb00c21f344ea87d50c9a183c3b086db03de223c19647cd93aa0b8c16087d50c221f322a7c54f0f3d18561b1861512791fae1078c73031d07be36c86db062205d46b0856703de10a430442a39c3e0a8a3e6c935136224aa0ccc1ef03322b4c16247b180b2044a331c5ab0cc511460d4818f0c222154720891e86bb1d54171825f0f62028c15d8861056621b401f803b00aa015c01e805308a21c5414381a7034a0ae4432835d10ea208c3f6876113aa1a943ea86b30c1e18442de84e9111a1e7c12b87cd10fa132c230874f0f491f366a780b5038e079a2b1c59d0ac51ec615c886506ba21d44ea82e305821ec443e89b111020aec4308187097e2c0a3d8c35d10ea275435282e30d6613a43d8445186ba21d43aa89d50d4a0b8c12f845110fa119c3ea86b30c1e13a42cd8bd68f630aec6d488608b37028c14381a5096316942e3445186ba21d44ea82e30582166c22d887913622204258845105760ae4159886110ca0a0c436459b93aa1f54352825f0f3e165c1ae88750c1e28321aec9d5157a13bc43e84f711020aec430835d08a621e44f782b310d90d7615c825f05c613bc4ea87d50c1e13a43aa89b90d4a1e7c1ae80a7050e06942de8885172217321aec6a504be1e7c4ea87d510fa0154029803b0ec20d7439e874f0226039c5a8435d8d4a097c3cf88650c1e208c3f682b310da0d7437f85a105ca22244428d4f0176105a1aec35d0b36167c05d8885082e22220c7c5bd031d1dce12786f3030e034c1ac804519111d76027804b0a4d1d4e43f8bc68d1b0184294c111051310644a0416b9096018a088c09100c205ac46f8b850b4a171c0db898b022217120b5c0610ea6316c3ae81b911920ad415e85290d1a23cc45880450512101c2e285a302d51d766488299008a171a3a9c14b00c21d740d981bb03720144464840b080e0af445887530b891d763b982910d361d723b9c045193a1732346c061189a14a6149829904d206e447982b511910446030827d05760ae467488b1119204441cb8914822304445e88cfe822311dc203837f00c22534167852904ae05340a38351063e24142b681108907073c0e88c8a859f252c2f7894b12821dcc167860f17ca17ac4a342cf928225342d2894b016e120c3ec85eb0be6251c4648c57059e1a32241c4830f611f161908d2307ba36123b9c94112961dcc3d8c5eb0be6251c464895719d21e660e884168ee71dcc1cb80b68ee725344a5893909061f6459086af125e213c04885a50be60e544648d9b144a33a2241c37f072e1e3448a8cbb090617ac05185f3128e23242d1882103c233a23b4c0910b891d7604885c68ea7169c059426584ca1c7208bc7a3029a052408b83e50141075e0eb8d3d05511d1e05a848e8d1b1a34482474584420524028456180120aa420285410ac212ba39aca2f16e51b9622386d1872a0f3235fc07d00da0fea21bca9906fe15cc6ed84f884c31fa43d787e714561e3454c89dd086e0c2c22c82610b311ae643f869e885716945e586231bb217141fd8395071601b403e842a8d6b09a460f8998841b0304106468d957a237a344c9830f9d10ae303860b08560f9a33cc06d00d215ba334c06d00d2159c712436586ca13e2332c5c5060614fa331c64b0c0d19162da8b610bd2254231dc63b1b3e13842728429001918ee09189688b1312fc48f895d0507037c2c48ba500121534006420d8506) (ReplayFast.packedGroup 6 0x106200ec105014e1e8c5258059003a237c09c8d4f0d5a37641ee808d059e04846418b7f04960614028819f00f605a427082bb11620d642c08b02830b237c11082bb13d222c2046c0a700b237641ee801d027206140db808c830b1e8c46f80a7020a353c028819f02d20aec4588ce9017635e405041698162115a03dc18308ad007609c80a7020a353c02c86ad003a01ec0dc81b51bb225041ee8c4d00a215540cf814f030a1914167407b820a029c00e87a31496353c356807b059e04846418d2307ba313414c82270aaa014203dc0a700f604e200ec139014e041402c86ad003a01ee3848a2517ed00760d68d4f13320b3c00e8169031900760d68d4f1332152c4f6801d060201ec01a835e831b343c5af8c8282d3353c4cc83e31a5e151c271869907aa333c6ec8cec8273232409c85f312950486090854b09c104e605381390b56192c30381691016171c5b04169827216ac053864b0c0a0f743038a13020a353c626818d04aa07e40fa87a3001a308c0b48d0a831b04e42d580a70c96181c0828d4f196606342aa8b61032a171a0c6c64b0b5618141ee8c4d1a9e266414941678302164209cc8c90bda251a098c5a509fd044e4cc8066820b04444a086450a51035e2d58762814f029c048828880b30164138826b19d1016602c80d70d3216c42d985fb0bfa04946fd84e481af016404880d703fe0c8457d86510cc2253a06bc0590d5a035c3d1810504f6361416983dd0c3e13941678d530249041606b87a300b202444a086ad0646320c1f181050c1a0b2c1688645026104161f187a300b21ab40b386d7059e139c62581390249035e02c820101ae264c08286cb1296016404885ef128104161918d4a81af17dc1f187a716d5016602c82770b66364424487c506460f8c64140598d5a016406b82ce80b3044c3d1810519fe09e409280591b1e18ea09cc3e51b2a35bc36b868d09bd04c604882db043225f2089c2f1077104162d883e51a9e341c67f40d7811a04446b187651a9e0164641827907ba0c8c6c240a7812202363228940810716940488a0c8103014460d89ea80b31224082401d88ce301c26f899907ba019a000c1ef00fe2e14053808d03be07bc03f8083003a0d743b089d50d4a0b8c12f82c1127226c43ea86b3041e0fdc38387eb0e7e1e7c04080590002063468840a783de063c03f894b04ae09f437982bb19d222c4043c171010e1502046c1ef031e01fc4a5876113aa1a94171825f0d660b9c0988939058e0aec1888171116102064ea86a505c61acc04187611ac2285c0c684cb00b101fe03f8083034a09f404082b90046095c43d4059810627543ea820f0d4a0b8c35983f706ba007438d87510e0e1cfc3b0825f0f4a0234089805902b60822040c9d50faa1a9417186b307ee01fc041801d031e0d7412f827d10aa0ae409c892b010224d4053847705d61fac3cf8d1d13de331a053c18f126a24ac42a82c103de09f469b89d50faa1a9417186b307ee020c107860f003a0d743b0875504be244428184bf026234745a88589031a029c49e859b1599029e107801d0ec21a942de87a50f3e1d4422f845d0e0902060c782b910aa04e449586ad058207bc13e8d3713aa1f5435282e30d660fdc2748083041e183c03f801d06ba097c2b88b3b1a7e1c5c38984670e9202040d384511a9e347405d80df0ac1020630781a517b224f203fc18f19f6275417182c1014e02040ef807f01ae26c4424813881af0aec452407f8106069450e89d50d4a0b8c05386b300fe2c1c27b82bb114d01fe690846713aa029c3ea860f0d4a0b8c35984e91a9e020412b83f70106083c00e81a506ba097c05d81e7038e01fc15d8829114e22a459d81a70b7a1c5c37f879f08ba228c0718560814f035c35682c105721bcc13e8d21014e008a09cc08313aa1f5410786a505c61acc1fb801d06ba11842fc40d7888a1bcc4ea87d50c1e193c34140af89860402043c187010e034a053c2570a821fb42b44087888a26043458991008a19da041c75504be0b8c143801b031e0d744ea86a50faa1acc1fb813901ae16d4298875504be0b8c14389d50d4a1acc09c87610faa082c164808310ce056c05784ef02261cec6f884f708ee0c44102808701ae183c05381ef06ba1ab413e82b9004606640d488a70676358c57f8cdf00f600320d4c31102e213dc23b831109d21a94356893902da21246a786d5176e02ec6928a61073e349a0ccc27d0572008c15981a8815f1d5412f82e3050e1a943b089d50faa082c16480830212219c0ad8311010e035c35981390c1e029c05186ad04fa0b0415c82b305761e7c01180af0b2e1ca439c8113098e26c40cc81a991d205c46904199833222840b8816c83330b040cc85c70b8a06bc1c880bb014235e401888a70d961bcc48340e780620032043c0d70eaa097c171828713aa1a9435981390faa063c1ae876108f2021c073820b10ce0b240ad84cb02261cf439681a881cf16d409c83f7003614c206bc75504be0b8c14389d50d4a1acc09c801b01ae11e404380e703530aec05740e793aa1a9417186b30faa0fdc0f7835d0ec2097c394872f0e721c1c1b1820b10ce250416483170996044a06bc2bb0d4a097c3cf89d50faa1d5417182870d6604e41fb80a70036063c0f7835d0ec209f406b884d128214c415c8d090416219c01186d50592)) (q (ReplayFast.packedGroup 6 0x187c0a9402b918217bc61a80d7118900a626080c1178614f414a8c4d0726123c249869908160ff46ec400f813e003c41a82b5056e07ba007c09f001e2144134802910520af401f882c8053027c134802b03c22164014802d12d613040608bc305aa14f442082df0442313419e8393108a124c22d8515093621245398792813f003c428883105720acc15d882d106a20a401b81d10f32073c57c809f038107d65d7859282fb26640be41e18056003c42881e117ca188c0f0c84d0056275c0f0409f8b5e220a015c02b013e2132015c02b03c317bc42a4065875a078440f8a930b9d00ae0158829041220b40078851057620c415b80651069027e00788510b4600ac4148209105a0aec41882b703e900ae104882d107a003c428809f10aa07f42ae85ef0f3621343ad8799005620d20fac81b106900ae104882d03ea2174015802905420acc41c8b111061027e0078851041220b401b803504ae20c4535809e841317c42f9884d04122152107cae70cae317a105c5a30d6a0812104c00f10a2168c15a82bd057220d4414883104d208165fe8997194107f61d684bb01b107d60fa800f10a207f4134883105720aec4168995105107f6195800f10a22be415482a7105a075415e882903ae388c6bc409394a6024c2ac41f98c9a223c19686da83eb20d415982b5056e20c40f7c82d006a20a2007c00f106a07bc15b882883df003c41a82b3056a20c401a882c801f003c42081ef01be07e434e81f5055609bc007884110fe10a42188993189107e60f7800f108212ec4b083a5075202ec2ed41f583de003c2ed884083df20a40f782bd105907be41481ef057620c20f7c5eb0bd2215450f884c836b06e4626862f169106a62d38ad6834f12cc5da409f856620d2007c5e9109a17ac42a809f10ba1bac30d81a710b217a442685ed105a17ac42a809f10ba003c42281a9107a28345ec8597037220c40da845b0fe106d60078845034e2164351809f10ba116c015802d0f261e5c3cf800105fe097441c85d7106a18f438841a9892a1574277879313722a641bf85cd037220c453c8001105220e45f78257064a01cc32c80d110e5069e2f4884d0bda20b42f58855013e217424a802b005a1b8c31686bb1806165c0d3883d0aba1e5c17f85d70c7a1b645cc86db0d0a314c2118234834f2f640db8aec813f003c422845b005200b429d849f0f2626e44ea85eb0bda17a442a882d109a169430d8a25141a20c441e81a710b21bbc04f41a78d4e13bc4dd819f850a1aca024c19f17a9003e007884900c2217401680290a6612742f4884d0f2e0bfc04885a514561f9c02488551ac617b44168a2510620aec1598829106a00dc12b85410e1e049c006817f01b638dc5938bfd0e89003e2f588550bda17a4416884d001e15a2024c02b005a18fc02485d6834b1a640cfc5a90b4e1d1a067c03b14522ecc06789b507fe1b34117829f0df506663d1819f0141063e41586ab125906364d088d4823317144a74105840207ec08f811507b6014204fc5a51805022e0bf8ab3169d01fe17a87fc80eb12cc1cb87c9106d01ce12b887680af06e4148869b148e266202ac11900a1014e0c384c30dee00dc5818bd101b61b94028814902961d0c006844116de08da021c42d0a8100fe0e78c6f0b56220a01ec1b901a900ee01d888d007a0414432803f04d2066201fc10510ca00ec44685ef110a06e42f58409111100f643482b3031e21b201dc18d013e21a415d8861056621b402188910dde0414432825700ae0154029803f007600f401b8a6b104e17a44428dab0c71010e04f8869056621b415d8861031a220402188950d4201cc29981a710f221d451a84f710e20b8c0d24073831a220404f8869056621b4021889500e601d42bc86a1056621b415d8861020a219402b805500a600fc01d803d0f5a1eac3d48a2b00fe26d443886cd0d922c9451a831d104e21e43b587370baa022a0d3c52b0a661c2a0d2c07300ea267c3594043820a219412b807300ea1b143758a530836010c29582df09da1a8c4e586b2813f0414432809f033321b415b803510c1027e0cc86c500861bac030818d11020414432805700aa014c01f803b007a0afc134843906562814573809f18de2b644488827105613b40d34199820a21940cc8861056e21b40d2888900cb073c6198064834b22540828865031a066443082b710da069444886a104d2220402b805500a600fc01d803d034e13dc43a84710bd21c520d3c18d110204144328d9d0f5627542f486b3110a0b7c4e441a584ae339418286ef0efa0d6c1948c86831b063443682b3056e21a44308199820a07f20c6c18d10c20aec4348199020a219402b805500a600fc01d803d04ae1bcc0d281a7104e17a444281b9141233120d3c65500c90696082802f10c906360c68199831e22320cac5ab039e17945928af917f6303c05d418f820a21942f785eb110a1e64444418d820a21940c2c2570de6021a0b4c485035a032209cc2711879035613480d4820b014c02a803d00ae00ec01f81050bda209a082c1050b56077c2f985f1111a221430d86b517fa04c465082bd10c1048630d8662820b0ae443440a78dde16ac325861d0c0a1a0c1fc808d937a1ff203dc389091d007600e85a500f5007609c80a7003a2b7c03dc0591281007600e80a700b212c44a040598c8a) (ReplayFast.packedGroup 6 0x6f62d18481072e36b452c81cf03aa06f40648aa085cb0e5c06481b314b10a262d48c3e84bb06bc546422182e61ef2089c2570c961be403382210225055e260825d11da055c45a82890b4a17a44754289913a0aec2f488cb12b223aa12ec89d02ae22d432e85ab0bba177c1d381c90576097446541df8b560a220abc1df09822d8a09ac8ed0bd6089c50f88ee825f1a843d687d90fce04d42b986af0d6604bc1f8815685c723c415b88ae83371a442cb89d50f3a0f3c0cd41a589820692165c339066e003432c861d0f6610a430482cb0d79084e0c382ef063e0d543798212824f040c093800c85c3112c222854109710b561a8867f06a90b4e3d0879d0f1a1eac1c342d18e6a009a166c015187108ee3e782d705b607ec11d42af855e15620adc4f913ba0d9c53f40a98a5e26d43b786cd045e14d4267815b03c1000e054800280af015c4ab839518990b2629789f90f8500ee3f3803b0fd1047e08f82d6858f10540878782847337344f941d9847207620edc19303b50afe1d88c8e84c3098449a42b5974e023a068c32f01a10a8e05f8370834b0e5c0d28a0c85430eac22183ca853f00dc081800d0396086c0288393079a100c245429781b62d3a081c037052e014403c83890436071c6bc8102843707a410d81ea852f0e4c21e83cc80771e34515803a852b015c148c1b916963132145c39d077506762d485a303390a264cd82a306f50a1e135874c84f701b4034856684ef052c186829284e705d454140e184e60382137c0bb01c627ca133c39707920f34210837709fa2f520cec5a71af20672106c2690a790306060820d18b60322130c341123d0976064847482d31a740b4423f847e331212dc5b30c15092e2d385a9016508d60368541143508c63e48bd6845706b450c42278bd233ba108c21108ce35641f285b1070630b40fd8d07044a1d5a110c69b163508660fd8d548423048c108827914e20c8c10b421184f2119c0ba817309a60e0c104c12305ae085c1ee87e1022e01420f7c7a3024a13920f2c1b3143100ee3d78436801f003c1304003801e00ec0014137807604da0f0c00f0076289a03bc00f00ed070601d8356800b003c002418f801e099a0abc03b05d904fe0078862825f003c1e0410f8076003c38f4101801e1662074c6cb16b1038615580e9054d033e2d581e4815b2fb4047402d830e12ec0168846814f063c235409f8bda250a04dc4bb077a0eb43f184ab0b5e30e202dc6eb00c20bbc13589d1064a016c09f817f0252004c059829280f708c430c405b85de0b3201fc8bb0be6247a014c029056a00d42f885ed0be623ac476820b11dd00a601a88b5005209ac45b803f117e01ec26084bb117222ec54b809b118e016c46483130d5214cc1a38a390ba61ad4461409b814e1ad404d8c35012222f203dc035005200fc45f88b500f622e404f88c900c222f4070805b118e026c053c9990d361ad45898c34813713ac13588b70d56096c3078b2114fa1f643c6847b0b72230435a88c30bd6186c462405b80c20c1437386130d7a34ac0c1805b0135027e01a807b1172266434d809f0fca275435a88c3186a17ac1c585c5118a183c02d8ad5118d027e13588b7146e1f0c45d852b161d00fe4cc826b0d3a00d445a8187098601ec45c803f05be313418183050516231c08089a9013e232405388bd0a0e3872053c26b116e274c3e989b5015a1f0a04fc2e10f7e163a01fc4c300f600d445a80a7030e09ac04f80cf007e1bc435e835b043e25fa067c4c3030e1bcc4238ad10ee60d54016855319e605d42b7407b93321a74060807a807f00d445e84c3030e03bc45c803f11920a5c376875d12fd00fe13588b704fa02b4463845509de00fa056c52b0a762c3c45d403f807e1f0a04fc999006a078446285390716027a053c44d006a231435a8806813f1a6c3b4403f8076231c35188c50fee1f9c3f2878d13aa1e7435986af02ae133c2668211025e113c19f87171472043c396877506d202b41fa402d889a2b443b9802b8a9a15440064029806a027c01488c7006a23042f78c35014e2312014c1c1006a027c460802d116a00a410481ef0f261f942f788c50056033c45e402b806a22e446085ef118a00fc030802b0d422322067c035019e22ec2d7829103261c0c46487f9053a009a067c5af075a29042f1402b806a23042f788c5041216bc03088c90056295c3e980cf08da0ef2067c00f11721fdc45d8a970a86033c295853314a222fa015c8c10bde231445c85bf0b6e00ac6588a97116e098c34b41ef841216bc01a88c1117222d407781ef00c2232435082190bde23143b18cb1152e147c45b4219918222e427484f7117e061c26188470bde2312104c035118217a446141ef8076003c45c87f7117a17bc00141c1805a070414941e18986034c2268ad1049e354a0e0c0b3006a027c0e088c30b5a0e9c37e41c18bd2230204fc035005a0a4414981b3037602cc65085a717fa23142f588c314d203ec07e838c805b00a40168c4d006a0c1446382ef116e1a9418182df116a027c3ec87d3136a14fc1ca82630a02171446185970bd61c8c46280e1089201840a988c90c7a25c204fc39511721ac4359860f09d213dc17b8501117e061c22384c3181a16341e1854514b500b601a802d189900fe27484f70d9e22fa016c8c10bde30d4462864b0892)))) (q (q (ReplayFast.packedGroup 6 0x16c4074409189b2018409d81230402264c12d86cb01222e3a008c0c300c204ec008812509b2264a008c0610276030c13c80eb029a052c28787cf00220662075c0610276005410085b30d1103a609180e900c204ec00b80b9171d005e00b80148187005c00a83e50b62018409d811d024602e40748b8e8173048c08e847307ca16c40768dff1a4601441e9800c802b018409d80150172030c00840b98f463634272828307ba0f9413c8d848023018409d801101720a0c18f832309aa23c407582b30052237205cc061027625d446e82bb115e35e421f401180c204ec2d883e50fae03f40b982830412004200ac0610276045c06180150171030e61682390a16086205cc061027602e4061420983fe348c2058d54817309ac13880b88187045c3d180610276028407e828312ea030a07ec7d70b62018407e8547149202446bd401580c204ec0a581c30b621f5c00a897505060a7c2a38600838704ec06180b305c60c7c4ba40c38276237415c82b3004623c459280c309b5045e3d18061027613941ee83e504f2310c31d40fd98321e8c1f184e7085a358c49f841d1b4d030e347813b183203f436580c3001a1b544a28d63094503f636a894504e201a41998211024637d448982d70fc2085c295854b02e610143d18209022e24841c18b1f00a2101c20180fd09f21e5c1568b8105fe070c302863d0bad03f63d1839d101e0f0c1e380a101fa1312061c1ff0662030a146c65b0019099e260826682cb17a40b288d685170184037416b851a05aa125c5b10405091663087e48473119c1418d8d07c6142c61684e7188607ec14f82db0d362032105c9331a86243a0cac26905562a3c4f941758b6618aa003c269000e0dbc4c2416589822ed209ec5a90b46092c6bc8238820b0ea400640858c9a1b8c16586da80df0414042892904160594469824500de05d4158406f810a24a4105806f122e04f40ca856b076a1ee2122cc1112560214494806f01ae245a09ecbad0ab101be10580851252065424a856500de04f2105c301010a24a40b288d3032a2494174892f0416245c09e82b9117a2c940e78b7905ea0a2c122854118661cca145c1cf15f20ab44b980cb05150bd617a87e71456021449481cf062226ac57c80cb165625ca17ac08512522c945bc8195124a27fc18881d115f1082e105813d827a239a105c195010a24a40b282e905ee043447c831f05ea082a180c0851252065429582e916ee0214494816511a60acc15c82bb11ce22f445281cf01be0e8464b887f18f612ba17bc08500ca24a2174c6e71335082e138820a827b059415988d2810b021449682e900fe04f2174c2e9010a10ac49642ed8dce26b20dac2ef04d60a4a0b2c10505d624ac0da816483f31bac0fc4165925204f449485e90bda059449342eb860a1ff2174c5e9124d05861928b6a80df01bc082415f82be05845d940898dd20222158c2b305720aec47388bd05622292173c27103ad0ac60e78c92853f090c14bc17508620032082c085125901560ff81fb020a00341eb83e100a90a0e19087a6832b02140ca420b962a16ac35c41b58cda06d439941bd818e32320dac5f300ae22f20cac51d1259059650f88bc81ef09a42a08351031205942644085810a22f407b85f1124d03de1058085810a065407b88e6832b02140ca892703722a2c1348417036a04f44944195810a16d439980f70562239a093cb0b0e4d03de01a82b71149021646982b905660aec45e88a5010a03dc473810389820a8c0ca8127006e0a7c081869908d211946f28483076d049e2608126832b05fc14b40f78566239c15c88bd0576229404280f7000223e418f8b53125205c409ec5eb125503de07b81bd030e1f940ca813d0cf21bb46544195832a24a40298a51124e179c4954195839e061625f8187006e0a8c252821b00a104f62958553125e1b24366863d062205c4495863f032a24a207bc4bf08ca0a0a042c2bb114a0acc47382b9117a02142a489290bd615b4495408592120aec45282b311ce0ae445e891701ee0614492808512522c9447c80010ce61f942cb8995140204f449741858576229415988e7057222f40c2892b0bd61ccc3cc8928833f067c54a416d84ae034a042c0f712121ab40b682b30d5a0b9c60c85eb01090b9e492891705ce1e3401085e90bd60dfc493809d12550b9e15987d90fce1acc142827f152a1e2438e85eb0ba20214543892e85cb1e3439182811529082e45e82bd114a0ae446985f30bda24ac10589288183130406042b18be217a445e86d5125106f635681f11831065e4938061128103fe05880fe8323168c32e80cf1646177419c81c90bb1020e2d18a0d072e183c0de84010da62f54260819712ae0a2431180830a7e0ba417287df0462064418882b10cba0dd42ec85dc85633064158419185ca168c50681970a7e0b9c30d8623037a1b4c0c886f505d50b962d18a0d0c3606f41cb8e4f0bee0b92175c2890fbe08c40a383548323168c506861b037a020c0cb8289131a19743868e3505ca146c0c842e9832e06f42d181d10d3d0b960cb839714b20e9c17281e316710ac6274850f16ee0b8c35787d3136a1b3415842e78292011411841978b4606f40cb86b50d3d0b960de86d3072e168c50680fb1c9e107c5f841978b460e5c52c8b9f032e168c34f81bd8d3a06f43e482e516f5) (q (ReplayFast.packedGroup 6 0x69c0ee8df705122fd20d3c4c3030e00dc0fe81c9074e022c5fc4185898600dc0c38107147607ac47681fd12ee086c1e583cd17f209cc4b78221030a052c2038239034d07ae2618037030e041c0f582511a2a1b941e581e9079a01440d7836b016109ce3788aeb0b2905c626180370795017657b8b7b02e2294402e827300e5087657b8b7b043a0ba412b80730886112443d8097137a064c6ea877c843b08741bf8af7169a2dec17f8d1d006e0f1c1ce84f90e4228ac05187ad0aea17ac0bb841111da2c9c1d5897704ba03ec15142ff8dde095c59f8633140e26f4580421d95ee2d345bd8a9906ca1e244dc839d14521eac5d985750ae6032c0bb8435006e2c9c1e382ff0dde095c10e8b3e85ff2bdc5bd80371a3a10442f582f504ba23b2174cb4d1a3a17ac2f78d0905d2392446c42f78bde3422174c571112e10d45bd8af7006e097417b82f505d10bde24a8571019632bc17f82b304b20bda17fc495195e032c4d082f7976628ac3d68a7f0ae60584274806e85eb00dc1c580ff01290ba601b89770b4615c428082e917e10b9e01b897706fe168c27c839d078e0b9c174c06b084a01c2173c5711abd0b760d582db88220acc15b8e4d006a22a42f788ac8597020c15e80c11155099e13e82b90045099615d88ab057617ac4564157810600dc13340498f920e5c0ab80491a41063e132818e834f069c0e18050839f060432b41678de6073c0b342c38246073c16b869d042d0afe1c580f901ff060c07f42b18b4e2cd2157c5a915bd0ab62d383910b8907be10381ee82a711c401c85a708de283c0a983c7085e0eda0d4caa1035209ba155c4490da107c65b2823f073212442378a0c83df07c402840138252004c059419b83de066c006416f8d7a1aec0f889bc81d703ac0b7806e852f229c01288a284eb033c2d5865d150a183c2b1865d04ea372450285590695046e1d68a930ea5033e2ce88d5002e236c14b828b0bd62bdc5bd88d91c9a00dc12e81fd0106168c468818d119e13ac12680cf0cba05fc55985dd164e0e7408d424d8b4609346af80fa853f214c0064297852e0a7a0b8caf702e22dea151cab300190a7e00b88da852f19b4136c5f312aa39343cc88b2829b14b40a6409b978e026a126c667057d090e2d2826c8267169c099423d898e149211cc4c70a4d08ce26385228027131c0094129898e04a210cc4c707cd01be272806e842f13840374125824a01ba108c3df00dd0826285806e840f144c037420189b201ba08ec11d00dd048e091806e83f7135c03741f987b201ba0f8c51100dd07be2ad806e839f152c03741c38a1201ba0d3c50700dd06961f1806e8337155c037419987ca01ba0cbc3dd00dd05863d1806e82bb11b4037415b88ce01ba0a6c4eb02b504f61348232813707f404d4081897a020209bc3ef0875006e00d8136827716ac1b9401f811210e200cc6a70031001600f8004826b0c9c4494133933204f2098c54105cd047e26082a281271bac04941178caa293208ac465034d0446313813081fb005c38440ed8716081a071c65701c503ae26f806e81d3139c03740e3839e2c8c50080c38d36093205fc1a5072e13043e488370c6102e62d385a901c5029e00888f11aa21aba048c227026a0adc455408580120c9c0ae406184f20b5a02cc8110bd2205202ac8dd09da235200ec4b5017e217a00bc0170c9a0214371861d14462a4418389bd0db60ff460a401795ba005c3e6801d0cf6007400b805511fe17a447e4055803a07e400b806100de015422d822880ab00743e681f9002e0184037888b00aa1de42968b6880ab007432686eb002e0044030806f09da01543d58c350ae6095c63a40558f3a133c4ea819b13620b0c3cf401d83f21bac3e6864d0e321adc6298566802f007400b864d0c3605d42d2860500aa018419286eb17de274436e8d5d07f500762d2864d0c36181403080170c3616942e386bf0139005e30d85ca802b09e408f40118022306400a865d00de1a8c32684d1069900560088c1900de1a8c053801515ba2e3a00ac01100de1a8c0538c19002e169430380150c0a01544e888dd03fe10fc192829b04e20cd40f889e310d60d2a00bc01100de1a8c0538c19002e14fc0e982f30ac62abc00e8271055e08f45a287ca803b004460c806f0d46005c0e980a7155e158c29f801d026619a200ec8f10ab2323c2168567022a274415988dc802f005c008806f0d462e3a00bc011014e2b6c60c40158022029c0b08c188023018409d8011002e09e409282010b6600543068afb07c60a0a00ac0610276004409186cb069a0164263801704f20494350801d0bde005200ec123023a044400e40598022018409d8017024a09e4091811d0122016400ec0ed0912137400e40598022018409d81230d962e3a00ec5b31ace292c028800d17be2d7a00bc061002e131c09d80110172016400a40178d42030a00ac93f0d42065a008c0610022007400b401180c204ec13c80e9002a1f3c3d1863b003a004200ac061003a03a4030813b18860f744c9801481d3018409d827901d20f8c301828305b903a6030813b01d2139c27187a30402096c02287ce81d3018409d827901d210c42c287a303de33fc14f82dd03fe101407a80a103860076350801c81d307ec10b82db048608943058699052e139a048c0610276047426c8091024a) (ReplayFast.packedGroup 6 0xacc0248af701f6004446e80a113aa1acc27480d9055a0abc05a823081b3003c1598af716f6342472685e911b200dc26082a1012d028600782b311aa2dec06788df00922bdc3f289710d922334295818d0f6e14bc25a80d9055a0abc13c8c39024a02d405040d9801e0acc57b8b7b1a1239342f480d911b103ee03480dd93ae03ec29080dc81f701244eb86c106120372076c0cf11be306c12884e9183629bc57188cd06220bc41a840d38de2145c35d406996f6003c159804915ee2d340348d1d01a6237400cc0ed15ee2dec01b800f0566033c46f804912aa393406e81fd0b462f4412e809503062344280838b05ea02c40658caf0032081c0a740ed819e237c5e985ab03fa234472686710f022f4404a85c511aa0634360837f09d21e2c2b940dd801e0acc57b8b7b12aa39342d18bd101f1034e00782b301a623540348af7030e2dec00782b3098625540478e4c81a72dec00782b3019e237c35080691a3a2d3457b857109ee17bc3598d090fb21e34515895503fa23440c682e7004101a65a68b7b001e0acc06788df00922bdc077825700d2034c46a809b0022237427b86b30fa61f744da87af1762037446680ed06a205dc2bd843502961a1a076cb7b00922bdc141832300bd037635987d3136a0c6c3ee87af0ebe0c4c1318a6f0f820b1431e822d0d0e043c21a87410af604b40bc409b84ae034c46a80cf11be1bbc361835b09d205dc31a816f05922332034c00f056601a446e89bd0dde2dec12b8a0a80d32d3400782b300ba23545bd80cf11be095c0248af70d4213dc35987d30fba26d43d780a7031a14bc0ae809b029613c45f7806d069e01a2053c6c9153615ca024caf716f6012405380ab84ae02aa06cc0d9076612a2055c037068a088c0f640a7801e0acc726804996f6003c15980cf11be029c30d8bd315ee14fc02480ab006e130c4bb825d17e2003407d8ab301fd02ae5bd8af70306023e01b8b03169e097404783a701d9029e0538b4d15ee2dec08f853e814f003c1598b7b019e237c57b80490c1e11dc30d86250a7e188c68e818311ba00dc03488d101560c4414e83130032233462183550e861bd4053800c8157234401b80cf11be28c416884e909ee23542f584c30dee23645fc8caf02e609740b0821680d312ec01b80690116041c006818502921d0a053c1c30585022e06e806989762d3a024c00f00920acc06740498a7e04ac30d8d1d001e0adc1598af7009233a4207860f16f6047c5a686230022237427b8ad50fa61f744da87af06320c6c4aa813f03fa26842ba404996f6003c15988d515ee061c29f80370882130c5818b6f166d00ce375825717de2604146400f814e2bdc0348b7b011623b40fe8259199200cc16f81451a3a23a40248ce911960aec2da8bd10b46020c5a68095002223c41a4866f158e2b0400780ab0c8619040aa813e812b0c2407c408b828a01862f58d1c80672bdc019818302fe2dec01b80a717a202540288061011506165fa82cc806700cc045c145038900ce045814500922bdc03488e916f600dc0fe8cc9014e2f4404a85a304ba020c028885301f20ba437a803306a9029e0a282f71a39022e0a28d1d05ee2bdc5bd81451a3a00dc3a180a7030a2bdc5bd811f028a01a4474803703fa168c12e8cc905d203ec05880ff01162acc0068c7902e3069430240a795ee2dec0a28d1d006e183c2f588ed04ba2bdc03488e916f6047c0a2803703fa332412c88e305d203ec05880ff0116032c6578499029e1e4c10389d5014d051657b806916f600dc465825700e607b40c9814502e218c42e1818303220b545808dd50cfa1f1c04b419195ee01a45bd8145017e232c0b8862d0c1e029c3ec8a2b0c62060c5a6814916062c9c25d80cb1996332412c849882e302fc5e8814b00e600dc12b81ed032623a45f786870dde10d4221844911e20d2404b80511baa060c1a8814905e62c0c47084bb04b217020a2cb7b15ee052c01b82571a1205141a2414b80e6095c12084f10caa025a0a2c0371c7e110c04b85e911d9017e12b806d0886157c278404995ee2dec01b804904ae01cc37580d114aa07b44398b3100be064c5f781450c5a380a024caf70092060c0bf8d1d16f600dc2f78d0917a2025402885eb11da01864bb829e809334741458b7b011601242f5841111da2f4417685a3029603e2024c28b00d2022c68e8b7b006e232c030804905ed0186474828b11e213b400880a31a3a232c5bd8b4d1652115423e85ef0f1a34243ec85eb157a1acc47688e105be06441268060811701a447488cb16f62c0c59384c10976032c5a68cc904b213ac012821d0f26004447889b913aa067a034c17108822dec01b84c3147601a404580dd12b60032045c06900ba2dec2618037030e041c51d808b034637dc07681e9035e023a0d1c037098628ec0c38107081a178a045cb7b006e130c0c38bf900ba34740f484110bd606bc47683a7011501a65bd805d02e2110401b84c31476061c034800d01ba07ac0d381a303b907ae5bd8037098628ec0b88441030e0174034800d03d607241e4808b071610420f5c05d038b34740c2c5eb11d901a601b806882e32bdc02e8b7b006e130c51d8187030a05c4034c069039a07145fc88ed187234541d280ec82e300dc2618a3b030e05c40b9802b17f105c62618037030e041c0b882370296))) (q (q (ReplayFast.packedGroup 6 0x70e0088694837f001c66041bb800e34d20dbc011153d06ce0088aa48363001c65641af802215da0d4c00708c5002e008800a82ab00440aa41a780220e7a0d1c01117610686003848682030044080419f800e20720c9c0110d91064600884ce831b0044266418580221b320c1c0070de9060600388dc82f3001c4574173800e244a0b7c007129105b6003894482c7001c49b4147800e25320a2c00712410506003830e827f001c49f412780221aba091c0110d61046e00388c6822f001c48140c78ad214640634105802213b405440f98a5603a207ac06105ae367c141819b034a03a206ac6f301aa14642b440c7897a00bc68986ca80cb1bcc36586830d0a111403240ab897a113405580c71836089410f868b0cae06040fa40d18c1e192c5724015802a0032063c6f3015611345ee8c1a815712f43678d130072195c1508b0500cb093c00640338066253c0328095801e03b4133406580663932022c127191900ce0078033119e2434133807d0f0900ce003800f008a019449f8cb51262235c06182670576095c03e88a9127615b4055809512821bac0688032812b004448d8931102232dc08086c90baa17445524065802e0114007806504ce01f404a8da3008a003c032826700fa0aec063805d01c7058c45540c7808a01940078267057601f44b380c30bd2004427b82571156247465f80ab08a616ec3d587e5014d030e00884f7050209fc4fa81a0812b001c6d3407d8186120a032c107002e237c007806500fa09c40e88aaa80cb003c08d8065029501f600388d511ba13dc3fd800f031a23440978a2b0be22f3c45980cb189d0126307864b009100ae12b802f0de600f40f381cb038e21cc015887f1665018608e8b1f00c1011603e8095018e24ec0228162818f0254063804584ce05b436780450ad1031e04a807d018d035625b844d1b0616542c3802a818f17a416c409580fa041a046c02f007a1b2a03fc64b0b5617741d380bb041d01f6018800e80df1bcc12b803d01c500c632585ab022e17743358a850a820e9c0ea813b017600c415440118022001e28e806f05d6001a037c007002e01fc063800704ae1bbc505808c807b06041948358800f001c01e86e709f500f64a780070dce077a003c105007a01bc03e813319ca035400381b30c6e02cc1c785c480fb00f4014806f801e01bc082851d012a01f4063c10d070101065d885730aea0b1c020813e80df031c46d803d020a188c2d282b900de2312063c07d020a031c06ec5eb18c9031e2d28623147a14045e5865f072a0e2c40582190c1501f601e81050c461694037c00f17a200dc15785c5057e0e2c6bc403d828a041428e816f00fa00f467280d5018e06cc0dd80dd02c207bc55081a900de085c21480f504f615046c540dd828a05bc03e8ce5018e1db408280d5037606cc134851d060a188c2d28803040609dc1fe8232812b1db41388173023a048c3fa857d03de08040fd81f303ee003409283a3056101f6082807d029616945e581b702f101f60a581050b4a188c0a28bcb0b8a06dc1ca838b012a03e44018141028e1db411a8dd900fa03720b7c16f020905160a28b6281b31a9c06c4145820a003c0a28999060a32ac0dc816f04862fb20bcc1ef012a200a0b7c5a50c462832082c16f02f2041446d826702e30b74076894e82df06ac16e816f01aa06b46728171129d05be6d78105835604140bc85ef05ba035467281ad02e205ba0bcc2dd01aa339413483050a3a0dbc1068629187600d410a81790362096c1fe8ca082f3085405981bf0b62013c3058233033105d62a081d682e70c7c3c3417198de31a403283290569041616e851d0bde041447e810d01da05be2f5893a820b0b744a78b250355017606f816f00ba0024082416f874212ec43f896082d3228415d88ce82cb00a43bd414f88aa13ac1f9414b97d2008a0a2c305139104b6467845311a104ae22a8b42823f13d417e410f93ba2022083cb4111ad03ee25b836d01760eb4549867481db16ac24140e1884e0862030c06102461b2a06ec887043103663e886c90a5e2462069c573016b14b42978922804f273c01389188143119406481690137071c070409783aa0382021cba5104a010c1bc408f8b4a16cc55a408b933227b40314077832e182a00cc2ef00322b84141800d024615fa030c11d00be2d6c092405f833216c4302405d82fe022a024cae10b5605d430281a50332065c141800d1886005200cc5ab0cbe05c2007c00f05662dec030804915ee017400c88d500be393200ccb7b15ee0124030805d1a3a00645a6808305ed006600782b315ee2dec03081fd11a22684024805d1a3a033c46f801911ba00443fd80ef08a613dc2f78077025e342454c8a2b05cd017e0c384c3011d017604b806b00bd00665bd8af70092017416f800f0566006404d88da80330374336800f05662dec57b804900322d32030c00f05662364030800f0566236402e82df00922bdc5bd82570bd2342401b814b17a213c43a186870306112402840698c0a18840cb805080bb017431e806916f6003c159804915ee028415682af019202d40b2808311b1028600782b300922bdc5bd8d091c9a17a412b868711b2110c04b405d80d2003c159804915ee2dec05080d300ba3932069c4bf030e0ab415780d3019202d446e80ed091902860348b7b001e) (ReplayFast.packedGroup 6 0x313411f817d0b4e0e2c1e6807900421712019c00104d204cc1024011800209a40ad8010805b027c462402b800209a4013823f009e2a9c53089cd01ca30140c481b90fb5009e000826900960c0c0a18ddd12fd008e1ca809c80431a0407b40158002287c1348b65047e18c41cc8bc5055a09ba008cb650c6208fc10481f0801f17a409f400b834a10ca004c0910001001e13e8000800b0cac57c400385e22cf2000c0030002236c136800e800302540038001001e236413382bb000a22aa003c5eb0006236c133800311b6000400782bb115a001602980048003000c4aa800304ca0004001826712a900060078003000e1b1414580cf06562fec02e800104e236945018ae71af2092400685b10dc20f8429586050c1e002401985e1068618946b8810903a613bc09387d30ede0642004c5b101920682000c00303ea000c4a7824709da16d400181570686254c2828001157a19cc3c987ab0fb21e340a68412800f000c4aa8003048e00240038a35000a000c0f5829b058216d400181570bc213dc0618011102a250c48e8cbf020219bc0db800b03ae2a540f0828502aa07b2008c4f7000617ac40c8261123e040454385d50ba206ca004c00303e9001e002800303d60a6c077805d02ae091c4a9850509ee00044c387930f561f943ec81a30a6e06dc3c6831508b207041058bcf078900164a78003800a000c007806f00462fa40078003000a01bc379806b015600ca002c003001e001413380cf0006003c00282670296043446682710272280c0ea8d790b5a083a002c79900f9000e00b8003001e00140a58065000600140a580c70065001600388d9000600142f68022800f000c15d8267000a22ac133800f00ca0aec13380050bd222a2002c6f304ae021c0074003800a000c46c800711be17a446b8ba111a223544d081810ff604b4262816909ee04bc01d8a2b150e175424b400791be17a446b88d5001e001c05f8397033a2e7c55580470271001e46889a103021fec336812d119e069c27b812f0bda1e3451588b300422a5424c8497061604dc05180cb0baa1d9c0d74003800a0aec00380031146229c45888ab0a660aec3f9817904ce16d412b800f0cda169430d8a0d02d2114c06184f70202075c00a80431b65000e0078005000e099c03981c704ae21ec01b8bd1017e19b42d2861b0012051c4a38939122a02dc4918343002200ac00180b50f261eac5d984f901a6032c1ce843505ea0f1a008c923028e071c04c89050022000433980b50f26174c27c40098c361694133825710f600dc0398bd1017e16d4004819f037e05140b1816d02e6074401382c1005613ac02287e702021a4c0f9402782e6067c0e382570132045c008825f09d604043e880a70ba21dfc3d540098c36099c05f85b504ae0ae43368009102a24cc48e890f197e030c27b81010bea2a1c05381d70f6a1ea43dd81dd0c910026133829b0cda002416085e1005613bc00187930fca01140ac80d9004e2464323815f03c1000e4dc810f000500ae034809c8013186c2d2826700e6071c12b887b006e2f4404c800904be00043d587e50022036401580270ba2175448c890b0d8e06ca015c0b509da029a008c0771bb201440cc8d7901fd002630d85a50b6a200447b88fb1a6223d40dd80c3020207143d580a6800f099c15d800f0066040c0714005800a003c016814b000e113425b8569017600ac2e183c2800f0014016814b01aa00ca002c00f0536001c2da80850296002400887fb11be060446a88d911360154297812f0f1a01d40b482d308aa26ec0c6847b01e602941f58361000a15d41c285a10f521dc40c781048023002404280070cda0aec45888a702f21fcc29784ed016205a400187ab0fca15d40eb80108013001c042800f0296010412b80bb0012039405c861b0d96036c02f8607088611fa004c15d0012066c2574041863e010206dc61b0d961a1a05dc3a50752150469940b1829601d40074085801e28d4042856d15550216007856d04cd010e00087e50f561cc4008c1550021007645485e91155001e0838033000e0aec0714007801e037c5d28a3500860de4216854114c202ec00e80090336062c006800704ae06c471b4009801e00240428380815f13b4485406b8de6061c32980b100d60ca406d803d06aa02bc12a814902620502058c5a30cae00342ef8c8f088a07541d886831af218c405880ae81d314343e8897111ed000e4dc8003137502a60e68de680d30e541c58c431ae207dc08e8d47024901963798257007a186c032404583be0a6c02284550a5e02a40c281d70f5207840aa8574802b0a6c1608015014e04143d440458b4a186c00ac31f002a018431e8d710fc2064c0cb816101f1005603087e10c0e1814034805f03fe06941798014808305745018041008a34cc05c8c4304220ebc1c7837c808b0c7c51a8044818b01840748199034a09e411d407588ca0e5c08184b300ea045408580c507521502085c48f106e18c40858b810b8907de18f8aba83430684531404184e2280c09a8de880230044020418f8022063a053c011014d001e003823c83eb001c26d4055800e01520f9c01105c907be00382e28153004405441ed80222b020f5c007059d07a600384a683bf004429a40b7800e02da0eec01107fd075e008822e83a3001c67e41cb800e2e3a0e2c0110f1d)) (q (ReplayFast.packedGroup 6 0x2d8a003c02302e2005c0028009164a00442f0800b008a001c27784550012000c002800d058203f400a814f0a5e1e243e987a9023e26ec4e9801b14ad001e002800b0012011400880490026049c3ec87d3145626d400380048027000c0048005164a178427b8014802300d4004c009000a004400c800b0b4a007c30d8bfd162600940284009802630d400180290011004e0108c3480030004002800b0006004c013801d015a280a000c00d00be168c090861b0c96076404e80010c0a2ce45a3896501c100a6002800b000606f4013400f800a00341f685ab0006025c1f44007800e0014001800b009601840628c8d001e14ac02e4021800a00a4010802f0055006606e802c80030064000402f82d60002015c1b5000100a61158000804f283c000402582fa0002010ca190001007e0888000803b1e44000401385f20002008cb110001003e4ba8000801b09ac000400b85de0002001c001000a09ac177800317ce07944e48293009a02cc006828b00b627441928129050e05fc03d8350800700040028041001e000400280030082002c00082ef051627441928287042a01ec14c8351017a05fc009400d80020104002800d001f084c014400d8002000c02080050017060c014800105de0c7c1a9807b03ed000e000800500820bbc1358029063e0be403f8003162a2c7c04787ff054d001e000815d05de09ac07a4005801600140088b63001a001c0448563008600f2003c0210002001c005800500222d8c006801d0516003c02a84ed0f2a00ac0a8812b003e1e4c4dc89d5038611ec590859706fe183c13a811880430044002800b16c6003400e80310106037200fc001000a004402a800b16c62814065828b004a0a5c15e88ba803b024c0108083006d0046000802900020034099800b04d22b9c502801118b22fac0384011800200440068133000a00ea008c033001b001400681aa800b000400280410022015c50f80590bd61dda008c00505b6003600b800a800b00040058269140a01040068cf1000900360008471000b002c020800104d2001400f894e80170004005800d005e00740238011001e2d8c01887910056013c2d18027007e014c29d84ef0cde2a5454c80a306fe19945074027801a011c5b1804f003a03ec013402b91720af445040278002002c006804716c600e400e802f0306009c11f804f0b4600ac262839507a100ae00085a30f2200ac43f82a4809f011c005800d01ba00c2023c00100520004134804702ea01b4573813a808f000400e8133001a002c01dc04700763192023c03b128500c645682bd118900be000800b001a00740418b570596230a00ec00d001606aa006c00d00ae000400e800b02c90076076800d80160104006801d00470a54000401d9bee0adc6fe400d800200341488ddc801b253c005c001004601bc00e802300160034020872503de000406880450ad200bc16f8c4d081618f432b812302ce28bc074400d8002002c00e8023005200d4262864b001a011c00082570df231342d580310bba19ac1df81e30d0e0a642aa8b1e801b000412b86f9189a16ac02b89bf0152094c1508099001a01440bd89c7009e0e9c303839b0cfa0f32027c3cb0cfa198a01ac113000100c600081c905f5008e018800a803b035c005400f82360af40bc400b8002002c0b6801d02f20af408d8a1f001d007600080290066000401a8c348017000400e806f003a002c0118c34803b000400e8a1f009e089c02cc8ab056e23b2027c0010052007600582570de60232008c8c9057a22c2005c001001601bc00080650017002c0088037186900460008a1f17ee0004003800b0022287c020867b016a13b40278059025e08a400e878d14561fe407889bb0b91013e000826900ce2d940058011016a11242768257163e01ac2a086870c7a036456387e905be1ebc30b87268023002c0278011186a013e005804100c6065c02782570c3e01ac04d824b00e5018e005804100c601a40cc81a500e7000413481350136039c264406980023134025806901d6283a034c00104d207a2031c00104d2019c10480a104ae0e4c2488073051e079c0e3806900c501ce00080a104d2019c10483930922022c034c1f901d5002e000800b00d201be0148b6280d300040058065943e00a4004401591d20adc453400b8002002c61a801500661e440ca826f0172186c5894055917e0af4453400b800209a409a806f143e095c05d800b00ca015433d806b0c1e0914034406f800237a4264406b8886193c34340698002183c58f8b2106061f743d78bf7139e14bc188857502ee0b52032c0010966019c22483930785002e00080bb04d204d40ae819b095e039400684430c9e002a02fc72b0001014e0b0805280bb0c440c280cc80af015c000405589de02ba029ca7b0001012e0008161035a0d7a023c3a70839011601781cf1b2d00f600086ed04d20cac3ca8a05004e04f40a88c05047e12b401e81b903b60e545d3806d04820edc2c186de8087000402186ed140a009c11f804f0a2a111c25e80810942162a021c0c10001010601a8000806f00dc010403b800217b42f5881b1189008e00082e1143e00cc01c8023009a0c0c0be84b9071615041d183c680470004011823e806f00041348b65047e0e643188033141a11240a940118022008601984c500720aac00080330072) (ReplayFast.packedGroup 1 0x1c000816f039617cc011811a80030024002800301060002001c0050012001c00181a9164a07ba003c0070016000c0148b628017001c0048003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438090 : (runProg 6 (evenMask 217) (s2438090,get4 s2438090 0) p2438090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h60 h64 h92 h96 h100 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2438090 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3911,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u117 Z1048 117),(R u70 Z1944 70),(R u117 Z2739 117)⟩,⟨⟨(R u1 Z370 1),Z3999,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u28 Z1272 28),(R Z2142 u58 58),Z2901⟩,⟨⟨(R Z576 u92 92),Z4086,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u96 Z1518 96),Z2348,Z3323⟩,⟨(R u96 Z775 96),Z1701,Z2467,Z3666⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3938,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1100 70),(R u71 Z1991 71),(R u117 Z2783 117)⟩,⟨⟨Z417,Z4021,Z417,Z417⟩,(R Z1348 u59 59),Z2209,(R u57 Z3106 57)⟩,⟨⟨Z619,Z4130,Z619,Z619⟩,(R u96 Z1562 96),Z2374,Z3384⟩,⟨(R u65 Z837 65),(R Z1769 u36 36),(R u57 Z2503 57),Z3737⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3959,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1155 71),(R u100 Z2042 100),Z2814⟩,⟨⟨Z463,Z4041,Z463,Z463⟩,Z1428,(R u100 Z2264 100),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4152,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1615 96),Z2399,Z3469⟩,⟨Z896,(R u100 Z1836 100),(R u52 Z2554 52),Z3830⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3979,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1225 57),(R u57 Z2081 57),(R u117 Z2845 117)⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,Z1487,(R Z2325 u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z706 7),(R u1 Z1647 1),Z2425,Z3591⟩,⟨Z978,(R u117 Z1890 117),(R Z2643 u116 116),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3919,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1063 6),(R u70 Z1950 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u1 Z379 1),Z4003,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1300,Z2161,Z2909⟩,⟨⟨Z580,Z4114,Z580,Z580⟩,(R u96 Z1523 96),Z2359,Z3328⟩,⟨Z787,(R u100 Z1721 100),Z2473,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1110,(R u71 Z1999 71),(R u117 Z2787 117)⟩,⟨⟨Z437,Z4025,Z437,Z437⟩,(R (R Z1371 u92 92) u123 123),(R Z2219 u123 123),(R u57 Z3118 57)⟩,⟨⟨(R Z628 u69 69),Z4134,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1566 96),Z2381,Z3412⟩,⟨Z868,(R u100 Z1777 100),(R u121 Z2523 121),Z3758⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3963,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1193,(R u100 Z2049 100),(R Z2829 u53 53)⟩,⟨⟨Z472,Z4047,Z472,Z472⟩,Z1453,Z2280,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4163,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1623 96),Z2411,Z3491⟩,⟨Z928,(R (R u100 Z1849 100) u116 116),(R (R Z2591 u116 116) u122 122),Z3840⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3983,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1246 121),(R u121 Z2098 121),Z2850⟩,⟨⟨Z522,Z4069,Z522,Z522⟩,Z1499,Z2329,Z3298⟩,⟨(R u71 Z721 71),(R u1 Z1659 1),Z2431,Z3610⟩,⟨(R (R Z1001 u92 92) u116 116),Z1905,(R u60 (R u52 Z2649 52) 60),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3925,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1077 6),(R u7 Z1962 7),Z2764⟩,⟨⟨(R u65 Z399 65),Z4011,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1317 u92 92) u122 122),(R Z2168 u122 122),(R u57 Z2926 57)⟩,⟨⟨(R Z601 u5 5),Z4119,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1534,Z2363,Z3341⟩,⟨(R u1 Z811 1),Z1727,Z2485,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3947,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1139 71),(R u71 Z2004 71),Z2792⟩,⟨⟨Z448,Z4031,Z448,Z448⟩,(R u28 Z1378 28),Z2250,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u6 Z642 6),Z4140,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1571,Z2387,Z3422⟩,⟨Z876,Z1784,(R u121 (R u117 Z2531 117) 121),Z3763⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3967,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u96 Z1200 96),Z2064,(R u117 Z2836 117)⟩,⟨⟨Z493,Z4053,Z493,Z493⟩,Z1468,Z2304,Z3245⟩,⟨Z686,(R u96 (R Z1634 u92 92) 96),Z2415,Z3524⟩,⟨Z935,(R (R Z1875 u5 5) u53 53),(R u52 Z2595 52),Z3868⟩⟩,⟨⟨⟨Z315,Z3987,Z315,Z315⟩,(R u121 Z1255 121),(R u121 Z2106 121),(R u52 Z2865 52)⟩,⟨⟨(R u28 Z530 28),Z4075,(R u28 Z530 28),(R u28 Z530 28)⟩,(R u96 Z1509 96),Z2337,(R u96 Z3306 96)⟩,⟨(R u71 Z729 71),(R u65 Z1676 65),Z2435,Z3632⟩,⟨(R (R Z1027 u5 5) u53 53),(R u6 Z1921 6),(R u60 (R u52 Z2662 52) 60),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3931,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1093 70),(R u7 Z1971 7),(R Z2776 u53 53)⟩,⟨⟨(R u65 Z408 65),Z4015,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2193 u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨Z612,Z4124,Z612,Z612⟩,Z1552,Z2368,Z3376⟩,⟨(R u65 Z830 65),Z1736,(R u57 Z2490 57),Z3722⟩⟩,⟨⟨⟨Z188,Z3951,Z188,Z188⟩,(R u71 Z1148 71),(R Z2033 u36 36),Z2797⟩,⟨⟨Z454,Z4037,Z454,Z454⟩,(R u60 (R u28 Z1390 28) 60),Z2256,Z3204⟩,⟨⟨(R u6 Z651 6),Z4146,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1576,Z2393,Z3441⟩,⟨Z886,(R u100 Z1826 100),(R u52 Z2544 52),Z3817⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3975,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1212,(R u57 Z2074 57),Z2840⟩,⟨⟨Z504,Z4057,Z504,Z504⟩,(R Z1478 u125 125),Z2311,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z697 7),(R u96 (R Z1638 u92 92) 96),Z2420,Z3570⟩,⟨Z945,Z1883,Z2636,Z3876⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3995,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1261 121),Z2124,Z2889⟩,⟨⟨Z560,Z4081,Z560,Z560⟩,Z1513,Z2342,Z3318⟩,⟨(R Z760 u32 32),(R u65 Z1684 65),(R (R Z2460 u44 44) u64 64),Z3642⟩,⟨(R u117 Z1037 117),(R u70 Z1935 70),(R u117 Z2730 117),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3912,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1051 u69 69),(R u70 Z1946 70),(R u117 Z2742 117)⟩,⟨⟨(R u1 Z373 1),Z4000,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1275,(R (R Z2143 u44 44) u58 58),(R Z2906 u116 116)⟩,⟨⟨(R Z577 u92 92),Z4088,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u96 Z1519 96),Z2351,Z3324⟩,⟨(R u96 Z777 96),Z1710,Z2468,Z3689⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3939,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1102 70),(R u71 Z1993 71),(R u117 Z2784 117)⟩,⟨⟨Z421,Z4022,Z421,Z421⟩,Z1360,Z2211,(R u57 Z3111 57)⟩,⟨⟨Z622,Z4131,Z622,Z622⟩,(R u96 Z1563 96),Z2377,Z3386⟩,⟨Z840,(R u100 Z1773 100),(R u121 Z2516 121),Z3739⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3960,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1156 71),(R u100 Z2043 100),Z2815⟩,⟨⟨Z466,Z4042,Z466,Z466⟩,Z1434,(R u100 Z2267 100),(R Z3210 u122 122)⟩,⟨⟨(R u70 Z670 70),Z4154,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1616 96),Z2401,Z3470⟩,⟨Z898,(R (R u100 Z1846 100) u116 116),Z2586,Z3833⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3980,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1229 57),(R u57 Z2083 57),(R u117 Z2846 117)⟩,⟨⟨Z516,Z4066,Z516,Z516⟩,Z1488,(R Z2326 u125 125),Z3292⟩,⟨(R u71 Z714 71),(R u1 Z1650 1),Z2427,Z3593⟩,⟨Z980,(R u117 Z1892 117),(R (R Z2644 u116 116) u123 123),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3920,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1067 6),(R u70 Z1951 70),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u1 Z383 1),Z4004,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1301,(R Z2164 u122 122),(R Z2910 u116 116)⟩,⟨⟨Z590,Z4115,Z590,Z590⟩,Z1525,Z2360,Z3331⟩,⟨Z792,(R u100 Z1722 100),Z2482,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3944,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1124 7),(R u71 Z2000 71),(R u117 Z2788 117)⟩,⟨⟨Z440,Z4026,Z440,Z440⟩,(R (R Z1372 u92 92) u123 123),(R Z2220 u123 123),(R u57 Z3124 57)⟩,⟨⟨Z633,Z4136,Z633,Z633⟩,(R u96 Z1567 96),Z2382,Z3413⟩,⟨Z872,(R u100 Z1778 100),(R u121 (R u117 Z2525 117) 121),Z3759⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3964,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u96 Z1194 96),Z2051,(R u117 Z2833 117)⟩,⟨⟨Z474,Z4048,Z474,Z474⟩,Z1456,Z2283,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4164,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1627 96),Z2412,Z3495⟩,⟨Z929,(R (R u100 Z1850 100) u116 116),(R Z2592 u122 122),Z3854⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3984,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1249 121),(R u121 Z2100 121),Z2857⟩,⟨⟨Z525,Z4070,Z525,Z525⟩,Z1500,Z2330,(R u96 Z3299 96)⟩,⟨(R u71 Z723 71),(R u65 Z1670 65),Z2432,Z3611⟩,⟨(R (R Z1002 u92 92) u116 116),(R u6 Z1912 6),(R u60 (R u52 Z2652 52) 60),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),(R u7 Z1965 7),Z2767⟩,⟨⟨(R u65 Z402 65),Z4012,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1318 u92 92) u122 122),(R Z2169 u122 122),(R u57 Z2927 57)⟩,⟨⟨(R Z602 u5 5),Z4121,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1547,Z2365,Z3372⟩,⟨(R u65 Z821 65),(R u100 Z1730 100),Z2486,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3948,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1142 71),Z2005,Z2793⟩,⟨⟨Z450,Z4032,Z450,Z450⟩,(R u60 (R u28 Z1379 28) 60),(R u100 Z2251 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4141,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1572,Z2388,Z3424⟩,⟨Z880,Z1786,(R u121 (R u117 Z2532 117) 121),Z3789⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3968,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1202,(R u57 Z2067 57),Z2837⟩,⟨⟨Z495,Z4054,Z495,Z495⟩,Z1471,Z2306,Z3246⟩,⟨(R u7 Z691 7),(R u96 (R Z1635 u92 92) 96),Z2416,Z3563⟩,⟨Z937,Z1879,(R u52 Z2597 52),Z3873⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3988,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1257 121),(R u121 Z2107 121),(R Z2883 u64 64)⟩,⟨⟨(R u28 Z539 28),Z4076,(R u28 Z539 28),(R u28 Z539 28)⟩,(R u96 Z1510 96),Z2339,(R u96 Z3310 96)⟩,⟨(R u71 Z730 71),(R u65 Z1679 65),(R (R Z2456 u44 44) u64 64),Z3633⟩,⟨Z1032,(R u6 Z1923 6),(R u60 (R u52 Z2665 52) 60),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3932,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1095 70),(R u7 Z1977 7),(R u117 Z2780 117)⟩,⟨⟨(R u65 Z409 65),Z4016,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1322,(R (R Z2194 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨Z613,Z4125,Z613,Z613⟩,Z1553,Z2369,Z3378⟩,⟨(R u65 Z832 65),Z1744,(R u57 Z2496 57),Z3724⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3952,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1150 71),(R Z2034 u36 36),Z2805⟩,⟨⟨Z457,Z4038,Z457,Z457⟩,(R u60 (R u28 Z1391 28) 60),(R u100 Z2258 100),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4147,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1578,Z2394,Z3443⟩,⟨Z889,(R u100 Z1827 100),Z2547,Z3818⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3976,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1216,(R u57 Z2076 57),Z2841⟩,⟨⟨Z506,Z4059,Z506,Z506⟩,(R Z1479 u125 125),Z2313,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z700 7),(R u96 (R Z1639 u92 92) 96),Z2421,Z3579⟩,⟨Z947,(R u117 Z1884 117),Z2639,Z3877⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3996,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1263,(R (R Z2138 u44 44) u58 58),Z2894⟩,⟨⟨Z566,Z4082,Z566,Z566⟩,Z1514,Z2343,Z3319⟩,⟨(R u96 Z768 96),(R u65 Z1685 65),(R (R Z2461 u44 44) u64 64),Z3651⟩,⟨(R u117 Z1039 117),(R u70 Z1938 70),(R u117 Z2732 117),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3917,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1057,(R u70 Z1947 70),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u1 Z376 1),Z4001,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u28 Z1281 28),Z2145,(R Z2907 u116 116)⟩,⟨⟨(R Z578 u92 92),Z4089,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u96 Z1520 96),Z2356,Z3325⟩,⟨(R u96 Z781 96),(R Z1716 u36 36),Z2470,Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3940,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1103 70),(R u71 Z1994 71),(R u117 Z2785 117)⟩,⟨⟨Z425,Z4023,Z425,Z425⟩,Z1365,Z2214,(R u57 Z3112 57)⟩,⟨⟨Z625,Z4132,Z625,Z625⟩,(R u96 Z1564 96),Z2379,Z3388⟩,⟨Z845,(R u100 Z1774 100),(R u121 (R u117 Z2519 117) 121),Z3746⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3961,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1158,Z2045,Z2823⟩,⟨⟨Z468,Z4044,Z468,Z468⟩,Z1450,(R Z2272 u124 124),Z3211⟩,⟨⟨(R u70 Z673 70),Z4156,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1617 96),Z2409,Z3472⟩,⟨Z925,(R u100 Z1847 100),(R (R Z2588 u116 116) u122 122),Z3835⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3981,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1234 57),(R u121 Z2093 121),(R u117 Z2847 117)⟩,⟨⟨Z519,Z4067,Z519,Z519⟩,Z1490,(R Z2327 u125 125),Z3293⟩,⟨(R u71 Z717 71),(R u1 Z1653 1),Z2429,Z3596⟩,⟨(R Z998 u92 92),(R u117 Z1895 117),(R Z2646 u123 123),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1069 6),Z1952,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u1 Z386 1),Z4007,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1303,(R Z2166 u122 122),(R Z2911 u116 116)⟩,⟨⟨Z596,Z4116,Z596,Z596⟩,Z1526,Z2361,Z3337⟩,⟨(R u1 Z798 1),Z1724,Z2483,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3945,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1126 7),(R u71 Z2002 71),Z2790⟩,⟨⟨Z442,Z4028,Z442,Z442⟩,(R (R Z1373 u92 92) u123 123),(R Z2221 u123 123),Z3158⟩,⟨⟨(R u6 Z635 6),Z4138,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1569 96),Z2383,Z3415⟩,⟨Z873,(R u100 Z1780 100),(R u121 Z2528 121),Z3760⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3965,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1196,(R u100 Z2054 100),(R u117 Z2834 117)⟩,⟨⟨Z484,Z4049,Z484,Z484⟩,Z1462,Z2297,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4167,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1628 96),Z2413,Z3519⟩,⟨Z931,(R (R u100 Z1851 100) u116 116),(R (R Z2593 u116 116) u122 122),Z3861⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3985,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1251 121),(R u121 Z2102 121),Z2859⟩,⟨⟨Z526,Z4071,Z526,Z526⟩,(R Z1502 u32 32),Z2332,(R u96 Z3300 96)⟩,⟨(R u71 Z726 71),(R u65 Z1673 65),Z2433,Z3613⟩,⟨(R (R Z1003 u92 92) u116 116),(R u6 Z1915 6),(R u60 (R u52 Z2656 52) 60),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),(R u7 Z1967 7),Z2768⟩,⟨⟨(R u65 Z403 65),Z4013,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1319 u92 92) u122 122),Z2170,(R u57 Z2928 57)⟩,⟨⟨Z609,Z4122,Z609,Z609⟩,Z1549,Z2366,Z3373⟩,⟨(R u65 Z824 65),(R u100 Z1731 100),Z2487,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3949,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1144 71),Z2011,Z2794⟩,⟨⟨Z451,Z4033,Z451,Z451⟩,(R u60 (R u28 Z1384 28) 60),Z2253,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4143,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1573,Z2390,Z3427⟩,⟨Z882,Z1789,Z2541,Z3793⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3971,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u96 Z1204 96),(R u57 Z2070 57),Z2838⟩,⟨⟨Z501,Z4055,Z501,Z501⟩,(R Z1476 u125 125),Z2307,Z3247⟩,⟨(R u7 Z694 7),(R u96 (R Z1636 u92 92) 96),Z2418,Z3564⟩,⟨Z939,Z1880,(R u52 Z2600 52),Z3874⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3993,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1258 121),(R u121 Z2109 121),Z2887⟩,⟨⟨Z554,Z4079,Z554,Z554⟩,(R u96 Z1511 96),Z2340,(R Z3311 u124 124)⟩,⟨(R u71 Z732 71),(R u65 Z1681 65),(R (R Z2458 u44 44) u64 64),Z3635⟩,⟨(R u117 Z1034 117),(R u6 Z1924 6),(R u52 (R Z2670 u36 36) 52),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3935,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),(R u7 Z1978 7),(R u117 Z2781 117)⟩,⟨⟨(R u65 Z411 65),Z4017,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u28 Z1328 28),(R (R Z2195 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨Z616,Z4126,Z616,Z616⟩,(R Z1555 u32 32),Z2371,Z3380⟩,⟨(R u65 Z834 65),Z1746,(R u57 Z2497 57),Z3733⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3957,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1152 71),(R u100 Z2038 100),Z2806⟩,⟨⟨Z459,Z4039,Z459,Z459⟩,(R u60 (R u28 Z1395 28) 60),(R u100 Z2260 100),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4149,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1579,Z2396,Z3445⟩,⟨Z892,(R u100 Z1830 100),Z2548,Z3823⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3977,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1220 57),(R u57 Z2078 57),(R u117 Z2843 117)⟩,⟨⟨Z507,Z4061,Z507,Z507⟩,(R Z1480 u125 125),Z2320,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z701 7),Z1640,Z2422,Z3581⟩,⟨Z950,(R u117 Z1886 117),(R (R Z2641 u116 116) u123 123),Z3878⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3997,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1269,(R (R Z2140 u44 44) u58 58),Z2899⟩,⟨⟨Z568,Z4083,Z568,Z568⟩,Z1516,Z2345,Z3320⟩,⟨Z769,Z1687,Z2462,Z3663⟩,⟨(R u117 Z1043 117),(R u70 Z1940 70),(R u117 Z2733 117),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3918,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1060 6),(R u70 Z1949 70),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u1 Z377 1),Z4002,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1294 u58 58),Z2154,(R Z2908 u116 116)⟩,⟨⟨(R Z579 u92 92),Z4113,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u96 Z1522 96),Z2357,Z3327⟩,⟨(R u96 Z784 96),(R u100 Z1720 100),Z2471,Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3942,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1105,(R u71 Z1997 71),(R u117 Z2786 117)⟩,⟨⟨Z431,Z4024,Z431,Z431⟩,(R (R Z1370 u92 92) u123 123),(R Z2217 u123 123),(R u57 Z3117 57)⟩,⟨⟨(R Z627 u69 69),Z4133,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1565 96),Z2380,Z3390⟩,⟨Z854,(R u100 Z1775 100),(R u121 Z2522 121),Z3756⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3962,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u96 Z1191 96),(R u100 Z2048 100),Z2824⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,Z1451,Z2276,Z3231⟩,⟨⟨(R u70 Z674 70),Z4157,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1622 96),Z2410,Z3473⟩,⟨Z926,(R (R u100 Z1848 100) u116 116),(R (R Z2589 u116 116) u122 122),Z3837⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3982,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1235 57),(R u121 Z2096 121),Z2849⟩,⟨⟨Z521,Z4068,Z521,Z521⟩,Z1491,(R Z2328 u125 125),(R u96 Z3294 96)⟩,⟨(R u71 Z720 71),(R u1 Z1656 1),Z2430,Z3602⟩,⟨(R (R Z999 u92 92) u116 116),(R Z1900 u69 69),(R u52 Z2648 52),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3924,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1076 6),Z1958,Z2753⟩,⟨⟨(R u65 Z396 65),Z4008,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1312,(R Z2167 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z599,Z4117,Z599,Z599⟩,Z1532,Z2362,Z3339⟩,⟨(R u1 Z802 1),Z1725,Z2484,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3946,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1130 7),(R u71 Z2003 71),Z2791⟩,⟨⟨Z443,Z4030,Z443,Z443⟩,(R Z1374 u123 123),(R Z2222 u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4139,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1570 96),Z2385,Z3417⟩,⟨Z875,Z1783,(R u121 Z2529 121),Z3762⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3966,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u96 Z1198 96),Z2061,(R u117 Z2835 117)⟩,⟨⟨Z490,Z4052,Z490,Z490⟩,Z1465,Z2299,(R (R Z3236 u59 59) u64 64)⟩,⟨Z682,(R u96 Z1629 96),Z2414,Z3521⟩,⟨Z933,Z1852,Z2594,Z3866⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3986,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1252 121),(R u121 Z2104 121),(R u52 Z2860 52)⟩,⟨⟨Z527,Z4073,Z527,Z527⟩,(R u96 Z1508 96),Z2335,(R u96 Z3305 96)⟩,⟨(R u71 Z727 71),(R u65 Z1675 65),Z2434,Z3620⟩,⟨Z1004,(R u6 Z1918 6),(R u60 (R u52 Z2658 52) 60),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3928,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),(R u7 Z1968 7),Z2771⟩,⟨⟨(R u65 Z405 65),Z4014,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1320 u122 122),(R (R Z2191 u44 44) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z610,Z4123,Z610,Z610⟩,Z1550,Z2367,Z3375⟩,⟨(R u65 Z826 65),(R u100 Z1733 100),Z2488,Z3721⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3950,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1146 71),Z2025,Z2796⟩,⟨⟨Z453,Z4034,Z453,Z453⟩,(R u60 (R u28 Z1385 28) 60),(R u100 Z2254 100),Z3198⟩,⟨⟨(R u6 Z650 6),Z4145,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1575,Z2392,Z3428⟩,⟨Z884,Z1798,(R u52 Z2542 52),Z3816⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3972,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u96 Z1207 96),(R u57 Z2072 57),Z2839⟩,⟨⟨Z503,Z4056,Z503,Z503⟩,(R Z1477 u125 125),Z2309,Z3257⟩,⟨(R u7 Z695 7),(R u96 Z1637 96),Z2419,Z3566⟩,⟨Z942,(R u117 Z1881 117),(R Z2620 u59 59),Z3875⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3994,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1260 121),Z2117,Z2888⟩,⟨⟨Z557,Z4080,Z557,Z557⟩,Z1512,Z2341,Z3317⟩,⟨Z739,(R u65 Z1682 65),(R Z2459 u64 64),Z3641⟩,⟨Z1035,(R u6 Z1925 6),(R u117 Z2729 117),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3936,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1099 70),(R u71 Z1988 71),(R u117 Z2782 117)⟩,⟨⟨(R u65 Z412 65),Z4018,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1334,(R Z2196 u59 59),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,(R u96 Z1561 96),Z2372,Z3382⟩,⟨(R u65 Z835 65),Z1763,(R u57 Z2502 57),Z3735⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3958,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1153 71),Z2039,Z2811⟩,⟨⟨Z460,Z4040,Z460,Z460⟩,(R (R u28 Z1396 28) u32 32),Z2262,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4151,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1586,Z2398,Z3446⟩,⟨Z894,(R u100 Z1832 100),(R u52 Z2553 52),Z3829⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3978,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1223 57),(R u57 Z2080 57),(R u117 Z2844 117)⟩,⟨⟨Z510,Z4062,Z510,Z510⟩,Z1481,(R Z2323 u125 125),(R Z3261 u125 125)⟩,⟨(R u7 Z703 7),(R u1 Z1644 1),Z2424,Z3589⟩,⟨Z951,Z1889,(R (R Z2642 u116 116) u123 123),Z3879⟩⟩,⟨⟨⟨Z368,Z3998,Z368,Z368⟩,(R u28 Z1270 28),(R (R Z2141 u44 44) u58 58),Z2900⟩,⟨⟨(R Z574 u92 92),Z4084,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1517,Z2346,Z3321⟩,⟨(R u96 Z771 96),Z1693,Z2464,Z3665⟩,⟨(R u117 Z1045 117),(R u70 Z1941 70),(R u117 Z2736 117),Z3910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438090 ok2438090)
