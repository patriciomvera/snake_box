import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2473539 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3326221) (lf 286739) (lf 286739)) (node (lf 6912532515) (lf 15034171488) (lf 6912532515) (lf 6912532515)) (lf 516155) (lf 123710025195727)) (node (node (lf 1695919) (lf 1187973) (lf 1695919) (lf 1695919)) (lf 3288703013) (lf 125908377182403) (lf 1071984270166769830)) (node (node (lf 2214797335) (lf 16643981319) (lf 2214797335) (lf 2214797335)) (lf 3557187603) (lf 1679437) (lf 132507057873069)) (node (node (lf 1318945) (lf 138549740404776) (lf 1318945) (lf 1318945)) (lf 1116998273120764056) (lf 51132995625029) (lf 132506789224625))) (node (node (node (lf 303109) (lf 3309861) (lf 303109) (lf 303109)) (node (lf 216195324652584968) (lf 136354743648356) (lf 216195324652584968) (lf 216195324652584968)) (lf 292768064398032928) (lf 141302345490593)) (node (node (lf 5570224147) (lf 14362386518) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488486564) (lf 98530627489893313900199942) (lf 128108474212521)) (node (node (lf 32437673631771) (lf 14227767313) (lf 32437673631771) (lf 32437673631771)) (lf 101716973625493) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 8265006124671624773776) (lf 116560715481146) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 104466155389082) (lf 47834326425623) (lf 2039929))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (lf 128104984289417) (lf 106115288670369) (lf 7181459491)) (node (node (lf 99516071190675) (lf 16912523388) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 5436416071) (lf 495455339819909162)) (node (node (lf 2214830107) (lf 16643981329) (lf 2214830107) (lf 2214830107)) (lf 4362543157) (lf 16040845519) (lf 132507192090831)) (node (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 8120885273) (lf 140754468831420))) (node (node (node (lf 918828892453732484) (lf 3227987) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204361732267) (lf 13356277955) (lf 129757741613220)) (node (node (lf 5838675991) (lf 14227767303) (lf 5838675991) (lf 5838675991)) (lf 132503030849709) (lf 58829174300739) (lf 59930565189709)) (node (node (lf 1302559) (lf 131951596797976) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 132505178579145) (lf 132507192107241)) (node (node (lf 125906229436579) (lf 14631469140) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472861) (lf 122060489179290) (lf 1157563658807279808)))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 16107913328) (lf 127004935774371) (lf 127004935774371)) (lf 516127) (lf 122610245099727)) (node (node (lf 401425) (lf 11275378728) (lf 401425) (lf 401425)) (lf 7315234853) (lf 125908377247941) (lf 128108608659625)) (node (node (lf 101715094462613) (lf 10200743953) (lf 101715094462613) (lf 101715094462613)) (lf 3959840803) (lf 7315497035) (lf 139104127639757)) (node (node (lf 87046200935750735069642768) (lf 116560312827956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064487979) (lf 6241820693) (lf 8892402629997261095088))) (node (node (node (lf 1351813) (lf 3195179) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 136354877866086) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744829) (lf 140752589668512)) (node (node (lf 10403094675) (lf 15033475168) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 118211393167559) (lf 136904835670185)) (node (node (lf 102815008792731) (lf 1785873) (lf 102815008792731) (lf 102815008792731)) (lf 101167217803412) (lf 5436465223) (lf 62129856929895)) (node (node (lf 2885984291) (lf 125356808634426) (lf 2885984291) (lf 2885984291)) (lf 35738222026781) (lf 14967038103) (lf 16712016057))) (node (node (node (lf 237585) (lf 3342661) (lf 237585) (lf 237585)) (lf 8560118005452542083208) (lf 9445602264933595545760) (lf 59380406698020)) (node (node (lf 117110136283283) (lf 10200743943) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 128106595147973) (lf 131407411765419)) (node (node (lf 2214830101) (lf 92369177608216) (lf 2214830101) (lf 2214830101)) (lf 4362543145) (lf 62128917192783) (lf 131407411994831)) (node (node (lf 29140078370853) (lf 138551351017536) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 8120868937) (lf 141304224751841))) (node (node (node (lf 253959) (lf 3342685) (lf 253959) (lf 253959)) (lf 102816082649251) (lf 1613893) (lf 60480052543558)) (node (node (lf 84023517438318590189256710) (lf 1785863) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766697) (lf 120410416455883) (lf 68727060930661)) (node (node (lf 4228112411) (lf 102265856147496) (lf 4228112411) (lf 4228112411)) (lf 106115288703145) (lf 8855378520966094717072) (lf 132507192074449)) (node (node (lf 125906229502117) (lf 128657088397396) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697964) (lf 68725987057741) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3162395) (lf 1597575) (lf 1597575)) (node (lf 1035920284480454790) (lf 126458870415456) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 105565935583390) (lf 1004422578034032798)) (node (node (lf 1450129) (lf 12483338298) (lf 1450129) (lf 1450129)) (lf 12684992683) (lf 8412670172895966150788) (lf 136904835915977)) (node (node (lf 101715631349897) (lf 12080021521) (lf 101715631349897) (lf 101715631349897)) (lf 33538930286613) (lf 6241755205) (lf 132507057823917)) (node (node (lf 123705863954585) (lf 125356405981236) (lf 123705863954585) (lf 123705863954585)) (lf 279255615845777434) (lf 1745044) (lf 811091))) (node (node (node (lf 319495) (lf 3326251) (lf 319495) (lf 319495)) (node (lf 128105521160359) (lf 138554169589866) (lf 128105521160359) (lf 128105521160359)) (lf 106115691323553) (lf 6913040483)) (node (node (lf 29138736029715) (lf 15436128358) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 127007486173379) (lf 9150634525732254580904)) (node (node (lf 120409073885339) (lf 15301640209) (lf 120409073885339) (lf 120409073885339)) (lf 3825524759) (lf 14027448519) (lf 7584211023)) (node (node (lf 3422871587) (lf 136351925076026) (lf 3422871587) (lf 3422871587)) (lf 68723570860085) (lf 5839167561) (lf 68726792364093))) (node (node (node (lf 9887797121271134814212) (lf 3162443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 58827831877675) (lf 1597507) (lf 130307766132933)) (node (node (lf 117110136348821) (lf 12080021511) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446959) (lf 1044949476249747652) (lf 129758144315562)) (node (node (lf 6241624093) (lf 109961363914776) (lf 6241624093) (lf 6241624093)) (lf 8120639529) (lf 101553310987325458780586000) (lf 1080995317645164718)) (node (node (lf 88253503491431971867082756) (lf 123158724870216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665309) (lf 6510157849) (lf 141304224555201))) (node (node (node (lf 1302673) (lf 3342701) (lf 1302673) (lf 1302673)) (lf 837765199746654370) (lf 55531042086981) (lf 495452590436827174)) (node (node (lf 118208171532435) (lf 15301640199) (lf 118208171532435) (lf 118208171532435)) (lf 7084346957107568115856) (lf 129207314784459) (lf 68727060930605)) (node (node (lf 14966595743) (lf 117659019165736) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 5704933395) (lf 141303419347177)) (node (node (lf 8412526040113556504708) (lf 14631485526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808193998979228) (lf 12839366271999003951132) (lf 3293443)))) (node (node (node (node (lf 873787397950718084) (lf 3178785) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 138553498501216) (lf 26940786663461) (lf 26940786663461)) (lf 35738222010417) (lf 53332555735073)) (node (node (lf 1812111379) (lf 13422862408) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 56630151028807) (lf 132506789388489)) (node (node (lf 828746454143238280) (lf 12885426193) (lf 828746454143238280) (lf 828746454143238280)) (lf 252230719546621972) (lf 13758980293) (lf 139104127590573)) (node (node (lf 123708011454621) (lf 136351522422836) (lf 123708011454621) (lf 123708011454621)) (lf 104466222637226) (lf 1761367) (lf 2040039))) (node (node (node (lf 1368199) (lf 3260721) (lf 1368199) (lf 1368199)) (lf 128105521160357) (lf 141300197728441) (lf 7181492323)) (node (node (lf 46732801187861) (lf 16107217008) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 8486466157489772093574) (lf 59930565173291)) (node (node (lf 120409073868947) (lf 15704342545) (lf 120409073868947) (lf 120409073868947)) (lf 30789681332246) (lf 14966972619) (lf 7449960495)) (node (node (lf 11208532131) (lf 117660629778496) (lf 11208532131) (lf 11208532131)) (lf 35738221977629) (lf 8120967255) (lf 141304224653501))) (node (node (node (lf 1286277) (lf 3178833) (lf 1286277) (lf 1286277)) (lf 10994736874783114616866) (lf 5570617411) (lf 129757943210180)) (node (node (lf 7822230220957683957892) (lf 12885426183) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 91880723694654925561987088) (lf 1044949476249747592) (lf 68727060930667)) (node (node (lf 10805813397) (lf 123155503644696) (lf 10805813397) (lf 10805813397)) (lf 66524816023605) (lf 123709085573321) (lf 62129789829168)) (node (node (lf 99517145063587) (lf 131954818023496) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138605) (lf 14899962058) (lf 141303419248833))) (node (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (lf 3288703019) (lf 117111478853827) (lf 15638257831)) (node (node (lf 963857191877664902) (lf 15704342535) (lf 963857191877664902) (lf 963857191877664902)) (lf 8855301943827363070096) (lf 129207314768067) (lf 110016824881924623227781164)) (node (node (lf 12819095703) (lf 126455112319016) (lf 12819095703) (lf 12819095703)) (lf 136902151184537) (lf 1744981) (lf 141303419347121)) (node (node (lf 56627600613411) (lf 128657222615126) (lf 56627600613411) (lf 56627600613411)) (lf 4362592315) (lf 6510338079) (lf 3195149))))) (node (node (node (node (node (lf 548899) (lf 3162383) (lf 548899) (lf 548899)) (node (lf 6912598055) (lf 15302606948) (lf 6912598055) (lf 6912598055)) (lf 4228341807) (lf 123710025195679)) (node (node (lf 927837191354318982) (lf 10200743941) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094042157) (lf 117111747322053) (lf 132506789404901)) (node (node (lf 3825410071) (lf 16644104312) (lf 3825410071) (lf 3825410071)) (lf 483379) (lf 5436448843) (lf 139104127639781)) (node (node (lf 53330676293663) (lf 102266661453876) (lf 53330676293663) (lf 53330676293663)) (lf 1116994424494424216) (lf 51132995624981) (lf 141303419117745))) (node (node (node (lf 565253) (lf 3162407) (lf 565253) (lf 565253)) (node (lf 252224121671548936) (lf 138553766936676) (lf 252224121671548936) (lf 252224121671548936)) (lf 292766964886405152) (lf 141302345375905)) (node (node (lf 5570256915) (lf 1785861) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 113812943986883) (lf 136905372803273)) (node (node (lf 32437673615379) (lf 14228267092) (lf 32437673615379) (lf 32437673615379)) (lf 103915996881045) (lf 1062963875027697860) (lf 9298226494919463764140)) (node (node (lf 8265006124671624741008) (lf 117660227125306) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1548349) (lf 423386199232135190) (lf 991288))) (node (node (node (lf 6198790635083801870468) (lf 3178821) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6789194545579406164104) (lf 141300197630113) (lf 1876069)) (node (node (lf 117108257235091) (lf 1187847) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 5436416069) (lf 495454789460115498)) (node (node (lf 1946378261) (lf 16644186232) (lf 1946378261) (lf 1946378261)) (lf 3825639465) (lf 8781650092566125297862) (lf 132507192090799)) (node (node (lf 29139809902627) (lf 128655746220096) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 6510256201) (lf 16980476092))) (node (node (node (lf 253969) (lf 3277139) (lf 253969) (lf 253969)) (lf 102815948431523) (lf 13624713411) (lf 1062977070777794724)) (node (node (lf 2080563219) (lf 14228185172) (lf 2080563219) (lf 2080563219)) (lf 106114751783081) (lf 1486230763086635074) (lf 59930565189677)) (node (node (lf 2214846491) (lf 136349643374616) (lf 2214846491) (lf 2214846491)) (lf 66524816023593) (lf 132506252353741) (lf 141303419363565)) (node (node (lf 99517413531813) (lf 123159530176596) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 53332555767885) (lf 1157561459784024256)))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 16644784248) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 122610245099679)) (node (node (lf 663569) (lf 12080021509) (lf 663569) (lf 663569)) (lf 7315365933) (lf 7822338331541218279556) (lf 136905372803303)) (node (node (lf 88520954912905) (lf 10201735192) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 5436448837) (lf 139104127639725)) (node (node (lf 106113677910173) (lf 117659824472116) (lf 106113677910173) (lf 106113677910173)) (lf 279256166205636650) (lf 51132995510293) (lf 9445818464107209818288))) (node (node (node (lf 1613957) (lf 3244331) (lf 1613957) (lf 1613957)) (node (lf 101716168335525) (lf 138553901154406) (lf 101716168335525) (lf 101716168335525)) (lf 106115691389105) (lf 1153045214564843680)) (node (node (lf 10403111059) (lf 15301640197) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 127007486189767) (lf 9150666052579048063176)) (node (node (lf 120407194837147) (lf 1786001) (lf 120407194837147) (lf 120407194837147)) (lf 103366241058964) (lf 5302214727) (lf 7584211051)) (node (node (lf 3422855203) (lf 126456320278586) (lf 3422855203) (lf 3422855203)) (lf 68723839311931) (lf 14430036119) (lf 141303956185273))) (node (node (node (lf 368657) (lf 3162439) (lf 368657) (lf 368657)) (lf 8560118009301034123400) (lf 9445602264933595480224) (lf 55531914428452)) (node (node (lf 99516339658901) (lf 10201653272) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 128107132035271) (lf 130857723322570)) (node (node (lf 4093911069) (lf 98966247473176) (lf 4093911069) (lf 4093911069)) (lf 4362543129) (lf 62127843418185) (lf 131407411994799)) (node (node (lf 55528357437477) (lf 116561655005256) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187741) (lf 5704851481) (lf 141304224751809))) (node (node (node (lf 385055) (lf 3318163) (lf 385055) (lf 385055)) (lf 129204361715875) (lf 55531042021443) (lf 60480052543526)) (node (node (lf 87421443301523) (lf 1785991) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 129206509478091) (lf 62129722662989)) (node (node (lf 10805829787) (lf 105564391079976) (lf 10805829787) (lf 10805829787)) (lf 106115288703129) (lf 8855446076609906966672) (lf 132507192074417)) (node (node (lf 6641602578041397330052) (lf 131955623329876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697948) (lf 68725987057693) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 3195163) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487942) (lf 128657893703776) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 105565935485086) (lf 1843297)) (node (node (lf 1712273) (lf 12885426181) (lf 1712273) (lf 1712273)) (lf 15906218155) (lf 8412670172896167501956) (lf 136904835915945)) (node (node (lf 6789122479188201341064) (lf 12080783412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638464533) (lf 7315628109) (lf 139104396091597)) (node (node (lf 123708011454623) (lf 126455917625396) (lf 123708011454623) (lf 123708011454623)) (lf 105016045559963) (lf 14295793812) (lf 811059))) (node (node (node (lf 581639) (lf 3178801) (lf 581639) (lf 581639)) (node (lf 128104447402121) (lf 136355548954736) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744817) (lf 7181475939)) (node (node (lf 46732801122323) (lf 15704342533) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 7896134315035445444742) (lf 9150666052579047833768)) (node (node (lf 102815008776339) (lf 15302008932) (lf 102815008776339) (lf 102815008776339)) (lf 3422871575) (lf 14966989007) (lf 7584210991)) (node (node (lf 6644097059) (lf 138550948364346) (lf 6644097059) (lf 6644097059)) (lf 68723570860077) (lf 8120885333) (lf 8389492828))) (node (node (node (lf 1286289) (lf 3244363) (lf 1286289) (lf 1286289)) (lf 58827831894059) (lf 4765294659) (lf 130307766132901)) (node (node (lf 6641530511650192507012) (lf 12080701492) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62125695672361) (lf 936859236700815496) (lf 130857655943338)) (node (node (lf 10805813403) (lf 116558433779736) (lf 10805813403) (lf 10805813403)) (lf 8120639513) (lf 101553901283135817486237712) (lf 1076488969238724782)) (node (node (lf 88255274378863047984037892) (lf 125357748158536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021045) (lf 8120967193) (lf 141303956250849))) (node (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 97926090784102505085681668) (lf 16040927463)) (node (node (lf 711652314142883974) (lf 15301927012) (lf 711652314142883974) (lf 711652314142883974)) (lf 8855234388183685070992) (lf 120410416439491) (lf 68726792429645)) (node (node (lf 10671579287) (lf 14631108648) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 5839151171) (lf 132507057856721)) (node (node (lf 8412526040113757855876) (lf 123159664394326) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1564735) (lf 1826911) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3211553) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 126459138850916) (lf 31338833174565) (lf 31338833174565)) (lf 292768064666533936) (lf 436900847076114464)) (node (node (lf 3422724115) (lf 14227767301) (lf 3422724115) (lf 3422724115)) (lf 12684992677) (lf 56630687899719) (lf 132506789388457)) (node (node (lf 828750302635278472) (lf 12886089792) (lf 828750302635278472) (lf 828750302635278472)) (lf 270245118056103956) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 123708011454617) (lf 138550545711156) (lf 123708011454617) (lf 123708011454617)) (lf 104466222637210) (lf 5839151175) (lf 2040023))) (node (node (node (lf 1630343) (lf 3309873) (lf 1630343) (lf 1630343)) (lf 128104447385737) (lf 106115557105825) (lf 6913024067)) (node (node (lf 83417800140907063963435012) (lf 16643981317) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040468655) (lf 8486466157489704943750) (lf 59930564976683)) (node (node (lf 837756402579759250) (lf 15704662122) (lf 837756402579759250) (lf 837756402579759250)) (lf 34088618868758) (lf 16040714443) (lf 7449927759)) (node (node (lf 11476967587) (lf 14631305280) (lf 11476967587) (lf 11476967587)) (lf 68723839311925) (lf 6510272537) (lf 17181941996))) (node (node (node (lf 1417373) (lf 3211601) (lf 1417373) (lf 1417373)) (lf 10994736881380318609451) (lf 6644359235) (lf 129757943210148)) (node (node (lf 7822230220957885309060) (lf 12886007872) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 91882494582086001678942224) (lf 1044949476249731208) (lf 62129722712141)) (node (node (lf 12684894365) (lf 125354526933016) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 132505178595529) (lf 508967238280806448)) (node (node (lf 125905424130211) (lf 136352864600136) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138589) (lf 14899962010) (lf 1157563659344281824))) (node (node (node (lf 1695879) (lf 1105925) (lf 1695879) (lf 1695879)) (lf 3020251173) (lf 125907571876035) (lf 128108608413863)) (node (node (lf 963857191810515078) (lf 15704580202) (lf 963857191810515078) (lf 963857191810515078)) (lf 434227) (lf 981897982156300482) (lf 132507057873125)) (node (node (lf 14966579351) (lf 128654135607336) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 6241820755) (lf 132507057660081)) (node (node (lf 3154452519) (lf 131955757547606) (lf 3154452519) (lf 3154452519)) (lf 4362592303) (lf 6376054863) (lf 3244301))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 15436824678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228341791) (lf 123710025162959)) (node (node (lf 139273) (lf 10201636888) (lf 139273) (lf 139273)) (lf 7315267629) (lf 125907840344261) (lf 136904835916005)) (node (node (lf 88520954929301) (lf 16912449543) (lf 88520954929301) (lf 88520954929301)) (lf 417827) (lf 5167996997) (lf 130307900350669)) (node (node (lf 53330676293661) (lf 105565196386356) (lf 53330676293661) (lf 53330676293661)) (lf 1116998273120665752) (lf 46734814781461) (lf 9445818464107210014928))) (node (node (node (lf 1122437) (lf 3309863) (lf 1122437) (lf 1122437)) (node (lf 252227970163589128) (lf 128658296356966) (lf 252227970163589128) (lf 252227970163589128)) (lf 106115691421881) (lf 140752589668560)) (node (node (lf 3025491222364862709779) (lf 1785989) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719403) (lf 118210990497987) (lf 136905372803241)) (node (node (lf 1270031589472165906) (lf 14362001425) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103366442524836) (lf 1695823) (lf 9298240007367613317292)) (node (node (lf 1335331) (lf 14631256122) (lf 1335331) (lf 1335331)) (lf 35738222026805) (lf 14967038151) (lf 17249018089))) (node (node (node (lf 7379382255801213173892) (lf 3227973) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123428) (lf 7121298999747529801888) (lf 59930162520101)) (node (node (lf 99516339626131) (lf 1105937) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 360328107062231048) (lf 131407546245323)) (node (node (lf 4093878299) (lf 16912449553) (lf 4093878299) (lf 4093878299)) (lf 3825639449) (lf 1712209) (lf 132507192058063)) (node (node (lf 55528088969251) (lf 131954281152576) (lf 55528088969251) (lf 55528088969251)) (lf 95507501207548606221221916) (lf 8120967253) (lf 140754468831420))) (node (node (node (lf 385041) (lf 3342675) (lf 385041) (lf 385041)) (lf 129204227498147) (lf 13624729795) (lf 1892455)) (node (node (lf 5838659603) (lf 14362001415) (lf 5838659603) (lf 5838659603)) (lf 132503030849705) (lf 1486246156383649867) (lf 68726792478797)) (node (node (lf 2214846487) (lf 138548666662936) (lf 2214846487) (lf 2214846487)) (lf 66524816023577) (lf 132506252353737) (lf 132507192107217)) (node (node (lf 125905692598437) (lf 125358553464916) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 68725987057749) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 16913219708) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 1008928926708908190)) (node (node (lf 1187977) (lf 12080685108) (lf 1187977) (lf 1187977)) (lf 11879686315) (lf 8412634141899923931268) (lf 132506789404873)) (node (node (lf 101715631349909) (lf 11274616849) (lf 101715631349909) (lf 101715631349909)) (lf 33538661834789) (lf 6241787981) (lf 139104396091621)) (node (node (lf 123705863954589) (lf 14631206964) (lf 123705863954589) (lf 123705863954589)) (lf 279256166205636634) (lf 414377900465750036) (lf 9445818464106941382832))) (node (node (node (lf 73735) (lf 3260715) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 131957099724906) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389089) (lf 1153045214564843680)) (node (node (lf 84672462880915) (lf 15301910628) (lf 84672462880915) (lf 84672462880915)) (lf 4228243499) (lf 127008023060679) (lf 9150666052579048063144)) (node (node (lf 102814874558611) (lf 15033171985) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 4058707078566841499718) (lf 7584211047)) (node (node (lf 6644080675) (lf 128655343566906) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 122060220711062) (lf 140754200363192))) (node (node (node (lf 630801) (lf 3211591) (lf 630801) (lf 630801)) (lf 8560118009301034107016) (lf 9445602264933327044768) (lf 486444291670442020)) (node (node (lf 117108525703317) (lf 11274616839) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622121) (lf 128107132035269) (lf 130857723322538)) (node (node (lf 6241394717) (lf 102264782405656) (lf 6241394717) (lf 6241394717)) (lf 8120705081) (lf 62128917192781) (lf 1080995317913796814)) (node (node (lf 55528894308389) (lf 117661166649416) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472891) (lf 8120868889) (lf 141304224686305))) (node (node (node (lf 647215) (lf 3178861) (lf 647215) (lf 647215)) (lf 129205167055019) (lf 55530505183301) (lf 56631426072614)) (node (node (lf 118207768879251) (lf 15033171975) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607917) (lf 120410282221763) (lf 62129722662957)) (node (node (lf 10805829783) (lf 109962437656616) (lf 10805829783) (lf 10805829783)) (lf 136902151184565) (lf 5839167571) (lf 141303419363537)) (node (node (lf 8412490009117514285188) (lf 136353669906516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401632412) (lf 68725718556749) (lf 3227907)))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 131956428636256) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 105015844126878) (lf 6510321745)) (node (node (lf 1204243) (lf 12885991488) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 1630279) (lf 128108608430249)) (node (node (lf 720660063086346376) (lf 12482723857) (lf 720660063086346376) (lf 720660063086346376)) (lf 270246767524986916) (lf 3984911095072614334532) (lf 139104396091565)) (node (node (lf 106113677893785) (lf 128654940913716) (lf 106113677893785) (lf 106113677893785)) (lf 103916399583387) (lf 14295793812) (lf 679987))) (node (node (node (lf 1122439) (lf 3211569) (lf 1122439) (lf 1122439)) (node (lf 101716705222821) (lf 138554572243056) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744801) (lf 6778806339)) (node (node (lf 29139004497941) (lf 15704563818) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 8486430125394151096454) (lf 9150666052578913616040)) (node (node (lf 120407194820755) (lf 15435874321) (lf 120407194820755) (lf 120407194820755)) (lf 34088618967078) (lf 16040730831) (lf 7449960551)) (node (node (lf 6644129827) (lf 109964048269376) (lf 6644129827) (lf 6644129827)) (lf 68723570860061) (lf 5839167513) (lf 8389492796))) (node (node (node (lf 1417361) (lf 3293515) (lf 1417361) (lf 1417361)) (lf 58827831861283) (lf 5033730115) (lf 128108474179749)) (node (node (lf 7822122132367603810436) (lf 12482723847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62126769446957) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 10537361557) (lf 117657945423896) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 114912858317001) (lf 1974385)) (node (node (lf 88255274414894044026257412) (lf 126457259802696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021037) (lf 8120770585) (lf 141303956250817))) (node (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (lf 1053944578930204834) (lf 97926681079912863791333380) (lf 131407277777063)) (node (node (lf 7895918115861830975622) (lf 15435874311) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8855301943827497320592) (lf 129206509461699) (lf 68726792429613)) (node (node (lf 12819095707) (lf 123156577386536) (lf 12819095707) (lf 12819095707)) (lf 106115288604825) (lf 5839151123) (lf 132507057856689)) (node (node (lf 1368103) (lf 125358687682646) (lf 1368103) (lf 1368103)) (lf 4362592315) (lf 6510338135) (lf 3211529)))) (node (node (node (node (lf 73733) (lf 3178789) (lf 73733) (lf 73733)) (node (lf 31339370061863) (lf 128658162139236) (lf 31339370061863) (lf 31339370061863)) (lf 292768064666533920) (lf 141302345490641)) (node (node (lf 5570207763) (lf 14228168788) (lf 5570207763) (lf 5570207763)) (lf 15906218149) (lf 56630687883331) (lf 136904835899593)) (node (node (lf 828750302635262088) (lf 13422362641) (lf 828750302635262088) (lf 828750302635262088)) (lf 270246767524872212) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 7084274890716363292816) (lf 105565599039546) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844155546) (lf 5839151127) (lf 1892567))) (node (node (node (lf 40134926082057) (lf 3326257) (lf 40134926082057) (lf 40134926082057)) (lf 101716705222793) (lf 141300197728433) (lf 6913024035)) (node (node (lf 83418980732527781374738436) (lf 16644087928) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745452199) (lf 1646665) (lf 495455339820105802)) (node (node (lf 981871590655615122) (lf 16107044881) (lf 981871590655615122) (lf 981871590655615122)) (lf 34088216215574) (lf 14966972615) (lf 7449927727)) (node (node (lf 11476983971) (lf 123158187999296) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 8120885321) (lf 140754468831420))) (node (node (node (lf 1679517) (lf 3244369) (lf 1679517) (lf 1679517)) (lf 96218878664867) (lf 5570650179) (lf 1062977070777794724)) (node (node (lf 1237015) (lf 13422362631) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 1663051) (lf 62129722712109)) (node (node (lf 12684861589) (lf 126454038577176) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 132506252353743) (lf 62129789599792)) (node (node (lf 99517413499043) (lf 138551887888456) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472885) (lf 122060489179290) (lf 1157563659344281792))) (node (node (node (lf 1433759) (lf 1089543) (lf 1433759) (lf 1433759)) (lf 4094009387) (lf 117111747289283) (lf 131407143297191)) (node (node (lf 1253401) (lf 16107044871) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 1053955576194228418) (lf 139104396091627)) (node (node (lf 14966841503) (lf 131952670539816) (lf 14966841503) (lf 14966841503)) (lf 864792845361676440) (lf 5704933445) (lf 141303419314385)) (node (node (lf 56628003282983) (lf 136353804124246) (lf 56628003282983) (lf 56628003282983)) (lf 4362592287) (lf 6376054815) (lf 3260685))))) (node (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 15705260138) (lf 96218610196643) (lf 96218610196643)) (lf 516143) (lf 123710025162911)) (node (node (lf 270353) (lf 11274616837) (lf 270353) (lf 270353)) (lf 4094009381) (lf 125908377215173) (lf 128108608659657)) (node (node (lf 84122774184073) (lf 16912539772) (lf 84122774184073) (lf 84122774184073)) (lf 417811) (lf 6241755211) (lf 130307900350637)) (node (node (lf 53330676293657) (lf 109963242962996) (lf 53330676293657) (lf 53330676293657)) (lf 1531963) (lf 6241820741) (lf 9445818464107210014896))) (node (node (node (lf 1220741) (lf 3162411) (lf 1220741) (lf 1220741)) (node (lf 252227970163572744) (lf 131956831289446) (lf 252227970163572744) (lf 252227970163572744)) (lf 106115691421857) (lf 123709957996704)) (node (node (lf 10134659219) (lf 15033171973) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 127007083520195) (lf 132506789159081)) (node (node (lf 1270046982769180699) (lf 14362484822) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 103366442524820) (lf 5436465227) (lf 1957999)) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (lf 35738222026797) (lf 122609976533143) (lf 17249018041))) (node (node (node (lf 7379454313395251101828) (lf 3293509) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560081976655523119240) (lf 9445602264933595545776) (lf 59380406698052)) (node (node (lf 117108525670547) (lf 1187975) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 114912455614661) (lf 130307900137643)) (node (node (lf 6241361947) (lf 16912621692) (lf 6241361947) (lf 6241361947)) (lf 8120639541) (lf 62127843434569) (lf 132507192058031)) (node (node (lf 55528894275619) (lf 136352327729216) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187765) (lf 6510256153) (lf 141304224751857))) (node (node (node (lf 647185) (lf 3277149) (lf 647185) (lf 647185)) (lf 129205167038635) (lf 111063963566275) (lf 56631493189671)) (node (node (lf 5838725143) (lf 14362402902) (lf 5838725143) (lf 5838725143)) (lf 132504104607919) (lf 113813212455107) (lf 68726792478765)) (node (node (lf 2080595991) (lf 98967321215016) (lf 2080595991) (lf 2080595991)) (lf 66524279021593) (lf 8265082710607389065360) (lf 141303419363561)) (node (node (lf 125906229469349) (lf 126458065109076) (lf 125906229469349) (lf 125906229469349)) (lf 7084401006900703232156) (lf 53332555767837) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 125359358771296) (lf 783718705347707014) (lf 783718705347707014)) (lf 105565935583406) (lf 1008928926440472734)) (node (node (lf 1319057) (lf 12482723845) (lf 1319057) (lf 1319057)) (lf 11611234469) (lf 8412670170696942895236) (lf 132506789404841)) (node (node (lf 101715094446217) (lf 11275477032) (lf 101715094446217) (lf 101715094446217)) (lf 33538930286629) (lf 7315529805) (lf 132507057823949)) (node (node (lf 106113677910169) (lf 123157382692916) (lf 106113677910169) (lf 106113677910169)) (lf 270248416591036442) (lf 1745092) (lf 9445818463007429755056))) (node (node (node (lf 188423) (lf 3309867) (lf 188423) (lf 188423)) (node (lf 128104984289447) (lf 136355146301546) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744825) (lf 140752589553824)) (node (node (lf 1220629) (lf 15435874309) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 118211393151171) (lf 8855486620552901755048)) (node (node (lf 120407060603027) (lf 15033573472) (lf 120407060603027) (lf 120407060603027)) (lf 3825623079) (lf 14027448523) (lf 62129856897103)) (node (node (lf 2886000675) (lf 131953878499386) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 6510272597) (lf 2072701))) (node (node (node (lf 630813) (lf 3342663) (lf 630813) (lf 630813)) (lf 1400875) (lf 9445602263833815416992) (lf 59380406452260)) (node (node (lf 117110136316053) (lf 11275395112) (lf 117110136316053) (lf 117110136316053)) (lf 62125695688745) (lf 128106595131529) (lf 1071986469458493610)) (node (node (lf 6241361941) (lf 105563317338136) (lf 6241361941) (lf 6241361941)) (lf 3825541145) (lf 62128917192777) (lf 1080995317913796782)) (node (node (lf 55528894341157) (lf 14631370824) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 8120967241) (lf 141304224686273))) (node (node (node (lf 9961593105864873607174) (lf 3309933) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 55531042054213) (lf 60480052314150)) (node (node (lf 118208171548823) (lf 15033491552) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607913) (lf 129206375243971) (lf 68727060930637)) (node (node (lf 12819112095) (lf 116559507521576) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 5704933443) (lf 132507191877809)) (node (node (lf 8412526037914533249156) (lf 138552693194836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 68725718556701) (lf 3260675)))) (node (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 136354475212896) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 6510321697)) (node (node (lf 1543675923) (lf 13422362629) (lf 1543675923) (lf 1543675923)) (lf 12685025453) (lf 56629748359235) (lf 136905372803301)) (node (node (lf 828750302635278484) (lf 12483436602) (lf 828750302635278484) (lf 828750302635278484)) (lf 270246767524986900) (lf 14027432139) (lf 139104127590605)) (node (node (lf 123705863938201) (lf 131953475846196) (lf 123705863938201) (lf 123705863938201)) (lf 105015911211163) (lf 14295793812) (lf 6577340466))) (node (node (node (lf 1237127) (lf 3244337) (lf 1237127) (lf 1237127)) (node (lf 128104984289445) (lf 138555109113976) (lf 128104984289445) (lf 128104984289445)) (lf 106115557171361) (lf 6778806307)) (node (node (lf 46732801155093) (lf 16107044869) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 8486466154191170060422) (lf 1925227)) (node (node (lf 120409073901723) (lf 15436226662) (lf 120409073901723) (lf 120409073901723)) (lf 34088618967062) (lf 13893198023) (lf 7449960527)) (node (node (lf 3615787041520735256611) (lf 116561118134336) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738221977645) (lf 6510272585) (lf 8389361724))) (node (node (node (lf 1679505) (lf 3342667) (lf 1679505) (lf 1679505)) (lf 10994520702001000833058) (lf 5033746499) (lf 130307497435301)) (node (node (lf 7822230218758660702340) (lf 12483354682) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62126769446953) (lf 1044945627757707400) (lf 62129722712165)) (node (node (lf 12684861595) (lf 14630977560) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 132505178595533) (lf 62129789829200)) (node (node (lf 95119098552483) (lf 128656283091016) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 122610245001371) (lf 141303956119745))) (node (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 112713432342723) (lf 15638257863)) (node (node (lf 963853893275631750) (lf 15436144742) (lf 963853893275631750) (lf 963853893275631750)) (lf 8855301943827497287824) (lf 129207314800843) (lf 110016382146554406048989228)) (node (node (lf 14966579355) (lf 125355600674856) (lf 14966579355) (lf 14966579355)) (lf 136902151184553) (lf 12470386349580669698066) (lf 141303419347153)) (node (node (lf 2751782947) (lf 126458199326806) (lf 2751782947) (lf 2751782947)) (lf 35738356244511) (lf 6510338127) (lf 3178765)))) (node (node (node (node (lf 172037) (lf 3227941) (lf 172037) (lf 172037)) (node (lf 31339370061861) (lf 131956697071716) (lf 31339370061861) (lf 31339370061861)) (lf 292768064666468384) (lf 123710025113761)) (node (node (lf 1812127763) (lf 14362001413) (lf 1812127763) (lf 1812127763)) (lf 15906349229) (lf 56630687948871) (lf 136904835899561)) (node (node (lf 1269787) (lf 13422960712) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 8264866511433774596240) (lf 109963645616186) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103366643761306) (lf 5839052823) (lf 16644882646))) (node (node (node (lf 79791760533807327459983364) (lf 3277117) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521225897) (lf 141300197728417) (lf 7181459523)) (node (node (lf 86321931657363) (lf 16912449541) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 44535120453701) (lf 495455339820105770)) (node (node (lf 1286173) (lf 16107315312) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 16040714439) (lf 132507192090855)) (node (node (lf 93469629776035) (lf 125357211287616) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311901) (lf 5839069209) (lf 17181941948))) (node (node (node (lf 1679533) (lf 3342673) (lf 1679533) (lf 1679533)) (lf 102816082665643) (lf 3615931174303144902723) (lf 127558718357668)) (node (node (lf 1677910035) (lf 13422878792) (lf 1677910035) (lf 1677910035)) (lf 106114751783085) (lf 43435877294147) (lf 68726792478821)) (node (node (lf 846764701413228692) (lf 128653061865496) (lf 846764701413228692) (lf 846764701413228692)) (lf 66524279119897) (lf 123709085556937) (lf 62129655382064)) (node (node (lf 125905692565667) (lf 117661971955796) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472877) (lf 14698496154) (lf 1157563659344150720))) (node (node (node (lf 1695903) (lf 1089553) (lf 1695903) (lf 1695903)) (lf 7315234859) (lf 125907840311491) (lf 15503777959)) (node (node (lf 18143619768341) (lf 16107233392) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 1053962173398221003) (lf 132507057873101)) (node (node (lf 8191210140627843104918) (lf 136350717116456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116998273120764072) (lf 5704933397) (lf 141303419314353)) (node (node (lf 6912548903) (lf 138552827412566) (lf 6912548903) (lf 6912548903)) (lf 532543) (lf 123710025195735) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p2473539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c04688c700ea136426d847909752ede04980910e4e1cd43c586fd12752e1e04980910e4e1e2c5c386fd126e1cd449d4b578122023c5ab4bb58d5213625d9c69d15712ec63958756975f079c344865e975b126c5774bab8dae2da2559c091011e0db45594ba98d1219625d3c79306692a2619b8a890669201e403806e974b1a0c32c4ba38db21eca5d0c5c512452e7e3748646973b1b5432d4b9b87621eda5ccc3590f452ae6049808d15712e5e3c9866a972b1d443654b93811e023419f834706a6244c48580cf02392e4639486390cd12e3e17d831496db12545b64b47815e2d1a5c6c0c906552e2e1bf80cf07092e260e68aa8970f024c04887c70d161e325c2c6850ea12e0e36a8646895b024c04684ad0d2213625c0c0b706312dfe34e86a91266243c5bec63116f707fc3354b79839a0c525bbc3a30f6d2dd60e68abc96e716d44854b718f3224da5b7c2d70eb12db6393866896d70e8c3e14b698c6619225b3c4fd0bc12d9624d8b638e6a19a25b0c091011e01cc038841508992d7e181833696bb08643ac4b5b8a9e1d5a5acc54f0ebd2d5e1f9840108960f3448b4b558e6a19aa5a9c5730fcd2d460708b4f87ea0cda5a6c6d516971f343dd4b498f9a1f125a3c4690b292d1636a87c2968707fc3364b418c661b842388646967f1b7c3da4b3d8f8e1eea59dc3ff06692ce631988318dae191a3f4c8790fd12016402806e8fe720c427187f310ad2cde0708338966b0bec19b4b338d861afc28484e296630e9420e47f78fee0142532c46f0c8d1f9e3f38a64965f0eec3db4b2d816e0c5a42cc85909c5214643b885087d7118c28c849087d30fac02d83e896431f3c5904b2b8c6218cc514873f145d2bce2b18af2957f0f8455f4b298a3e147432c4b25964a2c9e38b87ba964b2b243dd4b23833218a258fc7bb0e2e1c6458f4b218f761c543898b1f80c22c761f087be963714ec297878c962f0dd458ac19b02352c161ee832696071e3c57cc2bb0f092b662d9889a958f081c1244ac5879a1efa198c3d30f7d040e45d8ac506622b643cc88af0206222c1a188870d3e2c0a081c79b113e040c4418b19113616c4563889695b30cfc3d64331958a22ec56c879b0f32227c45783310682224c3ea88b70e5a22bc56fc59f0cdd2b6656288bb0206220c445879b0f321e9458c889f11362b6444987d70b5e229a56cc89f067e040c44180dd10f60d242d885af110e225c58d88a6958f1a743488b04958b22ec5638ac511152b1e57c810311062b1c57c8ad911261f5c4538103110616bc58c889a95b32be4081888315b22b1e1b987ad0f322c64457889b0b62225c3548adf158d2b6657c8021003a2c5c58a888715b2088a58bc5990206220c1b980dd10f61e6458c889b0b6216bc44b88a70fa622dc58b88871637010458d88a2962f008400e8b169637046c31086230bb2136426d84630a6e12ea58cc0cf0b212c5e16b8226962b1a7c3498b049627079c34d865a962318e4587c49b0cd12c360f3869b0df6196a560c36915812c2e1e3832496130da41778444960f0ec41c64b05915e2c0e57b88aa820703840814b0187a61f0a57fc13907412bf6387806095f70f743df410395f222ec08187a295f31e6c44f4af78046008455e4af5890e1962579c70f0f1d2b963898ae495e31cb4577c6310cd12bb6318866c95d718c4396866a95d30b0c0414ae7892a19a2563c021003a1aa45634ae58e2a0182571c7350ce12b86241858e902321dc4084adf83fe221a56ec17d08252b6e1d187be902721e44094ad9804200740ff8227115e0b5c34588b695af0bbc2264ad587a60e6a569c3230cc12b460f386a10cb52b3e1d587b6959b182427b85e0959717fc2ed4ac98e320182563c223110d2b16010801f05f60c62561c1e706492b06177844e957f0f7c0304abd8c62192a55dc021003e0c6255cc48709b52ade3f3881102492ad638187bc95670f742274ab1902e20b6439882c955f0bf41d88314955b18ec2b98796955711bc3254aa98c621922553c0c90b2103fe17d8317083a03fc19b4aa5854a095a551c85110ee210a550c65f0cb614843888060953f197c32d852109152a7613786d2953318cc36b86be8cef1e7454c84650a6e19dc259808309fa158415c851b0f112a6e31986df0d792a6629d82c701052a5e31986c2952b146c14980609527146c2ef4a918a761762547c5d9151b146c3dd4a8b8f46285a544c0e701ca2a1e10082031497292c0024a85872e1782541c0af06312a061cd8a7f82fa176a53ec1390bb529ee206839a94f3038419b4a7783fe0cd253ac6cb0a821762539c6610cb21a7c0f54a5d800a073c52e4a7187ae295a537c6cd0da60a7c28d806094db0b0c0df4a6b838206fa402c8050ff301443f5c7eb0ff129a6394866a94cf1f9c0598a658fca0012531c4f90da1298605c8a5f800a297602887e510ee1fda52dc29307312166428887710b1296623e858e94af1c2c384806094ab0f1c1cd4a538dd229461dd87b4949f128c526c4f308cd292e03787e910f22012524c80500dd291e23186ca948b033c2c94a3f947a28fc1a8834d03ce25aa521ca390b1e121c520ca4113e6173c4e64a418b7216f44e84a3f867e0c9451ec347069a261251dc9f50b72283a51cca391476277c2dc89e2947717142d989f2947327b44fe85af142d) (q (ReplayFast.packedGroup 6 0x114c62989e4897f18c4396864715e212fc3ab4c6398c6272a63dc4f70e921b2a63cc7030f85307661989e313da1a9c2ad8a390ba612a44a9885d80821362422c65d13d61cb431888e31246102c20680830a4a248444d87af0dd21f6c3ab8c1d0c26211443a885d0c8e1ecc288855098ef0d1453c44538e5a2bac31886e915522bc410187570c8e1ed4143854f08a531d6020811c98e71b1c2ef4c53867e0d1c6294c7183ca196a637c153089131b612f82c898d712143314c678e0a1b2c28c8658988b05dc1cd4c418ac618aa401c6ff0e02018232ecc4513da19744e58c4110052bf61338398900731144f68afd187d01be401806e98b70a4c1394c338b9e272a57ecc4513da2bf432e89cb078e11242e789e3033630ca57ecc4513da19744e58afd13d61f6462d42b38bd60f0c3db42b185660ac419a4afd988a27b432e89cb15fa31061ba8c338baa254a05ac0b507860c5a57ecc4513da19744e58afd18c530a60a7831695fb31144f6865d1396319c62289ed18662bf416587590dd231044f24afd988a27b4614843f15f930a63aa8c450f5e1f6c4f68445033630a2634c1bb073130ce3968c3298cf27bc3e88c5a98cb14fc29b86ca8fff014443587fe98c716f44ef4c618daa198262fc6d90f6931764e58c5b8b9e278a62cc3770f59315e3c3851f0f19314e5fe8988988b0ddc6228c530f5931560b8844c98a71e6c4ef865d13961a7c34986a513ca279c4f5849b15e131163cd89df0cba272c3eb85b713c5211e0cc844a88a7114c42347e98fd20012423c7590eae0b64285883b08e621ac423465d8cba0cfc1bb8c178f4627b23f5c2d900a21fac41a4c0390ea2112154c2a9054e0cd258ac3a30731197658a8c0312a6311432e8c4e9807197458a8599189e010444e8a391806305a628c19b1471313e35487ac989b0f343e04c458b8227b2601c19b023a300c2244bbd8d5228e232ecb150b322ef432e8c16987302a40aa80d8986b06ec0f84c238082044a32ecbbd162a12f410b87990f4a1f5c4f389e3188a279432e8443186919765fe898905f61f5c4918c3912a6308c1a2865c98732ff4471889d008204645e7824d02b210fc0ed80d9002a30e2622c7d5188a27aa625c5451893125426c4c47837a0e6261ccc39003130d65e785bb12a52f3e020811a977b2c542cc88e3179e2ef435088e31246227462489ef188e0e8c1e583c900c2121432c8c0f8daa1ed2606c04109b52f3e58a859911c62f3c5dec43d177a30d25e7cbcf13ce1e6458a8599181a27b44718b150b32312444e87550fb6303c020819b023a1114601c0a7180531261e68c47888a2ef40b680fa98170a3c1cc4bcf962a16645e789eb0faa302a5e7c9e5162a12f410b8c4513da2f3c607819b15fb2bf43d14c458e5a105c490889b0f9627bc3748c1d108a21d45548aeb0f6a1d6441b8203050e0b6261acc3501f52c564ef8b1518671e744f34b1593be30cc58a4c43840218f4335465d924622741d183cd07960f2418a865d13dd31065fe8c3f9862262261ec55f0c4d197603081c1090a1ed436a865c985707041264b15962a212c6154c3b89e21762612c26f0731308e1cd8c1b08892c564f28c2513be12f444e80410236063c6118041023619944718443087e2c54353824b049a06e410a82bd07312c5644e80410232046c0ac843f0f3627b458a88e312461f6c3d18347131203041cc8b0b03760a3c00c80610f86129423b851f09a530e6054839a984b277c6198c24986f0d143d14c3582e60e6a619cbfd13121e6c4f68c31868e1e8a617c7590cd60b2c0fa824a984730bc4f78c2313d60bbc3538447049a092c1e383c9037207c2617c04111c6248c44e83cd088e112417182e9032a020c03084a90aaa134c29087c0985b0f1c2244c2590963094615c9ed1853254c613c3530f4530964f2863113be238c44e804101da30944f582ef0d4e093412581c10372006425284d708d2192a612c9e5097a226c4708c2313de0f34421cb451085308e44d88e10dd2210a610c1950239307e32487590cd6070416581f50485212e3cd89de90871cb43188c1d108621dc3238af10eae212c22985290941307639686310c8e2bc43ab850b08a611ca60dc16b02a6067a60cc193026e05fa58ac0411629305e4f689df147217044a98c1580822c5a609c5bd139530464ef8c0f8b82254a606c9eb18171f6451c4c098a8a134a603c3a30f693016374875898070f1c1e580d898031f642b2878c97ff1bfc3654bfd878e2b0a5fdc4850cb12fe61d0839902ae29ba57ec33f068e26241e384448e3b1c4457e471b8e36017c38e4bf790ee212a5fac6490c9e18d42394bf386062fc6200838c97df017402d871e97db1efc208c5db0bb20a7c0ab8a8d00c1103e208807d081d2fae4ba8a15134e0b5c1fc841a97d312cc298853f0f112f9e02e805f07cd2f962a787290db21d5a5f1c329064a057406a4a9f953e2f86015865e97bf076c32d4ae980722ba25eec8eb01052f6e34b866297b318c43198a24900721dc4014bd788c613f25eac02702ba2b925e9c027005616525e8c15d0b212f3e2cc8a38979b0bf418a4bcb8236047405380fa979307045544bc78d462ee25e2c6df0f652f0e16b875e973f18c45cf4bc185ae10825dfc6390e6a2dea532c6310dd229925dec0ab07352eee0e683189773) (ReplayFast.packedGroup 6 0x33de1d288f699eb28042fa89f099e70c0c19a4cf18a6614f426c4cef84de2fe2676c54d0a922012675c0d107b60c9a674c35306a22522673c4630bbd33964ba85cf12d9338e0b8819e99c31c7403084890cc1337e16082c5037d337613788030d99336e40186ca99b3020429c86d311d609c266bc53d0a72119a66ac17b01f1334e29e84ba96ab18e45aa4cd18e521af2667c1770275333603a80710c1d332e5ec8cc98dbe191a663c8c510e633163198646995732ac51686df143d2f860148be09987269c4cf85d1129933064d58303197f10041c54cbd8a821d4465dc07d0c1d32e60148027065132de03d80770c1d32d63b387710d9532c66588cb39966173c2ea8958996727442e989509963285c4b185d113b5326e6518c9a995f05ec07d4047811a011a656c34906962522655c6d90dd22872654ca0f0ba6256a651cca313e617044ac4ca785e60a64652c28d0d99328e2dc85d312a9328646585b911ad327e231847d18fd241e0098906993b2e6c3d986e91321326e50b89fd0b76258a64cc98f131616e44cc4c8d80ba04ea641c5a1067131fe36588eb0e4930d633088e78376239a592c1cd155d241e064890386520c9c14d81ec91ff13e427888fb891a163a47bc2fd06aa2de2479c3f50692106a477c4f908cd23ae36582930da5239e14781ea91c70c0c1fa834914ed237e0e58aa891b71f4459240199172006246bc8a111bd234e44e88da919f225446b48c19182234a465c8a9119d231e45e88ca918b22d4463487b9132231243cc88d10f521de442887890eb22c443b4873915a21d2435c88910e52196448886a90c7229443248619102218a422c87f10c100d601280349083006c4204085805230d2041c2b51089011e0128046808700940214045804a011200ec085005a0072008c0110105003e0078082801b0034041401991fe006246fc8e70031236e471801891af236c00c48d3920e0062467c8ef0031232e4818018918f23ec00c48c591be006243dc8d3003121e6465801890ef23dc00c487591e60062439c8cf003121ae46b801890cb23ac00c4863918e0062430c8c5003101e603c801880ef01dc00c403b8076006201cc039003100d601a8018908321ec00c407b80f6006201bc037003101464208050907b210441e400590d6001242ac86b10a91fc643987f08fdf21cc3f7483990e620e23fec8750ff91fb643a87ec903f21d440f480b90ea202a414c8791051209e43b8826904721dc411457790c615da400c8650aed1ff6430857680a3200402847fb8ff601423f8c7fd00a100163f880048fdf1fbc00247ed8fda001207fc34501fd19de01d8676950f00c45434be980762fa2521c7a114851f9601087e498fb1ca45884ae38c722b8a629c37b189d30e61bd8bce8aa31f4459140e9805e03a216dc08905b506260438188817b007c05e42d981120b620eac02103a9074601081d083a700840e9420580620812250c033094111d6011847488e7008c239403f8116154200ec01d007d154e04585528177007c05d4c35851e30d260ec36d16152116048884497fb0da45fe4ab38f962aca25dc03b097512ce01d84b2896f00ec25b44b9807612e225ac03b0969123e015848e808f00d402345678126159a2b5c0930ad515a6049856881a7009c06940d7804e035a06ac02701a9036601380d885e7024417942f181220bc217bc09105ed0be604882f8833b023c0ce41a3811e068a021c0350085011601a8044954b09e4552419f811e067a079c03701e503d601b80f481f300dc07c40f7806e03da109c0390425083e01c820e81f700dc07d448b8056122a06dc02701b50bd604882f483e700a40f941a1811e0682108c0390421085601c8214892300ac248448d80561232249c02b092507c601481f083db00a40f641ef805207ba0f5c02903d5306e0478c1a97af009c61c4bcb8a322f5a1f5c02b07d51f96318863b0c7a00140e987e510ee2072422c28d05e919760c38357083912fe3e78ac488a7197422989ed097e238c491840b081a020c5e58c8d10892f2e32e8453097e238c491840b081a020c3ec8845983a278a25fc45313da12fc421c33f0f4512fe25f8c8308a627b432e840d108a1e744ef8bcb13c6277c2e088430336254a5e5c4530b7227b2422c4bf13d6114c4f689e718a631f44f144bf88a627b432e840d085e10d425f879d1087277c47185bd0b82272c4a98041179512fe42189e30fa227bc4f5845313da279c63f89e5108a1ba425f484388a6184c4218c978f3a28e2421c4530c261f6c4f689eb13ce1e7c63f89e50b9e19742cc8429113623844214c958aaa134a649c4f70c121762229c37708a62ab63ea86a50f59114e22989e30fae1e644f389eb0f36277c1bb8c4f13961eb424d869f15e22792229c9eb08a61e6c4ef83770b6e313c4e544538cba0fcc3cc89e70f36277c1bb88e31246102c20680830a4a105c10b89211136238421a87cb13de114c4f28bfd13120bec5568a89068a254c5e58041192316dc4e54c8f833618ba646c7a3068e0d4c4c48953078e066c5604c8b89ee1b2a644c195089d30764f686131839321e2a085330f1932163c385350f1d314e4f389eb18a6320e56289ee98a71cb43d1834706a6314c4c4895313ca0f1c0cd86e9089e3206165875898ff314c3d14c7d882e085c490889b0f46))) (q (ReplayFast.packedGroup 6 0x283c0e08d3117d5368639a8a12951725d45ab89bd06aa2a2a5abc92f11522c7c50781cd0f76342c36a8b6914250eb65ab83ad1b4136962b785710fd1368e0de82709b43171451b8d9f8f3636762d789fe918703943f343ad96ae0eb44618343075a367446185c51b36367c2bc82fd14720c642bf87970c621e745144d9f839a17146cdc8bd12862c7c51047c19b361f026adc3a31ab536761d688c31b3a17144e34d9d9a76362417e8abb07f20e94409841b071a0e2c5e68317059a06a405985c5024a24045c3c815102e1fb44168cbf04b1230e2e2897e875b0eb41a18b871185366e1d18d99871a047c2ed4d8b8f3222c25c3c3ad170e362a6cbc799138136562d789b89b2711bc3274d7d8e5a2702558c125156209626a8c79b13f52e1e0e68d510f76364c6be8933170e1c0c49f872b1275364e45687030e1a22d439588b89afb2c7458f8b2114ae287c3958a1c9aa307346be89bf1aa21c0c3868d8593861cac4e24d51839a26fc0e08d510cb5230e1d68d3b1b0a230a6c7c79b1141361620282fd0f7e0e8c1c68167066d230e20083ad1afa362417e8abb0f7e0e8c5e68317071a07340e180b3024a20546c983e11b0a230c49987ed0f7632fc381893a9b0b07346c482fd157636140e681c1005622b46c786609b0b36143dd4d938b5e36463cd89b89b1f362417e8abb039a1b546c28025005622b438688b90b861d5c44c85450d3a136a6c2c6d515ca2c7c4788931143e1d643ab82cf19d935f61fc83a51abf106c5e6821919e532fe2b788398c7e1e5a2f1c79b12e1145613286cc875b0eb42f1896b06820e941fc88cd110e24345e688130a2a137a2f1c889121e2c844be872b1abd0eb6444890f05fa178c2028839075a14541c58bcd04a20d044bd8d0b12d520e648788890bc6101441c834112d62c844be8b1f12ee01ac443890d05fa35a456d838d071604840b38d7d0fee2eac4138259035e0cf241cc5e3080a204c4b58d8905fa35f46c54813874a060c20e45e385fa36141d687bb197e1b5413c82510eb225ec37e897c8a2b0eb4444890f05fa073c13d897707162c7c1fc896a89bf362417e83f9074a204c20d838d07162f3418b806d013206a40928815102e207c3f688390fe2074c23582db0bc6137c375854d0a293616444890f05fa36141a0896b163e25dc3cc89790f3618c44b88d8d8ada1e5a6c2cd891b0a362e56d8bcc9b130bf41d78d8781720c5a6c2c8cd110e243417e8d7d12d60fe41d28813062e0e341c5806d016606a40928815102e207c41687f103a62d0412c4d7d919a2224443890f121a2c7c590897712fa071c6b487f71aa61e5c3198d5f9a1625ea409c2fd07f20e941c6838b062e106c04c8125054a204a5abc8a516ae357c6be4d8382e2112a6c0c011001a00e26bfc5d312c9142635f85090d8535f66b389809af702640924d798cae16526bbc6fb1ae135d638386609ae716444f74d718d06196a6b3cd15146d357e6b38d5e9ad31bac2a687569acf2f4c6b38d6906ba0d544a189c712562c7c5908a21146635be0e68baa9adb07345e64d6b839a193a6b4c7bf07460bf46b24d678f7e0e8c3dd8bd305fa0e1c487897f0822359467e8d5987c22afc54685210bbe35642ca4d65862e358e057859096af22945ab8d629a430bf41fc83a51a41358e4c08d618f3234d45154b5796ae357e6af896e88231efc20887ba9abf227449182fd1abe279458f89b707f20e941aa8d209abf227449181cd19ee26dc59089eb1756342c4f44b5785fa0e1c5f6879b16ad357629c8bca96af1efc3dd829f07460e1c0298ccd07ce176c5ab8d5b823e0e325f6c7bf0f760a7c5e98bed0b2205740308a8d0bbe35660548cce9aaf07fc59d4d3b85fa34ea6aac3190b0b1e442c2864a9aa715bc2b887e69aa334d44df86851381353e1b187a29a9b1b5c6a5c54f1761352649a88f510092d1e0e6864b168e0c62452c8a512e6263468a8a0a9a8f0e9418b4d4597a62c826a1c1c10cc5350632f8659053a07aa69fc97f1a4e28ca69ec2d7083534ee1d681c983920c52452c79b114934e6516854f13ad345e42887f6914b229468b8a0d147227c44c68d3705fa1e644f0856d0b5e284c68e8a109a6f1c0c3dd4d2b9a56278c2d889d09a5716bc6484d17914a345c6958a0c9a6b10041a18d3383fe33ca695c98d1a562802698c70d1a5b1a5c32d4d2b85fa34ac4b88d2d13720fe41d2835508362f3410c83349a5b249c4508d0b13f234b43d6833f0f3227dc697c40114ed34b63428bbf13ed34ae2db89cf1a53121c2c74d2785ae0d5420d4d258d0a1a744ea4d2386f21eb2690c317071a197420e81410132058c09280bd1016205268fc401066d347631c87969a2f263468b89fd1a2a25c268dcd15142d346624084669a2f28042dc8a0a914b280c4528d049a2b0d743d1492b917a250c6858a2e914b27c42bc88a311d222944b9892b131a283467b81cd05fa26ec6858a070c661e5c2b9857508020d0c19a8337179a0c640fb80e1075e1fbe05e87ef1019344e181879697bb24ac5ee4d1193ca343e50785af13e9343617e87969a0b34144f04d0b8f761efc1f08a569a132a3423385210f75341e36a87ba9a0b2804681c5af13e13406318879699ff18c450248139026292267eccfd06c60d644b34cfd92d60d744c24cfb8f4633e61a8834712cd) (q (ReplayFast.packedGroup 6 0x234444584011bd2388c1818799132638bc0ff8b5d0cde19ac679833d08b60d3c3cd898b01ce039424f80050fd220843fa8a4903aa0074167822096bb2bac3748b5d155137a63968799132536b62d789889a430ecc3da4ced89be0eb44cd8ddf0f961f1c4cb8967130a263c6d683f912ce0b5c48888d11116106c21083a9074e060c676854f16b21d7436a87270e661cac3968731132a264c52486cd0ff2239c37589910d0a196a676c3f912ce0b5c210818308360e9c1d483611222234444589871a421d742a68ced0ff21fd400e81fb0449348648888d111161ccc3988de9149234844c887f90dd61d7a1b0c361030e1082718c5c5131138be31e81f90cd537a6393872b0e5a26544c987030d0e37a43664e2d8b1e38ae2318de58a3212326efc4df1bc9375e2e789869b870fe46ef4db384b20e2a5ddc11f071d2a0e0e08a82914b03342c844df875a2eec26f88a7125a25d44528a191bae1f544de83f91b86278c1aa83b105fa36245cd838d083a17b40b18db29b870d541fc8dc29baf137c1d68bbb114a28644ba8a150802375c4f183b1125a229c17e8b9b0f6a0e341c58df30bda17bc36a86d90dd2093c50087f10ffe284c5078dbd902e20bc53186d109e238a40e0831b0166160c092879700d606d60da8dbc9baf0d0c6e1c5791bad2fae5cd87b51be60e3437781471b952e1e2e589d0914b25d41c387cb0f8e26f41d2835517d5137e26f88a5170e36ac4b74b87914a137c5dd83ad0802370c4be87d5170d371628c85de9b87221c48683b105fa2e6c15987b5071a0e2c6f985e90db21ba43fd87f10ffe207c40b882f1b860494000809903a60c6a6e1c06b04b216440d48dc2914b137c45284011b563712714c65b0cc21a742454dd18ffe36cc4178dd09c4f0d6c5964e258e7612643344e2385a61bc43ac4e21803e008418d4e1f8dde1d5a6ffc0890eb9367e4e785b713e1229626f83b1114934860458cec914b0bf42c880af06860c5a26fcbbb075a22944c08d2112de1f2c4b588cd110e24341a082fd074a0fe41c58bcd102609ec26f4d21914a0eb45dd89810f962e1e4b5857906823482452cbbb075a37fc4528d9f13dd22963e587c7114a385c5c389b69c3b21342504b879a6a27043ce8d94914b0bf44f588fd116e27141fc83a506aa204c20d8317179a0e341c58d3b059a02640e18b871149386e2a7875c9c331e6c4fb4e1787f2349e1d28d269c2714c42b54dff97760bf42008dff06860cd40ff8799145537fe2008bbb0af20bf41d687cb0f8e384c6ff89c50b2202bc1a1833506320c5c10c83a3168a1d6270acccf0bbd384e1d68bbb0f8e1f2c70989c50e5a365a709c5791bfd38462db89dc9c1f14dc27e4df79bee176268dc6fb0cb12eee5dd8d1a9c1b1984705c8e70da137a6473865a97772eec6f4897f192e34d45144de99a2a37a2704c6830e1a196a703ca2f0c662882702c3f91c070e9432e4e019a2a26025ddc2fd19f625fc1a18d35177628a44ed85b70f3a27f25ddc5911a5202bc5dd8a209bff0d546904dfd8a961b6c3ab4dfb9bea16426fcc3a3168937de0bb85de9beb055405480d29be31d5c3ae828505b130a617e83af185137b638186609bd317144b74ce7849e1b321d6cce7075a263c4b38de91bda0c0c2008df30f3637c44c54df387661ed413f838a9be3100418185eb0bd22444468888b0ff21fdc40888270f32264c0ff833d16aa039c6d783910b3e37c439e866e9be3292412c873b188537be2028403149137b65678ded0f3616ec4c54ded930a252c3cd837913161e643d683030802264c0ff833d0b6e16744c387970d3a18c44c848df8dea237a68fc3031a3d37ae1fc8de09bd3339c6f24de78ba6252a6f2ccfb1331378e28b85669bc30eac6efc18708393766489800d0022003c43c4ce799ce25cc1a18dd89bbb17944f04dd999ce280467383ad1b8e37626edc79b13e137666d589e09b5f059c04f812499cf36bc1d68ce712ea10041a18dd7925a229c17e83b117361ed42898d3b1ba7372c0a3838c9b9717c43f8886699cf36bc17e83ad076210046e5896f1ba60e341c5811f049e33e44bf8ce71b9f0d144a44ce78b22163c3cc879b19ce02bc06185db0bbe21ac6e7831a9bab003c4354dd3910e243417e83b105662f3418b8b9b071a0e2c13d81a9013217a43fd87ff0fe2207c417881703a6049459f8dd180d609626e5c3431b95373e29c81c10c1e06fc03e82129b9b003c4634dcb9b8e37126e4c79b1249371e17e83b11ac937161a182b31242226c17e83b1066e2e6c1c681670bd236ca6e1c0af0635370639a8a289b7f358c18d4dbd8d7209626ddc59113d936e6694891c9b6f34a46594db58902163a6d9c2fd1a760c5c3f88099102e04926d8c001000615da6d7c2fd075a0ec42008dab114e24b468d8daf00d61e6c4f9856d1b6136be6d789749b631e5c5cd87b5071617b42f786b9036a09fc3ff882f04b136be453892d06860bf41d88d891a762e6c1c685ed114a20443fb4d1b9a3625d26d5c5e51735229617e8d89062e02cc09243ad870e22941d68913133636ac5f689889ab31eec3df8d59082136ae4c78b571b5626626d6c349130936ae2d78da98f36262a6d3c9970e5a264a698c9950e56265a5abc5c5131d2a2e31b86350fd10eb61d68a1912ea0e1c5ab89bd074a0d545458cf7179a) (ReplayFast.packedGroup 6 0x2b6c45487cb1102218c5f6883f11392b6e44883030012001c0058eb510f2390475287cb1d7e21dc05b8ada9d7f0de47604eaf91223afc761888d1d623abc45e4eb19d621e8a762c5ed0f653b0e18183b11d4a0c5c5cd800b0012001c2c48e989d83009c0128e389d4b009c012833f068a3a9275fc8910016002400388a91d7e21e47508b9a9d7f009c0058009000e00a475783291d7b231c1b58ebb8ba621da212c329084a0caa75cc45509c5363e2168628907f16bc6c743c58fe220fc1e24eaf804e00a47574eb786a21e8a75ac02700520f741954eb38b923902758c33f068e32e44464eaf86da0ca2756c3c70731204e1fb88129d570aa43ae414b8842052c20d4ea9838e3692753c7d10f7d22b6015802911593a9671c88849d4709b43664ea18016002400385e51d3104060c080dd004e0094080811511093a7e2d3862c9d3b066c2264e9b82fa05dc1ce4e9997a6234a74bcd53103a074274ac6350c6e1f9a749c72d0eb13a4616b88f29d1f16d443b4e1389ae384c26d4e8d88d6297a456c6d50dd219844564e8b8a72177a744c17103413a1e0e78b689d0b1c1c38280609d0703943f64e8186e639fe06783269cfb017402d87229cf70e8c1954e798d46136a73bc49d093e292a1f1c3e307ca018273acbed0f7e39ce3dd83d507ae14840304e71818e1642737c1310bbd39b62b284d89cd7118425d4e698aca18ba56dcadb062d399e1cd83a105220fc2732c39b05220e82731c16b0c4d398615581af04ad397e1cd839f057e316a72ec1e70cb5396e2868dca9a771ed43d983bf077a143469d4e598f260c5247fc5911bea23fc2ef4e578f761efc14f8bd100c2147c312862f086e39560b8819c9ca714142394e5183ce1c1c3828325065205740304d9b925e003c00688ca94bb071c52e4b5d87821bd43da42ff8c6e0bfc3cb4af78e5a18c43748aa90c8e2bdc5758b5d0f661ed46cd8759050e069c28882a702a21fe43ff883510420b6452881d09c9f0dac5854e4d82e603ca725c0b106020c5a724c6a11c8f010426b4a698c7229a2722c6530caa148a721c00f002200da71cc19b0239389e2e589da9adb0d746b64e218baa16fc4fe4dd18baa272a6e3c4690b1d36f62448ba49b531c343dd4d978ac618ba6b3c70d16953586176878a92571f343df401b83aa006c0e1897d080224ac67d897f0af2221c48683b105fa2e6c3da845b07160e342f685ef0daa1ba436c824f12e61fc43ff89771b7a25ea5f5c1a904f60962495c887121a184c5f541ad835a074a0e1c01b03aa070c4954beb87620bf45f54d598e5a366a69ac7d71111070e1d882fd1ab210047108b9b0f6a116c1c5838d0dde1b640a38d350686070a6afc6131b9534d6031806500ce34d43cc8d4883870bf41d88aaf0386051c7108dd09ab30ec417e861311fa22dc49e840117361ed46f9838d0686051c28987ff10de1fec1d882fd164a2abc18b86f7038602643f68cbf1b95354614b82f297c3358c4f64b2d8a8a189a58ec6e90ead299e2d989fa9257006c1a183b105fa0c5c6e387a3173616244f648b98b6623820a1c7a31415006e0ea83ad0036050c4c04889833618a22f1c3571659050e444896b0682178c4be888912d60e941fc82fd071a0e2c4668613062e2f3420e841b015e050c04c81a904f6058c168859112de15b405b879703121f9440c8823040a2cea444c2fd070e178c3e48889121e342c4bd879912f224ac68e88b18ada25ba43ec29f07cd006e1d6801b10f921fe2328537096521f643f887c913318a431785330ad121fe70b8d351b2d21f64e283f9074a0d546af401b875a075445c8d611aa2006c43e8d6f0f322c7243ec79917c1006e45887d7003638fc685401b913222b40e6887f10fa006c72086eb15560d0c5334d518fae38fc3eb82fd070e354458f8bed116a1efc3dd889d0e560e8c36a8e270eae22142a28c8e9aa31e6469a8a0491631f5c3cc8e3f11b62c740e688b11a162f6432486d717c334d451248b19a6a22c258ecd351435236e3eb8e3f0d3a2f8458e88da917328d46a887d7117224fc6858a2d05fa0e1c71c8d1d0f32289a1d6c3ad19f625fa676c5b312dd24ae3e88889121e35644b943ad9b520eb4676892b1acd37fe4e985c913c9366e0458dfe95931c5c5644ab588de2ce245acab5116a2c7a5d5c1590c5d24ae68a8d9b144207345d58d1512552ad655a8703005200ac3304c138b66304a720c0270056165c44e4e3f811e024c3174a678c6a18dc5334e3d8b6627aa71dc5ff0c51366e3218d9a9a7700fc028885e94cf0bf469d8d890632299c3fb46eb88e21bac6b54ab5956a0f8446d4e39917224fc2b689eb1ab228226d4ce371c7236a43d189c69b530fe46d44e399466353c4e243ad875a075271bc35d06aa271a6efc5b3136d36a61d28d3c9a7f33dc5014ced9a2a28ca1d6c4011ace1f4468a89c7074a34fa10dccfd0f4507561d684df19da377c0ea898f12ce086c6d4898684371f544c28acf0bca26242f483ab0f6a388c1fc8911111634a44c8858f0dea11a43fc8e370f32264c3188abd0cd6086410d841a9c6f0fe448888d10f32264c39d873d157a29240c1841d043e107a71ac45b1c461fdc2f48e338dde1eca711c5eb1bd30ed43db41d599da137c4cb8ddf131e259c0ea8da98b6e36a222dc3b304431bc43da41d59222)))) (q (q (ReplayFast.packedGroup 6 0x244046834105f63ac45da81f51246091c5418590976b0244046834105f63ac40fa8247049607041bd8b811215249e029892f0126023445689430f361e6449389370b6e2bc448f849517692dc62d7892680a73c1c4a38053124638fc778891f1dfe250c3e98bb3127e24cc57b8b709de338fc77f89430f361e9c77889270b7e242a789c3bb1e230bec18b4c9f8902327a782c2710ea21b32775c0130275014e029891b00e601c403a8e3f0fae3bac4a14ef7877e2dce2f787b680a73c145b98f07128e15e402983731de31e6c778405380e601c403a8dd900a60dec440890e80a7023c0468053023a046c05380d896e72dcc77b4f0f86960bec7814f0d83c20caa77bc093011e01cc03880751dee249a785c3ab0f693c2606a832a9e0f38fc3e48f059dfe250a781c3ff14f13c0627c85d89dd72f74049808f0c4e17fc77589269def3bdc3134b4587a62d1277fc093011e01cc03880750c4e3bac77b89269dfb0a1420d4efb82720e7a77cc6df0c913bde2ff8bdc9deb17945d14ef38272177a778c08f011a01c4777c11d0236029c07d4eed8b9e24ba775c599011e023403887a3067e16cc2e089231216047408d80c301f53ba626c8e6b09b53b9e382847f0d9614fc2334ee585de1e1a771c3e114ad3b861e983989dbf1b5c35e4c838f2a320a6f2ca471bc93b765df89ac9db709bc3684ed386520c940ae8ed29db30c9476bc3cf07a2018276ac329064a196c32f815d0a423b4e14f806094db1b1414e8a6d17f13b461368399058e1b32767c39f0bae1b42766c7b30f6e1bbc1da87f69d970dc41b980429d931efc3dd83d715c93b1e52b83e50f7d3b0e2ca86570655396672c864a9d831594312418b8faa3b04224818b00c13b063ea82ed088d3afe2b287d90c5d008e01180210c9d3af600583050fd93ad602888710ded3a2e74585da9d67242c0078011001a21da758c2fb06820cd2757ce75066a0cdc0ff80e112b93a964b38993130a238c4c14e7593ee34cc4d14007800e39d2739c0071ce50f8e00383e29c87001c7214ac9800e2b22742c0071d0939460038e509caf001c72b4411800e10426c0c0071b0133860038ce09a17001c6854cdd800e3372677c00719dd01e60038078996f001c65b4cdb800e336a03bc00700ed00de003803680f7001c03d4039800e00e201dc00700751c76003871c97f3001c5fc4803800e200a5f1c00717c52b960038ae4963f001c58f4abf800e2afa590c00716412a560038a949543001c5504a73800e29ca030c00700c129be0038a6e94af001c52b4a71800e29c2750c5b7124d39ee290848c9813146427d4a5d852e0bd2261c1570275016600383dd00ee01e452e841500b21f0a1b0c28f04e1016660483dd064a001c60484c307ba01e44308361053a0c9c02c887303ce2b241798159088929760038c0909860f7443083270f860d8472f815515922972604cafb0fa2232c3e58ebc94bb016443948bd82b2112a261c00710c22c8202cc019118a1cac36a8633000e00ec01a86470eae11a42618058912b234c2e288ca86c3001c1b088c710c2295c44a88cf115b0d343d14361800e00e44308a5707ca1bf400c870b0e061b5403c8035112a233c17a83ff06c20c940f687bf04961f2434986a9119621d443d88a18e5a2d6a1b0c3e500320dcc1b8887710d60b5c3df87c906c2232a44ac3e5112a231c3e587be912b21843b288cb0f46171419f8ceb11a51d960038764911b11c42358a5c8ecb1f4468543b78e963a8a1d6c7650c550abe57b801883631124222877f0fb504062ae878480b3302443d402b8a821b2a014c1930c4d00961578024804f06c40d38314804b0a9c20d400b860e15c43cb4009812e297a003c0070012002c012888d02020c0c4328e7b1182009c014802b06560eb45bb402b800e00240058025111a040418188651cf62304013802906560e8c0158019115a1ed2015c025111a009c0148329005622541ff80070012002c08083b710c63ac445e837106e61f4c3cc886b10ee21d40ff80590bfe2284070833a80b3002c00380090606219401580590c52067474fc1370bb539ee013802919730f4c1954101820200ac1ff8894820304041dbc025111a0cfc65c4101866e0404012888d0056225401380291cf610720e4c3b703913a661db831505030a0420d4e418b4e134a6c5c81f03a500960158895000e002c004802511ae0d043cd8bd38f46231a44ec26d0da52216163841291030eec1ff82fb06820c5419a821917a5009644e802b112a0ffc0058009000e22044428599004a0dec43582fb06820cd40ff8d8a9b0f07ec19a4bd38776106a44ecbd3113a002c00480070b66231a1fec2fb06820ff4073833696630ee46c34adb86820fd45984025804e00940038119023a22a60b680fa9103001c004800b1102001c004800b0f36228401385b50b22234a015c009000e002c74c802b117a1e6c45085af0b6a22a475f888491231f5435187ac805700ac0138029186222341e3832a8e6f1cdc037483f8f9e1ef2110c3c104410eb675088a880572244757883f15b622140058009000e231c4608eb510f239042e288a903361f4401380250b66235c08e811506ea0eb40158025001600240038eb310f6159474f84d295b7002c004800711033a64003800900161734463483f800e00240058eaf1182) (q (ReplayFast.packedGroup 6 0x2fb60298bec99c3014c6704d0b80a6342a66ec05319b933be0298cee99b7014c66d400f80a6003a006c0530019004602980108e3b014c38e4bf980a62fe2401c05310052f560298bd495cb014c5724d4580a6351258fc053163d2afe0298abe9643014c5904a9580a62a5233bc0530ced2a860298aa08087014c021404580a60112030c05300c129be0298a6e94af014c52b4a7180a629c27c2c68d0e8a12ac3404f838dfa1b3a7c0c32903b200da7bfc15b1cfd3df63fd8121100d3be63198ef89ef70a6c0f84dcd80a600446e64f7980a6079c72e865f0a423b4a7bbc3ff13893dd60ff8a109daf014c76b4f7381960dac1934f718bca2f123b1c05314ae1b321d6c7630759375602980111ba931160be8c449edf07343254f6d8da21b2c16082709ed7171c4a64f6980a6003c006801110c93d9e15f82709d8f014c76387ba9ecb014c3e58d0a9b5b0ddc55689970f32264c3cd898b1eca261c35487ad0fae1f2c4c7899b15ee26446948dac9ecb2ab44cb849b0e5a19a41bb863113221a7c3d687d70b6e263a556c377155913d600b84f504e53d8e02984f100c204ac2ed4f6183b6337a78cc1731e313d7e31487770c4d3d760ac819c9eb71b644ca4f5982fa3d327abc131073d3d5613386cc9ea71cd44ca4f518d4e38fa7a7c0411ddd3d360ba85da9e4b05f47924f4b8fb23b9240ec82310393d260cd862c9e8f1a9c3c74f4582fa18aa078c0f100ed3d0e029823d00853d061bd8c749bc714bc6f14f3f88020c0c19e4f3d81d601da79dc1930c513ce60ea89829e6f2bdc4cb4f35851a0bc2799c0530c3e0664401878a9e6308241244f2f8a7a01d2796c29b07313cae24d8f298e6a2bba793c05309f213c4098813900c229b403c4f258c023762791cf0b13053c8639a8b7c999318cc6644f1f8606260a5a7c341169d243e4d789a912d2243c4d54f1d935207344b44f1b935e1ba44d44f19815604ea6f5c34b1bd529964cb8989132629944c34e4380a600347214f178c62191a6eecddd14013c5607680d902393c1e2ec8f038a5e145c2b54eff87d61762776c1811871068e0d081a302b2010408c4ee782ba0fc276fc6a909a13af6029800f002200344604ea189763a1e26b84d90a3a124273bc6d50d9632aa729c2b904953936020824c9c7f01041254dbd858a01ca6d1c5c712a901ce02980728387085c0e144df8616137a6cec34b1e05332e35b8cca9b031b8c743474f80a60554030474d8e9a02043a74d498f263af2446c021111933660198e7680370c2c00d44e789ce3b9a666c8af1a912f1e3198ede83930d540e44ba18e1e36f25b1c54119b12ba631c8b6288ab115472941b584fe06d255cc2bd1b45250e29b8e3e86c306ec1b0493381563932497c053001e00340088874924f014c007800d0022233a48fc0c3015901d60298ae880e7003c6c040559b3a27ba029c053125e01544998073123e249c34e80751285249e029892f124e250c039891f00aa24cc55c8ba0924f014c4978055126601cc493891e9767100467949279766249a5b0c01303c22f8a039cb6100e6250a5c7c341171d2f0e3e587ba907f0f7441f4bb991ce0e625dbc0b7068a0c5a5c9c3ab1d212dfe1b7832896e30ec43da4b6180a63bb25afc1e715cf0da41924ab387fe3ac2541c7d51a45251e0dd81ec927f2b9c269493b84de1b3249bc01301b1248e1fa8b5e92370dbc0678c74921f1ba45c4490b88f2163a256c2fb0671024631b81a70c91023e1e687c280ab01544a18053125e01d62e287a31726248a02ac055123e01ce029892f0f363a82038c2fb18ed015602a89230f3224dc038893f0e5a1e6c49b8b7f177101c63cd8bc680ab014c4978055126e01c448f84ad16e101c602985c3125d015602a891b00e601c403a890f128e2acc6ec808f067e0ddc1bc890a811f015448d890f128e1f2c048808f089e0f345b0490f80aa246c029892f00e601c403a8af70bca24fc3ea893b067e0db41bb83791bb2242e487890b05f607345c0493b8122023c5bb844e922f17943d9491385060b6a47dc6310cd518660f981be811b1b7c3198b3f0c920e8c0e0832480ab0234487834900aa2df430c893680ab0154046890f06921e8c4a1891311f624da489c72d127e1f1c5db48fb811a243c1a486198f461e644a1409387a6015e37e87c280ab02344878053082e024c048894700aa186437486df127e015c49d461980aa251c046890f00e601c420b84130c3224ec3198861127e23ec3da86bf07460eac1278399122d23ee029809301221c9c39a87890f1624dc34587de90c31cac5b7461980a624bc4a3808d121e0d241ff8861127e0b5c3d98bc30c321082430c053011a243c02a84170126024402bcccd0f121e2c3d287de80ab251c046890f0692190c02a80570e4a1c8c43087a312852186046890f0daa29444898053125e3334038807300ea2f7420b84130c86024c048805710c21e34351891f0b86248c54188fa90c301c403980750daa2f7443087b507460eac6128916999b1c9c39f8b7d126d218654187a710c12a0e02984f90bb21e6c666486180a624bc4308907124f248c3cd8b70811b02440468073124e24fc45689430d4a2a0c489837104963bfc3cc821495070ffc5414eff8122023412681b904953bc6126824b037207c271fc46509692ed637e87ba9507) (ReplayFast.packedGroup 6 0x7040ee905120bd3ca6794905aa0c30dc47d2505ba0b62772794cbd919563ca43238a1d20af27d450d8c7d13a5413e1b883249e53289c5168a1f13f6415c7945021845e19d43cc8e8b07261f0c0988397002e004c23485d909ba13a427b848d00c21e6c26786a90b220bdc0e081dd20be413c810505f944628ac4c08b751335413e5ec8cab0c9e287439586bca043289c516897d1e42287a17bc08100fe0a8417b842b0862307477780d28ceb08bc00b90210d3a1954245867500ba1824300904ea0bb2d5433789d7093627e2827c69d0d3e011c827505b93fe16dc50c5059944e2d545165057944e126c4ec5021845e005c234849107d6123c02e805f0a3a133c26486910d52415c8104831946a28c44188a2297b32f6450e86391435415e30086091db6413c0e081f31602414482aca35144628ac4c0905383fe2baa828ccab0c9e4132827c013204e020403f8413195e30741bc80d90231413650e8a1b20972efc4bb504995ee2642819c213037d380681989ea845f01fc11786551c023a2c2438489072e0e4c09881bf00c219e480182a105d21aca700d03b1c01411e4ff89ef208b16d44b250438bbe19e41cb81be9c0308bc80f8675099a380451c50219db61d342a14675a03e195400b848b0cf6146476d85dd0e9a0e5c33a81bea03f195404080170bb2176c3ce84e9072e122c0df86a1042508be74590210bae14bc1178e018c4a189c21a901e845f3a2c1cb83932042005c274848d0262018482184cf09ee1f0c2348e01045e1ab2700c695205e411451b8e01133541166558c9b2092020403f82a105ee10ac2188eeea087020403f879d0d5a104c0eb82e90541408681e8e8b07261f0c0988397010211a476d85d90c12180482184cf0906018481690431956411482386ad03ae0a84165823f05d23b6481087a3193228ec1ac8af71381411e65586951936411c824c1c10c9e28ec510504780260a8417b842b086232bc08d502f83ba40ba822ca2d198a287a821c6ab0d6a08240df81c12086290451b5043a08632ac3278a1d13a6352c507504393f628cc2dc8a14a07b0fac81e50418f861eec1e687e2a07f2bdc508503d8bb240ee30490398c0228e281bc5e5141d40d6192832b06de0352819c9fb206316bc50a502f8cf206fa816ca3514622ce4511502b93ca27a459c89eaa05327d44fd8b3913f1409e813902912a616ec4f150298b5e16d44ac502793e6368c4ef4dd7931e375c4cc467b8caa005c24585190a3a17742a18397096e19ec0df422f83ae0a8411781bea04b2664811ca3d0f4540865148a2f144228cc51b87291809407e2ed83930f861e943ee501d8c0605bc313501b8a3a122a80cc07900ee01ec6e6879d0b7a235a80bc2831b954056098815d073d404e0ff8b36a0232a1c19a500f82621e6c2ed85ff0c1600346cd8dcd001a17144698591019a174c759500d84ce40347378060a01b099c136826f0f3a0174278900d20161b2c3828a570bbe04dc09c8011125e3af4157c2af10e5403613386091f55402e03084f119b5402636686ff1006401e76b8f56a00b05e40b983a0a0070b0c209500182e602ac07d4fff80ba017c1f74f498fb23d227fec69915e9365e3ec8d969ff714743174ff985de1a3c1254ff79d162f2c2ef4ff58e821d0c7214ff38f161e1415a828d0d360bc26f2ccdb100637927f8c47709aa3fbe28b84669fdb01847d68fb29fd707647984fe98aca18b27f3c1e306593f961d88c5e9fc70b8c1214fe18b9a17244a84fdf8ad218ba7eec2b90f153e863dd8fa112553f6e2a0817d058e003a7ecc78d0f0a0a641784fd7903e1fea7eac4f91ed93f4e006803a9fa3056c0ce4fcf8022003400788d69f9b010c26c42f58496092414a82f49f9701847e4c4890b1d3f1e4e989dd167e275a7e2c29505e53f0e29884b29f8307a476986609f7f12a42d64fbd808e04627b1c6031ec53eee3a18fb985ca1e2240ec1a7055609ec40e4fb786ea3ed60cd81168e730adc17947378e721cda7d9c0cb064d3ec63d185b30b8a17244fa8a0f13a63ec41a889769f630cfc7d8834d137d3ec60208b17033603bc7d882e31c8618142ac86269f63010458b80ed033631d40658fb301ba090c0fa8fb1088a0f1c79f89a89f67078c0ec806110e6157c252847709a53ec60208b1701de01d416184a90ab2105426c822d1c9d3ebe3bf877105413eb61ed83d900c13eae2ed85d9026213c403040258776009420d83151d32086440ec205103a074a004c3ff0c760022544c7970c762a227d4c3d515f93e9e1a9834d129d39563178e550c4900261dd834105f60cd419b8b2f14a23a6418b8027029e144c0044fa583b20c927d1c7bf0f763e8638983e287131e5c1c486be9f3f010c2694f9d84d6003a7cdc77d0c513e661e583c900c13e5e3e18f9587ae3e4e1ea80609f231efc3dd83d715912e2e1928b8b06553bf63e68ec885170a2c77e4281850e0a027c7c349060a07dc59d4f8d84c60e627c5c33f065233e27c4c7410e8600327c3c6cb0da20b043a08dd49dc7030c2c8405380a63b8a536c05314d9062e029818a9d97014c7654ed380a63b4a76cc0531db13b260298ec89dab014c76a476580a61d92003c053000d39ce0298e7287c7014c1f14ac980a62b2245ac05311693a160298e849ca3014c7284e5780a6395a208c0530821))) (q (q (ReplayFast.packedGroup 6 0x18ba87ac4c30f85426e0ab8f1881eb01f41f5822f0bbe32342ec846901ea103c84d90b98d221aa4814509b80fa323426782b9058602048728469205642c430790f521361ab485c81c10485426e03e8c8d0d2a11a481690bf120633ec84d8998a1eb10bc87a50bf815242b2858d02d195617fc3ce8bd9203e191c85f5069860610a62b68d1c81eb01f464684cf05720b1c87284690f161a3435386a3203e03d485e842920d207548588982a1ef02ac87b893281eb407c87387df217617fc31081c10f460cfc07a811b120602a45f140f5815603d487bd0ad023943d6216862ea1e72f644188cab206d43c665587b4a1df2bdc51950ed93de171450c50eb93de16cc4ff50e993ae17244f450e78436407a646c48f0926005464650e5899a147424950bf8b8a283a834cbd908d21ac42669069064a070485f50e38a3a1e2a86ecfb113c940762d989e89cef017402f83ec84731324230848e845f08bc7ac800f203a39dc86082389cef19548664239a03a08bc11c8f59001e3fdc1c987c30262102c15c82bf058e11a473b879921ba437e5ec90df0d4a20c465586470f6a43864df83bb1321437e82f9067209943763cc80170f4a427483086af0906018486cc1dd05414276351878b0a3a123273bd01d04723fdc1c987c3045e3d64007840b08d239dc80f90d1163211a4817d023203d39de80e822f04723d640078ff707261f0c09882bf08d243340e08e7709061a3434a8061205e40b467d90d89cef407411782391eb2003c8668ff707261f0c5e585d908160b1c00b8469091a017c28e909d03821ad40ec902d204a39dc3278a51137d42760e0868f213a07cc2ff8591019e436c86b8a36a1b7434486cca211df228ba80ec22f1eb2407400750d793ba16f44ff4a6b995629ac511509d85720b1c347878b03e61f7c214906519614076860807d0472004c84e8ff6847308bc00b901d04721954866800f026e05f42ee8bcb09e209bc24586cd0d0e1a643a850cd8586186613481be84734074117801708d212441f5848f00ba017c28e8edb099e17640be800f00ea09a486682390d521a8c8148b010c3140a65ec904d0c8e32ac535ca310dae28d211cc17d001e0ae4205826900ea3b6c0098a6b160203640df81f304721a9c81480fb023240ac86890d593fa434e2da8962a1a33e9c3d150298bfe177c3f183930f893f6e3e183930bbd29ae76d8bd9203e29ac353902b0f4617142d9833f2052090c2ff81c10c96283a535cedb1fb629ac85d50cf867e0c92866c68d0d2240ac3ce90cba05216cc864ca3314422ce451750c797b242fe325904ca16f289c59c8a24a16727a44f289eb13ce25bc3958b7ca03b08bc85b84cd099242fc32a869d21662f2c860800f203a05f4860800f02f216b451c50c583aa33ec4d850c3936226842e6894ca1830b1c15f86cca16742cc861817d2181430e2ee812b2183003c03a82bf037d42fe00b849107d6017485950b997b242e285ec7d90f1542ee5ec86ad0f161f7c2ff90b98c9627944fa85b3203d42de00b848b00ba1464859d0b3216b05f40ba85dca167004c09d85dea163137c68a8968a14342840ea90af935226ac57b89aea15b055409d50ab83aa42a64cf90a7934616dc4d350a59316263c851c5b7130d42860ea89b2948329044ed89fd0b6e285a84fc1d9037d427609d81550b212c1e17e8b06a13732ac5b889691ad626a284cc9931316265463e8986a12f299c84b85b312e227fc4fb89f9212a26e284bca2912fe271c5178a37212b0b5c39490938db21d62533ca671465424608c811b02b20362847c6390cd5423650889ab1382264c701895ca11727ac2b689faa11327a431c89e6a10f28dc75b8980a10b3dd44ba5083933e268c840c5bf129941fe4f48b5513cd41f655f87c2a0f7268c2b689a0a0f328c45aa8a2a9aff35fc50c422f845e41de040807f082940de32387b316cb40dc4f242f78f8610a43dd422f810208bc745839705ee195434d868320650bde117801708d20bdc351868b091a017c28c851d1db617643048b6520eb0704839cbd90c9641725b2c5d90c121a2c2a08edb0d4a1a8c74583930f862d94838cc1d20df417c836d06720b92d963458bd90d4a1a8c04082f10f161eac192905d20ce27744ff8a3116ca28aa833cbd91b81417650e89f51436274c821c49b15d137063258ccb132a07344bd42f79d160e4c3e1822f08d2370430485390c023b6c17b86a70d1e290480f42f785ee3a2c1c987c31b8214e476d822f0c121804299854120ce41a482181c120ba326c73f8cfaa0d728bc5108cc9146d410e821879ea0d310bc215878aa0cf1f0c04080172042017c246868d0f3d41961b58e7ea0bb28bc5108ef9146d370611782f71d160e5c00b85d909d214dc27b848d0d1a1a9c2348dc10f3d40f60678c9aa03f28bc5108ccb146d37065ec808100fe004c2d6859101e6084c06781bf038233ec3258a208cf7370451742f7845e005c17b86a30d2e123a17bd03b045e40f400b86990916146476d851d0d06195480f85dd0cf60e5c3938767037e18940fa905d05ed418e517905196aa28a2810c2f10fbe1e2a17bca11145217144f3422f810208bc74583970f320bdc32a86758d3e40ca17bc22f0cea1e6474583930f8604c41cb801308d2408430485390c023b6c79484cf0d52120c2c8806105ee) (ReplayFast.packedGroup 6 0xec41d58984a2cf02b403b4d338f4626c44bf8d3314513f761638fdca16f3eb41934f4d8faa3582207c5ad1e32178217bd0b7143508be4f789ff0b6628da07ac22f01ea45b417b86552182103c2408f59090e12247a6914500f621ec8b586970d0a15a43a886cd04ce01843d2900f0c1e42d65d585909e9b430453e8fab0bb601ec13383930d9a0a843b586730ea12e1628c86d0881f03d417b90c122da08bc207817d228a2e14242869d08f645cc2124b85881e05f48b680f505ee43048a2822f22821b2c2a0801110f62e148b5440f81ea0bdc860865522da08bc7808a7d0bb23d34469807b006e00ec2788e291b9a16b420744359dae0caa17bd16d05ee42d47ac916d086a459c8a280f5045e45bc267848308f221cc03d88c122e6235c30791750d461a4400c8af7125d45d601b807b1b9a1e8c2e0833f10ee2c6408d8dd903360d644935173a28a01ec209900f00c2099c1e48ecea2df38ac2ef83970da132864be89c51102265a21acf5922da03d41178f0114fa3eac2ed85d904ce0e4c71587c3099a1b3401d80370b5a01e403d91711b9a32843138625086a1d9c3ee50b5a2da03d411783eb216a3bcc2ec916f0d961504008848f11a601ec8b88dcd084a17fc2e28d9aa2e31a8c3488750a2df0b1c5238078a2db3d6407a90c1082945ae0069164970b1a5c5c24dc5a282371424551699fb6176a8b3d0c101e9109e3eb8426a2c326c44cc82fd062d43be5108a3721de28a289bc35312b5371602f8f6c85ef1f0c1c983d507ae371403040f5845e03d432a82f7226e41cc8b08481090e3fdc8ae813910f6459434b86850d3e458a8b2c07b118e16f42e78fcf0bfe366a8b0c22f01ea195417b913720e6458434b86850d3e1a7402391411de6104c60e9163002245742ef86010c1232bc5eb87a90232409a8b1c8c5003221ac8658874a2c308bc07a865505ee44dc839916122ba45148a18424a2c345742ff8609002200348afc895118d457653e911b0bb144de04082bf05722f2c77985df00f20e4c098847f226d451600685391de53f968a288d6884b231c469840f8b66235a012c02700490bde20782f720e644342124ee3936228bc51b8a331fca2662659cee3196533263008a40971b3eb45c64425881e41cc07a8655082a02045e58cc90d2e1a1434f879b0bbe42fc2129156a253422c2b69128a2b728c45158bbf130145663db85e513d2317c4f55157a2ae41a44c5515785f6006c8a9c9ad20f634744d55069930626544c4906913253326839841501022f2c20780f50caa17642ef90bf084a33248aa86890f3e17fc8a9515599f644fa8a9d0c50d42375c6189127945e449c51b4cc98d361a0c86285ff19f633228a8c9db13fa16fc4b1514f865a42fc2ef514d9466285c36c8d4aa29726ac76ecedd12d1452651c8601002200347e785b311a5451e46b88c7228b16f443d5143a0720042631d0ff18c5363e2178d8ea2831464231848aa27f26c400d89989ceb39d44b8513d942a284450990cb12e944ee7d6832aa27326c44cc82fd071944de1508060a26b43fc4db51339366006c4cd51319346006c4c5512f93de44b64ff85b113b944ae4eb85b113f144a636c89f8a24f276c50b8a2917ca28ca892d0ff136e448e6a7896ea24328bc4ed89fd208628a288fc9df139644762df8952a1b7234c46585af11ad41d64dc89b5138231f44e2507380fe2f2c85a507185fa0e941c64cc993da26c451789fd1452266417e842881eb08bc23480f51eb241c47fb8139072604c43e1911b0bb241cc2058cc920ea436c30080111d7a231443987991995436e234860f196e1504299847908fa01843cc87a51ac23ca283ac469223e4472664c609199141ce07a9071045e3fdc09c911b0bb20e4c3e18131072e3d642348413110a020415c807908f211f403082a1224241cc3cc9074a0e7070483990db0d6a078c81290bb21f5436e34781c103de2c6486890db146d44862ff879d21621e6c3ef878b0d55447e3008cc98022332288eccb708f2290288dcbcb08c601ea085c10b0b213c7678e8982a233191c82e5117935a26a459c89aea22b3f6c2ee4f539ea6264a889ca21145e276c4fe8f2b145144464cd89ff00e22592664cebd10e63324462510f8b9e283a886cfdb1fed442e5188735145544264e989f50b7e256a881c36f064d42c6266851d0acd41c607a8ff702ea3f6e85f859081eb03d41f58fdb21620fac85a822f08d2440c8388eff22120044300879921e5442623490b9091d441e0068018a20b170c4f95071845e03d4858910307d642d487284690d461a94345848f0926004402f85d90c1215040f687a50f1641c4178510387d642d4234910308d23bfc81d8011001a373424790fb0d4e0d446ea51038bb240ec008800d220323144398b390031437e46988c70b663f3a865c1ff14d142c607a83eb216a08bc163840b057e0ae42ef85d902720e4c09880790f8642c285dca3d0682271a858d0e508d2437c23b80610542070485d90b9205642c486550bb8d461a3435390baa1bf43f488090cb0f321abc86f9075209d432e865902aa20317fc3ce90f2a1fb1e2c3d287df0bfe188487d90fd0d1e407c87f834d136d43fe2d985c9139943f619f80471dde32b486889c6a1f71e8c83540f581ea0fac85a8414a1f317144d340f581ea0bdc2074427884e)) (q (ReplayFast.packedGroup 6 0x9d451c874d023e2f6430491d50f761f0c3f183a3087a0b240fa91c90cd62fcc4d55117a3a2322c3b58469091e1a543dd87c30fc60f7488b52058c064862835c5e514213bfe09d8f9d0a821772645cc8b1dfe180c8ec85db099a398a77fcc8b1dfe17fc835879ea3f7279490489eea3ef45d427892170d9a098490251758d960b04368506ba0d6322c77f85ff0c021dac9178f1d0d6a133c2418f1b001a003c8ba8fce9e371d2c90b86cd04c23c1690285909dff17648b483ea991741ac3b58f1b1e3a1aac77f91fb191601fc03e860b0ea23c1465b91f70b213c16241851500c248f42c84c8b8ed641ac78d8f1d1dfe3c1465e8c8b0c1d3c163b5906b1e363c743558eff21de1f6c78e91fb090603d42c88609055e489c78242af801a0aba913c05b04c21b34162923b00f2030c91387a2855f3af4497800f055d4916130924300f13c1603080cd02ba031c0ac9245001e3c12922c079242e0aec22590d0a3f712441f5805d00be47ea921c207037d49064cb923f868e0c5a5cfc00d173d48f60668c9a973f3af4497800f10e62e7c00c4eff8ed641ac78d8f1d0d563bfc24191f4a477075c0df5239822a04641ba81a0a46f01f43a8920ca3eb176427b859122d247d491ac07d0ea148ce09a8076a4631ba45b84f1d8d2a31ec715848d23b21b2c2ef805d0e9605dc8ea4f1ba0d61dac35a86ad245e1e74241846924623c6c2c880c901a219cc65b851500c13c6e89981d513523c7478d864ea46341ac3b586b50d5a48bc24185910ce647d2917cc7b09220fac02f86d11bee3e747b652198bba189c0b5813aa0d71dac83591d1243148b60f18324a4572bdc4e2522985c6111a812d0bb2049489e19f8ce31f4e0b8c226522596e2263a90cc469091e0fac34a85d923fe48462ff879ea41327ac57b89e6a3ff40ac816901f0b8a40fe507903f142941ae83591d1a3da4742835c46909220fac02e805f0bb2177c9008ccf002607b48358f8b21f5445e0ea9116920f180c300800e8ed7484448391ff0ed62ed459087c30ece4824241859107c605741f382910ec547de0618c9aa3430ffc4ce50d9880234ca3b5d1a1120e48646fb84f107d638ac8d891f70ed61b2491190c521b21642911c1931d7d436606880c91f5a018486c8076a3ef241c90c8df709e246c41f5920d0bb6164430190c501a203248fb522192d234544c15219a422486290fc3b1071d486648392190e863e243a0921d801e486e4358eb7118d486648391ff099a46849048483217b1b342c8920109ee485c9028261051a00347b490bd118e075458c91e6a42f3e74366521582f602b2909c2650da146868d09211a3621a9c28c848f241f48042c851f39bee13c403e920d0bb605ec30180ad23e64082906c12b026a47de8f98060a343241c8ff868d099247dc6fb83eb0b224684905c60b0f3d46862ed81551e324682904c3eb0d95481e0ea821b136147de48391ff23fa164490084f7090647dc901c7431f1237546e68d4f124d47de36692031f3a481413091f71d7948160308271018e01e2901c0d10192018428a88cf10d6353c46352018bb247ac2ef51ff9c561ac439f86caa3fb12441f5805d00be17648fdc5df199e47e60098f6ca3ef00346ea8f691b9a3764439916d1ad947d62ed91690e9e02a48f9c51500ed47c658c8c9aa3d342fc1954f1f85f63c7a8e7c36b0235241e48391d323d247b4248805f07d6177c02e8ccf002609d434686a701ea08443cf81770c1247543dd8767239d47b67fb859123d705dc85f51e9a3a638ac246848f0bbe017466780a90b21241e23489070d1a1a9c80f91ed21f647a467d908723d64372659d0fb067e0cb467e4907a3a6241c659848ea3df25542de8950a3db41ac87d91e399d22c6467c4cb38c022f2c3018fdb0bbd241e8e98469120e133c34686a723d232cc58c90c4996711a48f4849107d601742ef901f199e3c643d180a9067e0462483c4691c561234247805d0bbe333c05489070d1e32cc80f49078026017c0f68cb123c6241c195836b1ced47ae665835112f547a680f91e799d21e8a8f2ca1712c6171c4f651e383aa26c48f0c99f0b9e269a8efc401136522a608e8907115204628eec4cd0c49476e2ee862702d644528e5d1cb1351476671585d8a3af0b9c3c551d5801a04ea8e9ceff23a317648b4807f1795473e3bf82c8a39b27a42e28a12a3970fd44df51c9a3921cb43958a24a393289c39a8a2ca38f1e6c82d51c58c02150a8e1c6970d4612328e0c601002146fe15f82b9054146f62d889fca3771824520516f88c61b448608a47072e17840be916ea373192c8dbc7a3236b0d1c4c851b38b8a25d28d8c69b0d4e1232839d073082546be49985aca35b430413386cd0da246ae27b8750a34f469c51b4a85950a1b428d4ca2f12fe28a48658a32a34f28bc4bf8a29146642544e351a5933e468e2db89a2a34316b43cf519fa2ee44fc8cec5b32261466e4d88b9b133146660068eb30b6a234a8cbc7cb163d46564f6919393b646462e18a16a31f1e74520518d8b62261a8c5c9ed13fa16c44ed518986d60c928c3c9a1133e16c44d151858b6227fa8c1c9a301c225328c0d099132d45fe51889dd13fe28ac63e8a34a2fb3eb4192517b885a10bc3165179837e01e28bbc9a1003626228b9c5cd0b66255286ad0d513d945be2a08010a2db) (ReplayFast.packedGroup 6 0x19548a0848b2316453434491bd224e453c6188dd6a29f45041b4914f074643b4874915918be28528e7cb71132545368e791d5145e276c8a68a36a3ab1e8c672c35119c9473e8a091bd8bfe17628c5c51d2282195473b915522ca1a248c4d1271086408a8b2d141212e210c89981d51bae25a4440899c9087210c8a751558fba43e62ff86248a1b44342864ae79f5a2b9a286c25d23162904309825d21fe43a4490889b13de14344f550bda282176284bc9b112fe28dc5198b93138d290e8de89ec84bb195434386a123520974521909b21f242f484b9154a17b18243d18bcb067e453c67c509b899a13242ff86270b5a06646b6cf190bb5290e350915504ba1f7452186870d42121c32a90970c1242f45e5833f1ada453a84bc4c90caa176c84d91e8948717fc8ee425d8d0e1a8424391a9090a195412e91571f5a290c8c480f89487121c34386a11486455c2678c1120ff066c8e7425d8d0e121c3508485099a19543ee8a39227a477431790bd22ae0cfc674819700c20ca489e90bd19d2455c51c86010182491c8b1825d037e07d484b907e9ebb3d7431450bd8f46469a1acc7a306b2377e6ef89b8a02f26bc00d89968a1b1b6462f8ba30e561d643ab81510a1a405a7c4c9ad003626527adcf5b132d3c164d989a70bca2682138c9ab02770fe44e040ab805202aa09ac17b02e61772055c07f179637da014c76b0caa03d4014869b0156122453a813502763e24366921704e2176c78290b114ea3e2485e4f058fb23c127c4c7431f12487209dc1350ed602ac014869b0d3219548b241358ed602ac24480290d061a6c34c8655027604d490691d4826b04ec03e82131bee1b2409a91d58bb6182c5204135826a06fc03b4f059e0a358414882ed0c3e112a8b2ca7524061b3490b82710bb616448fb8fdb801a2e368b5887a84e347e4670826123a904ee30185db241a05ac3b387690c5502ae3b580290d3245046e286cb0da21d046fb8f9c80531dac32a827101561a1c3448c7b24ca12240148c7b1fb619cc90b9155171a44ec068813b00f221ec8b285da80531dac32a827101561a2463d80f50d0e49942448fdb00521f6c339807d241a481a014cc7b0ad200a27edcb8b22a9324e30185dd02d618aa055c2710ed6195407a80ab0d663bfc2448a75192647f491b87db24ae3f6c2ed859102b2018467182e906ea111a92bc1b1047e112a91bd1fd1fb648442ed51fda4ae1e7a649cc9323fa00342c89175018e47dc03086c905760a828fed25524b5478645280609927494492b8a40815702ac53ac4f714e902ae07a876b0caa09c43508c9323c21f6c24292370156183c2d49267001a45d42eb80ad24d601848fe80bf02b20e0c0d8526b84c249a616f82a0a4cf495490d523780fe01f491b8751240f329c22581710bb54786908924d01571dac055879e99271dac24391e11472324c3b58485090e1a848f08a3924ae09c432a9207064a0cac1c280cb01820184923826122f102ae2429257099219542ed85ad015600dc92acf9d22f147863ee9254a33b3e740df402b89ee00aa6becd7d13892a9e91b90be84e31dac55382710d0e1a2463d919d24ca12247d681d523c244fa932d1411bee3c728cecc7b233a12247d69154a4c70a5c1f7519d89163c7428e802884e31dac32a919d1dfe122493191f5148232c42c892570c12030c1385263a49a498625a925f0f3d3bfe8a0848b1b8a1b2c368917500ba004c77f807f0ea14676553876b0992121c350848521f23eb489f9177233a497e2ff909a954f1dac73b83e9154e1a1c24586730d9a0a4492ec06124b303442c84aa79cee1dac32a925909160fa473b879f24ae2a9c2618e8b04e1496e03c9246a4b339dc3ee876b0caa132424386a124aa28e492b909b227a18241f482710b5200348ba85d7015a03048f3509b8bb6426c2d6525780fe48dc30585daa4ab48448ee5253997a176287cc4870d4212147d6917703aa43e489f5251a49a180c91b85daa49f219400d8878a49b13dc30085d884e345e47ce829104e145e63668dbd22f21d42014c603005143561c5816902490a163ae82850ead304686a91731821492e1c7838d055a0962924c3bb1339491e6e688ad124d48f655d888a98df055c637522f89362d0a913c9a313720fd473a4c9193be32444f148bd82ba22f28fec0c5227547e602d812f04e301e41385161832a045289ec9b112fe28a447189c6a22f27cc2f289de9e3b45046e29175001d398e223844b06ea306a6b6c3a31cee122c350908722b244f2645cfd703a11dae645876b1ada01fc6fb8bcb09e238ac3e18abf099a1eec3f186031cc6176a78dc0e519b135b6645876b222e47f48fc87c322d20e8c3008591015e48040ae84f11c5601841f184cf052e0a6c1488d6d0d5a1d8c6de8243067e1e8c8b04d6d991647e43e1911723fa45a42c8920109e20f8c30083a31e3a3c6c006800f1ed237646e68dd51ada21ca8fcd11709220fac02e805f0bbe47e409d5209a1a243528fed11719161dac90486ab23fa120c3dd907d0fc5029e0538036a4330fd44db5209a22e31ec91791690f3a183a88bcc8b23a6445c30085ff1796177c90091ed0f3e1244247805d00be133c34a813b1e32004c3dd87c30fa218841f3811512070e1448151179916474c3b580f5222e47b424883eb00ba017c2ef813b0026))))) (q (q (q (ReplayFast.packedGroup 6 0x19546b887dd0d0e00a477986251926180433c861910f601e48b546198c32003a73bc655005203d40698ef3160239dc34c869b0916017402f851d1e1249ac9368a390bb218247f9875319be01e27f9c7df1fe640843c5911b00f149b67798edb11a621ec2e188caa4d700a407a80d3237a1e7a902c9d50b7a27da784c3c71c9e3c2288dc2b7037d39de0148b010caa03d40698ef31cee1acc2458bfd00ba147481a83a3223645548938a390bb2177c2d48e89072a1e8c19f8fa7023608cc0df8034a2ab3b6c03d9266a2371f748aa86250c02499c8bf920518be446a933c6cb22ea1d42932c9ef243717244ee520593b228cc2de89faa23743a45174e778caa1a842428ed7086a0e641cd874f04c6486a069c51907d63b5c32a8399073610d409c874f04ce098c88d40298052491c069490f8b5e27da069c0d3005239dc902890ea4c307547c49017135225a46b78982a40b1a44902525b980e0c92487c0291cee034c48786a3240932ee0408cba921f39dc069890f240947d603c807b00ee0aba487c0290d52243c06991f521412a9e3d48aa705360c9a927caf7135147d673b859122ae39dc24180290b22034403080c9121e47d43cd8cb7197a1452487c0291cee034c2c8890f0d22487291bc01b1321243e0148e770b22034c48786a32439243e73b859101a6243c90ece2b2401243e01480d3099a1aa4927921d01a600a4354924f246e3c74487524f9cee120c014859101ea0344030924f06da3eb43eb8447052a0c92927c0291cee16440688b19099a42563d28e549cef034c014848f0d461aa43488e77214239dc01480d3091e1a4435486a321ca425490ec7d70c5e066c863cf1f246e42ac48750959cee00a4069848f0d221aa435183eb172a425273bc02901a6123c34886a90d46124423483eb1cee0db48639201064d431e1d18b9514d61ed48ad4e7780be39dc90e81c103da06ec36890c681a7034c01492478f4a1eea91bcf1f145626044cd91df222f07fc1a18334a157006c4c9896712963bfe0ff834f08020cd2752c72d0cdd2a9e3d4832881a73bfc24480290d3a1a7c34286970caa2a9c75291d10b221e6c8558a75015e15a43eb92510c5e06640cd806101a6003493583a31e3e44c488b801b062e0d0c4b45117a22e261a752caa71dfe1224014869d0d3e1a1434b86551d4a42568ad8f1d2129455e9008ff71796445603f90bea12b25a44d589af133a42544d64ea58f363a9278ec01b1326259c47189849d4b29d42c885690f4a3c74752801b21513c7653a92510c5e05640ce80c324aa493a553ceff091200a432a8aa706da45f2553ceff00521a1434b8aa7172a3c72886c56900fe14cc88a4f1d9bee44325cad17514ea2e52553c0290caa1a5c342869d1dfe12245538f1d17952a9e27b85690f361e943d4859116320c940688aa707da39542ed8291197a1b3277fc0290d3a1a1434b86551c523bfc34e91410d3e1a1434b8655246e455c34e91410caa0db49008328a46f1a7c34286971cee48748abc79b22ad4876900832aa40f28644ff85bb12c9243e4878982a40b38ac9075203943625e44e08cf7132547f647189bea3f327444f985bf12b147de50a85b713f547a62db89f6a26b17444aa5125930e262c88bc5bf129544164da89b90b7e253a862c9a7134241ae2d789a29a5734ac4e6910513bd37166e289e69f7b445c4ff4dc5a0d628aa676c32b064a0dcc06a4c3391c625ba5f8c32d06d63042055c0ab13410d8e3d1836302691dae3db916d13062cbc4ce425da2da49244c1413599da25c2014c76b00521eec3e18c330d061a2409a87e307ba431209ac76b18661a2409a80290f761f0c12e83a30fa237142448ff707c6047c78f821b17e226c26e2c6890d060e8c8a08fbd136228cc6e2897e9f7b46f48924c33826a1dac01487c304ba0e8c61989b1226a285c8f484891fee0f8c55f811f1332271c17e8fbca3d3276c2e189eca26b44848de8bcb22823c7603f910c986704d43b580290f761f0c78e8c3309120f8c55f87e321871a6c67d4fbd87f20e32619c25d2282122c02e8fbd0d3630ca7dec7e3087210fc2ef92011e32045c6584f1d826a1dac01487bb0f8609743e891d1228246f4748c8ad226904d63b580290f8647a43418689026a26c44bf8a331d221d941ee81d49d2326c43e183a31b8b3a444e34135a3d231ec3b586890d0600a43dd87c304ba37143f1907d07ba0f7c1f084390a3212247b68f1d03aa004c09a80d91f7a430a6e2c7c30f761f446e2848907c6086a6e2cc7b2282122c6e28f1d00ba14740099204a3d31dac01487c304ba47a434d8eff09121eec3e18abf0fc629d493051e98f761f0c12e86550d661d9c65a86cd22820a445e88ce084bb1a84242869907c62afc10d913e815716cc4d14029805202ac886825c9d3b038468f425d8ed6097434d86830d3200a474e8fe5228246f4619cc33135625e420083511a6530ce8ea8b55210a171461951d59d6e25ea74ec76b04ba1a6452080290ed60974341869b1fca3a748c5ccfb1fcb28bc4bf8bbf14513a763b5825d0d321a6c245851d015603d48c587d90c4a18047f282e70f460cfc74e8ce8a317122c8a086551cee210a8acc7810899453e8f78e210b8227328a6c9e70b8a28427f2c00f1baf00347f2450da24a448212ec0ab00521dac886850d04ba) (q (ReplayFast.packedGroup 6 0x3e2e83180d3005249d46ae85df026237dc63d910101ea1ac47c58399188e239c1318619234e01827c5c46921ce35742ef83950262004c1e481f300c2120c06c81bf03ea3e2c828915ea4eb42c463d80292202418c06980f508d2476493986a704c60e641ea904d20be332c8af50b181ea00a40698c7b20c6440435590b11aba37dc2ef813124ea4844820527588d240b487883a30732098c1348061001e469e241903aa16349cc131839907aa0f2487790250f45418e63d802901a6195488091a70d361a6485887c307aa0f5c67091410bbe0e540df81f519f6418a858cc7b0caa44048d3869b0d3200a406980f524ea35742ef8df724ee098c1cc83c90f3e46f430490b10fbe45aa93bc13119c2332430c81f520c62f5c7c5cf8b0f4549d62ec92731796098c936c0812065469e014910118f6034c07a91a720821f0c1ea921124e5469e32a91a70d4249b49398d5d1bee49d46648618a4eb081c3cf860900e549ce2ec85db0a3204c4030526d84c60e641d183c922cf408c8b3526b87fe270a8d3c6550d6612149358d5d0bbe04c4030826307320f2410d91a6a4d717642ed8bcb026202040308213228d459e5178a3318be28da880c02901a645746ae90f39de640e64638f6f986221e2747d1cd00c131ee01480f51ede31ec1db8e8f04de003c09b83a09d1f3dbc74790390d2a38ac33986caa0733dbc747802901a603d4879867320721b3428c83eb0bae099c030859102ba0e6a879ca7d21e5406668a886a9d1f3dbc01480f51d1e19cc6774e8f9ede00a41db86870d12011c3418c7b01a6406463c87bb20820f341ea83d706fe3eac03086210bfe180c24491451f9e3bbc74788d2a0333dbc01483b70d1231ec06980f5203240e428c85d707360e84148806107960574880817b22cd44068a28dd91d7a37544408926a0733bcc879501980521a1c53e90189edf40e401491010d1a47647158df701a61a3c7798f6f091a017c0f9911b19931824664515f945e30c44ca4b3786862cda7b7c46910f221cc462886b0c663dba880d039005203d49358ff7026e04e4880926d0d2a47648af918ea4e31cac3ac515f84121804007911b04d208dc8af526d9fee04c435a848300c2098c1cc829b0cf2451a880c469220149ae81c802901a611a4248848f07d6017c34a8ef31bee17640f991012076446e30c820d001d40e601480d30caa1a2481c8ff7091204dc09c813100c219e48a3911aa39b0f543e1514784c606fa88dc07b223540e634386890052195406991411de637dc2ec879d2072446e33c861921e733ec46350df8f9234aa84ec1cd1c6e3962116c22d059142563ec862499c70ffc4e04c2d9382289c605c3bb18bd2f4e13783a08d233b5c605843481a71a443cc80d30b22032484a80290d22437c58080f517a647643cd8cb70d2211a401480d31602437c84a8b1901ea16445e991d91c563b6c87980d119c6123402f8df70c1e02042a086a50f4a1ea484e8c2d05e143ce5ec8a6b0f36191c8844bd38192034486f8bd2a12b1a443cc80d30d22164406480d101ea2c6401490df16022f4c715848d23b237dc02f851d0c0242548fa86a50fa607b460e8e54a12b003c1348399078e42525e9c4830d462f4a86fc65509121ea476c4ebb878e41925f1c9bf0dbe270a348c02901a603d458c859101a203243488be3090632c25f1ced700c20e6413188c71d76232a348c0d30b2203240688b1900522c0407a869117c6437c3468e2b091a47646fb91bd0a3a43cc8a788c6a1e718048e6800f0efe0b9c72a50df81ea00a40698b0117c6164434880c921be38ac35a91d91bee18048799019a03221ea879c1d90412186286fcbe30b2203240688b1909063b5c030839904c61e7446388770b82235a5f1c5910d22032458c8be321be38ac358804523b237dc8de8601228e07640078269040e0b941cc831f0485437e2c88be30192034458c84830d4e3b5c030839904c6231c43b886b06ce1e8a5f1c69101920344355848317a73b5c030839904c647d2348c0c901a219542448ed91dae018419f839904c62f4a069c02901ea034c7798b0108d22f8c248848f21ca08e402f90df0d461aa4348911b23ea3b6c87951dd8bca27a288dcef316023a248fa8edb17b21d348e282af04d20e641e382f923920bdc16481f50cd5437e88d8c9717c6123c88d849100be01740148b0101ea034c7798e8921be47741e3839924d601e4139526b878e0e6477981bb1e11477634a868d08d20be43ee91dd0c0244048e6c00f041a09a48afc6730591437e01480f501a63a248de8ef318f63b6c1db90dea2372f8c0148b01091e03d40698ef308d249ac88d86a722be3b6c51c85d91bee1824007826907320f1c93691cd199649be51b89811a9e27228e6d1cd145d49b651089771a9e26fa8b5c00f0c32337c15b878aa23749ac5f18029160203d40698ef30d5a47d40ec8a390bb237dc3048c92a04327dc4b88f2113f13fce4f3896f1e4227a2744c1370c061772649c619040e0aba5f1c02901ea034c779865519261a5c342869f0d3a38a460e804700ba33b47f985d91bee1e6c3d48e891dde2f8a7f9c3a31de62c048de91550bbe0e5473b81f5037e458a73bd1c91cee45fc5aa8c5f144d39de4eb8a2513f2126c3374c938caa00a407a80d31de62c0473b86870916017428e8f09192e) (ReplayFast.packedGroup 6 0x3b5c1e3847708fa1f7c66485ff002243a4164910103ea332c83c4faf88d240bc7cc847708fa3ebc3584f8b8efe1d9c00b847b0d3633240088f2b84220b22364c0f51f161b24234901f07321b24858847708fa1ac487387df0bfe43a488090ff13be272c79589e6a203274c879c5bd13e9439e3ec845321c717142e489d0a163005c030825f051e004430486010fbe42c423c9148a1632b9c3584f8b8d921dfc3b380f508d23e2c3538cc9002208b4030847d1f5f42c43ef85ff22260d647d750b18fb2114c8c987a3236a0d1c4ca898f1ee2266a7d7c9911336332c4ca422d84be08b41504f8b8d92005c35881ef08ee11e40308faf16cb097c81d80108d93195423d847f19920184008825f1f5d19d6014846301a6177c0988df701ea11a433a8b650d1e3e2c36483c7216225fc4e3834921f542c687d8e63869a0d444b546c98732398c15a86c89cc7005c73182729f172d94347868d0052118c2ef8df701a619d409880f51f16332400887472162017c28e91d707e142c65b2802908c637dc2ef813101a619d4346868f01ea3e2c66480110e8e0e5403082971f8f19e41644f8b802e07bc7c580610a3a3f1c3a3878b056a0e627e3c01704e60e627c5ce6305c21b241504e63998e00425b2c02908c6177c6fb80d30cea04c407a8b651cc611dc0308ed70732097c1468f8d0021398e07a84690d62332400882e50d920e641d18ed7203e11f47e390e90b92279466589ee96cb00a423185df1bee034c33a813101ea11a45b284770d4e01847c5801703de331c008825f05c20a82663cf8d051a0e625b2ccc70052118c2ef8df701a619d42348e630746407c858847d21da43a43db8ccb16c942c62348f99205d398e23486750d6203d4664801105ca398c817509d8022414612f83989f1b14cc2a0878a998f00a423185df1bee034c33a8131002e11a430085ff0022331c23b86a700c207bc12f82e105423e2e7cc90e6998f00a423180d301ea11a435882e5203e414481746c984be0b0487180608ceb04c432a847b0d3611fc0308cc90022097c17082a11dae0f24085c21b24de26644bf8881138d034e6fb8a7522ea0042014c10b00521b2466380d30bb2176c8ae927317960e543cc829b010219d48ec86a92065034e085924701a539de50889f70b6e275263dc9f90b6e284a069c0290216331c3648d5d0bbe0e8c63d8799072a11a40698e7710632f6487888309cef0e8c32a86850d3a06fc3cd81f51ced3e1e4fc85b512bd034e364802901a6042c6638c7b1aba177c1ca81311bee1a5c352868b2386017c28e83f103e649b43ea916a98f735747c38c7a998f1b24085802901a603d43e18cc722ba3e349394dc189361c9c5774cc79aba177c0988df708d23e2c63d839904c609a4030800f0c1218043cc8cc714d63ca45ec86a9090620c43d98dc116c9331e030869d091234aa63dcd5d1de611a446288c100321b646638ef30d0a1a7c63d4f8b9aba37dc23486970d461a943458f87073209a4007860920dd3e1e34586a51de6231463dc875177e21aa364c10b00521b247c38a7d0bb2176c7d58137072a0a6c28c91c309ee00a463d911b24a931ee28c91c309ee01e463d86cc9f0f042c92386c9005244047c580f50052034c28c85d71f0e0faa7c5c0f50052042c069869d2202450428c85d71f0f3e645e88e668d9300a407a87c30d922bf47d54c7b8ea245c43428e2a8d931b2407a8029184a042c63d915f1de61e648fa4c7b8d9203d4014810b0d0a457c5ca46c981ea00a4612810b0d2e00a43518e2b1de621cc352886b0d1621d423480d316ea21e2085c10b0052034c07a909d234e31ec364810b14ea499c07a802922be4272364c0f50052042c84e8f8b01a643cc7c380f50052042c84e8f8b216231ec06986b1099a1b227c5cedb0bae2f4a364d1010a323e5488085d70742099c13686c900c20f2c0ae8f8b23e645127c3c10b0052034c07a8c251f0e43ce8d8851921e53e1e84e810b0052034c07a8f86a373066475f50b1a13a042c63d80d3005203d453a90b10d3645e48d3d1010a3240e688085d717a60e84133826d00c2057481c9215228942c632a909d021600a406980f52162469c7c3826f188e06fa7c3d15f1de637dc7c388c71a2a21e28d3c10b216229d484e8c7b005203d48bcd26722bf175c1cd50b1a13a042c01480f521621a648808519228244042eb83a104ce2f4403051018bbe0e5436850b1a13a042c63d802901ea1acc26684851f2a29d493385d717a629d41d0826704da01841e5900f02b605743ee862f196e4854307509d821631ec01480f50bb2176c7d5851909ee099c84e91b10732099c09b8a7d053645e284ec0d3021600a47d582670bb604dc2ec84f701ea0e6453e83c905363e2c6778cdf001d3e2e10d88c6821742c4880802901ea49d46ae85df1bee042c7c586a70f8639cc1ca8efd0ece1dfc83191bb001d418e10382c89f17042c014906301a61f0c23483a3079a086c4cc897f213a2882247c9790e6a25ea085c02924ea35746fb90b1220203d47c586a702160e641348cc9001d042e8588f8b2362017c83186a7091e034c01492751aba177c0988df718f644045ec80f508d20e541f882ef203e457c8de8609001e081c16487670f460cfc226819f237207040858242a2bf2904828c7d90f460cfc226819b229d))) (q (ReplayFast.packedGroup 6 0x3ce0798699005217fc2c7822ca19307a421a40f381e642e6014858e81e703cc34c919501e61a6411850b189e600421b1c39b073e0afc13940f38f3e0d8c34c909d0bb604dc8de894314fa03cc2d6509d833607ba1b1c6990d3600a484e8a7d0cc217642ed8131216207a40f0806109da233c1b188c6a163086c890509d94fa00a48de85db0262427433081e903c201842768b64a13b1a6c085509785360fc283cca2915d228ba83ac011026e1782837ca2912fe28845ba8998a0b3078c81a503b938e0eec4cc503792e227dc4fc902b83fe423a814c9b1159e271a80fc42914253f1e76b8cec9f5f07fc4b74f2b8b66279a747c55d2389333e4bc8ce31d5d332636f89be96cb00ec01b85ac8d0b25f451381ff20b10e767cc839c84eb1a74695423f933e25b44ea88e3136908b61189194836327642e489ea81eb27542e489e6805300a423181b1248e1764116823f0052118c06981b101ea3324040807d1d1e4744664846308d209d485c807d16c909d66648463002e005423d847f010215a434f86851f5e1d342ef8ccf00b609d417c8f2a9f5f177c3eb8ccf02a618ba664cf2923a23e6c3498cc89f37182430580109e5318043018010906341d44e146938d5234aa116c8310052118c6fb823f01a606c4116869301023a3e3cd860e9c2b4774509469388d200443048cc90d521a7c3498f2899931e64234915b199229ac5ec9036999311ec695422d906200a423185df026237dc11f80d3036203d4234848108f208b400886090f323ca2663c9eb13f616d44b04cb3878e0db463648318052118c06980f5036217fc11f846910621aa434f869314d632365ec91189063118c6fb86010022177c098846910621e648144831802e1a1423f874d0422018412f82c905bb0a5c1cc422d88d2120423c847d00c2323434982dd0e9a08b41d18830991b1e643574c6d87320ad42234c5d85ce112a11fc02908c608fc0d880150d461a5c907849300ba3852345cc6f199d08fe0d88b3d047e06c4351868b17e31e6c695468b8052118c2ef813108fa01840d88df701a608fc07a84690f361a2c35286a30d2e183c8378ed70f4a331a11fc1b10fa61eec01481b1047e118c30186a30d2e483c5b2cc8d0bbd210e33989cd0d6b172c4aa46738b6214362da8950847f00a43018601002206c423185df026203d48ba868b0d2e17fc35286a308d208fc286904d1fe640842d889d719962772286c46908fa018412f84c3033a2c6483744c39f320e6211fc4630bbe04c4301860100221f4c34b823f21ca18ba11fc7d30d161a9400b847d0c5e018410887810ed231b20d8c02908c606c42ec41ef9f36189a0d8c02908c600540f781b10bbe37dc87a4231a1c631720d8c02908c6177c0f78015199e054c02e80d3240237dc07a8469046206c411f87dd0986133423c862f2056143434a91fe8a1b43242e289751a9e26f2261c7dd0d56463c3008fde847f00546678153098611a411f86ad0d6a133c3ce850d219108fe11f87db24ad08fe300801105c608fc22241b181ea00a40f7846301a608c42ef8015199e054c02d8df70986480400b8469036219cc34686a703da32cc80f467381ea00a40f7846301a6177c00a8ccf046201748e88492836319cc11f81b08ce71f64300844b05ce004211fc33f21f508c600b801508c6177c667805b04ea054c02e8df70986195423d8481047e08c43448673108646f48b248439bee467c42190968ce748043ce8bf1233d1436800916123cd08c63a686b3199200442b4823123121f74317423185c6111411882c8847f120423d8655002e005423185df199e016c13a81531bee130c90086830d363324008823f0a1a46f433989b1146e27b44e38a170d93179456746738656086a11fc69b0d060b9c22587671e5507be0f78e8f208207bc07a802908c6034c5b285df02621b2423b8e8f0f860e542348f9320562c0400a80d91bee18042ff801121921aac35a820b0f76188433982c9047e09042e6811d23dd3e4e3e1847d1f253a3e01481ef16022d9423b847d1d1e0f3477e902323293a3e3e181ee96cb00a423185df02623a3c0f746c988fe3a3a33ac3bb16f107be014846301a6177c0988df708d219d43648faf14d63f1c81581ef08ee41e487f91bd21c507be7d7903b002203d4030849304be1a540f78ed7073107be00b81ef16c93f1e0988faf08d240b45358c07026211f4030847901ea3f1a83cca2f198a28827e3ccc921393ebe07a865509021a2423f806116ca3b5c1cc825f0f3a450a5b2ccfb133228dc51789ed12fe28cc36c88810f66271c2f283c916ca470450b4f8b87922d9612f92688d9319d4014846301a6177c0988df701ea11a436486ab08ee11e4418806107462d941cc46c98052118c06986750e9a177c0988df701ea11ec23f86b31992018400882dd045a0e8c76b8f9922cd19d6014846301a637dc2ef80f508d219d43be87670efe1b24341868d1f163ebc76b83c708fa43f27d7c4630bbe1a343bf876702623ebc02f83f10fb2463a7d7c4630bbe0e546fb8f990fbe18047e380109f171b24347868d0d061dfc3b3877d0262005c00a80f508d23e2c1cc8faf00be11f40f68f0921f940be1ff89c69f5f018412f8cc900213e2e67d8999146e28bc510897f039a3be2364c77f0ece04c407a84690d920e547c5901f1f5e) (q (ReplayFast.packedGroup 6 0x1d4415182589fdb31845148d33021626c420091a912fe006c89e81ff133233cc19f834f12c619447f64e5183ce39443304e3d9c7a27ea1acc35914713a6e80e89f898c343fc0858d330ca231843508e9b0f4633a432887a3067e398c7f6cfed0ca61c147694fed8cc23fb40f481e109ee3db2889c0cb06593fb6330926703d213c47f651018c7619a274dd15b1d361e8c6748a4522021ecc181835112f225ec4b7857b1a3944061a8897d0db225ea630d0ff1a66194435981e718c2079c33087a3067e3942630cc61239244045158a3113ba28d43ab84c115d144063d1833f24b543fe67d86510d4243f63d190f50b92163c84c50f5868e261a84cc34713113a462e6894a9a673a4437d869b02161944699866103d207847b684f109f2018484c897f1362231c09780c5015a0374514879f060607fc076896321870d3c19c50998ca234cc74886fb0cc207a408581e10d321a6c84c4877919e3fb443b50999eda13c40309087213225bc2e4896ca1330d4486c8e9aa10f03442ca4e9b9d361e8a699c10b0d36430c4cc89b1080225fc1a18d32a07b0ec417e838a9e1316f44c54e919d221a6434d8f08a07314040304f099fca1e8c674835112da172458c896e9d370d444b446518ca200a2748c10b0d361a648ad8cfb133226c420081d5076244842ff85db023e44e2085c0f302161c147428e91026228fe76b8a3e9d2303cc0858e850e0e1c1409886d51d2228dc4cc8f091f323eac2ef86c709ee0e7474d840b09693c2652889c69d2304c48118c359f3228fe2ef86c7073d0d6681e859482170d6408580f30ca6194461a86a11d2228fc8d44e919d221c8402e851b1de6163c7844e91878e0a4c3ba8efb081a102c109914722c6293c0084a3f8daa421c3d18c07147d30d61ac810b01e6194c32886b317fa30d4390851b0b1e3a4489091bd224d3a462ec82310bfe3a4261ac05f00b63f041e78293086a0dbc77d858f01a90d6608583590d4230d23bac3c914b50d660858775213203cc32883590d653dbe28d85d88eeb042c07986d50eea28a4517863914661ca489391211d1746f426e86bc8eeb03cc328858f01e61dd408586d50d66472422985d909ba43a42e486bd0c722752722d17f1baf20c452891808eeb042c8118a33146e28bc81d8c5e821703cc32986fb0d361a64388870f0e3a1dc43ba813102163e646eb8e45086a29541b18c4501a2102c007860918c64482722cf99026239140be840b0bbe3a2c00884fc9c8b111c22581950705042e08584351db2032c1c24dd78262176a44ac1ff06751dfe8a28a7c8b53003c139437f8b7e3aca079c02901e60dfc3308b010f76140c44a85a918f20f5c03084f11de645522d4c29b18f1140e34d876711ce1b321bfc37f01e600a433085030efe1a840ed81e513b61eec82087c307ae01842d488c714fa290e2c785ff14851dfe7f2850381e600a43308b0106fe140c0ed81e50f7641043e183d700c216a47b7921114f916a687d84ed0c3a3912281c0f316020dfc3dd90410fa2086a1bfc69b1fca1a6c01480f30cc22c044738efd16421a6402385030026077c0dc87bb0f861df43b3877f07ae018429184e9171a0e4c2ed817d0c1e16a41bf858f212243425c6c3a1059204dc00745038d3603cc0148661160207ac14d87c2884b07ac14d8bb881e700a407985031bae10945c6802b24ce13c42eb8ff52072403e76b839a9feb43040be84b49baf3b6c13787f309e213dc36681df00c21d4409890c117a52e3644a8a7d118d109628180f300522e3433081e703d2078435988951f5600ac93384f11dae01847688c45201e45146948424971b140c0798dd70056499c27c9039218205f48a2800f1fea1a845c650398056499c27c84f1207245e26ebc02901e6140c3308a7d1bae077c7d54dd78052225403d80790ea21b341338faa912b13e423386cb0a7e499a3f9cedb04de06fc27b86cd058a1d42281cdd701e647241c380290cc2079c87e8895145225fc5198a37145e41e471786d90c7249c435e86bf0eae2a94293850308ae1fca44ac0f3005219840f386b303c207a4014858f112a04e41b18323015a16a43cf4895805222541b185df21ea3b5a44ac0290262175c03085230996157c2338894a1fb375c014866101e6079c35981e103d229f42ed85d90262018487ac4ed0a2e00ec01a84d29fb712942334dd79fb61a8407991c9005243f46eb8a29146628dc51786390db2406435e4dd7a1ea19840ed8a7d0bb61764098813700c213b42748b6500f2375a87ed09906b3163c1ac50999452276c5198a37145e31f45f289fd0bfe285a1acc231036217fc84c835921fe114a87dc5db0bb204c42768060a1eb0794330501989ba17627edc0f3186b33ec8d44a4f949e01ea116c3c9188e451a079c0f31d46439c1168c35241612d261ac22d01e61a6434d8029186a19840f0920b1d46439c0088fdaa00b0dac7f64c359d46439c61a8a630da2175c7fa817d07413fd6007800d20323762116c0f31d46439c1168e9f096b00346e6422d81e600a4116866103d23eaa116c0f30d321a6c01484b50459375e00780111bad08b62c7822c896b1a6434d8029186a439c53186cd096a16b48028ff49d471d0c75150e789ee1d0436540f38d3200a407990e7224131762058c5ca1cf163c631422d826a1e8c87f835d1311) (ReplayFast.packedGroup 6 0x18aa61ac6a71bfd29862788eda947f1ac427886d08d63401c0304553879e0bac13381e3054107e61f187be826b1ac40fc86fd026a03cc2a946b1826a3f9409a8a3f136228dc07981f90daa1ac44018a61142e075448b925913d929864d88f0b2372271a51fc135146e03cc5108771026a07e436a897f01e62884514870110061bfc51f92591712266251fca370daa27b451f8917142d28fe0798a29144225fc0988fab0bfe28fc61a8999039a28dc46f903b1c6e29822a9c97f1442154c51441f981e604d451481f9145e1cd45108b7d12fd07e60fc8b21026a07e407986b10052462c8b3899912fe271c514902f03fe3ac20fcc13503f23f9267dc7351fc11dc65148a2f0e6a250445d8d1720f1154e7908a2e83f342e409a81f901e600a4358855319f607544d88771109e28e410d88c7027229f456683a10c1609b40064cfb83f203cc35881351452154c4f68a37144218c44bf90d913fa15b446f84711332288451486311282240445d82ff0f2e41bc1808b731d19154e079813512fe154c5104a6193da28dc3188941120222ec4fe856d08e218c472c82ff0f2e0c74235830114c1213e76d8c2509e23e622a9c999039a28dc81d8b8f138d07e6014858f03f107f639d849f0cd107e609a8a3701e62884514863112fe1ac44f681fd0aa633ec4d88a1703f216bc4fe41f98c6212f42cc81f90e762dea0fcca1711be18c423889411176388c02887f7109e240445d81f91aa6344a67dc3c70ee245c452a839909e242d409b826d21ce00423b8d0e70816103425a45538aca1f642a986030c0212d43a191d68aa715948b08d610e4e2dea0fec9ed12fe271c6e68cfb12fe28dc4e388df0c6212f43aa8771142e11c42f28941120222ec0fe8ef700a21fe442f85530e762df22a9ca490aa6060c30d47718aca45848b887710c023fd26e6c0292312373285acedb0272231a6e6c5f30ee233ee47189b08ee33b5c53e8f010bb2231c27b826f1d460e7c09b8dcc843713e47ed413581e61ac467d8135236246543b88773100642d492c81d52442086c61ac131186947060ac8590a377174c4ae51b39f32458a8d8c6ff09e215842418522a3531d3c2c851a7810e022421051958052163c09a40579f2a015a6eac00d1ba9464e37e9166a31f14a4334518b8dfa462627885610a45459e1f187c2826b03cc67d86b11d6e25bc8d9896f0aca45848c4896b026a17342ff9166a313105c80e4de98bde37a28bcc5c5137945c676b916387360e640989162a2c31bfc0149160a2d71bd41de87b4a2cf15943ec8d611e9218b43a0874303263aca0fec1fd0e7a23ea8b2c5130c8d35862b287d916461c046b04b23964601828b1c26700c1458637f9148a2bf1f345da514989e2148a8a2c5cd12b52dce1e18b72a287163c893c469170600a24a3c28f128d412e0cd8ebe99f733ec8ea4d4f892a03742d641f9800607e4250866c88e311c4379864699f733ec079904b12f2286c8938a2b1642353c4e0512799962f1423487a30b0e0d9c4f38a4512b93e863e68fa0a0971cd48258f21110e24343d18ae91a2e26045908e629a2f2f1477c8ccb167e2a6c288828702a214ac68b8eb8a09703cc82551218a4200a27f4c19b1fd1446605c83b90639444e0b5819d82a6067287fc771217143f673086c2a1f328ac511898122162df286cc7d90aca43e280cc5651e913f8680c8a9a87130e2462f4fc1894a00ea6e8cfe11ba2254a693c05f1f81290e3ec86290c4a0664329c56300c1140e39a89c282cf26ac39a89ac8217436463c40f38216194428180f302ce1c0c33086531a4e1a840ed81e513b63db42788c790f7641f403087e302ae290c2ed4d27936225fc693876521fa0752693c9b114661c0c4e387c307f243646938998a1fb0f7463c50d985361c0c0f083e309e23db269cc58f04612a1e5168a131a721d5a0b3c503239203cc08586510ca628a451989b1235228bc20082170d4218e44ed912120f219ac6218dfd092e12640b390d90daa1d5c35e854f09ba0a168de8a1682cf080c4d88941120222ec4cc8167138e2c7c3e88a170a9e1d7414282d9106620d403787e70ff2048c1d7913882cf0c0c8388b4f02ce027c54346538216194487f86530d42079c86c8ac907ca421c3df90fd0fa208c286cc1e70cc1194e87f810b21b22b2432983e50f460cfc8898ce8a1fb1e8c868833f222543663e183dd203b398c3d14acb83d21982079c503021603cc3818ac90e2e194c09883d70f7e2b2c76c8ad51cbe10bc86687e31d16104a7f6c97b16de270a745c6030bb52b2e08580f315920f5c09885030e061b543288e8b0d421efc8e490fd1466276c5658ea716b6285a565c7e315964482745c10b01e62b241eb81310a061c0c8e486d519f628a45178639073e093c35f45038216194438680f30a063a2c33081e903c23db463c84f107c53a2e745810b0e1a03cc590869b22793a2e085870d01e62c8434d914b1cc64362281c10b0d3619448c5870d0cc2140c3dd4d338bde17b43fb4c618bfe16b2085cc61145234cc519872d021626c451b86510802310c7f686a1203a079c74586610daa3c2c4e38e5186d23942745c9db14521cb451b8a2f22422f9431c86d91d16285a80ec9b1146e28cc4a088bb1dc626648cd845b0d6e2dc4583903d0a261b540a3824f0d9a1b443ff84f7105e)))) (q (q (ReplayFast.packedGroup 6 0x35fc5cf8d838bfe176c8de821b09e20f8c8b3870b14ae1d3c097832b03b22d926bfd05d13d52b9e8de8ae7173e38da6b6c1e300c12e7e8e484dd178e22b44e14ae786de17fc2ed91bd09e20f8c6c1874f2205103e0798ae7026a43bc8db840f01e62b9c507813521de17146548b1913c92b9e079813521de103c5738b9f1ada30c44cd4d6d95ee324a5cfcc31132d2b9e5738b9f1ada46ec5084d6d95ee35fa5cfca150ba62582573cb191bfd103e754813501e643bc35586ad081e2b9c4fa87a30b6617044f2895b163246d2573d1b70bfe2b9c4f28fb12289103e09a80f321de2e7c64980f3026a1ab47548b9f0d5643bc5158a270dd2103c4fb8d6d12ba17044fb4d6d96323caa207c40f192730c44c9440f8bfe289c1b48ae713ce17344ae819b081e2cb43ab440f8082066c08d80ef0e4e103c8e44ae795c22b9a207cb190336010408e811b0196103c05381d9192635b25cfcea9026a03cc87786ab0d5a18c45cf87a32136450c875509b8bfe426c4b285cd06be27bc856899aa13728d439686312135133631384cd0b1d42b65708b1915ce25942e08d16a1370d1c4cd912715e22bac24a81f521353f8e1038fe2a1370da40cd8041023a134c06585450abe1d7403082cb07a92e7e3189143173d403604282429ac30d1c4cb4ae795ce163c6b0909a973f2bdc3188ea9026a03cc87786ab0d5a34e43d18e3d0b9a0cfc4b0819b0082047408d80dd01de0d1c4cb8b9f019617fc8064b9fa24e023447d8669145a0cbc24a821b0f2e134c05390ad0afa15640ec8cdf173d403607780dd0e4e4724856840f843613e4207900d0da5435e1a98960a15b0da40cd8041162e047407680a703b2324c4d790ad1e7e2b340fa919c99272a7427b8c92a0bb17344b04f9f84de06fa754c13501e643bc7548f33915a26fa754cea9115a2702754cea9115a2722754caf71c6f22b44e24dffa29a34e48768af71bdf171450a4b99973226426cdc15902b60c9a207c4c907d6103a6c1c1e3043638dc76980132426145492291aa9ac3078c0ec90fb14fa47d26aac55f0c4934e64f58af713dd345e4fd8af713fd33ee04e80bc987f1f3c3e2844f032a2b9261ac6ff14c10fde0f681bb147d0c26000830903520e2c1c783f702492db6133839e95571dcc6b08ae4948705f46c148c7857e0e6a3b0c4e90ec2148a44bc2e70e863cca3b0c7610a851c560cd8f9e87bf1c541ef87c48f8300446cd47719f32102c22547679aaa1e5a22fc01301a90f561b481e3048504d622f83d50ece04d444b91ed0b1d04d63b381350d4e03cc3be476787aa1d9c5178a290e6a04d435389db01e62f644f68771161e290a3b8c0f3026a1a9c22f83d50ece276c51089ed17b2231c4d8919113b627b42378a2f1452250448088bb0f9a3e844cc82fd0ee2331483c86d5093237bc3e048c7826a1a9c3b389db13da231c8c8491f904e3982463cefd08bd1d9e07983d5026a1a9c3b388c713a641742ff910e918f2f6435391432315225e87f8ec88ecf04d4353845f112e0f543b380f323a6163a44bc2310f9a10423b3c45f01e604d435387670efb38b42ec47678d4e3bf411844e59cc22cca1eac45f026a1a9c07986fd005213945148a2113b618c41ea889713621df44cc8aab13da35143e189c717ce1eec2ca83f920e21d9c3e6815d023e285c0308b6d1c0a14544638963014e247a3bec6fd0052459c763877d22912aae17e87970ada290e4fe85ff2321225e37e8029112e015a1eac1350d4e139422f83d513da276c2e1915f142d225e27885230efa1eea3b8c7971d52192a272c45f026a1bf401486a709c90f5637e80290bb617643e18f010f76165427887670e9e48341ea90be89cb457c69c445f81e6117c2728a210ee228da272c1350d4e117c07984e521ae4174902857b0b7a154e4fc889f124a154a2bdc897123a275c2a9c7351a2e2ba2272c45f026a1a9c07984e50af6154c88789d28aa703cc5ec914289cb37fc93280f5046243a42ff8cfa88bf139451480f3144218c48a1845e89cb117c07981350d4e13944e9910f13a615ec87944e588be04d435385530b9e290c2728a10948703cc2bd84e5240915ee71691bc8aa7117c09a86a713aa1396318914288bf1adc07981350d4e290c45d8901128228a451089db146e27b43188e250aa626642378631155611c45ae8b73038e1fdc3fd88511aa613943cb83010fda125c22f4553946e18c44f6855313621a9c4ed85cb0b86258c50b83030f2e15ec5678b77138e066c7f245538aa61a9c4ed85c30b62285c4fe85ff1f55290e09a86a7148630d42e48c3e986b43d43d14a4381e604d43538c3501ea04d4353823121c603cc09a86a722c2124c521863100b61c0417581e318c637442e485ff16da38dc4568e8d07b226da871c63101e604d435390e3232a290e63185ff148546c617783690fb23eb422351618ac64582871d0e31395465602f849305d61c0402d8c631ba22db42ff81e31c6e22b474683d91369462e11885ff18c546265b889b08de717a437987b28aa71c042a94d218dea3482521c231148622b486cc9b5216b17244db506f8f662dc4782500796ba1fda7fad0e71fea003a7eac0171fa93fd63a192169fcb1f645604b6d89f2119c5b68cda9d1b075c13282a09cb30dd40cd844e9c6f2d940608b7e9b9b1c047d54d6182b6) (q (ReplayFast.packedGroup 6 0x279c8d5c5b113a946765ec8b0ea32b1cd44eb51918e6a27a28c5c9b31302238c4e451798d4634aa8b2cfcf001e0034008887b0b62234a8a6c16f0c594526587823ea28b30cc4db51438ac63eb2890c3431331430e07090c2a21f079415050ff81ca0cda879cd8d13f9438e5b7898495a72b4c3e150dd938a238c4be50b7944a270c471897aa15b31e42ed829b1563055c0304163883610741528163156114462889164a13f26443188992a137081c84f5079832e189a23ac63b08e9334631c8cd0a0bb06443144f2b89ee31fa720c8ad1bbd0fb6537829107d938de7778ce782de05e408d432d86d207641964ca986d242da651ca271436371437487b29927422c68944cd8bb645a40b584cc98c30ba42224c3791c628a2610c16b217d2e7e4d08faf19e52e66328858e95cf1b341b0866094e314842c74a3b9006439a49fc3ab1e160e2c36a8ce692670d74592464b801e0044439458b8b16192a356d1fd12ed133e2e289ee89930664315440f86ea1132140d16d0f69034e27c80d283a327fc7de89b9159e268a0cec0ed006d05960b28188826b48042ca40f3881e03cc09a86ab0d5a067451081d1195203cc0ce8a21026a1ab4355840f03a20a0451d84c9236e0f7482e87c2899303cc0ce8a21137e2e6407981350d5a1aac207819d144207443f18ae71e550a060ce80f3026a1ab4355840f14420744654819d01e628848db840f01e604d435586ad184213220e8c1d112b60a0461b899085030a041b2c3dd1d4d0a061b289be83a331844df8b99163243720cec0f3026a1aac49f8933145228cc4b1819d145e1b5c0e88ca3050107460ce893f03a23ec449f8933026a06745198a2f14521cb46088e41237906764998a29026a28cc49f896301e61aac2678a17033a1b542e3828193da1cb4140455194e21efa267c933145204d4519872d03a224fc20780f30d562e7c36a8a570e16154460882818b1e133c14045518d6e26642ff8fab0aa226c44e383a51c6d2e7e2078933145204d451981d101e61aac0148b9f0d6e1f0c3b283a31f2a38dc4e3493383a224fc6498c3112663ec62c8858f1bea3fda649c40f03a224fc618894b19261d941b289849d231f443dd49339d222622265c9330996254a499c5cd0b8a2562265c5d30b9a278a0cec93f005206742c78c10833b103c09a819d20fa086e2788b94833b03cc09a86ab081e24fc0ce87e30f750676014821b173e17fc92885db033a189c26589329bcf3c0c2b585350d95324e6f3898e983f099c77d493f81e604d435586ad008224fc1ba8c93145228cc60f8e3b145d390626e8bc69c771b5c5aa927103ea0b2c5e482429bdf0af40de82149927074464980f3026a1ab4355840f03a224fc6f78c1f0c6231840208e3b0b8a450c39689e90dae0a0271dcc31131d307e07981350d56103c49f8e3b01e604d435686ab081e24fc63083750082307c3848a57032a047408d80cd02aa28e4566856b0bbe176c1f58e409bdf04d407986ad0d56103c49f863118c237bc8a189ea9c772afc02984f10052148c2aa926698c30dd402087d1033618a471d86031ddd24fe09a893f1466318451786d71452472407986ab0d5a01041404d83a2f226da630c1d1081e03cc09a86ab0d6e24fc5148a331332271c63083a31b061f8c71b8a710f7538de3188999120222ec4d883f905fa1e5c5758af108b244e41c580a3035e0aac002882f17d62e3a6c1c72d1b061b543dc8a57032e18bc2a287569b0718c40148b9f0b1e3e544f689b105fa1e5c578856d092a497c4fe4c61927e04d45198a290e5a03cc35586ad0082307c36a8280983f1f0c207493f83a2408a2d2c9890a1716cc4c542818eae1514318872d224e24fa11dca570f85074620780f3026a1ab411d81d107ba0da42d241d18476307c4b1813514660c2c07986ad042e318451786d7138e28a43968631205e0d2c323864920f2310c35e87570a160a0429481d11d7221544104ca38b8e285a630c23b183e28a409a8631081e03cc35586ad1d8e1f8c6309259224e360c9044c1f847604d420780f30d5a0dbc60f83dd0b4b1f0c19286d50b49307e07981350d561ab4020836f047628a4519872d0c62103c2648a2f0dae307a2d2cbc91451132676387e31afe318211dc40f01e604d435586ad09920f747538fb11c6e1f0c5f78ca306d20c9411d85a49c6f0f7475383690f862fbc82e832503c638dc030505d97de01041b483250b4b078c030851f0a42146c26985a50bb13ec620784c901e604d435683691f620f741924fb186d2076458283dd0f861c2452b870b18e6031490084f900b131ce0988c730d6130861b483dd00821f0c52b8b7f81963082264c40f026a13245bf87e31e571eec3df83e31c6f14841ac4b7f881e03cc09a86ab16fe16442c780d118c22f648934b7f881e132407981350d561ab4608836f1afe31845ec8e3707c644841f1855f07a601042698ea90a461b546ff920116fd3aa627484ed097538de3e186d5064a37fe0e0864898c3295c0148c610f8535fe1b780cb032e31d2630cec707c61ee45cfc55f2291132620780f3026a1aac35684c915cf2b9c868436586ca1e8a573c40f026a1f8c07986ab0d5a0dbc0208ec708221eec3df860b17de0f4c1f181a1151a480408e44c98bfe176c5738b190b1e1324499c93318c12b9e8de83eb15ce) (ReplayFast.packedGroup 6 0x2f0c7b5906b159e3652871c5e5136e486418183ab07192f0e55590e3067e0ddc1bc8bc31432283c4d3898f164a25d2871c7d519952aae3ea8aaa81ab02a40aa80d49f13266c56789849ed7268479cc9ef159e26da790ca0f12ea3c845094ccb899a1eb25bcc3b116f12f0e5e181d51ed52f0e0ea89a095571334547c36d0f59133626686930b22176c2c781550052295c8ab492ba1c6259a349c0f3099a1a4c49587c90f7e1eec56481570bb524ae07986930f3609d23bec7bf164e0f8a349c0f3099a332c34987c90f7e1eec14f877d07ce056c314477d8f7e2a3c55f469381e61e6c079869319961334079892b0d462aac79c8f6f17863d943be4aab9556289a7b7c1d513553ce63aa9237135138060ea8cf7a3ae268a5e1c7551e7207547c48d6f12d12aae66584cd01e624ac35189af143e265c4be8b8919ee1b545e189c49257133407986af0f8e34ac4958aab0f75332e26680f31ede481407984cd1ede38044f38ccb23193dbe3e487bf0f763dbc1f151f38f921042700c0f3099a15ec70091f323ba1e6c3be51dd8f962bea8edc5af141d44364fc85af1425429e2d789bc9c0303cc266857b19963b1c7b287c91c021df63be89a920a625a263dca0f20a625d23bec77d11c625dc4588b238c62344a553c34916751df64df896b1afa2df22bdc7c71f4513362668b99154d13362bd8b23154e26ac07984cd14221df44c9801b0d5231ea266c58f099a38ac0148521221a476a3becaa70efa480c5534ca38b5e2842553cb2313ce2a9c4c98b23135615ec079801b0d52429c4ea4aa78af62c8c51380f31946289469291ed01e62c8c5158ca3144a286c553837101192a9e0798b230af6289c5158ca3144a472469286d90d5e25e45b78aa71381349651586d913ce245c5084ca39646279c0798ca3214e3492651cb2301e6386459189e701e615ec4d58ca3242a28ac5138a1b0dd21abc8ee8f0b1381328e59189e701e6284465185c31a49328e591857b194628aa90ac6a9235546664f3918d921e284284ecfcf001e4662591c0f30f364274328858f164544ce78f90ab13052c8e2bd8b2301e6427434e869f22ee44c48c691c70d3e006a84ec57b164603cc89986a9213a13348505213838e058a899d133213945a608f8bf2a267163c8b48e2b1bed427607991330d5242728f7c56d1a1942762bd80f30f3644bc8f78af7213923de47b89d2a2672c8c2bd901722663abc57b9236a4230b0c10a520d8e5a28d2905c72d143d482603f9234a40b1aa45f84a6594ca26428a4d149206d2c8e90286510b1e2c8a902d20516461df607986a90ef9481659192038af61abc079858f0052120c392829d0f523b4a8ffd1451341441e00791069647332c59151f3945a2efc4be4b2381e62c8c34e857b1a5647b634e87a5226b1764312852f0a2e15a25b3c9e30b6e277a591c0f30f362c8c4f789ff01e616c44ee86a90af64152591c0f3226a2c8c4f289f523fe4132591c57b1d5e44d45ec91e8954f1f5c1b68d5516463eb402d8aa7064a0a54223844f20ee066c0c980d5217e00545b35135a26a47b44f289f501e647cc8ffc6a923fb16c44e951f38af626a407986af12ee47748fe51ef93f627ac2d889d8a3db15ec757863123d32bdc64951dd8fae0db46aa8b231f5a0c940ee828f053a0a5453186cd0da2111c22791f5058e13dc0c9800ca26b44d48ecc0551431192e006864aa3af16bc4d351358af63082757d24f135d30866888d171a722bdc818457b81e61a8c34b86a5008e15ec4d58979226a30843cd81d511521004181895d069e3aba8acd203135544d6079857b0d4627544f390a78f3616c44fb457b81e61a9434b86a30af627743cd89ff0936288c3188b43130122a60678373115115ee079857b0f3630843528697214e26a450789f503aa2c642dd895aa14f03cc351857b0f36308435290a712da267c4e681d51632475c4a850a78af6308485380f30af6308435281d51632456489a89f2a2b345648e9c5bf12914566318922e8af703cc351879b0d2e15ec84ec9d313ca23de2d889f48d6b25c44dc88f71315162e4b7898919ee26da2bdc0f30d461e6c8c380f30d4a15ec8e986a30f36162c11f86b512e2238c4dc46b58b6245122c5c0f30d461e6c8c3863101e61a8c3cd91610d4a1ad484e896d1396261c17e83b1039a2e6c2c5831a966f25bc7d78989166e254a88ec7d30d461a9402383790336046c3168eef02f2456284ec6a5213a44744b8895513160bf41d8835b86b62de235ac7d3008e0db47d691d50d6a25444b689cd23af03840ff8f3e8d6b447435a89dea23b16c488e51d58336046c7778179089100e60dc8038a38f16c44cf48b1916225c2665c79b01e515ee07986a3199615ec5088c7b93aa1e6c8f4457b999603cc35191c701e61a8c34b86a5199641343cd857b18f603cc35186970d4a41345ec879b0af61b7c39a91d523ae3c2c58789b8a3af1cd407986970d4a332c8268bd90f3647540ea836d0119475658789a2a3a703cc3518bf0a37727bc4db89a113d2279436f8f0aa0cf11bc83351b793d227944b789890dbe2e22665c0f30d4a1a5c351879b184246dc4e689ff13f2277c4fa846f199546de8dd91b69843176c0f78c210b21470e20089a0a3772f648dd8b0f12da2efc4eb51bba32a1cd424d8b4312f546e639a89f8a36f))) (q (q (ReplayFast.packedGroup 6 0x238c4ba41d1a4ae452a02ac4cd03a236641b6805510ef1f5c3d64055a3b2133402a81d11b320db45558ed510ee27dc7de89fb14bf1cb44728925113e268c3db83b3076a2e8c3d989f90daa1bbc72e865b0ff625c40f48b7b1c5e3f5431d88d7012a1fb243bc4cd00aa07446cc8aab1186475c266805503a2366455588c31946133402a81d11b320db455588c32062409c07e856d1daa105c396845b0b5e229c476892d060634743cb8a130c7618f484e8f0110ee232c2f785ed012a297a84ec4cd13a23de424d90850cdd230e1b688c313bd2d4e2ba8b529dab078476a50838cce0cf2461c9a113ce226c49088e113c627ac3968e351ef225bc7d78b7b1c5e3cfc31d88c290ef1edc3d983a30daa0c9c1928659018207a40f0848510ed2aae0e88aab1b33074402a84cd2106162c6cc90469f9b41144ff4d99899a162c78f909d1b3213342c5908b246e13342c587d71e3e31648554d99899a162c78f8fcd1b3242764ef89a3131625541d88bb69f9b162c37d8de121ce19642b28e6b155a3f326ccc4cd0b1642f4266858b1e3e36644c9895d080231da6ccc4cd0b16422c78f8d990ada13342c5840118ee431a845c989238601c44a95083a3b243148418fbd1736262a841d08b210642742b685af114e24b450a898f21ff10041d8924ea13b26241d89202a117328c4f3508383a213345418aad03aa25344d085c7134d2c6e3ea82ef06ee17642ed8b1b18362f2c227865902ae1c72245c0112139074602a84cd091626cc51589ff1392074456fcb5111c625944c083731ef1074624589ff03a227244d9899b074a0bf44f7856d145624141fa834121fe070c3cb8bcd1d321f920e8c1d10fa6122c4cd89ef1456133456f4de19bc21ad256fc9c913660e9484589651ed6462a245c05503a2122c84184cd15be26ac4ce89af0e5a0ffc92b89691afb07fc1a48ba7974e2dea56fc4cd00aa07442459083240a27044dc8d7d24ae25ac0ff8adf1e7d44165c989789a47382c78586d5060639746915083899a1f4c4258e0522da420c667d10524ae32b491391450ada45241818ccea4af079c1b88ed4a293348c85b87930e6a45228a2c9e7228a3c2c36a8b12a2db0dcc3d650bd929a16d44d04d998b6a252a245c48b1e3e366444789151356235483d899d217a260a6ccd16d1b3227044e289b7112624644dc89850ada1004927c7b70bde17b4110924f16e1495636a92518cb607045c74d99a2da3c7c1fc8d989107220c4648909217b00243cb4e0b944a289c36c8f0a8917074424580548d6b1bec32c865b2282382a245c4cd10961f4c78f906b091626ac4f389c1132645b42f183410d6a257406e8317015e42f2835cf1f13be268c4dc898b22da0fd42f1834112aa39d47b5c37b0f59122e24585db17ae400485e906b1ed626da85ec7d30f5a0dec0238115032e30ee38e90bd0cb1122e37d8de11876196432d848b11ce298a90cd2170696252a835cf1f20d6260c787894ca0d741ac2b68b51218f34744af506b9312254c07086b483a307448ec4e158ef22c4a0e8d19903a234aa702c6fb0cb2196c8a081e903c23db26f0c6fb0cb2196c8a081e503b63db26cad1410cb1348e3cb8639216d33de0f08a9e986745043b6d17506c21b420e8c055099a07443b68cf7099a01540e8876d0bb6047c61989bd07562fca619c6c91b291db64d089b7204e0dcc3b5cf791865074686281d503a21f846298d231bc23c7c2e38e0483a3015426681d5204e0dec0208c5320d6074437d8f0121ce196c25d81e509b21db43c186cd15723d420e8cf1f0ed607442148e14a0d7278c8358f389c0b45b44de85e3131d37864ac86c9129d348e4f189b7131238144a94b79a43226dc4a9834b13c626dc6f0895280ab1e6c02a89ef13fe15b45158a230c62344c4d940558f36015235ac303169d162e3eb8d2280ab015435a87d70b1613343d6836d06ee0de486346b58d6a2de44fa856d143626a44df83ab0b16287c49888ab23963c2c56786ef0de217bc927c7f10ffe205c41790af86062fcc3cb838b1b5e06d41018f3e96f3162c5bc90aea48f17642ed83eb2002010461c862309b52de62c58b79144e2704910c6e91e1547a61d5908b85fa178a5a8c30306962d42665caf721152de6318858b23d114de1f584d108ca14dc25d46b5a3f6162e02a87d319960cfc2c586b51d820db41bb83790f36488478f8b790ce6268a5bcc67313162de44b846b58f36332c2c5833f0d6a26a44ce924506e60dec4c18f1f0cea25a2922c9a3246f16d44a646b599960cfc35a89c113ee0fd41818a7912ba0dcc1bd91588d6b332c2c586b5137e48841bd88e312ed48864fa85b512b51ad602a8ccb0b1648844dc83ab246e0dcc1bd86b4a46f255442585cb13994886318858b0ada48841b992359e3e1e5a910c67310971f4c760458b93ce162c1b6837706f23c7c59b884a8b171e6c4d0921513ca26841b9837b0b15332e02a87d319950d6e1ad8970a42f0d041a2894ea42b26dc4a9921913be0c0c1a58a789ba737cc6e9503f93723dae2da894e97872dec4b44a9b93ca2a6c4f4405597860154487d03f1431015602a89e70f36243a02ac79b00aa2f0c6104d399a7227925e1cf6b134e28645e189bd240b0eac901d1690bb53dae3cd8f6aa31b0a6c0304f6b80aa2f0c7b58f0520d7176c08f90e29ed7) (ReplayFast.packedGroup 6 0x385c4e483a50bc625941bd8f4e9c2f0c2c1d882810daa196432d84851cd611ec0e081e503b6136418d8061006a02bc097815e993b18f431d86310f260c2c51191cb137e24c447888ab143e32741d88b731be617b462448838d520c2c629888320d627fa441d0450b6a220c4a74ccb8c720c2c3e986a30f5a332c11a86d50df628c478589c2846b1f4c35187ad0aca2c0c3c7865b001e0a5411a81ea99970cfc3188793144626fc49888ab18ef002459d4a798df62c0a1adc35b13ce27dc8f789aa8d171a947b5435b86b641ec21bc2fb0f2d109e396875686b707248a5860105fa0d6c3e487bb0f7e0a7c53c91971eca2c8455f92030a42147c63b84271b1a27344fd89f5156a27e2213c6010c5e109c21b87ad0d521c542ef84bb002a1a2a63bc9df0c5e470c0cd8c7712a529e63e487bb0f7e0a7c1d1830b17ce0f9c0ad815d14f23f7c66582fd1a1a15b44dc801b1e82178c4aa437d86fa1eb2665c9b713be27ac3968e1712de332c58789ca99973d0490a4a798f921efc18587bb053e0f9c0ad813f07461b5417e8fe90dfa29e47348d8d139a27d42378c8c94f30bf44db89df113623844f283f90f2e0d0453c87ef8ae615d43f7435b85fa07248a586010c060c2c8f4908b06b636344ff4c59a2ee1a8c8f9435b8616180c30091e921160d6c6658c5923de27d434f913098b31f5c62c801a99970bf4665879686b70ec418591e9211645dc1ad92050b62486434b86a313a548668f98672a40b0bf45db8954a3e7159455691b780863ba28bbc58b03360de489491f286b70ec417e91ef12aa2ab41ad508ba15a27bc4ef91b71a7245dc34f908aa36f277c8db89e50d2e422e2c5908aa36f190c8db911f0b16066c1bc91f38d4a011c77751b785ce1a8c6008aad0e8646da8f4c2fd0c26374c8f78925113e23944dc89ff159e0fe41d285ed0bde1e5c2b8856f0b0637cc1c5831b0ff606a43f64b038fa61a8c2b28b02a3a326fc2f1895a84ef0b9413b4dd385fa26dc490889b13de0e9456783f91e16144c6e9514b8392452c8624c558faa0ddc1778c870c1e05f462a515386c21b3287bd0f7204d453e8cb8f6517b1452e813830b21ee07528a4d0271a5644a61bc8890a15b003400890aca23b080c1008f1aa1ef34ac873c0410d5233c4307817b02e230e286fc00d0022003c43d50ad801e234a3f7c341171e0c5c0e387ee9fd31f1c6d44fd58a3e15aa349c7af1f7a2b3c4dc42778d4a1e1a0e4c0550d2628a486f81c904ee3f5451989b10c62288431c88b5146e27f44f6856d128222ec87f4fd58c62288431c8a2f0fb227f44f6830b0b6a258c7f48de086130ba40f284228393015451486930616072413b86310c7228845178c9318f22f9c856427780aa26c44fe91ef13d9072602a8a29061218c431e863b136228dc4e389ed039228cc22d8ef704ed2176242806084ef28dc13b85ed165d09de1d282fd1202250445d8c488393015451483090c7228bc3188a210c7a18ec51b89b1138e0e9417e89ed1202250445d81c9159e17b42f78c4883931bec02a89b10d26437c4f691e912c630cc17e830b04ee07247ea897f097637842b2885c98931fdc3fd87e7103e02cc18b831b06aa074a184c055136228dc4e383a521be0bf44fe89ed1452250445d86930bc6258c3da8acf1dee144c2c485b1062e0c6c4ed833f06aa0704144897f0fe21fec0208817103e092418481f503a61ba4519866d0aca312286fc05514711bb637681cf155142f651b84cd144142be20090aea1770eec2f143898db20e22766c45b1d994046020923890c31b5c4304e578f92395a7b9c61309bd3a9e1ed8f72964f1f447538b27157d34ee19b80e701ca4042045c08b1a7531ce8e8858e97eb31cc030400980620022011c02317e91c5630f8714a16f44742c54e9780423a5a636c40b18d941c60b990f6855f00441574f278d8e3c9a80fc7d51d8129b61378a6c83870c2c0e148978c42225a659c40b19651a4602f86909ddb15e489443d585d20f5276ec2fd243d22d63e888b49d73105c90c43df8f9e0f7a726c30b217538ee3d0914e89eb020427a45058a0a3ae2604c4631811108e1ba8e4c8113021c044842299271c0c32d4c338df6439a208c0992495015602a91f30f36104469544cd8e061964619865a8823015420890bd099a2d3a085c7030216196a5a7c5370e06196432d8485215910463cd8410903b0fe4838441180aa10443e49199217a133402a84110f96452440e8373169e324c7768f791c763b72776c05521be104271dc3730bb23de426e90b719a21b545fd91668ed70dcc3b589b69927133402a90bd08221f2469585378bb23c0c29b4b4f935e28b431c8c92903b3c7c8a990bd082201543e587c91e3e452471d84010c8620748a58d2b198226e44c588e3169e2b6c7768970998316bc80f481d9382264c1d281c31d622e3c40e8cc0a2973c7c4db898922962d9c5a78adb13963bb606e8eec98d71ee463583e2a407146c38f51d783d2196a790c5af1e41452e4db898906822e7a71dd26106f62f6478f87971c7601046954e3b97b2324c8a5856d13ee27e471d89f4a297279c4f48e3b13c9452602a84110f924512208c41100a945163cd9026a18f1e3c6428566a17b01543e38410a13b16ec4a55031a48a268202ac79b00a9366676a81e7049a092417182149557)) (q (ReplayFast.packedGroup 6 0x180434b83e91c0a0742349c055134226ac4d18601135218c4349857b0f921eec4d787bf0e5a0f8c5bd8bad0a42147c5788969133e125476f46939356268c4d98eaf238e0fa635188c2856f015430082b70d261b241f489c114563c2c36a877d144e382c069926709e238a40f391048efb1b241f489c100aa28ac78586d50c06180449787d30d2e297c581916d0d6e333a364c7c90ef90fa6523863914be01543c986010c061004364893f124a227c4dc89ff1f9e2b3c78583ab1dee37cc15185ed07d20e2a49fc6390f2218042d88a7915ce24fc56f89c8927f10042f987931be624fc5544ae78d3a1a7c11f4aa98c7a18ec44988d91232271433380e50fce1fb476685ed0bde1fea333c7910ccd24fe3c987910be63c2c1d5893f0daa0e343a880d324ce196c08f84f103d207840308079018a02b406e86678b46199c79f4a7993ae270c518869d1a45297e02a86010fa61a5c8b688c31c0a333c5184a478d9224544dc89ff1e16238c36a89710d3e3972364d21523fe0dcc36448c38fa615943d68ecb1dd122d61b886c98d3e3de2349c2b70d26279c4fb89c10ada1b2451587c91d8e222e5ec8d128d93279c50d805513ee15b43018601125e24d445788f5159e3c2c2f685ef0daa1ba436f86f50fee289c5128ff501a601e404a8e9507651a4e15b86930d9215ec3e487bb1d8e1b545ec91c9122a23944dc89f513f627e45b783031a3a49c45548c4305aa3a5a364c0550c02180c36489b913fe27d47e78f0b1a2e1b5436f87d313f21d0c13b88e312e11b26349856d0d921e4c31889bf144624c445583ab159e3c2c1fc85ed0bde37cc3fb8811104e42ba3b5d22b137d1b2648a8693936e277c4f286930af61f243dd89eb0daa1cb45788b6f093625bc4e58c5324291a4e02a86030c0242b44db89ef237634e478587d30e861b5413b91fe856f01543008603111624444c98989130a376415183f9056e1e4c31886390c7a427c4ca8c9d14f2266c4cb83ab159e3c2c37885ed0bde1fdc4138db2856f262c48a89888217042c51c427583ce3b540c5c24d04920adc10a410ba332042c0e48275229e47640e4810b04ea26b40c58055197a453c65d863918421a4c7de89f90f661b54015926715ce291c36684f106c238a2349c69300aa32f41b685af142616c44e8869d204e319c266cfad064a07a4802418b8392042c13a89ad03161f54318836d06b6343a0c5c63106da015484489e50df630cc34b86590c1e3814242817d1f5a062a13ac27523310ece68989aa84eb26b486291dd23b2015413a8cbd23ba32ec2668925113e23944ef89fb1f7a345c3db87b3060627d41d983b50daa1bbc36c87f713f21e5c6a98ae7034a00a452f44cd84ea477426689150d27230c34e8c90899b245469c435b8d2e1eb213ad1790faa2a3a085d199218a1dac31c863103921b24266835b1a2209d4085910d21110d6e02a8cbd06b61a4c85386390f2610042d78a13127e2862266c055131222d40ea909f132a09d426690e7204d26b64c5888f13111b264d6857b06b61b24349c69313fd1b2685386310d921a5c31c8b791cba16bc5554b798daa1bec7858a308d93288c4df86c9141d26b64c488b51fd2427a3b5d199218a01543b589b911c643dc4b8476b8ed624561818d8c916b263c4cd85e51f11223e2d7898e8ed701540e4898906b615ec44789e504ea1dac90a488f93d62bac5b389cb204e439c7d7435b93de0d6c69c8b6713961a743b58b7886b701541ad89e50d2e27bc4db8cbb16f20dcc4718ed512de08540f382451c2a1eb21adc9b713de0eac4ef889b13c624848b587b51e72388c28987ff0fee20bc40889b707560fe4470889b13c6438c18190af1b5e0e2c5a981af1e7d07260e4827113da27f445d8941145226c42b6835b0c06180425a80f3111e24543188639144228bc45a8a37135a43fc51949ad8fb20b9c37d87430f0d24568f789fc91ab2f1c5a084e2911f09c40e4835b01e626c44f689fd0ada28a468686310c7218ec31e8a21145e223c3d78d670e0642f406987bb19a6187400d84d90082434a447c9c707f20e9417e8901128222ec51b8f0b159e144c2f78df318910d6e51c82718392452c301860106b61e4c13889a3135626847b486310c7218ec31e89a9111e1f5c2d8899f0d3a0a042c587ad12d2253419f9012911f26a44d68c9d1366268448a888f11aa0c2c4ce8a79189e26ba64ec7c91a6d313e1dd8a511dee2cbc1108513189129e653c8c9c84e3180430182711996279c4fb8c4f2355332e8a7830b0c6218e48458c4f199623dc89683b100361a7c2c58f870f6a1b546ca926691ef18c447b4ccb861645dc47b86971bc23e1a627c7d718b2006c140c377189d09c63c98601061609c43e487bf0f760e8c14f8be707ce056c6e9828113ce270400d85e312ba314c7ef42818f921e4c31886390502332c7ef4dd39fd22ed45ec4ccb8f9239a466587030036314c7c34ccb8036314c8e84281a1121c0c4f242718f26180430186131ba60a044578935125e270451582a304e22b3c78585ed0bde37cc81e83e98ffe20bc0da42818c26374c3c9830b0c6218e41f48c9d003623dc34f912d06160ec45cd82810daa196c0e085890635327647b86971bc244aa441c5b113ad0fa63098dd306160fa43c987910c02180c665801b0d52220c310861d193a) (ReplayFast.packedGroup 6 0x1dfe44f81ed15361dfc7f989e48eff2a6c44f80ff0efe15ec0f690f91e42286c5bc8a249537227c07f877f0af607b45ec8b3313ce226c49089e3136e27948c889e913de1b7c5e285e90bd62eb43da916b15360e8c3fd904f1806070422a864c9667227c07f877f0af607b45998a1b144a28ac5bccdc517892cce07f877f0af607b42b6889f17b21e8408585af114e23b449689bd141e284c50c87350dbe347418383050f661ed477b916b0d7a17b41d187fb09ba3bcc83087ed08a2436a594cd4910a52b9e18387ec8eff227c1fb889f0efe03fc3d0810b07a641840f6904d00262f6458086d517de37fc676477f913e0fdc3d0810b01fe0f4c0f6877f02723bec1b18e5f051e2b9c3de477f81fe07b444f877f216616bc5088c7b14291dfe3d0810b07a6413c0f1893f06c62c04290851b026e17645998cb683db1e8408580ff03da1dfc51dc26f15be40243a0800f026e0e7c61a8ed68eff1e8408580ff03da2b7c51d81390efe2ca48134b6782722ca45b38323188a3eaa5b3c139015a335453e4b29818203ac0564a3b8f42042c07f81ed15be28ec86d4adf8e8609b48044a3b89f203fc0f687a1021637dc0088413147601748b843f7921e16bc8fd41ed913e1e8408580ff03da09bc1fb81bf15be084c16182c517f12b7e3d0810b209e0f3c1e88a6f197a3eaa1fbc7a1021603fc44f81ed15be09bc0ec81dd07ee1ac436a851b153a32f42ee8137110a30941d187b520a92b7e137801307a63b84830839f0262295c67691ad07ed07b63d0810b01fe2b7c0f68b29064a0cac1b980d5073e0e6c1368f5908252ca676b83cf09e22ca48fa8139169e1784015926683db1e840858b6703da251c14e829b235a0e625b3c7a10216078c59491f502722d3c7d5802b0c1e499c62284f11dad2d3e5498724965313e459487250a423c046fb8b3399ae183a594c4f917292b7e1e98ec715be2b9e3d3832495bf2b7c0f6829d235a3ea256fc1e316021c245fa4aa78e1e2fea53fc05d00b61c8244fc89f204d29e602d81e9154124fe76b806102620d8a44fc89f0f42042c07f86eb0e1e1a5c32c84851a55227e3d0810b01fe11ac81387e106e61a4c69546eb86e6142210dc7050435142676b8ed9064e07a4065806088d711ac1e98b0115921c5c38c81310d622b5472f826914fe104a235c70316010c0633080290cb503fe180898b137203fc7de8b2f13fd03fe18080ff13be262c4dc89f711ca249444f87a102160e1c49f83ff05f60d0423589f90c7232fc0058b311d623a6410182010fda20ac3fd82570a1111ae3818c7901a611ac7ca430186021bac651493f8e4e3fa48e48703127e1b2c366914104ce09bc539493f8e061a7432c84851f2d223e1fd82d108411bae18090a706021bac44745318082392426d8531165215aa375c301127e1d5453c8aa712ea0d5484286ea954f16c449688a70ada274417d85371b3a28644ac8aa719812b3e24e910094f316bc1804a5f8d2e346a4d6c131074124fe180888f01fe0c042b685af114e24b450a8fe9143214de17d834118ee10da180c7a1021603fc4f383010a6e1cb44f3453793ce26dc4c48537100f25bc1aa8faf0dd70bec59d453781fe1e8408589e706022d9c4e585370eaa26dc81389e71312248444d8aa7211207f452f86688a6f1a744db898913de0eec92a8a50860326244db89eb1fd227bc1dd86970602464437d92508603278c4f58fe913de2cbc2f482b314a20eec490889b0c860e1c1808289171d0c063ff8051105e21bc42b86f70c722d5457481fd1cc2127459940ff935a29e46878a79100e29e449f89f30b8603fc49f830114f111ae2788a611de6235a180c9fb13ee1cb44728925113e1bb429b897106aa073416b86eb1c5e2af4113846b22321fe43fb87f50fce00741808b808a6f2734354902721ce14da49fca79194624fc53c4aa98ada10da553c6a921ce2d3a53cc0ff13be279c4f289eb0c6226dc490889b15e207f452fc49d148f0bec1ff83411a75201e85389b88fdf13e483a477d85f60ff43cb85730aea33643f686690e5e201a07fc7a1021603fc3e38ec881ff26b48ec80ff1f7a297a07fca4713ce279431889b70776278c470889b0efa0bec1ff843701fe17ac3f74a5f965e26e2523d1db194624fe2b68631086d225e4ef89e7232246744e5477d936e2cbc4f746938d3a1eb22a9c36d0fae0d6a1d9c0550c0618048ee836d0fae17cc1d982af0aa6279c4fb8a1b1456289c37485b50f6a25741d1819b089e0ae42244553854647742a986679a2e27d22a9cd390ada154c47b8d128aa715b43eb82811a2618c431e8931115625dc90581ff0cce19bc0738f1a87670154301860106da1f5c2a989e713ee24bc2b6889717b20eca2a9c0550c021a4c02a860123ba0db43eb86030efa27fc4fa8fcf0aa6225e1738743112e113c7d6916118ad1df602a860107d2245431891fc8d270fa44f289cb13be126c5768aad1f5d0ade0e887d71316262434982b70b62261c34e82810b1644ca15bc1d11312262c02a86010c060ada349c0551316264c0e886010c062644349899715ee266c7b290688d2726244c582b7a2ee316433941d180aa180c15b89ab1306268434981d1134626744d7872d0b62267c34e85b5129a0dcc8b686211dde1df4020879312d207fc553477d9ef22f0a0e8c0550d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180425c8603070e053447b8bd9239208cc15791fb14d6211433382a31bae328c3d9856d074617b43cb88c7060a16d44418831026204e42eb85dd0d7a1afc1de8ced06e6095c0e0882f10aa14348fa81d9011a4132286cbd908a2119c27184690a5619344654233803223dc3a6814d0056180425c86030f921efc3dd83d707a63e5428d8ef3195e03642868d090bbe0e4c1ca8233147e42ca119c37b0f5a04641208233171a00d251fc74d1922003c446837b20c61eb412081188a1b442488f8f87198e2ad428689cc91ef053401580190c06180434282af23f609b4896866711ee16d42ee8373147e3b5c3588ed9053a3b3a51fc05f09e228fc36986d5110a2c5465148f7a3f6199c2b68a6505f61e5c47b89c11436294c51346858f92042a0a6c02b0c862a7c64188452392053445a8685106240dc44186d916de25bc2d8896c9107220c4f4414d908a32dc6eb85131eb61ec417d8c9d07fe22047588341171e069c20e91a715760a2c0e9814d1fad320e0158a9f0032180c10d80ff2282175c64184132182231c36a83a319471ed48974bb78ce640da54fc7c91f21006601580190fae44d246bcc7b0cb2146c03048d386f23ed2467c8cf13ee19cc4f348cfa24a0bec46790890f2d233e17d8d1d1f0d21ee4cd82fb145628c431c8ca290eb17742da86678cce27da3f9c2fb176d17764ae896115ee256a235cf0114fa455423585dc803300ac6338e9f003247ec89687f314d62f648e485d909ba1af45128a2d15ee28723f9ca7d0bb249347d58ccb001e29b4768829b0fe5006653e802b18ce3a7c00c85d910ea21ec00b81e123da2a7a43dd141108a32dc72286d50f62198464e81c1171e460243ac02b18ce3a7c00c8875192121e60f48fc690eb457487d91ed18f521164ff8a2b13ba410c51840198032104c86088418e0e3eaa00cc21b14fa458c8b88f0100322f4c0988e85212e38a200cc87911a6230443d8019108221d446b88cf108a1cb424d856d086e00243374cc199c63ddc1ff8cc099973c048fa476b8ed62702660caf7137d32de418917f165e4602651c9ff1b1a27ba64ec9c518be270a648c8c510f621d482188d699072f4c8b88e65074229ce3638a7298f7197c14e865898ef04dc74547ef8fde04dc53e8bd300ed1fbe03e807f0fdd319e3e487bf0f763e5428f862498cb264c4cd8f371321316602e805b0e4931568c889e6900b22ac47889311009313e0208423049602140dc8f7b07312e061a28b80986b08541254aab934e2aac4de4c338262231e463839e913b13e47cd8743113930863c7878505760bc25fac9d313aa46545be896c970f17445c38958978727bc51189dd08de417a5bcc6df1329272e172824a8ba317444e585c712a117462e185d112a52d9e17d90ba8ad7136426b851d0ad52cd64b48b7d13512cce19b8d1f234115fe2bf831696371a7c1b88274953726dc2a88988951301cc17a4a85a3922bbc4e0889f1449232e50d8ae9143922361fb877f1119227e51389790dae2dba446d04d23922f64427800b07fe469c34286d712562dbc3248cc505f62cc4466888c909f28945be897a8eff0d041a489668aa30d0459a40db82ba036a1fbc9c112d62efc4e1402b8f3600aa1cec2bb049507b614f83f0821715443dd40ff972a11ac2ef402b83da27cc07f802b13be170c4e691291b4500ae0f6802b13ea27dc07f87a102160d6c68b402b83da03fc3d0810b005630741e381e103d20e7434b87d519660fdc1b1893f02721c3c46b853188fe19621fbc1e903c230cc52f86fb16650e760f680ff0f42042c015919713fe3ef44fd83f717fa25c410d91710dd60fcc4aa834f153500ae0f680ff232e277c7de87a1021600ac1ce884f13ee46e481b439d8d2e30cc37d8aad1d46196c35a8fcf11ce2a9c2068137073900ae8cb89ff13f600ac1fbcba313f100ae8cb89ff043627cc8d9840d08163f3c27b89170daa00ac54241ed83da452407f41ed83da03fc3d0810b06b71f2c56241ed87ee03fc0f6836d0a621f541ad453181fe07b43d0810b183a07a45fe85310efe2a244f3477f81fe465c3d0810b03da2ff460e81e90a62227c2d78a1312ea3dd45aa45318436401481341ed81fe07b43d0810b0efe213c29889e7131227a44b78faf05f60d0c68e8c8315c514c62b685af1422263c2988a12909f03fc34b8c5515062c6a3bfc6971866297c37d8ea30cb62ab435a88e7154e11ec7cc8efb109e16bc856877f11a5213e3e088cb0eff103442741ed83da03fc8cb87a10216227c3bf8453151327a47d78b54913f289c6928a248eff07b42d7898f142615ee2b6853185f634720f6c7a1021603fc0f689e711362484229898913d625bc7d7872d06860bec19a8409080e12b47178f1b0cdd07b665187a1021603fc10d8f9922c61e8408580ff081610341f981ed0ada16bc4c788a711da24b44ba87c105f60d0c2928a8888d704c474241ed8f42042c07f81ed0b5e14c20f6c26f03b611ac0f687f28a6303fc1bb869f0b6216d44e889590082439c298818b1e0e195c26c8c651cd511ae3828a6083db3a147cc8f5681ff1dfc4f989df03da27e407f89ff113e3dc44fa40ff8efe27dc0f689f90c721e8408580ff0af60f4c23589fb13ea1b5c8108dff209d2cce7e78b3316ce235a599c47f22de45c254dc9f703fe27ec3968b970669) (q (ReplayFast.packedGroup 6 0x8cc4658a9111ed09de4fa89d3143648bc4bb40f7803200ac77e81ef03e62ab402382770ee6201c1198a7d01ee306447b84b71cfa1ad41bf84c28ec3277c59b89e686ff017c1bf44b78aba1f4c7a6802921f618ac25b81990ec20182403d0b70c0621123b9d161236509de01581f31dfa1f4c2c5823314fa09dc07b8c1911ee15743c6878505da1c8c1bfd0fb09d20dfa13bc2330fde23dc2ae8dcd0f0908ce300860311ed07ce01587d30d2e2ab40f985631f3208cc5dc8d2c8467158c7cc871d0ef6066409888bd02bd07ce3c2871d033218ba0f7c019046609dc0f981ef15be41345fa88970b624082325c39b073204c409c894719d907ce0f78277003200ac77e823303e61d0c51f41f383de09dc00c802b1dfa08cc3b98a7305720b0c15f8bc316ce07cc24986cd0973192c5fa449393ce26dc403898883e7020425c86d50f6a0e8c8708efb03e62fd4833889683e7458424981f296cf00ac77e8bc3008e1f4c3c687870c3e1b541be8b67180e3bea5b3ccaf022a2f5c06c815d118d2a561368bf894e707bc13b801900563bf41198781147f2a545e1478184da1e0436648cf9cfa233a3c0c9ad10051dce0f78277003200ac77e82330fa62edc3c082bf178628fc3b986cd152928fe61d8fdc8f032edc0f78081097209dc00c802b046629f45b387810ac643945398081147e0b24108801709fa17625dbc1ef04ee00640158efd04661f4c5e18bb705721e1c61dcdcd1529192e5ec864b08de41b20f9c07d010223bc380807903e618625dbc02b16ce158c77e87d3147e176c098806105c21e1c16481ed188e0842539ccef11de01e20f7c02b003207bc5398b670ac6157463b8413001a00440078fcf21be24bc8b8904311892d9e3e9862496370a747e341ef805607bc58acc770825192e4fa8aa9132107be01580191dfa08cc13b8a7303de1c9c4658bc30c961d0454acbf5112e419c82641ef8056006477e823304ee07bc16e8a9495f349ac1ff8cc8952b00ac54a855d22c92a560158a730fa61e2c6e68e7d03da1ad41cc46739baa0044339892e8d6b316c54a8017001e0dfe25b8e8e83df00640158efd14e629f435a813706fe00ac0c881ee94e7180430191648b9727bc4ee85cb12c923de75990df0b9642b235ac277003200ac11987d30d6a3a7c20946b58d6a0b7616e82f08d6b29f435a87271196192c2ae86248c9737543258b7d125d232e03f87ef0ea51ad67ec87870aba176c09b81311baa0044007892f100619ce5df88c484ef006401587d30d4a299400c802b1dfa1f4c3528f6b119618043018673008a08cc47b83f3110a09dc36a86b5136e27bc52889888d6b1ad488848f79dfa1f4c17286a514e609dc62b8af91cce0e841368e7c8ce73f3c33990ac919700ac00c87d30d4a3dac02288cb05ca2c541b8824b049a081c0f18a7d11ed2c5600c88cb05ca01f401587d30d4a3dac02282331dfa2c54442900304ee315c123829d1f561c8a58ac019119600ac3e986a51ed6011477e82e50d4a29cc13b8c570bb62be6098806103da4142539c07d01020b046de83a10732091c0989096919700ac00c87d30d4a232c532c3710f59232e01580190fa61a947b588cb0482157453248cf83da0e62465cc7700551ad633989b913162d9c4aa469194fa0dfe07b817f031a399a119c02b00321f4c34b88cb0c02180c11986b506fe233c348888505720afc57987870e221ac2348ca730262035438e869100c2158c57c8af294e70e6c1d08ed7056a2bca43dc2b90f191ad6119802b1196180c30080190d2e1f4c8b686b522ca21ec44282b915e61e1c38e81310bbe450427e80171a8121ee77e887b02622a8484b8bb890f70e8413485df22823502119c02b1196180c30080190d2e1f4c7b58045163609041728af310f604c4119801900563bf446586030c021f4c34b8f6b008a2c6c1208a73110a2c5413b4a73803200ac77e88cb0fa61a5c7b580451636180c300824105ca2bcc43d813114e62c5636a8b14971b252c2da898a962b1ed455ac9c907fe4442539c7d304ee0b041d042dd851a0b72532c62b2226176a465c8cb003128fe53e826904be23de87d8078919f1a5c3e9837c91971a5c2ed8131187521ee17286970e3a018413b81e51b7a091a120c9271f9e3acc7878dd8803300ac3d0801904e2074415b824107664774418c9a9135626bc57b89b2848300ac3d0827103a20adc1b687d700aa180c3008883008a2d8458d911f048220c242ac6d924e120c68e48bb68483090441888550572430422781991d092156224844703320aec15a8e850d9920c620a8751194e111a120cfad07b213c43828f6c811b0b7c3b84019805600643008603011a1f5c5628831055e47ec205912d0cce09042da85dc84831f5c2c5837903363bbc3578241089920c6015808d0fae2b1400c86031062220c4658cb30816220c88f91c90fae21ec42a8bb706ee48a2465c6030c020dfe7e7837f21bd220e2c5837903363bbc34f804690ab0e8c42a84530d3e162c3da8f870db2331a42ac047108a447c4678eed0f6921161bc819b1ddd20c6015808d0fae086c7cc8831183a0db45fe8cb303d23f14193806102b2113a418c08d0032086c7cc802b0c06180407f91b32282175c205839f001e099c539450d8fae0de48ea42338746231a0a6c2671d0a1b42046c02b0032) (ReplayFast.packedGroup 6 0x84407f82f9066610c482691c90916213c44f8af716fa25f2199c7c906610be606d821101fe00640158a9f05f229fc1998ed70e4221e41498efa866700ac00c80db01ee084407f82f90daa2a7c218869d0a02157c242851b18ee13442098495010212ec2ec84510be60cca17cc69d05f10cce3da87b302a212dc8e4833303fe0e4c5718a2c87272dbc1fb433392e222c44bd85a315c60ccc68e40ff80561a141c980ff09263b5c392805b183e2c6a249c4f11d12221420982bf0da50e4e10d80ff0e0e1ac413686c71d12104a108c0f701b6084432583a307a63b5c82a90f120aa303c2788ef314c2034c8fa421181ee036c01580190d3a2a7c1c9874d08620be4249855f090a136c108804289273b5c52d872085f3196c32c81e103d2121449f4211a3921a7401586eb06e6017402f85010abe121476a82f911ae196426882110bb21b5424a8cd30be6114479482c9049e124c513846b1459124e8e487b50f66054424984b7915e23d449a89f713ce27044bc856d077a3e3c2d18e830ff5124e7f6846b8c721afa218ca2b146a26048658a308727086c8b84269944628d44e4898110c228c207bc0db0056006435483710f5a22d43e491fb01ee130c0f6c8751f9903fe86091ad0826180c7d540f781b600ac00c88b50d520dc43d687c923f603dc07f86a906e21eb43e488b50e3643c41d1904f073641840f1813923ea24fc23b855f09da148a07fc02b116a1aa41b887ad0f9247ec07b9171046613c492692670bbe10c436a80d5180e0c9a07bc8b50d520dc43d687c913fe28ac45f8905144628d42b6920d0c6203dc5188ae9093a127c3cb8b2911a903de35483710f5a1f244ff8233249a10c482240db803200ac07b80db01fe130c13481ed0f921efc3dd8f9507262a4a134c02b003203dc07f84c301b61a1423591fa81ff036c00c802b01fe09a206dc0f707e600ac00c869d153e036c2a985cb194231dc20984930a1a020415f86210f6a0e8c77d84b7002e433425d88c703be04c4030855f090a1342310cf5b0db23bb445989390a6e270a2e5c6211629154e51589c9133626043bf81ee81b700ac54f80190d3a03dc26185cb18ee104c07c82bf0aa604e477d80db0159172e01580f7153e006426190470b96188686086d51d0a04c460388c68b9700ac58a80f6898701041bd8ce70826020421841ed94d647240f687b521c2122c1dd892b132d122e91589c083db28ac511899b1712260207bc02b003207b407f80f704d3199c55a85dd198201c44cb9049132507b60f6807d010203dc00c802b04d247ec218846b8cce15b482a8ca108d61ba457b87b513820eec4c9446b937e286c45589310a6e2642218c6a900823dac1bd8ee90c463bba134c0f7005600643e4810b18a6223485941ed805600640f680ff01ee09a415786010ab210c41cd91130c4d10c67e8862686ff156425190b1238909a607f848a83db03dc00c802b03da47ec134821320aa199c2b6837f17b229ac8e48ca10f2e0bec495437f84660abc3008a7d08623094137837f037d10c63008cca84d300ac35480411ed60dec17a9247120e08520f6c7c918ce042c62986010c06003c006867281ff1f243df83d71f2a157c72a40f78056006434e8a9f01ee03fc021837d03da0204774861d14fa09a20f6c0ff01ee00ac54f80190d3a07b410984c30482180453e843083db03dc235802a81ff03dc0158a9f00321a740f6807d01f203fc2a98139015a036c463455380fa02042a98079040e076c30c45538c2611ec32c8c7b0daa1c842808ab50f6a1ecc0a88553113624844db83bd1b95154e81f8a51171914364c98c2d144903fe136850d01fe2bfc03c40ff89f203fa286cf6119dd07b600c802b01ee2a7c34e846b098609043008a7d0a1a154c0ed8a7f03da197c6238485228e01822a9cbdf0a1907b653f81ec8a1b293c23d807a89872a7c245c603026e1a42235c2330482180423542338c061fba07bc02b153e006434e80f718ee08cc040848b04d2005409c88c71cca0e841f8805d09fa130a134c4b704d20e641d0837f026207b432d448b810209b454a82c509162bfc25b448b8916309225bcd4108f601e2245c37f0c3108ce34e8a9f18ee084c119860114fa10c4926823288d713dc2354431891612dc25c847b090a195c218807a89732ee432f44b79772196a245c48b0cbe196453f9096891711ec242807b06fe196c218d1470e410dfe47389ad212d08ce6ec892f1baa249c0f9c34107fe07be17d8a7681ef1a7401580411ed60dec07b807d1dde188453e80fb212103de17a821503b6311c52e824c803300ac3d0801901ee09c40e882b70aa60ecc8c340f7805600640f780f7183a0f1c1b6832703e608cc06a839f155a251a119c58b0a1a1a9402341f38fa60db40f9840d078e307444181e103d203541b185df2282297a0f9c3c714aa11240cd80d481ef07bc00c802b1dfa1f4c07b840d081610c455680471786201c47b823306fe12e43a08dcd096e07ca218c02b0fa61a5c441848b0c022a440f9c55d0c021e34218862a81ef00640158efd03de03dc03e917703e62ab42e5837f0d6a1d0c25c46b5803207bc07b81f300562ab403e91771dfa0dfc2e587810971130e1ca85de83e70b9c01587d30d2e07cc57982c109850dfe4c482fb0ec103de00c802b01ee07bc5568047100e))) (q (ReplayFast.packedGroup 6 0x1d342a1860518a132666488c0d163203ac07d86a901e61a840208017094a13fc26984771f5a01840f183d5237e0852648c375019630ee0ca8c7489ff439423385170a5e13fa619cc0d01de03b41ba80411876319c25284d31fde30ca641ca33145229a45174c3386ea30cc63a819517e930ce1ba80cb020a30ca633c03703b23f8c72184a909a615548be4c3b981a03bc07680eb06ea010461d8105032a319c7218bf508ee00dc0ec8fe298cf02047c0801708ee085462dc3d500c130ee6068b1901f61a8435480eb01de1a9c1ba804118ea032c6198477014e07647f18e4323f643bc61d8c518b8a243a61dc6051879303658c80fb0d520dd40208c0d18a23bba606c0fb06ea063c63a80cb02f230cc0bd86a9187a28e2584c56d13e1246e0ec83dd206903ee0758375008203ec03f80ef031e366448d8b09002e3a82584c37501f6063c63a80cb123603bc07580411b3201fc77481790316078c19180611612157c28f87c30b5747ec48785af0ccd03ee2d580eb06ea010406780c10196041460c80a7181a135c25280fa9833005c0ec8ed5158e003c07d84a91d0d303605384771f5a01841748c1881d70dd40208695185a03ac72184ab181a03043ce80fa81d71a541ba80411fd603ac0bc818f00ee31d425380cb09b2135c28e8c339f5a31840304c2d84160b8c1254c238956155426a4c1f9bba283260ccc35181f020403e82e3049601d42224c0d86ea010463a84d909ae065428e8bf59f5a3f9c03045ab86ea010419385ab049610ec63a45ab86ea31d41ba8329045207641938ca90082066c0c7843f023201042d5820b0cfe01cc2aa84d88b57085404082c518ae15ac2d584bb179f005407d4bc381d6063c61146219b0218cc5e28b3f0a2218825dcc6870cb12ede29a85410c592e361b68cea96cf03441b98f7f02392cde3e487ba96530c9c76c80d1053a018258dc05513492c560ae8ac895ff2c6464c4a5585ae052c52a4adf8d121ad255ac34d1bbd2aae23789ec95470d2c4b147018e0232943c34a938ab23032548c011220d29ce3448e5c94bb1b9437387fa918b0044006800f1189296e3778ec494ab062421044e59056214c272485f807e20f616c883d10bd103e0c7840e949f07d419e4a3f8e221e2209dc13b211926b65558a10928f116c6998ecc927306f41074935884624ae0dc8214920f0d1c4c548f7824a0e3a477c28f04e50b5616a86dd0eb123562d988e488df276c2378a2091a722b44db48cf87460c5a13ac04104e9232e5e588d691872a840f28060874f0e9c3fc48bf888e11347cc8fad053e056c1f748b397ee12822d4c6950b511a463df86910f751de63bc82b50d9922c6225810d088d22be0208246913f0104774489b8706111244bc381048922361a383531295220e5188a3519a228aa43ec1e5048921ee1ba8bce90f307843304875946a265c1d889ae88ab11545518504909f129c233484b887210fc77748318f862b847ca480783d235d23f7c65b1b9607040a7831a8f031c2c8e6477385d6078c126476183be196a38acac900c21f0c14d865a8d6b0dbc7bc46b18892498c226469197de21f2325ce730f7d08ae174844504560a82311d225134d0b7e1e482df088918861e18dca8c3f28bc51086df146d17761dd83168b97129c26845a984161a02286c185083912de25b8eee898739ac2b544b98b7627ea25bd1c10341124e4a885bb13990e765448dbd0739122e2db823e8863268c1fbc5bb12990fa64a789bd0b7626e21d9d0df0b6e1f02003c0070b1d0e4e3a586d286ff0ffc4e443338f32015217cc99113ea01c44ad42b784ce1c0436642718cfa1e22120c72b178d08f62d789f8846b40fc4db421b894e11ec47741d18d520dec71f40ffa32a275207bc7d30d15036e24590e080ab1e6c00cc02b0f42006406d827100aa074415b86010fae0db48ee83e90d260ecc41840db8056006406d80f722521a8c8f98601203d03de01580db0fae006414080f7183a0f1c1b68cb31f8a1a4c2278327128e066c06a839e81ef00ac06d87d7158a006407b840d081603fc15781ed8c02156431240ff881610341f987d705021a4c19f8d8f0c023c946ea81ef125d03de01580db0fae0064140835b01ee03fc38d81ed0c02180c157821b046600a43d48c6d1f32148c3178ea90e2908ce3eb82810b1646da10dc55f0c3e3e640468c3300c107b606d802b0fae00641ad80f701fe1c6c3a68a7d1aaa3e642ed8399026e04c40428061045a3e2c8fa837f055d03fe06d802b06b603dc8fd823301fe1804157826d15fe03ec1d08bd711a607b2108c5dd12c903fe015801901b61f5c6aa91b281ef00ac06d87d700320a0434e858b008603dc07f86010c063ba42af861f1f32112c1cc82b5051a16a207fc7d70d3a0a046aa8f990bb612e41cc813108f6239c03087751c5103de10d91b281b700ac00c80db0fa61a8c2b280ff01ee230c300884a81ff0844301914c81ef03dc015801901b61a8c3e987ad1dfa159411a884b0c02180c77480ff0d46314c11e82410f1a1e3c16088ce846b1f4c42586010c0608d438e81311cd2056c1cd40f78056006406d86a30fa6159407b884b0c060846442887b082503de015801901b61a8c3e987ad0aca08cc42586011dd203dc07fc37d022239a207bc6a318a608f412087430f19036e01580db01ee) (q (ReplayFast.packedGroup 6 0x21ce4dd8d3f12e51eae2c880d110e60324740807b121601dc830804303ba0c941b686650f7e1f0c3d586d50e1641345428c4b0cca472459a875721b921ce0308a710f850cc6040841280f70cc43e4807b06661e6c682486b8b5e278203dcb0100f62b240688d79197101ee03d833116021f1c4328a710e3d219692c8a568f83163c2c885210e9d01ee580833107a6017c3d38b2880f30ccc3cd867280ef01ec03c8077001919ce68189e087831b9c1e087b487671b943d942af8e063832039c5650d4e136201dc2ef0d4e300201ac1ff174d00463518799096d0036157803b1d6601cc548800d001e004425a879b1f9e00d4894884507650abe25a82af00763acc1b98dd905f60dec6ea833f124e0ffc3cc8a77125d0abe493803b1d6601cc54884b50022003c00680351c861e6408d811910ca056446081a10f9a03dc5da8672807701cc548800d001e004425a879b1f9e00ec01a85bf0b76437c58b87c080e712d43cd8fcf055e437c43980730b6e16fc3e08eb30f921f5c75e892710cb30d4008800f001a00d47218119019e02bc6ec808586823c4a039c873055e437c3aa84b5186a0044007800d006a390c03987ad0f321e6c49787511f9e126c39685b70b7e1f04759811b023221140678181124e104c6ec866f15d207fc4628adb10d6219434f808517f121ce15790df0eaa12d461a88730f363f3c2db85bf0f823acc2c8858f021a3fec7ef48738f4e12d2157c75510e630d425a800f0022003401d80351a521e643d4879b0f4e15ac15780070b22395c308810d0c5121ce3aa84b5186a1e646948873124e0abc3e5800717b921ce008800f001a12d461a8d2910e61e644978755082e2a248298dd495130044007800d006a1aa45444c35896a1e6402a8bdc962f1a8c73644b5896a1e8c58b834d124d2c5e19f800f0022003401a8e4306a221ac1a983471d66376408c8b17006e033c1184a8f8b161f5c5478df49833016c133876292571c1c7aa48398ae620e23c1c0dd0aa912de0208c5306f612dc03f807d1dd21e0c7a8892b049902160428083048503b6020836f01de03b460c803a98670da47bc4c0d81a23b0a4a4c303181a25242da896f1aae279a4a4c95d1aae2522606c9711aae27da5fdcee919e218925e1c53f09b10a063eb8280977b148455f4b8782f6046a5b2c5bb12bd0e9e1d483a6960b26f44ac8b51134d2b7e2dd895693c72e1c4f14885873e0e640ba8884926b0fcc1cc891b88024682458ccf323060cea431ca03141a1b7c503485d96122782425c9f10eef273c3a6c5bf12ad0bc604082f08c1b2dc492487b489ff3994773839a892f3e541cd413b89fe04ec24b899115e2265a27fc9af13522bc44d5449789fe3c7c09d8497137e2bc44e245ab931e26f42aac3ff0aa1150e1ff89ba89ff25744ad8af112c112669168060892f0d5c6a3444383fe12b2207c4970932292a1eac6410f2d09c674080cf07c6120c2cb423982f6183a11bc30910b908ae0208375185a136467384a71fa507c6125824905d207c2082c4a708f61352075c06115922fea01cc04106ea30b41778ff9084601cc0c78039053a0a3c14d8ce7045500e6020803705de0dd47fc8423041203ac0c7806103e2041401c84a708f6135411b840f089e05e40ae8112846f1ddc5dc410586ea02fc5e140eb80ba017c2b081f1090a1c7413884d480b30dd40208935049500de01b83750082046458b8c9110f6033c060818f01d608dc082823900b20f5402c8237006e21ec0c7804106ea0464067869515be30b40088e8687ab2ef477484d70ad614743b9806080b300dc020837502320304075887b031e08dc0828239019e2c5c5de803710f601041ba811901822c5c64880cf00b203ac11b818f020a08e401d84a71dd2062c6cc81e300c215842d542398b5a12945b2423781d600dc7df82371922010434a84ab09b2155403081e305d2108a11bc081006e21ec0c78375008208dc3548c531096110c8308c34846f00dc02083750232033c58b8a3881d7016402080eb19e21a8435386950d5203cc0e8ca0d140a280c07dcaf7141103ae01b887b031e01041ba811901822c5c30781051f8201041ba803710f6063c0828b170c1e324407580fa820b07647f1800e81f701041ba803702320304067879d01f61aa4079886281f7366474340eb8c1e005c3ce879b0c1a03cc0c58ff11ad9016601b887b031e01041ba81190182033c6488b1707ba246c02c80fb020a03ac82c8060820b1294251860e81f703ec01b804106ea046406080cf1922246c02c887b031e128c00882e3094a2c5c082807503a228e2082c04106ea00dc08c80c1019e324448d8059094a2c5c43d818f0946004417183dd11621f2c51c40fb80820dd401b81190182033c648891b00b20f7458b85ad01d601840f182e9177a108a075c47709ae134c35385551faa1f0a01bc375008203ac07d86a10d5203cc6068b1901da324411c83dd123600dc2528b05064a04140f1823700c2111423b83d509fe134a11ccc3304720f5660680ef01da03ac07d86a901e6324409e83750082150c17182c304860f540ec8061006e11dc2778fda8a87390c20a84a9078e0e7c133826f00c200dc23b8c94847330cc07d86a901d630343508b1901de03b4353837500821c6c64c803718ce0764872823907d63f8c72191fb21de) (ReplayFast.packedGroup 6 0x11ec2e546518336189a2c0c7910f661604323456b88f601da138c2b91f8907c60c585b91465062e3cc8d790f32289c2c78a090316194450f8631224d062e3cc8a271632265c0f889c5141208a47bb818b0fc23ac43d681ff06f625f20c5ca09114a163c0c587990212295c2b542298b2202bc0428a350f92001a0f8ca090b1e08a40f8848109121e6c0c589d90f32289c4fd8b19114a01841388e85145a4724588427186021d8414d81e5051e01dc77d901684531e6c4fd82710b1e062c4ec8799144e28240148651143e1c6c6e082288d5f1e6c1bc819b108a2e1c69a4575819e0dcc0238b67148a1e6c45484891cfe463419441f184e207c40c589d90b161e6c8fb41a59c560692138c7cb1b3107c63cd89fb0f32289c50f8631031627640f88b0f0e4e28242c782298052327c73d41f18d5e28220d2cc9f1cf61b2a0c5c27114121e6402a88a506f234a450f8b19132e289c3188579097a03f449e88fd116e0bec3cb8b4712fa230414086a90f361f2c50a89fb146a0acc2b9857516ba368c0c586f30ff5062e020899701fa23f445b880b0fda02f40d2831b03e2062c90888750452313a6d1c1c1038e108c3f682e920721fea5a3c2fb0c620d0c5a34271941209c44e2879900aa2c642c88997015e021233ac34905f619d2467cb1900a909c651a879904e2233c4cb42718f3209c46bc48cf9af227141a082fb141216446d080af119d36860848591019a08ea6ccc0071411363e1dd83149af3015450446af91061aba639c58f0b223fdc241874e96cb1e6c8dc866500aa220c5568b65002235e25b2c79b237231cc5b24d8d9b42284249fc8830d4a1f4c3d6893f066531ce44186a50f320ccc084910b0e6a31cc50885910fa62ab405787ad13820dc40428f5298e71e6439a8883155a270470c87990e6a220c1998c73082e166430986a5096e16ec4ae4d798f3231ce2db80fe91070ccc084871b21720ccc441893f86f60dc47d8488386661e6449f810911061e6c63987ad1af21f82397c109121e29ac5ec872e9af3163c2c884831fee11e43a780a91bea01dc174804103af075c1264c73821229ac61cc58f08d23232518c5bb0421220e3d6888302120ccc49f87e120c20c9c24c80c914b201da49fc883066616442c787ad22ae3fdc0548a31245a418449f847d00ed28c6199858f02121e643eb846914d6319481680db81b61ed2441c1090666163c234902d021229ac603472f944604242bc8a351456442c5188b390e5e220c3ab854f08a920c61a2895886472b5c340410982120cca0d0c15d05360c8c1f3410998e61e6c08481a10b1e16440668d8d143a11a46bc87c9142627e43cc8bd90b6e191c4eb86d51061042603d8fb10f3604243e38c39143e18cc03d89971af21f244fd8799144e47245d689d915c23e543e186d517121af44be84dd21ce176261cc1a106b7163c2c880cd1b19068603d8fb0821335e43e4835b00f61f1c2c7859108d23fdc09881371bea06846c687990212363c3cd8c391672415a6c7d04d0dae3c5c17b41098b2201ec2c78ff71bea041c0848d790f9204dc1ad813103421e6c7774d8d89122b247cb4d79800e0cca6bac5b513e10b0e1618212806b19944c289671b4e0ffc01a476b8ed627226b3c01b1299278e5bd89728ba317444f14d579d72485c4c24d5580aa27826a4c1d512d134fe917898a9a7727dc5aa89f89a73246c4d189f312aa262c70189b897ab07544d24b3d80fe01f43a947c7967a1f1c3df8bd51f463b2437e8fe91e3e1e643cd8bd90b22006442e87969a6702b403b4d2d83361f642274aa78d322a9a4bdc97b0dbe25da692c4810cc1348e1ee8d178fa21f12688c53b181132de1f28cb699ef005c67b4d0f8cb2335e23f80608e331a7438c8cd707ca33ba684c17d0c1d252665689489a0b1f3461087c50ac60f8a681c0c500ed1c6638c91d6898f131c80d4cf38a82183a677c3731f6533b637d8d2c85e7112422782b905e5335e34e80ea99ab196432d8489090207940ed806119a739c403b4ccf8cb2196c3b688e71997302429d86cc99931d043a1800c998f3d8c6fb472f8e5e463c3ab433180fe0cc2660c6cd0a761b423d5c17d001915ae5ca85190e2a38aa25dc7ab15c20f8a0d1c0410d52424461c8015034601fc25d856a93ab27644ee89d315ee2752209c39f073205d42094cb797de1ef2659c33313c132be7e585911b6a031e063807699533e641cd4b8185f62e0253ecf0114fa01da06dc3bb01b51326137839e873b1f6426442f585ea01f41ce4ca5a05228da651ce3b22a132866508963189634a44ed879d1c4105b60b686269943312c6948c9d8f3a38ea64cc65b0cb207a424480608997132c8f24c139ba2258c71389ec850b0a144f68231182646f44ef4285850a08c460985c9237a2732142c9db0b62170c14289fc992b10341cc4c918e921d2c0064c679ece0afc628c40d0019312e3ce8c10986b1f440c98f4508912fe63958a3297bb1a3c1778244976b29c424cc36919d63eb424c4bab8a421652095c12b0bbd2e9e37f85630f092bd67cc840d08952b5e3a3874500192a464d589c116a22572457c7b7146d225e457889680e701040394a8997563952107c1b9041d03b625280ec950b1a8435a492f805e00c4256492786ea2b5a462c6a115e921de1b68876918327644b08c5312f9)))) (q (q (ReplayFast.packedGroup 6 0x4ce0998076817f02fc03b40c3818601da060c0c100ed036609c8076815302a403b4095812a01da00ac01501b104f600a813c8057003c38186d5005604ac11a879b0592283434f82f30b16133a179c2f30502133e4c68a5113750d664f08d7512ad0bce42189e08593307c3d991d8846b00ac00787071d0a1c0c36a8caf0b221f040ae84c9046a2832142c18b12c104ae1ac8d290daa003c0158703050a0bcc1ac82c902561f5c349833f131a119e17d842792e629dc50242c9933628ac164898085e70bcc2678467050a3a1438286fb084e1742179c6fb099e011c1f982850056003c3838e850e0a1c0c36a818b032a0de42b582f30bf622fc22482cb02ba38e47498f6e8bf71f5c5ea42f386f23e643d282f28ad70a1426784670b162fc2267c46707e60a14015869d099e470c2b5858b0f3638022b5c69d07e60a14015800f0df6133c78f90ab1349133e74287051f3230941cd8d41025a15aa233cd2906b31bec3828e85050a109c0078358884f1f5c1c9c19911310d6650089cf0b6e376a142c7030daa1bec007802b0a86154c14289c1130a25ac164c2fb222d0a163bf8a51006a264a138c26d059108d64c68b7113490726656894f069e25aa062c1e1037d00ae01588b5001e1bec36a81c8805700ac45a87050dd63b5c3838e850df62e341b68c1d1b362d841938657031a03143a787d700ee0e7c1cd86c718ce1e6c23384a31a55086e1b681c9940a28244b989bb0e5a2dba056c72d140900ae3838e850e0a1c0c37d86d500563b4c32b90871b3622d43cd80ad1f5a40140c687d7204d06362278271089104ae60f87b2815b035c3cd87b5074633bc8188f0b046900ae45a879b001e3a1437d86d5067e0dcc1b68ecb0f521e9c0159259141202b42a28bfb0c4a18bc67b8b63031a184206bd18b145502b62138a0480571c0c48d86d5240e39d44d68a910b6e245c11f8d29173d003e742800f015a035c0959259005504ae3cc80d7815a1bec00787071d0a1c1436a80d7025603cc0e4925909961ad4802901c839328a45198a170e5a245c4f69087090e2d6c4ed412b815a003c3ce8a391482121c1ac40d78e06003c50c8a37099e02b492c8e84815b0724420800f01ae269c05681d481af04ac74288a510821bec05683930ba644fa056c12b015a210406b81db041206fc363920e81af210409580d719a63a120e4c799015904ae09580ad0e06072410d8799146d086e36a87031082003c83741c98f322662095c0ad0f42003c64b40ad8e06003c4208e85015a04ac87686d50f663c145b88e310c4504ae4528db6815b1c0c37d88410daa02b451a89af16e2265a056c703001e210474280ad114a04aa056c703001e210436a81c91a5232c43cd8cc3015a477c88840ad815a473a0e4c703001e2104095c05513da28dc4d88a171b562662056c72d1a522dc43118b5b130d003e7428013001e02b469488a5194502b600780130df6086c095833f001e004c05680f30e062104742813f0daa0a1451b8901117625044d889ed145227f40e4872d0ada26647bc897f059e116c3ac821d14b61ecc3fd866f0cd616245678e2f0ff21fb424f859f0f26292409180a4859f0b3c3ac4285801e004c38188411d0a1c1c382861321d602ac36a87b31e16116c5b882850bda26dc4c4900518210a1609f828515b217ec2d989208bf716cc6e5428593be26e44c5900522e504ae0078013182e04ac3d189fc82571b5437d87031d0a04fc4208013015a003c09580310436184c2b685b3146e22ec4a089b11452072439689991e16271c0cc8203050a16c452d845b0ff2216c3ab803f093e168c60880dd01960dac08b4285928222ec2fe85fb00de251a10dca6713d5003e74291bd0bfe003c2ed84f9025f04bc03b412b9082004c09541539daa340c193412b97661e8c4d8400f802602b438388411d0a1c1438186fb0daa46f42ff924d1ec61b1c2ed800f0e9e055c0a986290fba086c142873903c22cb40954739837e44ec161873911350a160ed9242843718a43ee90050c4e15142b4812b06ea31d2095d13f0256405a106c5890f6d04ae0958427135504ae00d8eb712cd02b637d8013108202b4095821b09ee1b1c142879d04190e4e6b3894a841b003c10681bf03c2076c8cf428584361c1c7b1421b815a086c9268df7001d086e1358392825702b4742924d043604ac43a421b8e0e49340568f630d8e003c106858f0cae06fa056c8411d0a02b466980d789f2120409a40ad802602b403b84f904360a12056ce8500261c0c42086d5025e176c30185ff01ae031405680f9032e057c1d188a90f6a28da454c5ff0f6a289a06bc22f01ae22a42d99189133122a64d08b711311035e4c58b711345004e38380d7002632bc19940d79d0a22a406b879924b20152454c7070e0a1d3c2c8833290eb00347ce839281af3a142ed85ff0f32015445285911d0a056492688410e0a1c0c37d86d501ae34a42b4862f0fae18344cd8f231309183648d860d2221210642088750665210642088a90c0618047428131001a177c13690150bfe1c0c4608a37144f27fc2d98d72915321d445488411d0a1b543da8131144e05f41d188c7001a2b3451c4a2787460e6a460c6d50d8e301c1cf48759d0a04c443a48a98e063a140988a19146e17144f788758bbe1b1c80a8590908b231c26490728b97) (q (ReplayFast.packedGroup 6 0x1a442bc88c10f3201543bf48c18f3222d402a898d140e302c4dd489b86662832348cd29196508f60c587b30f361b6411e4427842e042434887cb13760d542a182fb0f32109a348c109042e273c349879905f60d0c1bc8543084d192e3e487390b1e192c34848998f92163c3df8b370a420f8a44ac799239122061d887f2908b1cfc36648439a0634ca25cc4b9118e176c2ef8539001912e609b8a80831b0f740c68324845327141998229050a28543cd84b8882302f400084108a07364402a858f1382015458c9259129e03842df89b5090611e4030859100ee140c0ee899d10863a7479f83251da607240fa829700520912281c5031dae225409888450735140e290851911023b6c28148959dae0184740906104c6253c4b581c9126a038444a4881890612244da8bad137d218e24d89b490870cfc1b98e9d129d0f964218ac901a20f94761484390c6210c56948638b2a210e244916690832c046068ac88f4b0794123477fa39225cc4dd82d72126281a2a9caf7140900d64c289930efe00d21bfc37f0aa51e3e03086250a3a163a3bcc3a307620e641fb4753930e34fc4b345b98326003225aca1d18fa287a166c343069e252a13bc01b130904663e987ac80231ebc08c861f0ea616e425a877904ee0b3444c87a517c632ac3c788410cea25ec3cd80108f1f1d4c25a88c08ea71ebc2dc81191086187a25ac7af0232187c65584b50fa622042dd899e896b1ebc08c861f19560b3444c80fd0b721b543cd84b50ea6216a25ac6a30aca1e3c3d68f4317f5129687e8ae28233218c3d140ed894a12a402080ed0232046c060819103b22b1c25a48638f4a0d345f142cd8f4a2f8c3d782cd115a187a166c99f059a16e45ec87af0936218c5a1897b127e22042dd8b650ef22eb413b47a58f5e226c30f899f0f5e226c30f8cab155a25ec3d28899059a16e45ec922e8f4b268442087af1136187c65582cd22521e6c3bc8aad10b625ec3d2844381c2110a4d0c7af1136187c655836d1342224444c49a199561ebc44d861f13421e6c42d84bd134e16fc3bc49a795061a942ba49a18f5e226c30f85b91085267e3cd885a92d3129423c8e46913725a444087a30b8a174c44d87791632267a4b4c6d5195625a43d789a113471f6417789a292d325a444c49a38aca3d1a4b4c9a312d10b362dc82cc934732ac3ec88890f5e268436a8cab0fb2066c17789271f1a39640be800d1fba158c3d18fad133f0d1c42045b98f5e16e43cc861e8b7316e44568be291832c643bc45b98b7232ac46086d50fb2268c177878f0aca22642de899e93471ebc4d0c7a50f4516e62dc899e918323044cfc79d10b52306655868d1181181e3028607001916e62dc8880932f2b5c03a86808ea716ec440449f8ab6136224ec60b0c12003219dc787190a1d4a166ca1b0dbe289213bc7a10f5e0b341bd8276859b25ec3d7861f14360b340ff837906e621044df8af91d610b363d7861f04ef210c655879904ee03dc82642778f36216c6558799110209dc55680110b6e226213bc85b0f5e286c5ec8931115623c450e8cab0f4a25ec13b81ff11222b8c4df8af9093e127459d8f8f06760c1c3f480e70fda292452e82cd0295260e0ea83f6918316f444c41018fb22b5c08088c092d317543bc494d8fb2181430388c195ae0034173878687ab0c141ea48bf83b22f72454cad70f11220650786df14251e9644087a50c3e0d444bd485b93f21b7c4fa47a59152216c3d28a6b22521e642ba8842915322044bd83431081226e4f486df13c922664eb86df13a522064c088810686266a440c98110b61e9453583510c3e44a42ba89dd13de1e6c8c2485b90b626041a489c890b725ec42d8349137d216e4bd86df0692270a421c05510c521065bc89908f4b1e944c0834f12c91e964bd834f0ef3257c36f895a8d8f0bb403046b5936626745288b191305188e4c183f713623c7c91f45fb83361f64493459f8cb610c60f481e1195d0fde3cc8b1b0b3e10c431183f6886326ac2cf8969130607cc4ce8431129a0fdc694899f0b7e17ea218c59f07ee1ad46948431134d188e3cd8d291346267c2ba90808bf71e6c4d1459f87ee1e6c4d18d29133e188c840459b955a44a4218c0470d5d0fde3cd89a308620fdc4d387d30b361a9455680f70f5a26744a683711e1e260a2cdc43107ee269c3e9879b0f8e26cc4d5896903fe167c351859b0f5a267448d8881067e260c1b988b08b3f2c6c4d28591243a163a2cdc7d30d461eb419f81ff225221dc8c184ad13050fde3cd89a3135210c44d58b1b0ef2267c1fb896903fe2bb42dd859b0b3e253436385fa87ef1a8c30989a3046a0fda3bcc79b234517ee4d581ff133a246c1a4833a886326ac4d78eaf136626944d5872d16362fb43e489a713562cd42fd879b08611ce63e4858f0f7e2ef43dd46c7935218c48948eaf13661f2c57d92348d6b2c6c694879b2349188e4d285fb9356015446785fb07ce260c4d9899d0bfb358c04243e7914a0dec0848da10b1e16449078a5703420f9c0148297192609340208e2a8bf7032455689b31d5e1a7c694879b0b1642a2299c56900fe14cc7ae45d182ba295a2b5c8250409133e7428c98896f2ed472e42f383d2121480242c98b2236d40614235a25212da008c0f7002104e615d877881933d940844077819201da096c12d00ed) (ReplayFast.packedGroup 6 0x93c5b890f10daa1b44366858f21723442166c7d7067e1eb4694869f008e1abc16642778b260ccc1aa830b138a2dc437486d5137e36d413b801b0d3e196c6ab81db043509de1858aaf0382196c34f82768b270ccc142835507620bf43e985930be226fc34b87ad067e35922f8c28506660d542c983b105fa17c44b58343164917c618580f71aae35922c9c28506660ec417e8aad0b363594166c30b059a373a142c35507620a142c989bd0be2283c3f78bcd068625d43528a8310611fbe0e68aad12e917c614283550b2626f419986971a522a0c3cd91f88b270a141aa808707620bf41598b710f6e1b5428985930c8617c40e0802105122f6c67687ff1042137c10b8aad03a626ec0d48bbb1fed17c61d8833305fa36fa2c9c3b10f6e2dc428982b3050a1d5404382fd00221adc2c988ab1d6a178e2008df28b272dc400883b106660bf46df8b7107621edc5ae86b70a260acc04382fd0042071c32287ff0fe220bc40b924b0802344c81e80a3126916161a28d1e850b021c1d88b710f6e144c2c2923116ba2cfc50a8285116e17ac3ff87f1105e205c5f98401068a40f45578e4b126916161d887b716e2144c36a83330af2021c17e8585114e283c50a822109be1a7c3f745858f320ec45b886d506660bf41c385851a52137c34f879b1b3e236c2ca84890902164c29d865b197a32ec8a9459386660ec4694879b1b3e0bf45b886d511b616545f9811f1fed16161d887b70bd6021c50d88ab143e317c1108e351022209c1d88bf3080236bc81e8f3f0402080c12c433386661e641aa80870b0a27845018a051376164c2f1888112ad178e45189e10b161e6c34b885d21fe28222c9c7af183e2e6a2c2ca0506aa0ec417e8af70c621e5c4dd89e11412161455689728b0b07342c2831a86ab29441fc86d5207a093c1aa85930c8600442f188451aaa0ec417e8591015e0d0418b45e3882e0ec417e85791b56178c2f8884500a917c64398a0101ee255a2c9c3550eaa2cbc1fc8b07028e294428986d505fa37cc04383b106822aec55783170ffe070443786f70d6e00446b885930af2160c02a8d1d1409164e52882fd07f237cc5978513010e2c1c0a3834115761ffc557903d104206a40e9821700a221a41abcb2f07f22c1c0a38a510a26137c30985f086ab2cbc1fc8b07028e2944289903d05fa37cc04383b106aa007c04c87ff0ff61fdc410882f101620442c9894f14a6252c5e68357017a160c092806b036a1e5a4a5c1a91296074a4a7c9eb0bc60a124a5cb2f028e0c2c1c38217202e302c49acbeb105b01ac092459394a22cbc28983f9160e051c17e8df3010e0ec481e8d6306ab0c5c18d835506ae00840d482850ffe294c2c94087905a24640438ada91d724942df8908905b23ac057882c91d723ac4a0806700ca018c026804900960ec417e83170636070449a893d068624343cc8ccd15ee24c45b8869f173924d649a8aad09bd24d62cd8345121123ae1d882fd105a02bc91f482d905a164449048db815e0c6c0e08300905b2e6c2bc8929105a0ccc4a0482d87620bf44168583247d20b641682fd0762236c059923e91b70bf43cb8b7100ca018c02488db102a20ac09281b51db9236e17e879700960ec440f81ad068e2f320d6c645035920b65b8806500c601241d882fd06ba100418b903d160e02cc2c181250f2e205c41681b491830edc006489b81b20e7a3bfc13714f51bae34780f28d2306746994685881645d427891b28a7714ec18046739bee183c2ec45939042074a2a9c29b02ba018229dc1db03ca018409785da84c31d0c3668261201513ee3cc81d0884f1e6402a8359941202b402a8a030aa62832056c79b015a0ccc1ac436192c227145a889fa847b157c24284da815b02b434e823d084e1e6409580550cb61964242847b0dd604f43b6836101023022213c799015a08f434e812b00aa196c32c88e7090a11ec09e40ad8f3602b481380ad0d3a13ec1998593097a14ec4ba8427131d164e649870311ce196466586d08a770ccc33940ad8d3a1f2446d80ac89f71c6436491448643077c030431f8b22163c0668a571f25086e0618590827b1b34368853b09f502b609e87bb0f3204f42c985590abe1eb408780ad00aa34a42c7859108f202bc3b590550436021401a421ba4b20c7c190807700c207e428a9157228e0b0c62341f999be1d42056c10f14121e6405685930a8a26ec4b982d70eb904f6087813d22da1b543cc81f904360dfc6328a510ed5086e3cd800704361a145ec864b006a217421b4007800e015210dcf1d07ed07e6087812b047a00d454f801b07ed04f636a85930abe1eb4087879906fa07e406b8d2900aa086a06bc6d50e361c9402d829d05260a7c19580d707322214209839f219a23ac03e80a91e4e04f206bc3f701ae3c2c3b545938c4a1eb4348859300851a4667881118f321e6c774410f8d461f4c2b2877f021e017c2908c20821f1dfc08786910d461f4c3d685651cd218940888191032e33c458b800d08c22c0c38e84908eff1f4c2b286a30f5a1a4473c8593822218ba087c6910d461f4c3d685650efe164c0878e788eff1f4c351879b0f321a443d685650efe2c5c08785908eff39ac040853f1fb11a462b287d30d46010c3cc879b17f508f6348857911361a443bf85790d3a1e642c580551bba08f4500477f8316))) (q (q (ReplayFast.packedGroup 6 0x17c448488cf1b420f9c7ca87b90b220c7c53080c28be310444928285128224a42ea810900d21f242f1c5bb125917561448285063625022c9c80515ee24f2208c2850f362502144c285051110163868abf1691100e2ca848907c60caa1c7c2ef071d0eb6020837503363054777817b11110e3e1ba8f50850b0a143d1435f825a01821aec591062703347e54285850a0d3448c4285850a24742ea85c9121224841a38b1912210a160eb890d068e0d4c4888037121107c6570849883af075c142893d03e2018c032804b00ce01240268d5919990a161898919050a244403180650096019c024804d03e233341a181ff06ba44a43cd8909124a0384256435d923a37242df85b71212166c49642858626246410b8357123a011c142879b0d5e23aa1abc36d11210c4e1a4831286370154494431387fe469a17fc6fb10890ab664987030cb21db428c916685131e644a04285925a16dc6e441f18f32075e75b8940838748cc74541b580ee16420d6c36b1a59053e0078b6d169d051e1b48b0a816b04c425c40a395c2018204ec6490f6a07041d1904e810f076c0f28cae80d71aa41bd88a50082030c0eb806080d3042c5f64003914a1c72000c00100d20ec400187b706163dcc67e84df050a0c6a000c3b104ee000c3db821700023934614400196e20ec43db8513013a0a24010808705fa1fc40d68817000101a613b800316e20ec43db8513013a0a2401081b5010e0bf448089c707f240f458381a9028e1ffc3f887f710de219c03587971aa601a410b835680d70a2432286b90ded000e13b81b50006240405a809d0042021c1d88b710f6e0a24289806b080240f40d480a3042e073475a86b9013a00845b883b10f6e144c14480870fee0bf4185879703aa354c6af40a396e20ec43db8513013a008404382fd035a01a43cb406b84ee06d451983b10f5e0bf41858387027e17ac0a38c29142e0e3419f87d903360fcc358400387621edc00183471851000e5b883b10f6e144c04e82890042021c17e87f1102e000c26f8217035a00063cb8069000206a4156838a80d302745b8828907621edc289808700421ffc41787fb103e1fc440b82fd03a62cfc92580a3024a01ac0b485f0800702740108b7107621edc2898289010e1fc440b87f7000602d417e830b0c261f640cd8285035a0bfc3cb8cf9124e0fcc81e8b070352028c6e5812500d2354a001c3b1013a06d417e830b0386000c50a814f16e60bfc1899240829f06d41858b7107621edc289809d0512008404382fd1b96053c9204003836a070c1858b7107621edc289809d051202d407e8021010e0bf46d582b30fe21fec3ff81ad101a20bc3cb8003167e10449204003903e0a240e98001000607c43fe40b5836a09dc1ae8a3312c2173405a435d86ba0e3c1af89570ba628021afc35d04ee137c5b886d5013a0704375865b071e0ec41ae87b706be0eb42f285cd12b10eb605a895286bf2dc400886b7071e0ec43db8513013a0a24010808705fa15e41a3831718521fc43ff880d105e104405acb7107621edc289809d0512008404382fd06be02d42e98dca871f09dc1ae8963142e0acc04e802116e20ec43db85130512021c3f8881717e636bc2c2435d84ee0d744b1834507620bf413b835d12c60c5c05b8be086bb184c1d887b7050a0d1c18dcc2905ff0bf4043809d00420ec43db8b710a2606b43cb82890c26164c18b4285813a2dc414483b10f6e144c01081b5010e0bf4499835d062e30a475a8593071d02c60cd855d190a1e3464383ac813b0bf41d8831b003e06d40438b710f6e144c0a780b10c86027417f87f11d6a205c3cb86b905090e3e5b882fd0f2e100435c903c85ff0bf42f1409d85fa0ec418d87b7029e2dc40578bcd04ee021c2c1809d080609fc6f9838f02d2049440a880b05fd100e04e8583029e144c057801f0fe2203417fc0bd06be36ea058c2fd07620c6c3db814f003e2f340588583013a0bfc1a280bc85ff0ec43db8b710a26021c17e8809101a20443f8827f1be60ab61c78405024902c617e83b106361edc0a78b710a26007c5e68277010e1e5c156835f016224045108e95200d0ab617e8b7100221adc1d8831b179a09dc18582ad236a2882156c3b10f6e053c5b88513003e021c17e8b5d05fe1fc43ff8817101a20bc20887ef249506d60da857907621edc5b885130442021c185882108060084156821706ba07546148d5e855b20842018b710dd20ec43db822118be0ab2410c27716e21b5437483b1036a15e417e8a0b1442236c6dd41b5810e09dc41688bb0eaa27b44a3882710222dcc1d887b716e20bf40e18821036a0c6a416c75516e21ba411083b118be1edc20181c3055b20840a38edd055a06a46c5882a904300845b886e907621edc289822118be021c17e87f10ffe06b440b8821105e1e5c0e982ad014606a486a47ef96e60ec43db8b7105fa160c0598797024a05a43f7440387621edc5b885130442317c04382fd179a0c6c1af801f029e1fc43ff8817101a20bc20881b58b0602cc3cb87ef080610140da88f68fdf40f4583882d036917c65f5903c855b0ec417e838d1dba0ab45f545938b06372a1aac9011176292a199c69b1dc906b61448fd703590b3624490c6850b0e2c1c781691af509de1d882fd0666359414282770fae0ccc2c983b1067e1eb41668401207a) (ReplayFast.packedGroup 6 0x75435a80db0112163a06dc6a30f361e6400c80810ab60cc410982dd1cca036c268847901b2098c796914681b7156c251853f01b21e2414e9146811b003c01486a30f361e6400c8c7300b6017c06d82ed0faa2ab402181d507ee3e643bf819f011a00342ad8bc30f19036e3cd87990032003c694809d00221ed41d1825d0cfa164204ec00f00521a8c084879b0f3200646948a2b144602744cd8b47130208d4903409d919e481a014c79b0f3200640078d290e5e1e643cd81090032003c694890f0e3629ac4418c7300be2f6404e8c652142036c3da82fb1f32163c2c884b908d200a423c80af1bea02a41bc82630f5a1de421982a103820c64326834312ed02763cc879b021200646948667119e28c2007c79b0f32006404e800f021204d40ef86d50e220a7c149829d20b607ac192832b0f520db463d84810b2507ae3cd90a503d60e7c13b83f683d71e6c85281eb16e20fda0f5cdfb0f321e6c44a818b0b2236d4054914703ea2a1c5348e7683bf04d404e830103be003c3cd87990032163c7fb84810152164209ac00f013a1e6c3cc80190b1e3fdc24491a881132f2c339400f813a1e6c3cc8019001e0c0409a80d314ea19cc278806103d603440f08089025e08e42ed41eb8f361e6400c809d001e04d453a867309e2034c180837300c207ac4c18fab026234245e94135813a003c18081e503d20a3c0ef829b14c6226c4c1409d8f3617d404e81350e82178c3394135813a17d43cd879900320adc2f186730bb21b2c09a85d316c5178e3cd87991c5a006215bc79b0f32006415b900b02622f4425c409d8f3202743458a1113a2283c6c68bac813b1e643cd89f713ea178c4ff885b237227e45ec85f51a7607fc4b88fe1155a027459f846b19760e8c12e824f08251a2e2f18e1100221e643cd8c39003119f66fa84b88beb178c3cc890f0f36199c2db89d48be31e6c3cc80190be2017c27885df1f562e543398cbd0a7a148454e8595149a02a22f8c79b0f3246cc205840d001a3cac27b92528bc71e6c3cc80190f8e04242c78e2b172a177c38587c0816b0f5c05a45d78f0201822e9c0171cf514ee92c85d286e714ec0f281db0472175c03080c71a65070e32c8489090204f432d87d30f361e6459e81c31f96164480a815906e5070e3cc829b052a22141cc840b067504f609e86cd1992070c3b08cc6847f1e6411f8cc88bab37942c745d38d2e1c7464c459380ee455c277c413219a0e62262c0f72252043a1b9cbb70c2218a211fc0470fa61e6c3e38727167a06441b984c5067e1ea4314879f008e1abc0c8860302fa05ec0bb811509fe0fdc913823f09de04ac66744efa2b22eb435644c583221f4c08d84c50f590dce0c887d306e645b408d84c58ed205ec3164457878e325218dc17719e50bd618189b0851326c45148b23144107ee060819d022d075e0fd820312f106360608326805f00bc3d1403187320ad4222402f86a200dc1b58b1912de16cc2e2897112ea066c01889811d7e25f4017879d0bfe25e43138af70abe13344bb4031833600dc1b587d11d7e0632017c03712e500b60eb802f120200b41a388d0805b00c40168456850b00ec9118ad683af00bc142402d805e240401688f50b821e744724033954e29e4802403191c200bc48088d5005a1e7447a402f805a1e6447a402d805e23943cd8901005a0bd447e402d805a309c464402d805a23b43d18347069a0d4446888d9119a00dc144402d8636075c018802d00662b8c576866f11f223c439386fb0f161e14165869b119a0d44112431b8a8a159446e802d006613142e484690b1e23820ebc2f503ad0a262e788dc83af0a2418d88d103ae240447e87d911da17142e988e108af2c64464441186d22b0c34d81e707b62a82144c1d7051223641a689008637075c480834705110bd601880331d490a260eb82858f4624020ebc02f0f362392017c02f11d101563e9802b14be1e142ae8c090d9500be01789010b7a237445c8031006634a4142402f83ae199402a802f05ea23f418d88c9000e241457b88f11a520a22003c7c9000d0c6e0eb80311632162c4688ab311b10bd602a8119067e0bd458c892f11a10bd62cc88c903da0a262df88dc83db1f4c02a85910aca39a40f6815904663952017c8ed0bea199402a802f0066168c3ca85b70b76237446482892252032447e8d29120a2bdc4784289806200bc46c83ff0679075e018803303ae0a1657688f083af075c480869d11ba16c44708b9911d1075e33287a101e623a2094c30515cd02260978d3280d31cd457484570d79019e1378267026604a4277806080cb01f420940638d4e3b92026c43d049609341048f7a809719f417a404980960124026806300ca019c0eb890d050a25041448ccd00d2251449480550baa0c6c48e86a91a5202242c9431b863610442df89248bab0c6c20885e312490226142894103ae2434556811912320dc4044431b85120a144a089090baa0c6a044c08912211756142894103ae24341bd8069128a018c032804b00ce01240268289199a17543d6868b0d3e164a2eac2851282075c4868069128a1044492806300ca012c0338049009a0a2466685d5155a1f5c49e892d15ee16dc6dc89308bab0a2414289411252233c4888919011301a44a283bb06820222034c289050a25040eb890d0baa24a4064810900d2)) (q (ReplayFast.packedGroup 6 0xdc408c4155800e25cc004810f00562c643cd91090012043c0158b19000e1ddc3cc8009021e00ac92c879b16fa408439385d482231a8c2b28b17180214fc088402b800e00242c880af005600240038799140628144dd898d155a2d1c4b9402b8f8e00ac506412993fe02144c5402b810a2632004c00900560ada01aca7100c100ae00485910f9222643dd87bf0ba2192a004c0090b221f243df8b150f75002669481290f361e64004869f116a335436a802b1c890026094879b0f3200244fb89fb137225c439683ff1af9002669487990252001c16181c9006a0dfc50282dd03161cb462182f703ae07fc4b588870012055217bcab310c619ba16ecd29000e1dda0e4c1291a5249642ba85911f96072402f8d2703d2120476c832500ee0fdc48d8291018a0c0c0fa8334858734a409480070f4e1ea4161916d0eed0b0e19f8799000e00d42a184668253001c3cc873902520cfc3d4836d06ee0de41618a050f36001c694897303fe1ddc4e689552262262c01e82fb066a0fcc16e81c104450b763cc865f0cb6122401587750e410b0e39c82b7800e13ea094c739000e04a427d428f8f32001c50241298252085c69480470d5e34a4003879b109509de2448f988253001c4b987d70f5a001c39c87990d3e0742016c02d02510126024835484d3012475a42618092396a12ec049074d08fe0168049081d08d602486208453012464542138092251a0fcc04914b907b60168b5283d700b40248c4883bf01243f541a58092291a0aac02d00921df20a7c04921fd04f60248536827701241e24135805a3a5a004c0490011042601680490e6d03de024802d1ef9036e0248cd881af00b46d240d3805a354a064c02d151502d60248dca800b00b400240a9805a1fa204ec02d0fd9023601687e6811300b40248a4880df0124016806e80d701243f8405180921ffa014c04900a1006e02487fa803301243fc401380921fda007c02d0fc9001e3cd87990032003c2c8858f00263fdc8ab8137000e1b543e0829f053a0a4c1cc801b173236d454780a9200606fa00dc58f08d224fc161914701b211e464640078f361e6400c800f0b1e004c7fb84690b22001c85c8a8f005224fc00d810f22b60044646402982aa36d47e587610151006e00988950f361e6400c800f0b1e11a40038667127e1dac134904d01920bdc6328af7175a02344ec40138f361e6400c800f0b2202bc2c780070052004c00d809d18ca0bec0358b95011238ac1fb82810ed60d046a3406b8026003c01487990f36493400c858f000e1484392829f00d61d4436282c722c6483a035c00f00521e6400380130f3600642c785210e4a0a6414f86d5003602746328591034a327c140806b1bea12e4306409d8f361e6400c858f24b20dc404e85211ada3b4a04ec3710f361e6400c9259005249342c880072172034c5ca887700ee13c40ec90611db207e41f6401b8026003c01487990f36493400c858f0b22001c00d9259013a034c5ca807709e201840ee81f90a2902763cc852100c20a7c14e832506da035a00dc013001e00a43cc879b249a00642c78591000e319400d83f718ee0034136901501121484030829f029e458c79382c718fd02263cc879b249a006463b800d04da00a42c8800701a62e548608ed10d0a1b3427884ff0aa607e40544013801e00a43cc879b249a00642c785911a52004c5cc848919aa0c042cf804711ce154c36687511da20fdc78f801b21561abc01a40298f361e6400c858f0052004c5cc8db5091233b466a859f11ce04f2014c79b0f32006401480f70d4a04640f6837111fd00a63cd87990032163c01488a5098a08fc6f240298f361e6400c858f249a39ac0218b1711fe38ac92c8df71992336a007c79b0f3200640078d2900522b8404e88cf016a022406d858f0b2211e4068807700c2200c13281dd04c240ca06dc90f1462199a044c79b0f32006400786a9013a0dc43d6808900522b8405a87e1119e34a42c7859108f2034403b80611006099451d851524760fdc48d872703ea0c0c19a833d0a060d2c4aa895b12ba18c433885a11a2502d64329166813b0124044879b0f3200640078ae1005234a404e80db0f8e164405a80af1e3e246c90083e709ee355c6fa85db0c1e0cdc19a908d1a7204ec0b0923d2239036e04e80890f361e6400c800f1a52036c48787e10cce314c51840db8f321e6c00c800f1a52022404e80db0d5208d490385fd07d1036e354898b131e319411a909c8193294c114409d81121e6c3cc8019001e2b840148d290b2202bc04e80c9016a00d41fb879922b21ab45a38d48816b02d42eb40c998ca4154042876a813b1e6c3cc80190b22022401487c703aa0fdc15b8cc9026e3d6427f40898f361e6400c800f15c200a469480c9011202740ea83f71f3216442f884b9225237d204ec0c90f321e6c00c800f1a5200a455680891b5a1aa42c785910be248041fb84f70802130c13b8041222102263cd87990032003c570849901921e643cd8019001e34a41b688910cce233c108802901120fdc82a87991d3a0d3c4bc897715ee25f2044c79b0f3200641b68891019234a42f84029801e00a40448357001e0224046c79b0f320064639805f0b1e16447fb847922ae02a476b826303ba13ba044c79b0f3200640078d29013a004401486a318e6042404682352252) (ReplayFast.packedGroup 6 0x3ce8e487c70f9e1c9c1778375187e2afc62b80f314090dde8e487c70f9e1c9c1bb848f05de0dd461f8abf18ae03cc5034377a3921f1c33d87cf042e0ddc38987c507ba0f347a984df02cd0dde1ef80611a2a3a9c4ca40ffa3921f1c33d819b1d7e172407f437385de39621b8c5e907650db604e885286c3025c19b4359801a15743028f4886af00540ce435595121474299413382660e6a054c0a91c390af615e893886973544224411988c61962059c0b3017204621a1c0050ad50c6618c876507ba41947b28cb086331d947b28d45196206f452043039f922afa0dec1bd051e1d947b2904106320c0c4d241bd851e1d947b287c30b2241041d180af037a075431141bd86ea342c7b287c30b1e164421e8abf08fa122428c80c30da21db40de82450f3a1aaa18cc31906830be411d8ae1157d0c663b281d485f3033417c4303914a483c11d84f1157d0c06353856109b50be61ba8c3a849308546f787430d9905ce3d08c9b147230c457f416b8956127a08dc16b02e6046a11cc249052a092a0b8ccf10472183c0b8811a859f1ccc16742f78e6202220c8c1911e7a0452178ce510912126216ec34f14ed0b0e1a78e9c856f2afc68b42a782fa3cba14cc6d7137d0a3e4528a56850327d44dc897110c227e2119d1bf20a10896067836f03ce0ca2111cc21218e0bc42b34159891205620f7c2990f49075e02d8a3f052a2a820e8c0d1159601820e4c1a10cc1070e066815e834718e439686690a5633420c5c18b0c721cb43d98ae90f461af4283852b16aa1ed423587590eae185413e8419043a130442f418b8e5a1d641538b5481e3225407841598e1e198a0aac1d9028d04ae76b88c68223054405a410f945e0d1c4ca410380221eca078cbf9145d02b651b8b3f1441021e0788d3280f71b9c372801280f3215c1da802880ab33e4890897e8057003403a82bf0189003e0f08e4e801306140c18ab70025001e003800f141a00240038a010056001c4dd807900aa001c2fe898c80ab2c640048087000e0154003895680ab16ec500402b800e1e6c4f88007001228044358007001228043cd8d9f001e001c506800914021e645028d2914062bdc504912915bd003e003800f05f60c0c1fb807b1319003e3e3879b000e00243cc8055001e21743cb8103204e21744f8811101ba1e5c695810f015a33fc01541118b5616bc4db83ff1535043e1bd81a282071e6c00389f1000e1e64502807b0206002400387990c62280c45a8719091626b2081c3f70f36001c3cc89bb021e2524318812a801f01543cd80090f32003c03d8b19021e040c58289f2821f2a444fb410382061f1c03d83f70f362c641b0810f0e5a124c5ad85b70daa25543e1834b0746370a087c7c71a5212ea081c0071375003e02a879b000e27c43cd800700121e640878797001e0ffc67189bd0c6216dc4df8d291369003e3cd8007001233d43cc810f0f2e15e408188a71422263c4de85ab02b201c41a081f301ca202474c800f171e0c641dc80bc82071e5c3d081550222040c2aa889282231e5c004879b000e33d43cc8111140a056631e863b011a039484185a282ab1e6484f8d29214504460888341137504460388579066e03944dd88091d3203ec05e8319140a29dc007410f931a27c44dd85430b3a154207dc3b90a1901563e3879b000e00243cc87cb01f601547b28b1f23ba27c4504889516121e440878a01140a281c2db86d7198a2f1c0fe8454821f286c17c8a1d096a0de486589d30f5a1aa44bb40fb8f96100456283f680ab1e5c3cc914e8013001c3cc810f00121f1c3b28b27112a2f6402a828113c62812004c79b000e03ec0048217008e05544254009800e043c3eb879900120de4894869303a1002607d8217021e0024003879b0f32010c1ac87d70d4615944488b17022208cc29e84410c5903ee147810f0f36001c4f88a0d12e60a044e780fb0d3e162c3a640fb94062ab407d41558d5e043e1478055000e1e6c4dd89f10a86043c3e48155131a07cc4b98c5300e2255a0aac007021e1f243cd800910ba1e64364807b1d8e222c1fb410f800e26ec451828f00aa1e6c004885d141a04f44c6810f1412109c57b812b916a280a087c7d30d4629940874119811a004a043c79b000e27c202ac0090f36001c4f88007139e16c44f0403d80de004a015ca1b137e25dc0f98990801300240158697007a000c1ae86590ec2120410d403d807a0554004802b0d2e046419f8d290fa6001c3cd804506fa335438e8591010e05740ac862f1ebe15743bd8611048e31140fa891b116100f60aa802b1a5200243cd859b224a001c015828f00122ab401e89730d2e046419f81ee807b0024556840107ee01541478155005634a43cd803d132a18e43a9403d80122ab42cd828f00561a5c08c833f1a521e6c01e89cd12a2110c4b6403d80122ab420083f700aa0fcc3e9859b051e00ac34b8119067e1e6c095895512e200f40ff8223044a07041658591117a2a82095c49b23a616fc5a1863912bd01560aa800900561a5c003879900aa04ac67688e703850556015853b001100ae0038799140a0024015818b02aa21dc35181c9000e273a0e4c0090056062c0aa836d03ae0c940e08b190f3607244fa8dc71579075e92c80090fa6001c3cd8fad07b2365c3c78035032610ec7c686108393001c3a6418b8d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec2b3850d0d5a2a9c38846e385ea1b2475d86e185f613d236bc6830a551b2609081670c67132c694859289cb13742ec412189ca0bec36a86430c1e04841fb8b0109e9127e1cf88c7093d14ae5df837689cb1b2437086d7000e0ddc09085370dc6139447d856f0ae2001c1bb85370a86080404e882b1cc22a5c2958ae889cb15bc2b886330dc6150c47d8201013a1392370c5370c661e5a36bc6c90af20ea63ce84c4824314dc36483a902411ac63e787ba875f0ebc009467b880219ec29e43a98c66344c2b681858f3a13fa090c6d50a6e1b5c37086e30c86183c35786c90dee18cc2b3854306ee001c200879702420c2c41f853d16fa1c6438980d701a620d400983a9030a1ac41c5471384aa1c4a38ccc4302690486319800b197e10043cb86e30dc2150c27a8bbf0ad61c64069801f00260ebc5f987f307160484277825311f62bbc0fa823f0a060e3c35947198c6609540e38713840206da388c5c30a051bde1c382f48d93190c30786af09f63514321860f09f61b5436486d98b221bac36c858e8dd717648f581428db335745e591150bb51b263e183a316021ad62c880af0d6713d43398f10807b14f431986430ace150c570858f0a0638ac2ec84f90c120034151879d06ee38942fa8673083a06140c1803c8d63107c12982da8533271414c89c28d5f14dc29a86d702cd1ab629b86d90a691aae44685fb00a90d261a683490ad51aa629b860b9a3a0dda2efc6010bb10ece34483b280671a1c01940679276019a0c5c6d90315053602d814c8287177c0a145db8bb6050a097c12f028513ce2798142826304c40a14137826e050a276c4ed0285182630581428c07180c0a146018c02050a2ffc5ff028513de27b814289f318240a144e989d2050a278c4f9028510e6278814281db0dbc0764393880e361a026c439009908ae34a822a81b7039c06d40b18fb202c211bc05d072502ce34d88c2803f007c0594065992a0192114c6a1046d00e634a803880430084114416b8d1a05aa2e5c6870b950c2635083088d4b0da45fa41058d0e041216fc40b05bd130e26184c48d471c1c8eb469f920e13fa34ecddf0a791a5e87a85028d2746d40b34691a13213ea345d0e90a6d131e23084c688f711ec72445d98bb2050a24ec49d028517862f081428d0b1a9c3508c648cfb472429a85371532059a2aac5350ace386c281452986ee1cb42a184fb0512170c2b780d7106a213425085291be1058e78f867307ee159c27a853d074a155459d85d3071603ec20d809f04f206bc0b144b7833a12da33dc3a50715001e003867a821f001c0874673800e409202ac00700a902b600380ac8cd3001c48142f5800e0bd2024c00700910a2600382888ccf001c70340ed800e03b2331c0071949192e00388968c5b001c4574623800e328a310c0071895187e0038c128c3b001c65044cb800e132a30ac007190518460038aaa88df001c237460f800e187a306c007186d181600390f28beb001c81745f1800e40ea2f1c0071c99175600390ee8ba7001c89c45d1800e3b8a2dfc007182116ae003919a8b47001c89e459f800e2e2a2cec007227d166e0038a408b2f001c8204593800e32c22c5c007193515d60038b2a870b001c1c2456b800e25fa2b3c007142d150e00388ba8a7b001c4e3453b800e1f8a29bc007145d0e0600383808707001c1c14535800e28ca299c0070fb5145600387de8a1b001c51b4503800e276a27fc00713f913ee00389ec89eb001c4cc44ef800e258a275c0070f3d135600386b282cf001c51040d9800e105c50b8a3713da17946528007098a132c20b8143000e285c51b89ed0bca036481d87b681b328ec0b3889d01b2030434844d1a2c6050a262c0071471130e00391f089831a9c44f44bb800e3e9c55189c68973157c26a406780ce1b3225bc0bf1a6508be003822e896b001c4e3876b0f463e9c51e8e63150a089486c44a387a621021aac0070fba0d521a5c34b0899127e0dd88ee893739bc0a144938a8214d43134129825226e2247c0d90285123676b8b2887ef0fdc4d8441988321642245c1c11bd911f66b4801288071f0c7e48f9486c3165420184890cae459a04dc09b06c1119e067910288870db427144418d96378c3c4443b8a9a387a215c79d02e50c7e02e80cd0b2e0c7c2464427921606d220cc31f01850fee3c3861d0f1100961dd8eb105f600921afc7d918820ada033c6cb04da099c033800d09d613d41af43e78a3e1f121bcc40b18a1050e1bc8142806b017c01a8b850b1d0de61fd837913c2001c505835307cd103e52c81b487bf066c6cb8fad20c90de61fd837907be26ea1fdc00714160d1c4c643ed8c920c3c3da43e985de34b20a1c0070285036e07280da87cf2c644ab40918122081213ac36f0d4209d21efc007069a282a1bcc00714160de44e7802f0b9a255a1ecc20903b60f142158246878b076c3448f3082db05ec0b643b9845a01821d9c4b7044a3e9a1d3c4891f3230921bfc70d1c121a0c0f48d0486fb080c1fd833486f7006c0d38d8a86f3001c2e48a0a82df15742b187d923623eb4560816f033201d462d4377800e28a20b3ca3b14f903fe1ba8c8881e703cc39a91c906ee351407f8c5481e747241ef87c70cf603cc247816700c23454753899282cf47243e787130f8a0f741e68f5302ce3dcc6c6819b1b2d) (q (ReplayFast.packedGroup 6 0xbd40a084fb0012184c29b86d50d5a14d428686dd0db632fc0e98a7306ee18e430285ff0f86356c2ed41d387ee14f41fa82f50a8615ac1a482d71f1e074a0a4c3f70a7a0fd417a814109f6002430985370a86079c2b58349029214d436e86db05ae0cd40fb8cbf03a72ccc479814b08420974009881b011a037c0b2414983ce15ac1fb8149036b183429e41498a7a079c1a481e103d20fdc17a80090a6e0dfc0a481b50a062a9c0308d03124603740978d32836b050427d85b10309052628686d5174a14f41a4856b07ea150c228847f0f3a018427f813f00f6248c072808d03ee0cd20a0c6d5030605040a481d30d0635c414581e10369074e0a48141041e060c36a81d305ea10c4589859f079e0f4467041d382921b540c1820f02820ddc29e8b130ad60d240ff85f50669052629b86d50012060c10781411696143429e84f50be219cc17d86e70c86150c36a83ff156602146c781c1034e35c41bb841d14ee05240e9881f03f105060c186d50d5a14342c7848922ce060c36a820f0d5a143429b85350bea14f42c784890db61b7432184f50ce62acc2c880af0f8613d42a183a31f2a107420d85d3063a0b5c0a0837a841f002436a820f0d5a3a44286420f8b1e060c00482730daa0df410783770a6e0e3421287d906e61a6c1778333008a0cec1628246871b12243ec865504460bbc19980b306760b1c423420f89021a0c6b88101032601f43ec86290c5e290c4a6876f05de3f0c107868086fb00240c18489080a14347d684f505b73e64166c00107ed0b065e585e08307002436a818284e7002436a8d290307183c5a586ae82433ff434d82ef059a196204ac3270656079c1c24009812a0ea4004408f8d121d1c10582e50d021e2426386588013025427d86c90242059c2b385370daa0ddc00382230012023c1be81830a1a145435685e504e60b945bb827e84e7159c27d80070a6e0ddc1be816703061434160869b0bca145419d82eb04e62ddc20942c182ce1a6c5ef427f8d360cec3c382c705820e620c1c6391f2214ec34d8bdf0232127417281250f86050c7ca84dd0a2e1b0c3c4824f058e0e82092c48f0f8614c47ca41198d362f7c2ed848f02321762047c6d50012023c09081670d920254111853709f60ddc0048bfd09ea001c28685431a3a2dcc07bc07b009f310c06940098242059c364809504460ddc27d85670a6e0fdc004804f0a1a1ab42f284110b55013e31c86d500161e5c65f84010ace150c3dd87cf0a6a1b7436d8df917e60e2c129825501a6027438c80f70bce0504092400987ee100410b86390ace150c36a853d08521ebc65f8797001610cc5b5840117e60e2c027825304fe095436d809d001203dc092c5f70a92186a027c57107160e34129827f04aa034c04e883310da205416d86f9083e013c0c1812488671ebc36a85130bce1eec3e1853b07461d541c5827f0e2510a628685e50cc5027e2b585f503fe027a1bec42909fd0d865df8536844715ac2958536813f14f41a48334812b1b2409081670a6e1b5404f82230a1a1ab404a83f706c20ddc1be869b084b2efc2b5437d86ee14341be856b03aa3264675833f1a5d0df6208837c86c30fdc2868ba106c212641bec00109e90d863418ba107ee1e7427f81d5193229e46759005067e3a74277409584461434356809f0242059c36486d5012a1e74341828b17423e64694830305de02cc5ef8be9025a031c1cd8d3307e6103406e8a4f06450c0e6948ba10d060a2c7cc8d71060610342058ad7041e0c8c7e18be908661e12181c6831ae231a41458425073604b464c409584461434356809f0242059c36485670a6e0ddc003809509fe0c0c75d8bfd09de15ac0ff90c28607150c27a82b31a3a01ec62181ec812b0ddc2868599012a40ac2b5409586ee18e41c385790a861b54208869b09ea0a2c5ef80950f2e18e437286e7056601ec03588270aee117422c84a4852b093c756428b8902196211fc3770a6a14dc865856a8447027c09081670daa0c0c3e140fb8d1231c204fc1210a6e1b24111829506c20ddc00384ef0a1a14f40b385670a861b542fa84a307ee238c2b5822509ea19cc40e8eb10aa203ec1d2837d0516204c04f820108360e2c35d87bb0a761d547fe871305b6140c2878833047e01bc2fb852c894717d4286853d02ce159c2a186d509463e4427a86730a7603ec14587550e2614047cb4361852a13bc111850d0242059c36a83611f2214ec5d08f9686c30d8436a87bb0f8614ec5f38e090aa616421b0c0cf06c10a56090829502cd18ce3ce8376844704840b386c90ace14dc2a186d50d5a1b9c37287370bd6006c4058223052b03f431942238a7a15e429b816709de2c6427a822306ee18e43cb8cfb0109088e7fe87af0a2a14f42bc8ba10d0635c432c90c709020a5411181db012a02f404247378a7a1cdc2778b19165e13d239bc6ad0242059c36a80fd1ffa164a364c12102ce1b24319473587460eec3e1850c8d931cd427d86c90242059c36a82f505f613d411280cf094614343568ffd0a2a291424484350caa07a411147358242059c2bc84c50ace170c281879d000e0ddc3c982fb09ea2a14397cb7b0ad509d6339827506911c6636e86db00251c4e01488710df11bde27f86e38b5e159a364c2f50daa0bec27a83c70f860bec27a812102ce1b241b585090dc6) (ReplayFast.packedGroup 6 0x16c44683471ac2263c593899b08362294742810f1a52062c34b899308531e74784441b8ce6015402d8347131e22340cd8691071a101602086a10ab233c4313438d8b921a5a02dc0b10ace016c742810f01e20e341bb86010c721b541fac4e50d790e360588e85021e2b24286867309ea0d14277819b05f614d436a8055067e1a24202805f05d221f41fa81f504121ecc19e8c5f07860b2427a85430d2217b41c68184880b018428d85de871b15b417d80e5197e0f5404682210025016e2b386730162017402d8b2706f61c8207fc3e101fd070e27b85d881631b5402a867305de1a6c386871d0df6070c1c684f50ace0d1405884ee871b015433982ef111a0d1c058898e8387043c02a867305de0e344468347133619cc0ca808100fe0cfc3da891707461a440e18445026210521c6c4f50a1a0d142778195071a13e43ce8377000e18e435e800109ba178409883f687eb0fcc20084451f320fda1c6c4ff0f6a0e8c1d885af07ee13ec09881c286ff01841bec1310bb50dee27b85de86bf189c2b4852f09261b3a1abc3c907963f2a19dc4390bb10cce3ec8abf07c20f34572856320ee3f743d5835e863b172434843078d2e0b162de879d0d3d0b062e78696857324dc1ab42a780aa19cc17c828d8b8a1a4213fc11d17ae050c1f58f0309a5091e27b86ca84470e3c35382ef058a01643a28038841f1a9c17780810ab622a402c41f79dde05ec80085da83d71f4431741d3911a015433986ab203201cc153838e834f14ec3df418386f20e6a0a0c69b05ca1e1a084cbdf0203123c2ed409985720b1c1fd407b8c0600ae300800c804f002436a8099004e060c593850d0d5a0424015807b029204045fe856b06ee07fc847853680f7069c29b406586f21122015c4f5004e002404c8183164e1434356814109f600ac1f9806500f61fcc27741bba282235a0d3c69b063905263ec86031e7501ee3ec819b00de01ec006860301be18ac2b18f9880f7066c3ec82e71b2e1dc2037c55d0c0218aa032c02b0812101c1f984f5004e002404c8183164e143435687d9028214dc2a186d507460f0c03d806f0a4a01940cd8c5d021b003406fc137073501963ec8065001a05240c983830891019617384470706023c13f402b8daa002404c802703062c9c28686ad01ee13d417d8537028213ec2a1806507460f0c19a807b197e0cdc06e802b09de2e0406f81a7011900ae3ec853703360dcc2b582230dae040409b8603005503de27a87d900aa0d1434d82ef09de32141bc85fa80cb0bec3ec8b270a1a1b9437387f3062e13bc0cd8065086e15b427f80b98bfe18a2032c63f03a500ae206817e804f026400480270c1e3bf43574027805613d417d86730bea14f429b8099028213ec00485430daa190c013850d1dfa1cd429a86dd0db60cd465f8b3103ed009e27a82fb0a7a150c37386e50be22acc0428cbf004e02e40f5402b8daa0264580850d0a7a14dc0a084fb0a8600ac2b684ff0f3a0ddc0038ef701ed00ae36a800901322c0428686ad0c1e019401580af06563c340f48247093d019629b86d500120264580850d0dce1ab43078387028213ec2a183a31dae158c08681bb174a21e4291806506ee13b468e87b7091e0c142f783a10bb601ec56e81f9904e07861518256837714dc28c847f0286123c0f080c51ae207d45aa8376821b3b5c2b1824f072a019428c814280cb14dc5d2852306ee001c26e86390d8500ae36a800901322c0428686ad0c1e14dc0a084fb0a8606ec2f781f90056093c0328ba506ee001c31c8d1d005a114408686c309ba050a032c5370056019408688c707360cc456e82c0821b0e5c098848f026e0784786845f188e098c30c8325021a01842ab86010c4d01962a1845108c611840168b130286347415e813706ee1a0c191402b8a860e64032839f066200ac2478451005a34741bb8683174a11844cb41bb8daa002404c8b010a1a1ab4307820f03760e64032839f066200ac123c131091e0184276856308fe148a0ddc20f0daa0264580850d0d5a183c12782471ae22e940dd849f0262335c24742478a1a14f429b814109f6150c123420f8daa0264580850d0d5a183c29e8537028213ec2a1820f03d20a846b8824f048f0ddc00386391a3a1edc1828307077e01ec2c686c310a202342708504841f0a341708412827f317400641098d5a00243ec80110a6e150c36a8727000e1a0c08087870f0a058417685630212018409f807a82931a6c3ec82ef03262bcc57a41458b62140a04cc2470a1a183c10782f507ee050429b814906661e5c31f86410d721a0c20084fb0a861b541c8838b028a1ec432c807b08d2023404c858c8667052429b82f50c150526004814109f615b427f85ff07ee1004123850d0c1e083c0a482f50a6e150c36a879d06ee17642ed811f06760ccc09f807b01a609541c843339e320cca19dc5630a323d2432c84ef0d363bfc2b5433384ba16b218ec6d70ad509ce1a284ee84bb119470742478292002410787d91a0d083e0a480090d5e1ab4593850c83a7190400f414985ea0fdc0a084fb0a6e150c29e83f5029213d433983a503a61abc29a86430dba1b6c19a8cbf1b1207de01381ea83a7052427a83f703a6000428641d3969a00220a4c0090292183c7d086ae82930fdc36a814903a635c40da8b130ad5074e1fb853d07ea))) (q (ReplayFast.packedGroup 6 0x17c1ae86930dd21ed20e9c0810ad20b120a0c05b016201541a3899b00a60194339833f05de01f40e986ab0fb2066c69686971b2e3e642de869f114a163c31483ef0c0e1ed414882c70282004471586ce80fb015433982ef068e01944c781730b9e1a5c353838f05f21e744b4842300b206e403e819d018640420bac22300c502c61a380530ce602c434b85cf1d22263a058c0530ce62b8483e405b80aa0d1c02980650ce60cfc348805b1336172434b85c50b66263c34f819b182a31d415c805d056d01d6032867300aa0d1c348833f0b921a5c285819b0f3a04742028c6480b701943398347051a263c0cd80550f5e016c348833f0b921a5c2d9869f0f3a319434284050239016e348834716ae1a440e9838c80a7019402a8673067e016c02982ef022e01d434b83470582263c3ec80b102ea0c72160c07500aa19cc032805300b60cfc1778117058103fe2e1869080eb19cc02a806500a603fc28684f50daa01d440181950f6a0e8c1d880bf07ed01d603a805b0d261b54662810e84e701bc1bc41758336365c8f040ff85de2b943e780fe80eb0194029805b067e015433982ef00ea045e02086a71de20a74126407588d2016c2c7861080cb223413984f480a7016c36a80550ce6019429a81170a06014c078822b16b6159a029c673022e014c02d806502ea18440de807482eb016c032869302ea18c41bb879d00a50b162ff862682eb016c5c1869280eb1e742ea404981ce039402440538ce6019420b8055042e016c34984f5022e05d429a86d5067e0b140788a5700a6065403a875f0596113c3e8859a858b19cc02a805b0d26019429a8117082e085c27a81750daa1d5c03ac67300ca045c281853500aa153c03a856682eb140c29a85430daa14345ae87b30f6a0c3c1e1864f1b2611b4088801916b62d6441a873305b1045e02a806500b619cc19f811704561d940ba85d48457066c115871a822f019429a84f500b61a4c08b810f0cce10dc36a827f09f60a9e2c78469198909fe2a1856d0ae215bc27f879d06ee068c78b86490482071c1b68504822f19cc02a805b0d26019408b833f14ae014c17c8195008202fc262887b04fe41c42d385da822f045c2b34237922e1e5c5ae87b50de60acc2b98029061e2124239864c822f143425e84f50a861b545ae87b5122e1bcc1598029061e2124011406580b619cc02a833f068e019408b8c650f3a05cc0bac79d0082066c60a8eef19ce05ec34a86290c4e01342af8c610e49045e032805b068e01546b08673022e043c0ba898f033608ae3e880b10e3e147c0f54175897a016c34986d5176209042a48b390b8a115208bc06500aa0d1c3398a5705f21a443b28b56817f04c4264815f017e13c40a14065868e1a5c197806500aa19cc03ac19b0fa202c43e881eb046e147c0304065868e016c34b82c518c9016e032888d00b63a144528065068e01d402d86fb1b4e3a1434880550ce622340ca833f071a037e0208c7510f60f1405384a708f5016e03a805500ca0d1c446805b0daa19cc19f8d311ea60bbc386871d1336065406f819500721a6c1bc8175132e1e7433b84b3179e1bac08b417582ea05f42ed407584561a4403a8d290d2d01d6115869100ca223400184bd00aa01941a382a7021e08ac348888d00b619cc19f8d6100ea0cbe2e7898e80eb066c03a87170ad207aa03ac19b133629fc0c589930d123f2c174829f10fa31ec2228209090201d40bc80c3022d0a9e115869100ca22344528e84845701941a38055111a016c339833f0af208ac74281950b921a5c350811d0a1508ae032834704561e4c197866b068908ae02a8065068e043c44686d50ce60cfc11582a70c720d164c982e38f3a142a153c0551ac20d1c2e486970d422234020833f0f2e15b434f879d185e264a08ec04110f608a408e800d05720574607422b8daa0bbc386899b0f6617944c787b5074634b2032c05b00aa19cc19f84f5068a0194386871d0a1a13bc153819505de1b5406fcc070889019627a834509de016c36a80550ce60cfc11580df0a6601940c78195001a3a14171850d0f6a17441d18379088d019611580df0a66143427a805b0daa19cc19f80010f6a0fdc1d1806481bf08ac28684f5068a13bc02d86d500aa19cc19f819b01be003417180010f6a0fdc1d1840b0889037e115850d0daa301c33984f500b608ac28682a701bd10ce27a80df8002037c1fb42a786f20b32115c4f5068a13bc02d80550ce60cfc564871707c20a9c11587d11cb20b8c0068c3502f230542b4422b8e06016c153867309ea0d142778ac9032a03c41f085350daa159c7ea822b07b32d6c281422b89ea0d1427782fb00aa19cc19f80410d4234a46078691001a08a427f856d0d520f6411542a78e0619cc27a834509de2b240ca80f107c214d436a833f19021112114c0ef10f502c6174829f1cb1016e02a8673067e016c309822909ea0d1427780b10a061a846948691054e2b240ca84c5086301042548c7509b233c45eb852f0bc10a9e36a89170a1902c6058805b0c2619cc19f82a71d0a1c0c29984f70936050c83b8c6e854f016c058822901e20a9a20dc79d0b350a9e29a86d516b508a602d82c104522234153805a845302c46b08347111a016c02a867315923a144cd810f0316264c34485cf0d2e010418482291846018202dc0b10ce6) (q (ReplayFast.packedGroup 6 0x16c026810f01d6143429a806500aa019c0208673067e1a846948691174617942b3819b047a05c42e88eef1f32103421941718336053e218811c80db10e4933404d8d6e016c075850d0a6a019c25e84f505f6150c029806500aa19cc19f804d0b321e742ea83770c8634a43968691000208845b98a5b0026006c4138bf718060afc2b385e50c5a0c44187811b0f2215bc0698201036e19c412d806d0941046e3cb84750b19013602d80eb0a1a019402a8067008219cc19f84ff0236066c60a8eef02f205ec82e814f0baa1a540268432829f019c032805b01d6143429a84f50a86014c02a8673067e037c69483770d2215b40a782be8237016c075806500aa019c02080530ce60cfc2628d290baa1a54616817100fa176c08d800c81f709fc29a40eb8ce6014c83e805f00ba019c02a80fb0d2a03aa123c05b09ea06f617d86670f2d03ee02d867301f6019402a806700a60cfc12386a1037a0b1427f82f70b2e0a2217bc56d15c213ea162c05d15c20a3421f87c2858337bc806428d80823c5443d424780be017403380eb81d619cc07d805f00aa0194029806700820cfc778843d0f8506f63e88d17191e157c55f406780b6019c0de85670ce6014c748417780fa10e47b681430bb205dc43a41bd80ce016c281853500a6019433986130a9e091c27d87c3157e0a3429b81bd08721b2c0a1831b0bb10a3635b872b004e1d5a123c05b0e2109168b4814283a713dc1bc40fb80a61eea033c05b0a6a13d4029806500aa19cc033872701e21cb41bb80fb0d26143429a86e90542091a07dc6890d9619648a0859101f60c4a05ac1091b2a1762033c24500ce016c28685030a6a13d411080650ce6016c28684f500a6015419f800107ee02d41468756816b016c28684f500020fdc032867300a6015419f85470a960b0402d85430052215c309850d09ea0bec029806500aa085c3398417067e074c05a810f004e32fc84984e303be0a9436042c187860a343da42b798c20d72122c05b09ea1434032867300ce014c02a833f056d076e0ed820904890afe0e983f6857308247cf42b797360fdc3d9828d83a6009a0fbc2e90792099c88741d383360dec1bc81d3079231820e9c19b02c210e47cc80bf00c105868ba800d0c061762033c05b0a1a13d417d805300ca19cc02a833f0ace074c27f81f702c217cc2fc85f700ce0ae4044840700020fdc14687b3004e0adc1bb8203067a353c337428d8a6a140c2a785e5051a13ea15cc67300a6016c27a850d0ace015403281d3067e07dc0b080670a6a140c2a78543057217ac2f480190de21d5a15cc05b09ea14342b385350a861ecc37786f10566006215bc3b705421d241bc800d031e03bc0bfc13702fd0a861db893b0d9613dc278843906f200347cc813280cf17e42f985350e4e03c410d86cb09ee10e41508b9b07ee019c1bc8ca88543150c2f585e90bb6006403386f1048f2dc41fb41618a6a140c2b3854f0a1a150c159861b0bca17a427d8161044200620b0c5350a06159c2a7850d00020fdc146872701e21cb410d837702c20edc123800c851b1d5c58e875d004e059c1658db50b1e164424480cd018601847cc8e8c84371ccc17b41f789fe14cc2b385030a6a060430b86330e5a18b41d1844f0596386a0e9c5b70a0501f63a4824680b70d1c02d807d08521a5a0a0c1410d9501f61a3805500b60194339833f00821e7403e898f033607dc60a416d80821e7471b40df8336037a058c03900fe083a03ec05b0c2610aa03ac0530d61016e02d83a3068e014c339807d00ea319405886910b8a345c4c740b1868e01f403a80b118c901d603281d302da018445283470436015403e80748437086c087805b074631e210dc16d068e01f46b0899300a619cc0c5899b01621a442e282b7131d05b602a834700fa35844c980650436043c0c5816d133602c434b869100821a842e2823d131d086e02d83a318f201541a3807d1f9201d634885c50b92263c34b86a100e9074e02a834700fa016c1d1805300ca19cc19f82e90612079434b82a102da043c74682670b921a440588d250186173c0e9819b131d074e2278445057e10540bc8fb70a6505b61a3807d1ac2264c0c5899b0b9202c4348407d80aa0d1c02d83a3067e019433982ef1a5a263c146805500b60e8c19f80650ce60bbc696807c828310e4030405b868e016c0a0816d03a601f46d341d3885605b60e9816d02821c9c02d8055068e014c0328673067e066c7a58da70436010417c8c150f3a0a46777817b02f230f403083ad009a318210dc055068e19cc02981410e4e074c7a583071b4d074e1a3805503a61a9c34b85cf131e016c032814100aa0d1c0e9868f1ea61a9c33982ef02da1c9c029833f033634b46cb88a500c20a4471686ce83a705041a380551b4e1a54183416d828201541a3816d0d361a246d3416d80b60154029806505162f7c10d4109851604220a0c05b068e02c40a0816d131e05cc2e786970f3a34a4632416d8282358402d80b100aa0d1c4cd80650ce60cfc0cd81d30d2e010460a8d290d263194374879d0eae3bbc2a2816c83a70d1c02d80b1133605046b084bd0b7a1a7c15c81d30c0d0ae603286730336014c31385450eae1ba47ad869306ba36d42c8805f018609941af41d380b60d1c058899b0b7a1a7c25e80650ce6066c0a08d6103a6) (ReplayFast.packedGroup 6 0x122c5c7428f836e047401a81b501fe13fc38182a6823f06d40f0811d823a06dc29e81b5051e13d42ff85db023e20740e783f6851f06dc0b3828f06ee047401a84fb08de06d478b86d5054d0a3e3ce811c82830a4414786030c0230640a0800d07ae04c446342a7846e069a147c74b0e920a3c14dc60300190a461478c1904a90a3e3a58749001a04dc2f084390d8a3e5a0a0ca57028109562ec843909e23e5403081010262132211bc43922cd04ce137813283c31c0c1bd87c302c210e47ca41cf8bfe069c2ed84390262175a0dac0350d1604740da81b7004e18cc0e4c1af19a106de0db8035115a42d20dbc8ad136906d601a81b10a6906be26e81a78bfe17620b8c03518c505760d78b00823b00d4631850301f613fa01ec45f01aa397a01ac03d006a04740b887031a6e3ff429d411d83c209540ae83f7006a00f40b88d370a761c0c08e8c7917ce0724240859b034e06d42b541a78e061a6c0598c9317be04bc3b685db1bc63eec24e41718db2057601a803d1f2214ec3868403007904763868e0917421f0c14d8170807b078412a84f50a7a00f41fb83a50d690436278811c807b00d4086803d006a07840ae8ae10b223e5406681a6821b042c147853a807b080c01a8237021a182424e81b704aa059c01385370cce164c0f084f50b22163c0668469034e19341d18f95039e140401e41b7821609b429d81b70dfa10e47cb428f8dfa1f0c7ca82638872050c029c053026e332211ec131047908de01a859a835f04c456441978b2a38ac0a14035846e00d40d787cd0aca18bc0cb8ae50f7506be01a8237035e1644570858f019a11e406182630b22163c23c80c3019a2b84030828f14ae099436685ff0f3a176c90490be84c71b640308f9504c60e642ff833109fa17620d7c1af04aa078427a853d006a08dc2c8828f015e0fdc1d286b2835f078412a84f505f613fc29a85f50a7a00d402680f1066a15440728d290a6e20e42a181670cce218454c8797055606bc2d08af106850a3e570828f1f2d00d60f0825509ea14f411b8291006a0fdc0f083a505f601346b2403586b600d2148c6d90a6e009c2c7835b08d233140b3427396de15aa12dc5ff021900d618f823b1f2a1064137803484ab07840ba423783c2434429e8255046e13fa12ac4f5048f0bec6ce84ee82bb163c2c88df50451055e0ae81570452165211ec2290b1d08de2c885ff1bea176a114c1431aba176a0d3c1a715ca1f0a0c7c18f1601086619581dd0656078c334420f89e6177a0f0c1e1040f05fc3d142038b22163c71586ea839307242ca41ef881e01820f0c1e103d71644068823b07a60f8c21c86ea83c30f940138537054e059a0dbccc91f05063e3df8ae50a7505fe58c84ba817b0d24731853c80b701341ee805b0f85026e04d80bc82e301842c8815d0f8503ce17a87968057311401540b982e20ddc079819b03d61f4427d86390a3e0f9c69183cd09ea0fdc17e8605033602e2079c53506ee1adc01381710c7203cc27a83dd0f861c5c0b38f170c922bac9388611043200dc2b540f38a6a0ddc35b802719a213740a1811f01e611ac0b884fb0c7214040bf83f70b2e1c5c0b38f171712192457592710c2215ac0e081f5059601041ba824282ff150c12882551a1a034c1d78bf282e31adc013837702e2351429a87290a6a159c57083d882f735140b8817f02f6351429a816715c2140c0c7819d9a9a14da0c7c05f00ba08ec52b83cd02ed05fe1ee906482f71c5c2448ba90b2e16720bac04d0f4505c63e8819b03d6147c3dd411d88f2213a087c7c304761c24098849b0a720de424b410d9c5a1762084c7bb0f7e0a7c2ec85db151a2ac207fc50301f716c427d40b181a229cc3448baf091212040308077041207ba03ac5750d9901967d2807680b70cfc5da8e7f0ad60d3c2774059878e01f402ac3b706f20432029c13101f63374247404d8ce60154032805300b6150c27a82fb009a0bbc03184ff00ea159c07f85b7098a166c69480b10d4e0e3c02c81750d26081c3e7850d0492009c11b40ff80b6018c03a804d09ea0bec029806500aa19cc2cd87910162088c1c783771bde3474366853680eb016c339804d067e015403283e9033617ec199850d09ea0b6c3ec82731ffd018e339804d00ca018c033c19b0fb202e2031c05b0ce60194026806709ea159c03a805301f6016c339804d16421434031850309ea019400083f7127606742478d33018603fa07dc4f10d9503de39e820311f501d6590850d19921d04000818f01de0fdc1bc860902fd019e3ce805b09ea019c1fb800100b6013433980750a19019e02d804d0ce6019c25f850c80cf016c0038377009a19cc013810f09ea014c02a806702ce1a6c07d80f70acd03ee0338167070e18e42cc82fb0a861e5c1e082b306e21ecc48b86bf00d6014407d8db1105e078424e40fb8bca042427d40678c720fb2031c0550ce60134177805b09ea014c032833f01621a9c111838f00c6019c02c84230f1237bc10392110f9e083c2b0850d01d63dec000839907ed03ae35383091a5201840ca811c80cf063c114404d80b603ac2868067097a13d417d854300ca0154339833f009a009c0b886930baa199c3ce84ff01f613ec0bd82370acd05ee17c879d0d2a01040cd8291182903ee02d8171009a199c3498027021e13d407d824682e3)))) (q (q (ReplayFast.packedGroup 6 0xddc18c814b800a2b8455f809f02ce163c3e184690daa3c5a0a0c36b16fd04be240812e826b00141ba87bb0f860f8421f828c824b035c101411f805e08c208ec005023231e455f848908720aba08cc703000a231418c40e984ba126a04fc00501d205d4017809f163208c208ac02f1d7608c2087c49d021103a68f3809f01d2132a084c1c30bb604dc00640f38bb2176c4a191ae81d3027c2c9817501bf07c400240d7800a0f34087837d047502a600287d104561eea04fc05702e9024e00283dd16bd01d61ba80de80c71d94002405786ca001201ac0050fa22b143b287bb164e1efc14f9203157e1bac5d540099d6e25ba002c009006a02a4002805700c603cc27a804d0a7a0fdc1d284df0d36324c0e08bcc80c71bf476382ad046e32d201ac0f302ce00d427d853d0152002437e86b70bea018c27a804d05f6015c1fb83a50cf6093c03a8b8f16623a645f9800b2425015e05480090dfa098c00480570151018e07980a900121bf404983f7232610e43e183a304890026079853701520024002803507520ddc31c856709f6170c28184c5099614f413a80d709ea0bec00e809f074a018c1fb40d781e600142b3803509f6170c281800907520ddc26580d7150a0bd404f40d7801202a43868b0080c71c3408c869b17be127409288c707462e3c1148d42801303cc29b81670cce001401a800909f6159c29e854302120ddc00385c70b5e17d40318b7d0ade15c42be864d08d606a413d80d7013a04d4407882b0bc6154475880e910263982031c063086e13d2031c79705ea11ac1e9824f073e04c4031410b81820ca2054c11d022a001405486b70a76042c29e83f707f2058a08ed023022b02a4002853b1d8d02a6079810906ee009c29a800501e214dc01a84fb0dee166431c85670a86002c31c8b5b03462e440348c43015104260028035075103ce002803501cf22b46c140c987a61ef2031c00507a6063a00ec57f0f2d0016002915f000a1f346d48063006a13ec0028667003a03cc06484fe80c7018c00280c98f9a020e2ff810880c705c4031800480e3444c2ed40638aca1f343df87bb15ca056c3174049826e180c2ed401d9dfa001603185350a7a001400e811d00920ddc04184f5009a0bec0f9856b0d4201c43818c930f8607041d183148107018c024853d003a0474041870316020fdc156860d0d4215aa041c06300920ddc29a800500e3009c0e4853680c740740ba811d003a00140f38a850d4200d42ff85db02120354635809480931e74002c01d023a001402684bb150a02f2002c01d023a184c01a87a30a7a14d427d84ff0bea01241fb82f5000a14dc00e87030a7a04743e1804b07c613d42ce80710d4213bc6498715008206840ad87830229012e2af8485036d00162b68543000a13d465f83d512462d4407380e509de0234542881914aa15aa024c01d03c217d401a84fb0a6a14f42a1801d0c2614dc002804909e900162b683d505f60ff42a88ab300e220e43cb8b3101ca02340028639103220940a0818917820812024c3d302ba2c041cd88c71cbe1c5c56e8331002e13f42f0401d8092020c29e801d023e047406480628093020c0b385350a7a007402483f70f3a0ddc4918af101ba012a041c11d023e00743d186730976398c6bf808281930694041ca57054d012e24a85ff0b59012600e81cf023d00ae21089130839007608f811d006a00ac0da84fb09fe15b400e833f02ce14f401a82f5009a12ec1a48797034a01043188a5706ee1a5402486cd0da20fac26b8cc100950126041824b049a078c55c401d836a14d4015804909fe00d427d856d02ce047425e86130a7a0fdc1fc854305ea0cd43cb8b331b3a06cc318863501ca03243fa881b003a05041a182d716de1914113414185a2223c0a58164809306d427f81670a6a00ac08f811d0e4e1cb4398873306ee05042f184f5067e00d427d856d07ee14f417a84bb069206943cb80410d2a1d8c31b86350106012412581f51e7d050627f803509f615b40b382f50f2e2ccc31b8140834b12ec6bf8348828318d4024402b835e150c29e816709fe086401584f502820ddc3188acf03fa06920a0c141023d08660d78535023e1cb40a08376836f10e429141afa04600ae08f83d3160208ec385813104aa231c015411f823a00d408f81b7043214dc29a8167035e090210ccf33097a184c45689b71b0a270c4e28299133a2d045b487a304822a643ab87590a4e094c128803f043e20f20dbc11f006a06d427d866709fe03ce2b680f2823f047c14c88ad004d047e08f82190f3a06dc811853703920dda10ccb45023a047c3ce91c917b206dc2cc8387097a086429e853706ee068c57480690942213430a86bf05aa20a4730421997b23ccc1e986490f46070486741b7938a22b429a411f823e00d4811866709ea13fc55484fa823f00d408f81b50a7a009c29b853502ce0ddc430856b16022fbc5e483d319720c941b7803c836b00d4720411f9602047401a811f0a7a14d40b3853707a621842b581b50b7d047e01a869d023a00d408f81b7050216cc89141b797de0f4c01a81b5007a32e410c849f03b20184901848f0a42213a0dac69506de440c02083251fd6127c14e80c10e9e129c23b84b8823f00d471e411d806a06d40db853d023a1c0c08f83f707f20a3c27a82fd074a0e2c12786d12282) (q (ReplayFast.packedGroup 6 0x141aa4195800a3162056c0050159063e0028210831300144ea417b800a29fa0b8c00523f505b6002890e82cb00142ea4163800a14ca0aec0050a29053e002850c827300144e44135800a2592094c00513dd049600289fe823f00141f8411d800a1c8a08cc0050e49045e002871a81ef00144c040d7800a159c27a850d0a86199406b80270a6e001c0008d810c621bcc15980e180a220bc5aa8e610d7d035e06f80b781ae00f41bc84f9016d037e00284f5059a143206ec03d01ae074c0a140a78fb2029a06bc03d1952032637f8262817f040c3db83a3007a0e6c4638379093a02de27b85e081531bd43da82870c91029e2ff88891d8203ca03ec07d1181027e3c28de30d9501c60388626804b0ffc01240158e7e1b343468565002a1e2409c8f34812713c4369405b8c06042200ec6d5003a004202bc68d2096488c0218ad702d63004173800c802b159434687848017001400581750baa0ea4002817502ce143400585350dd213ec27a80010b02294c3d987b507ee14f41d182fb0b0e1e5c6b586670ad61e7427d84ff0b7e16c40cd83750a0605b463a80bf10f6309400a80a680a7086c3ac400b809a014c00281750a7a002c2b3850d09ea13ec2f28b2e80a7002c0ba856709f61c44002817509ea002c27d84cb098a0bec28685670bca059c3ce837700ae15ac177822300a601041ba82c10d9a040a02bc631039a1d9a00ec73f0541002e026817502ce002c27d84f500b6184400e82fb00ad007627d83770c3e18c427a87d905f62dd42b5837307460072031cfb701ba0cda02bc00509ea143429e85f100ae0c5a02dc05b02ea002c0b383770c6213ec031857d0f2d018e002805b001605d40b383770c6213ec27a850d00c62dd42b580930be20072049c0531345018e002805b02ea13ec27a850d0b7e13bc05b80630bba14f2031c5650fb217fc312405b82ea1b82029c2ef06ea045a01ec1311006014a01dc5ff0aca3b0431385db0fb2444a01cc005243500d6002822e80171e7401a84fb09ea059c31084ff0ada16c4281868d0aca06f439f803d000a13ec27f85b10a0614342b5800b0cea1a7201ac79d007226243108c630d1a159401a873f007a262468a896e806b001463189ef0022345401a896e80731e7400285b305c600e439f8c63045e34544b8803b0d3a04a402bc3bb041900f6020807309b6129c1f58bff092100e631082e30f3a00142d98c631d3608bc4fa86df1a2a25c401ac04102d600e4528869c805b1764278810080171f6439f868d0aca30045d3870105ce01840cc839d00de0a6a002c00500162c9c00580570152018c005c05b001607ac02d800b07ca016c0058005006a027c29a8afb004e14dc0b386670db21cac32481c1161610bc14a86be8017001402d83dd001631e404f802d0ad614dc01a85352196024a005c09f09f6059c00582f5007a3404049c3a906ed00f60028b21005a14d42b587910ada13fc3ce83770e5a2dea005c0d7013e199c29b802702ce13ec2b3802d0ad6150c02d80350a6a00f417a8bb1048215242a68649197e002c0e28442807b00141ee86490382393c192832b01aa2b542178cb7007a0322041c11f0995016e02d8083023a020c04f805b0ace009c049853501e20572041c09f005a00140418b210269020e04f84f5005a15ac0b3805b0a6e024c041405b898a001406f809f01c2131401680350b3a1e7402d40e1898a001405480df9642046202dc02d047e00143e7870d00b502a604f84f5005a00d429b856b02ce020e6b7853480b73134002402d805a00d65908004805b027c01a84fb005a020c27f8005164e1b8a01ac02d0106027c27f8d290a06027c2db80350acd00b604f853500b60ddc05485370e52009c0b3808309fe150c10b8005082e2d5407b92710cfa080413c82d9159e20cc41b81ed005a3472054c083013e02a400281250682020c27f84ef01c2035c06f83f70b0a13d2092c09f00b6020c27f84fb0ada035c14440a9813e13fc002831909f6018c371405b813e059c054812500b6009c333814f0d2a159c002816306ea01040bd82f91c26018423482e9185619320b1c0830b15056e37184fa80b7049434a809f0152159c002815b00b60dd4020817b05f2295c0308de7047219fc26c405b810613fc00284ef01c2035c02d8d1f07ed056e054814e824b027c054856702ce14d4281819d015204940a7c09f0ace020c05cc4ff0b5e13ea054c0b900c602a20a5c1670c22191a05cc083006a16fa049cd450009020e0028b210106024c041809f0172052c29b814f01be056a0a7c09f000a020c0a580270172159c29a80f116b6140c01b84ca8297020c002814b01be0c620a5c09f000a02e42b385350b32085c20b879d01ae059c1bb872d01ee2bc462185288173015c041c0b9000a1f4404140b98296027c08c85370ace00140b184fb0f3a170c28186a109960dd405c830900c206540a74163813e052c08c80f1004e159c29a815d9a520f620a5c09f0a6a059c08c8537029613ec333802709ea09fc21b414b813e046429b879d06ee052c0adc09f02ce159c29a8d4d0a05046604f8119026b035c2ce4119813e046427d856709ea01343ce815b0e06132c09a871082b7027c29a83770e5a0bec2b3854302ce18c406b83f708020cd410087970dda3624069847c8233027c00281190f3a) (ReplayFast.packedGroup 6 0x12b406d866e80c7018c0258f9900c202ce09888c700b5012e382804a815b00040ba83770046059400f800102ea14d4396814f0bfe02ac35680eb0a6d02ae02180ab03a60532055c04307922bf204cc6390bfe0fd2021c5ff06760dfa001c4eb02ea00040b2801f000600040ba8377008615ac0b2802306ae13d417d835d03fe0cd41f98afd16aa14da021c01f004605d4000816509ea0bec021800280c71c1c0fb404386ae066c1ba835d00860ba40f282df07e60de4303833503ea090c03181070b5a451c25780c2804705d406f401f804613143ce801e8047008c00f8d290835007e00f84cb003e00040ba80990b3a15ac29a837702c6008c2b384f5029e0e0c17d81ff066a0fcc694850309aa2f9429b80ab0696306c5e9839b04ee3502055ca9504da0aec1d08c1b0899007e00081750132167429a83770ad6008c321856709ea150c0a782fb03fe0cd41f980ad09f62dcc2e1872d1c5e2dec1108a5b0c76007c05540ad800205d429a8377029e34a42818be50a6e163c1d382c881571794719804f8e5a004c00d8c03009e046a04cc1750ace026427d871102ea053c2a184f5000214d42b3802306ee026427d82fb097a2dcc2f2872d0c86088452d80130036300c62180d30f2e046c31d801e813305d427a82fb000214d41bb80231a52085c39684170a6a140c2b3854f0a86053c04c82b30442155421d81de813f37f4088409b86ea1a2416481db05d20d7204cc2b11d55023e2e6812881032a5402d404383360dd415b40039a5202ca000c04d0102002c04d800109ea010c3ce80ab000613fc123853c808700041fb81a50003002c04d8081000201240018043008a2b5c0558683011e003405a8381015a027c06680990262055c46340cd8bb6176409888ca815b082c4e5408f8d06157430080d70bb62e8409881d700c1010e2b28ad70d06023c0218105154e027c0eb80610262126c06685da811f34a456b80ad001a023c2d486fb0e3a1c3c07440ad9f0a180410782090201000e0248003015a03cc05acad70d06003405a80ab0f3a035c04c8131093621fc3408997057a0e8204cc6830e3a0fec04c82e1056a047c1cc40f38d06180406bc5db0bb204c40dd40b58f3a1a0c05a800d0416023c191871d10fe126a05ac6010d0602d42ed81310e3902b656b800301561a0c2b285cb015a2a9c0eb809f00c241e424d80cd8c0213f2056c5650d0601cc02084ab09b60034105808f05ca195c32540ab82921f643418ad7015a066405540ad8fb21a0c56b803501571c743c287870ac61b1a01ac7d9079601bc09f40018136002c000879d0b4a34a400186228003026c00580ab0002049401a85c1026900d60018034800302ac04d800b0002188c0058d290b7d00060008c6300072e8400185911ae20b240668320800334a400040ab8f3a026e040800b01561e8c0a784f5015a14f406b809a81d718e41fa40d78df63a8c02dc37b00b60032063c565098102ae3d180de800300040554039807204a2059c5ff01e502b60408087814e13aa040c08707520202043c0c709ea053c00580810d06021c29e80d907ee0bec6c781c11aee197c0908aa0810f002c0638081010e075404f80ad07ed021e0058d29174213d40a782ef0166021c000823d07ed031e2158080815b1e74181823d0e39027e17f88e71aed021e341873f036502060058087010207543d1814f09ea159c27d85e5013e2cbc29e409f87ee13ec2b3814f098a027c050c027122d027e2f287b70746028404f82e70939020604387a3029e159c27d85e5010214f400280270f650206040800a81431bec05082631f31028601e809f099213e424e824906f21d0c138408185de13ec2b3869b098a170c265850306ea0e3c21180410372085404080eb090a0c0204fc03d0bc213dc0c1408780161e8c27a8377010e15ac04f81f30a79027e3d1800b09ea021c0ea84eb07ee0ddc2b384f50a86053c05b8537004e001c31c908f0782027c48f86be810f028406c83f709d6057429e814f1a52026c34d86fb1a360a2c2448086814313ac0d7838706ee159c2a1814f0af2166469480ad05f614dc01380070c721e5c15983710782027c35f86bd0052209c22e8e611002028419c409f85660dc406b40878d361bec04f80b317be332409680c7010d06ce37d8440824304c411440ad85de1a6c37d8d1b015a2f7c145848904923e64059812d096e0e6c022842f0495035e1e08012815b1bec090400b815a1e8c29e84f5001617f40a740ad8f46008c30984f502ce053c2a1800b0af202b411a8536815b1e8c01180ad02ca035c06ec04906f6324400683791529035e3d1814f02ce13d4056853524620fda056c7a3029e13d406e82cc81231e7405340238f46159c01187a302ce0244005409b804e2942048c14f0be214f427a85430af22d7437982b300d620342fa86b30cba026a011c7a301ae13d40b3800b015a13fc2b3814f0a6a2bdc37484170a8615e45ae86f30566004c00c80291046212417d8091039a16dc0114091906a02443ac82a905b10246399821b0122102419a41af859a053a056c7a301ae159c0d283f702ce13d40a784ff01ba14dc6c086670a8602b437982b300263be40e3830d03da1e5a0d2c0d909e9035e3d180d70f3a059206cc001029d035e3d1816701ae18ca002c00501b1068600284b4833b))) (q (q (ReplayFast.packedGroup 6 0x20b6c18d000105ae0d68000806700cc0004147828e00020b4c45700010586351800082bf133c000415d976a00020abca73000100de01b8000829b403c00041418d4a0002010c48d0001002e00580208277002c09d413f9fca0002095cebb000104a621a800082433eb4000411da00a000208dced70001045676a800082172ff400040ef96160002076c3db000103460688000819f033c00040e986560002073c327000102ee00580ba81b30f3c00040d787a20002065c3c70001030e0f480008183079c00040b583b20002059c3690001026e1b7800081070dac00040658002033c522835d0912432202fc04500021a645538a791dae018409880cb1e1a0d8a01cc6d5002a0042018c03100022c6400480390f450116000803d0286016c21c812a806300040048b1901cd003e00080091632234a004c00106d6005c1e38009064e003c060808303360124107837900620032017c0b709d500260008065002e3aec0048001002e01140178ebb00bd020e0008115002d019600080171d76114c01b804500bf318c2e4879d0311011602280e9008e000400b8ebb078e08c4631819b0fb202cc62e80ef06b1011600080171d760dac1e3803707d208c201cc0ed1569005e3d180170976007c3d18017156a1e743d18017008a0d340d040178f4600e400b8ce88073000401c80170f4600bc02f85c906a225b202fc35112dd0156000819b0d463b540a081fb1d0a343a01cc01723c61e8a00bc039002e18840008017006e318c3ce8038802f00e400f8c9d00021e8c00f80d7008a435c01c83b3226e1ba419f80010f6a0e8c042832d002e019201cc05f0136036401c861f00be026c06c8c630f46020c02f809b01b20cfc05a804500aa06c40c5868a816b00040f3819b01861c14330851d08fe189c085860704d6426a02ec00100ba02d204dc00100be01143d1809b02e200dc2e4818880bf01143d1833f003e026c00081e7065203447e5805f0931020e041817281eb00045da80f481071e7402287a30106026c2c980d980021a84619409b86a6063a041c00101360894041409b8002011401b816d0b9e0622022c7a3008a047204ac0010d1e35fc06c880301b5011600081290f46011408d8ce8808b000404d87a3067e1a3c17780950fb204f4142804502de1e3456b81210326365a09ec0010fb20bbc34785fb07d23eb42b18c5715ae05f484a41398002103c097c499000104b6421800082531e7404d41278002082445f40f781ee0d9c09a409b8f46026c08ec11d1c8205fc00041258986000208ec7a3023a12ec00f80ed8976398c076834d21b103b600080730d4e03b208ec11d01cd047e1a68138823b081c00041139992200c3c540d786a604d204dc00101ae044c04a87a3013633a2083c00105ce01ec08391432129035e0898095023a047c06b85be824300047d691b11fca41dc16385b8823f04740898e3a81af035c000411d8002044c08dc09b0129044e05380948223133400040b186a6256204ac0010f460254674802f19c902560008083012a007c2c9409583e20002038c00114e62ed404a4025804a01c204ac00114e62ebc112817b0a42011403080b1053e0252079d259000103160008689186501de0008c9901e60444030807704ca19e40624111800207442ca40df80022e8434180df24b9041e00087d906d606b40cd82e705da01bc224800d02f2180c08990950196194a082c001163216440ce858e81eb1264079c05f02ed03ae000868717720bcc32d40e9805e000206fca790001036e0008565150a0dbc020877309b6148408e40d980021594346836f008201cc7f5816b094e0364060819080e300042b2868d24b2021458c858f014607741c280710906167c7698603052e22a206ccad71f720032012c0010aca1a3458c807124b2021430180250146082456b81bf05d60a4c1fd40578002015c06bcbb51345034e5688000819b22b40d040c3800202d67d68b5e816741fc00040ad8912017c38280a30165017602e80ad087202d47429266816b01fc3008eeb0bc102ce0008c990cc2079c26a407780021224240865500ed02be000819907b603440af85951e1a04ba056c05f1d0a10e47b640a5864a000204fc2f1000101de03b913a81370f7c0178c62810b109c000407582221ed2031c00108721bac3b6832880ab00044f380f50b9a00bc4ae404d8daa0044664878a804b00040f181d903dd007e58c800080170c2c000c04d02ea000429e84f5029e007c332800b0c860092011c5e50acd007e0008175029e150c27a853d0be20ddc09e80850f6e02bc2c1859109f5000e2db84fe800301340ba806309fe000c27d856d0002015401183870a6e14d427a8543029e2e8c2f785ed0442004c00d881105f60f5465f8589013a0394052833702d2049a001c175000615ac00f800b0002015407885370c2614d42a1814f0af234a42818ba310aa0b4c04f8c5e800705d403184ff003e000c005809b09f6051403a85be813734a404d862280ab002c001801f004602d47cc80ad06f60152056c0b51f3202cc74240638f3a000e0ba800309f602b427f8063028902d6382843906f60582031c17509ea000c27d80ad00c614dc1bb857b09fd018e0ba84f5000214d400184fb015a03641fb84ff0ada0ddc3968165003e150c031856b05f607fc1c987970c7a) (ReplayFast.packedGroup 6 0x2b400380090002059400884fb0ace12f41bb86d50de21bbc069856b03fe005400ec4ef069e0554005c00900150056004800102ca0ddc07e8083002a047c0b8849d00d9005600480ad000e03642f28af707ee0bd43db83b5009e006c4058f3f012e02ea008c001001234a40b240078002002429a40018012004427d800709fe051401280010c3a02b4004802500020074011853d00be05f41fb8f0b0daa005401340238012008c27f8025002213ec00086210b6200cc2814025802200043108009002213ec00384ff028a02b4008801d004a000404a80390056002405684fb005e161c3d9402f8012199c323816680570024056853d008a3c2c1fb40258022000431080ad001200743ec80110002020c09e904b008e041c0b580ed0242158c84a8603009a044c333814a8047024400ec0010752004600080df0022008c00f8001007600943114017802e123c01a4017980e02b2008c0ad0012008c000801102ce037400e8667005637fc02480170fb20004077911b0c0201bc2ec842d09d20ee2015c049002e032c09b848f041e0de4006839904be05fc0304023803e001c2c540118012007c27783f7002214f40038b5109fd0046008801f0002015c003862280230024008856b07ee007c277834f000e3a7427f4011815a00242b383f7003e13bc0088deb0a79004600080b3024e04e2003c79d0001001600480ad01b218e429e84fb070e1ecc68e85ed0bde0c143da86bf07460ef4127801303f2104a000c4eb015a00240028377000e004429b80270c72000427d87b3024a008a000c009000a001c008853706ee000421240078012001c29e83f701ce0024003853d07ee00140c4811a800f00240158377005e02dc29b8027000e019c04c8566805f0024002816f0ad60ddc017836080cf00240568031922e13ea017c009015a03641fb802b09f600140b7856b0c860ddc3aa86b705ea07fc2008335069e13bc6f48df300ce159c48b82690a02020c088402b8012029c00f856709de00240568377005600bc29b8027000e1ecc05680d90c720e1c20b85eb0bd21ed435f827d027500ae004800502de15ac1a7837703fe002e5d983f6800b002405680d5070e002c29e837702ce18c401884fb000a14dc0138007005615ac46f8471017e02b406c85ef01c100ae015803100e616fa03ac0ad01b217b42f7801880e700241bb800b0a7a03540188005005613fc0b38007175a140c35384c50aca026c063807300822a4c06d85f500fe180429f84610f123bbc08082cb030202d420f83a3014900160048045000900c600480ad01b215e406a800b0a7a0ddc0b386310062184c0228537004e001c3d986bd0a0e45ac03a40318056007c2c5402b801204a40568009005615ac0b3837711be159c06a8387006200240568007004e14dc1bb81670c62040c05680d90bd617a4070402b8012085c005853d014213bc2b3818701aa0ddc0b386310eaa12ec2fa8031001202b406c8537004e001c20e87b302a20ef42f4805110761afc21082a50055028600480a1025303541bb81670c62049600485ff008a14dc013800707e9028600480ad0ace002c29e801f09f60014050411b8c1a15aa06ac00907ee0ddc0b38631023613ec06a891509fd035600580d5001202b42ff853d07ee0eac8b485da8237035400f803b09d50356004800b0a7a0fdc07380d50009039e00480ad004e3c2a06ac0090ace007c00480ad09de14f46f583f6817f00240568bc50a6d021e06a80e68017021c00480ad0ace002c08d84fb0bca16bc05f84fe823700240058377023615ac1b0803109d5046e035800b8012159c1bb81670c620fdc17a800b09f604a425e81250ad607fc2d7879716f619b42b7811b0e7622ca094c0090e2213ea092c0370995046e00480ad02ce1bcc07bc009015a03640b38de91a42004a005c00905ea0fdc1bb800b0ad63bfc031c01f09dd002e0928009015a036410b857906ee059c318859900c6009c00587b280c702cc09786ff00c503660048542815b00240a74035918e0e6c56e85da802f066401a400f8236035c05640098f46003c00484bb002e00240858ce88163055c055c7051d0a046c09888c70161010e055804301b2099c442892a80db10e4382806d1db61784273848e811f046c26840118df63a8c087400181821a6c00081590e3a0344094400f8012004409a800f011d02a608f805a801f004400780110012005c03580f70f45004600480110152188209bc8c700f6176a099c0b5057102a600480a923cd04260ae8058819b0edc064c137016304240a18add0872053201dc03b04b50046008800923cd00f60658169081a04ca008c03d015200242df80170152114c06687a30012032400880a90f66005c22980b3019600242f280b10fb204fc2ff81a7029231b40cc85db001a0354274814082ab043c08fc40b04da05d2066c0170152114c00480b7019317340c740a9807a005c035c155027100f600490d080171ed40a8864901521444005806b1b6206ac3cb4031819200f408d88c7021d003e08f87a28013003c2d98031001222b44dc40318f3a00c400480cc80032c4c000405980b200020c4cb0d0001060e233800082ff103c000417d950a00020aac155000105e6112800082ef201c00041759d5a00020b9cb5f000105c6284800082a7054c000416f8822)) (q (ReplayFast.packedGroup 6 0x3c27d85ed0026209c785879d09fe15b41ea85e521261d5c552808b0a4e1b02007c003000a0004004800b000e03c4008853d001e34a4038827280230014004879d09fe005427d85b10002000c00480ad01b20034003800b002a13ec0088387082e03c462f8ba31dea296c0a8813b04fa0a0c36086bf0c7e1d6c2938859007d00560028011001e04ac30e40118002000c00480ad000e002c00680d9001e03c41fb82f50f66116c62f83b5002213ec03a8cbf0bda084c00d8851002a15ac00b85030eae0b3c849854709c6022435e8641013a038c79f821d1a3d005e056800d000e00240018001000a003c1fb8c5f074600542b586870f3a13fc16184ef010603ac052811502f6195c0b688d7109d005606280048023000400180ad0012003406c8007001603c462f83b508b61ecc00785791a52140c6a582610ead003e0048003000202b406c800d0016001c07881670cce003c1fb80110a7a1ecc120850722d643c454c83a3077e093c0288413105e0a8c12b81a90c9100460018009015a002c007866702ce105c00a84fb002215ac2388649039600240068003000202b406c8167178a43c42f7813a8023002400884ff001e0fdc00a84fb028a000c05980cb006e051c043849e802b001400080090016000c00783f70cce045c0b3812b0f3a19240e0858b0c46001402480cb01d2034405280a3010a08cc88d822d00f615648bd400f800602b406c800b000e002400680010cce059c07883890f66090422e850721e234841da802910ae138c2938756801b000c00485368017000c056800100121ab2001c00b0006003405580050006002c066807c8017001400480ad0022000c065800d00b202a436a87051d0a1c1c2b3808f026204742068379099203e427b812d096234640184003800e02b400483f7001615ac0018b930a79000e002800900061e7427f800f0a0603ec002800d015e3a1403b400f800a0034343804b02c2047430e40038012159c00785030022000a007c00500120034694879d01710036007800d0012001c054853d00320fcc005801d0ad50036002841b0012001c007800b0ad6003400a853d002e00641f9801d817a34f41d1801d00f6104c137802c803b00143a5800500020edc13688c701261b4c247843914da046200cc009000e02b4005856b05ae059c04087271809005e002800d0751005600780a9023e043c262400d800a001c0568009001e059c374800b0ad6043400f84ef069e003429e80150bea0e1469e826f074622143668ae1004100360028001001e002c06e80cb023e016401e8163032a3244006819f194e13dc22586d3072e050a007c009015a0364003800f09f60fdc0b386e9001615ac35b801109fe15b416782f508021e5c31a863714b603dc6f48d21104e023400c825901ca0e4479f83370246087402940118f3a0012007c00907ee018c00280090f3a13fc00582c30ad5002e002800f018a02c40028009015a003c062853d07ee0eac00587b4801f002400785030022005c27d80050012170c2b381330b6213fc2ff802c802f00140088109002e32443a580c8802f0014004800f00221e7427f81090266002c00e84ef0b76159c00b805b04da024a00ec0cf0306065c06b839514dd00460078011000a00240c2800901fd0046056800907ee002c0088f0b0a79004607a8004801f02b4002800900161e7427f800f002204cc00a84fb0f66179401685670c0616d464884ef000a00240058133002a13ec0568009000a026c02086950016245c2b3805b152a082c7294015800a043400b4011800e02b4004800f0a7a059c91083f6801f0014004879d09fe003c054806b02b5003e002803701ea1882005c007015a001400486d50dd2055c0b34005800a00540118001001202b4007800b00221b5435680c10cc2450436592670a82002c00791410bb1002e00e80058002001c056800906ee14dc39486390d5a003c27d800b0a7a039c3d986bd07ee179426e8567034e00143ca8604803b0074011c009000e0ddc2b581ff001602f429e872d172e2cea00ec01101a61b5400ac0ad0012004400784fb001614f43d98f0b0bca0fdc2b3804309d5003e00380ad001200041bb800f0a6e0044694850317ca008c2b3400f8002003c0088d290046002428185670012001c4508376801f0024000801100161b5400e85a3002a019400784d5070a057c1458152803b1b5400880d3003a0004011c00b0209007600886d501a605e42c940158012000405684870d5a05dc07980a28023000400481648017002400383770e5a002c29b86390e5e00040048007015a03641bb80110a06002c29b86ad034618e4396816502160fdc5d8854b00d21af42718c5f08b601e2005c4eb001200041bb80150ad607fc00884d5008e007427d8155000200241bb81ff0022140c0b2800b067e0d3c27780550b86159a00ec009003e007200ac0090002059408580110a06027c27d85c300ba159a008c00100120ddc0b2801109d600242ff8015004614dc00386390e5a0fd2011c007001200542ff872d0086012c1fb82f5024210040b9856b0eae0b742a2865109dd005600080ad00121b5435680430096034c090856b03fe002c19f834f014a13bc061811c802300242b38011004600542624023800202b400486ad00cd005605680090ace004427d85e50f66) (ReplayFast.packedGroup 1 0x24002879d09fe003c27d8145097a001400080030012001c05680d9001a002c008853d01e2317c1df83bd0f66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473539 : (runProg 6 (evenMask 217) (s2473539,get4 s2473539 0) p2473539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h45 h52 h58 h59 h61 h63 h64 h110 h122 h123 h125 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2473539 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z913 27),(R Z4132 u45 45),(R u27 Z913 27),(R u27 Z913 27)⟩,(R u63 (R u27 Z1547 27) 63),Z2410⟩,⟨⟨(R u71 Z313 71),Z3902,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1069 6),Z1727,(R Z2643 u113 113)⟩,⟨⟨(R u44 Z534 44),Z3973,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u57 Z1226 57),Z1905,Z2783⟩,⟨⟨Z739,Z4046,Z739,Z739⟩,(R Z1424 u91 91),Z2122,Z2904⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3495,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z974 u52 52) u148 148),Z4150,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2471⟩,⟨⟨(R u1 Z383 1),Z3920,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1105,Z1768,Z2689⟩,⟨⟨Z583,Z3993,Z583,Z583⟩,Z1309,(R u70 Z1950 70),Z2803⟩,⟨⟨Z789,Z4079,Z789,Z789⟩,(R (R Z1480 u89 89) u125 125),Z2185,Z3052⟩⟩,⟨⟨⟨Z187,Z3613,Z187,Z187⟩,Z996,Z1630,(R u57 Z2506 57)⟩,⟨⟨Z450,Z3936,Z450,Z450⟩,(R u71 Z1152 71),(R u44 Z1804 44),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u6 Z635 6),Z4009,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1376 27),(R u71 Z2004 71),Z2835⟩,⟨⟨Z845,Z4096,Z845,Z845⟩,Z1499,(R u44 Z2233 44),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3701,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1034,(R u65 Z1670 65),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u27 Z484 27),Z3957,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1193,Z1864,Z2759⟩,⟨⟨Z686,Z4028,Z686,Z686⟩,Z1392,Z2049,Z2886⟩,⟨⟨Z880,(R Z4114 u45 45),Z880,Z880⟩,Z1523,(R (R Z2328 u105 105) u125 125),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R Z4136 u45 45),Z928,Z928⟩,(R u63 (R u27 Z1553 27) 63),Z2419⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3906,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1076 6),Z1736,Z2677⟩,⟨⟨Z556,Z3979,Z556,Z556⟩,(R u57 Z1234 57),(R u6 Z1915 6),Z2787⟩,⟨⟨Z761,Z4052,Z761,Z761⟩,Z1433,(R u44 Z2130 44),Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3519,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z4155,Z978,Z978⟩,Z1617,(R (R Z2484 u108 108) u110 110)⟩,⟨⟨(R u65 Z399 65),Z3924,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),Z1777,Z2693⟩,⟨⟨Z609,(R Z3997 u45 45),Z609,Z609⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1965 7),Z2807⟩,⟨⟨(R u1 Z798 1),Z4083,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1484,(R u123 Z2215 123),(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3641,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1001,Z1636,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z457,Z3943,Z457,Z457⟩,Z1158,Z1828,Z2742⟩,⟨⟨(R u6 Z644 6),Z4015,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1380 27),Z2019,Z2844⟩,⟨⟨Z856,Z4100,Z856,Z856⟩,Z1509,(R u44 Z2237 44),Z3302⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3749,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1041,Z1693,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z496,(R Z3961 u45 45),Z496,Z496⟩,Z1200,Z1880,Z2764⟩,⟨⟨(R u7 Z700 7),Z4034,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1412,Z2060,Z2891⟩,⟨⟨Z889,Z4118,Z889,Z889⟩,Z1529,Z2343,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3441,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z948 u91 91),Z4141,(R Z948 u91 91),(R Z948 u91 91)⟩,(R (R Z1583 u91 91) u127 127),(R Z2434 u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3912,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1091 70),Z1744,Z2681⟩,⟨⟨Z570,Z3983,Z570,Z570⟩,Z1281,(R u6 Z1923 6),Z2792⟩,⟨⟨Z772,Z4056,Z772,Z772⟩,(R (R Z1454 u61 61) u157 157),(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3525,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z4160,Z986,Z986⟩,Z1621,(R u57 Z2490 57)⟩,⟨⟨Z424,Z3928,Z424,Z424⟩,(R u7 Z1129 7),Z1784,Z2697⟩,⟨⟨Z616,Z4001,Z616,Z616⟩,(R u27 Z1330 27),(R u71 Z1991 71),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z806 1),Z4087,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1488,(R u44 Z2225 44),Z3178⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3661,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1013,Z1640,Z2579⟩,⟨⟨Z466,Z3947,Z466,Z466⟩,Z1172,(R Z1846 u108 108),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z653 6),Z4020,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1384 27),Z2033,(R Z2857 u127 127)⟩,⟨⟨Z866,Z4105,Z866,Z866⟩,Z1513,(R u44 Z2241 44),Z3306⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3817,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1051 u69 69),Z1710,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z513,Z3965,Z513,Z513⟩,Z1210,Z1886,Z2768⟩,⟨⟨(R u71 Z721 71),Z4038,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,(R u57 Z2074 57),Z2896⟩,⟨⟨Z896,(R Z4123 u45 45),Z896,Z896⟩,Z1533,(R Z2351 u45 45),Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3469,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4145,Z952,Z952⟩,Z1598,Z2450⟩,⟨⟨(R u1 Z373 1),Z3916,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1099 70),Z1752,Z2685⟩,⟨⟨(R Z577 u108 108),Z3989,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1938 70),Z2797⟩,⟨⟨Z781,Z4060,Z781,Z781⟩,(R (R Z1476 u89 89) u125 125),Z2170,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3548,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z992,Z1626,(R u57 Z2499 57)⟩,⟨⟨Z440,Z3932,Z440,Z440⟩,(R u71 Z1144 71),Z1797,Z2707⟩,⟨⟨Z625,Z4005,Z625,Z625⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u71 Z1999 71),(R u63 Z2821 63)⟩,⟨⟨(R u65 Z821 65),Z4092,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1493,(R u44 Z2229 44),Z3199⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3689,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1027 u5 5),(R u1 Z1655 1),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z472,Z3953,Z472,Z472⟩,Z1184,(R Z1850 u108 108),Z2755⟩,⟨⟨(R u70 Z670 70),Z4024,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1388,Z2042,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z873,Z4109,Z873,Z873⟩,Z1518,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3310⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3868,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1060 6),Z1721,(R u123 Z2629 123)⟩,⟨⟨(R Z525 u91 91),Z3969,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1215,Z1895,Z2779⟩,⟨⟨(R u71 Z729 71),Z4042,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1420,Z2117,Z2900⟩,⟨⟨Z902,Z4127,Z902,Z902⟩,(R u63 Z1538 63),(R u63 Z2392 63),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3382,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z916 27),(R Z4133 u45 45),(R u27 Z916 27),(R u27 Z916 27)⟩,(R u63 Z1549 63),Z2412⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3903,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1071 6),Z1730,Z2674⟩,⟨⟨(R u44 Z537 44),Z3974,(R u44 Z537 44),(R u44 Z537 44)⟩,(R u57 (R u27 Z1229 27) 57),(R u6 Z1909 6),Z2784⟩,⟨⟨Z749,Z4049,Z749,Z749⟩,(R Z1425 u91 91),Z2124,Z2905⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3498,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z4151,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2481⟩,⟨⟨(R u1 Z386 1),(R Z3921 u45 45),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1110,Z1773,Z2690⟩,⟨⟨Z592,Z3994,Z592,Z592⟩,Z1312,(R Z1952 u110 110),Z2804⟩,⟨⟨Z790,Z4080,Z790,Z790⟩,Z1481,(R (R Z2196 u59 59) u171 171),(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z188,Z3632,Z188,Z188⟩,Z998,Z1633,Z2541⟩,⟨⟨Z451,Z3940,Z451,Z451⟩,(R u71 Z1153 71),(R u44 Z1810 44),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u6 Z638 6),Z4010,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1377 27),Z2005,Z2836⟩,⟨⟨Z847,Z4097,Z847,Z847⟩,Z1500,(R u44 Z2234 44),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3703,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1035,(R u65 Z1673 65),(R Z2593 u122 122)⟩,⟨⟨(R u27 Z486 27),Z3958,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1194,(R (R Z1874 u5 5) u45 45),Z2760⟩,⟨⟨(R u7 Z688 7),Z4029,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1393,Z2051,Z2887⟩,⟨⟨Z882,Z4115,Z882,Z882⟩,Z1525,Z2340,(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,(R Z4137 u45 45),Z931,Z931⟩,Z1562,Z2421⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3907,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1077 6),Z1741,Z2678⟩,⟨⟨Z564,Z3980,Z564,Z564⟩,Z1269,(R u6 Z1918 6),Z2788⟩,⟨⟨Z768,Z4053,Z768,Z768⟩,(R (R Z1450 u61 61) u157 157),Z2135,Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3521,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z979,Z4156,Z979,Z979⟩,Z1618,(R Z2485 u110 110)⟩,⟨⟨(R u65 Z405 65),Z3925,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),Z1778,Z2694⟩,⟨⟨Z610,(R Z3998 u45 45),Z610,Z610⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1971 7),(R u63 Z2808 63)⟩,⟨⟨(R u1 Z800 1),Z4084,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1485,(R u123 Z2216 123),Z3096⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3642,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1002,Z1637,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z459,Z3944,Z459,Z459⟩,Z1163,Z1831,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4016,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1381 27),Z2023,Z2845⟩,⟨⟨Z858,Z4102,Z858,Z858⟩,Z1510,(R u44 Z2238 44),Z3303⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3756,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1043,Z1701,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z501,(R Z3962 u45 45),Z501,Z501⟩,Z1202,Z1881,Z2765⟩,⟨⟨(R u71 Z714 71),Z4035,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1413,Z2061,Z2892⟩,⟨⟨Z892,Z4119,Z892,Z892⟩,Z1530,Z2345,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z949 u91 91),Z4142,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R Z1585 u91 91) u127 127),Z2435⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3913,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1093 70),Z1745,Z2682⟩,⟨⟨Z574,Z3984,Z574,Z574⟩,Z1283,(R u6 Z1925 6),Z2793⟩,⟨⟨Z775,Z4057,Z775,Z775⟩,Z1457,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3545,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z987,Z4162,Z987,Z987⟩,Z1622,(R u57 Z2493 57)⟩,⟨⟨Z431,Z3929,Z431,Z431⟩,(R u7 Z1130 7),Z1794,Z2698⟩,⟨⟨Z618,Z4002,Z618,Z618⟩,(R u27 Z1336 27),(R u71 Z1993 71),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z808 1),Z4088,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1490,(R u44 Z2226 44),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3665,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1019,(R u1 Z1644 1),Z2580⟩,⟨⟨Z468,Z3948,Z468,Z468⟩,Z1176,(R Z1847 u108 108),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4021,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1385 27),Z2034,(R Z2858 u127 127)⟩,⟨⟨Z868,Z4106,Z868,Z868⟩,Z1514,(R u44 Z2242 44),Z3307⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3823,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1053 u69 69),Z1715,(R u123 Z2625 123)⟩,⟨⟨(R Z521 u91 91),Z3966,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1212,Z1889,Z2770⟩,⟨⟨(R u71 Z723 71),(R Z4039 u45 45),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,(R u57 Z2078 57),Z2897⟩,⟨⟨Z897,Z4124,Z897,Z897⟩,Z1534,Z2382,Z3328⟩⟩⟩,⟨⟨⟨⟨Z35,Z3470,Z35,Z35⟩,⟨Z953,Z4147,Z953,Z953⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u1 Z376 1),Z3917,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1100 70),Z1754,Z2686⟩,⟨⟨(R Z578 u108 108),Z3990,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1941 70),Z2800⟩,⟨⟨Z784,Z4061,Z784,Z784⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2172 44),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3550,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z993,Z1627,(R u57 Z2502 57)⟩,⟨⟨Z442,Z3933,Z442,Z442⟩,(R u71 Z1146 71),Z1798,Z2710⟩,⟨⟨(R Z627 u69 69),Z4006,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u71 Z2000 71),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z824 65),(R Z4093 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1494,(R u44 Z2230 44),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3690,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1028 u5 5),(R u1 Z1656 1),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z473,Z3954,Z473,Z473⟩,Z1186,(R Z1851 u108 108),Z2756⟩,⟨⟨(R u70 Z673 70),Z4025,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,Z2043,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z875,Z4110,Z875,Z875⟩,Z1519,(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3896,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1063 6),Z1722,Z2630⟩,⟨⟨(R Z526 u91 91),Z3970,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 (R u27 Z1220 27) 57),(R Z1900 u69 69),Z2780⟩,⟨⟨(R u71 Z730 71),Z4043,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,(R u44 Z2118 44),Z2901⟩,⟨⟨(R u27 Z903 27),Z4128,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1539 27),(R u63 Z2399 63),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3384,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,(R Z4134 u45 45),Z921,Z921⟩,(R u63 Z1550 63),Z2413⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3904,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1073 6),Z1731,Z2675⟩,⟨⟨Z554,Z3975,Z554,Z554⟩,(R u57 (R u27 Z1231 27) 57),(R u6 Z1912 6),Z2785⟩,⟨⟨Z755,Z4050,Z755,Z755⟩,(R Z1426 u91 91),Z2126,Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3505,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4153,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1614,(R (R Z2482 u108 108) u110 110)⟩,⟨⟨(R Z391 u137 137),(R Z3922 u45 45),(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1113 7),Z1774,Z2691⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3995,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1317 u89 89) u122 122),Z1958,Z2805⟩,⟨⟨Z792,(R Z4081 u45 45),Z792,Z792⟩,Z1482,(R u123 Z2213 123),(R u123 Z3083 123)⟩⟩,⟨⟨⟨Z189,Z3635,Z189,Z189⟩,Z999,Z1634,Z2548⟩,⟨⟨Z453,Z3941,Z453,Z453⟩,(R u71 Z1155 71),(R (R Z1822 u52 52) u164 164),Z2729⟩,⟨⟨(R u6 Z641 6),Z4011,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1378 27),Z2011,Z2838⟩,⟨⟨Z849,Z4098,Z849,Z849⟩,Z1502,(R u44 Z2235 44),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3706,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1037,(R u65 Z1679 65),Z2594⟩,⟨⟨(R u27 Z490 27),Z3959,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1196,(R (R Z1876 u5 5) u45 45),Z2761⟩,⟨⟨(R u7 Z691 7),Z4030,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1394,Z2054,Z2888⟩,⟨⟨Z884,Z4116,Z884,Z884⟩,Z1526,Z2341,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,(R Z4138 u45 45),Z937,Z937⟩,Z1563,(R Z2432 u127 127)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3908,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1086 70),Z1742,Z2679⟩,⟨⟨Z565,Z3981,Z565,Z565⟩,Z1274,(R u6 Z1920 6),Z2790⟩,⟨⟨Z769,(R Z4054 u45 45),Z769,Z769⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2142 u58 58) u170 170),Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3522,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,Z4158,Z981,Z981⟩,Z1619,(R Z2486 u108 108)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3926,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1124 7),Z1780,Z2695⟩,⟨⟨Z612,Z3999,Z612,Z612⟩,(R Z1321 u122 122),(R Z1979 u167 167),(R u63 Z2811 63)⟩,⟨⟨(R u1 Z802 1),Z4085,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,(R (R Z2218 u105 105) u108 108),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3644,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1003,Z1638,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z460,Z3945,Z460,Z460⟩,Z1168,Z1837,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z648 6),Z4018,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1382 27),Z2025,(R Z2853 u127 127)⟩,⟨⟨Z860,Z4103,Z860,Z860⟩,Z1511,(R u44 Z2239 44),Z3304⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3810,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1045,Z1705,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z504,Z3963,Z504,Z504⟩,Z1204,Z1883,Z2766⟩,⟨⟨(R u71 Z717 71),Z4036,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1414,(R u57 Z2067 57),Z2893⟩,⟨⟨Z894,Z4120,Z894,Z894⟩,Z1531,Z2346,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z950 u91 91),Z4143,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R Z1586 u91 91) u127 127),(R u44 Z2446 44)⟩,⟨⟨Z368,Z3914,Z368,Z368⟩,(R u70 Z1095 70),Z1746,Z2683⟩,⟨⟨(R Z575 u108 108),Z3987,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R Z1291 u58 58) u154 154),(R Z1926 u166 166),Z2794⟩,⟨⟨Z777,Z4058,Z777,Z777⟩,Z1462,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z988,Z4163,Z988,Z988⟩,Z1623,(R u57 Z2496 57)⟩,⟨⟨Z433,Z3930,Z433,Z433⟩,(R u71 Z1139 71),Z1795,Z2699⟩,⟨⟨Z619,Z4003,Z619,Z619⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u71 Z1994 71),(R u63 Z2817 63)⟩,⟨⟨(R u1 Z811 1),Z4090,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1491,(R u44 Z2227 44),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3668,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1022,(R u1 Z1647 1),Z2583⟩,⟨⟨Z469,Z3951,Z469,Z469⟩,Z1178,Z1848,Z2753⟩,⟨⟨(R u70 Z664 70),Z4022,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,Z2038,Z2859⟩,⟨⟨Z870,Z4107,Z870,Z870⟩,Z1516,(R u44 Z2243 44),Z3308⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3854,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1055 u69 69),Z1716,Z2627⟩,⟨⟨Z522,Z3967,Z522,Z522⟩,Z1213,Z1890,Z2771⟩,⟨⟨(R u71 Z726 71),Z4040,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1418,(R u57 Z2080 57),Z2898⟩,⟨⟨Z898,Z4125,Z898,Z898⟩,(R u27 Z1535 27),(R u63 Z2388 63),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3488,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z956,Z4148,Z956,Z956⟩,(R (R Z1610 u64 64) u160 160),Z2469⟩,⟨⟨(R u1 Z377 1),Z3918,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1102 70),Z1760,Z2687⟩,⟨⟨(R Z579 u108 108),Z3991,(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1944 70),Z2801⟩,⟨⟨Z786,Z4077,Z786,Z786⟩,(R Z1478 u125 125),(R u44 Z2174 44),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨Z161,Z3551,Z161,Z161⟩,Z994,Z1628,(R u57 Z2503 57)⟩,⟨⟨Z443,Z3934,Z443,Z443⟩,(R u71 Z1148 71),Z1799,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z628 u69 69),Z4007,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u71 Z2002 71),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z830 65),Z4094,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,(R u44 Z2231 44),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3691,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1031,(R u1 Z1658 1),(R Z2590 u113 113)⟩,⟨⟨Z474,Z3955,Z474,Z474⟩,Z1190,Z1852,Z2757⟩,⟨⟨(R u70 Z676 70),Z4026,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,Z2045,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z876,Z4111,Z876,Z876⟩,Z1520,(R (R Z2326 u110 110) u125 125),(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3897,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1065 6),Z1724,Z2639⟩,⟨⟨Z527,Z3971,Z527,Z527⟩,(R u57 Z1223 57),(R Z1901 u69 69),Z2781⟩,⟨⟨(R u71 Z732 71),Z4044,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1422 u91 91),(R u44 Z2119 44),Z2902⟩,⟨⟨Z905,Z4129,Z905,Z905⟩,(R u27 Z1540 27),(R u63 Z2401 63),Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,(R Z4135 u45 45),Z925,Z925⟩,(R u63 (R u27 Z1552 27) 63),Z2415⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3905,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1074 6),Z1733,Z2676⟩,⟨⟨Z555,Z3976,Z555,Z555⟩,(R u57 (R u27 Z1232 27) 57),(R u6 Z1914 6),Z2786⟩,⟨⟨Z758,Z4051,Z758,Z758⟩,Z1428,(R u44 Z2128 44),Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3517,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4154,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1616,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨(R u65 Z396 65),Z3923,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),Z1775,Z2692⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3996,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1962 7),Z2806⟩,⟨⟨(R u1 Z795 1),Z4082,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1483,Z2214,(R u123 Z3085 123)⟩⟩,⟨⟨⟨Z190,Z3639,Z190,Z190⟩,Z1000,Z1635,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z454,Z3942,Z454,Z454⟩,(R u71 Z1156 71),Z1826,Z2736⟩,⟨⟨(R u6 Z642 6),Z4012,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1379 27),Z2017,Z2839⟩,⟨⟨Z854,Z4099,Z854,Z854⟩,Z1508,(R u44 Z2236 44),Z3301⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3746,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1039,(R (R Z1687 u105 105) u113 113),Z2610⟩,⟨⟨(R u27 Z493 27),Z3960,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1198,Z1879,Z2762⟩,⟨⟨(R u7 Z697 7),Z4032,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1395,Z2059,Z2890⟩,⟨⟨Z886,Z4117,Z886,Z886⟩,Z1528,Z2342,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z945 u91 91),Z4140,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R Z1582 u91 91) u127 127),(R Z2433 u127 127)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3911,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1089 70),Z1743,Z2680⟩,⟨⟨Z567,Z3982,Z567,Z567⟩,Z1280,(R u6 Z1921 6),Z2791⟩,⟨⟨Z771,Z4055,Z771,Z771⟩,(R (R Z1453 u61 61) u157 157),(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3524,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z984,Z4159,Z984,Z984⟩,Z1620,(R (R Z2487 u108 108) u110 110)⟩,⟨⟨Z421,Z3927,Z421,Z421⟩,(R u7 Z1127 7),Z1783,Z2696⟩,⟨⟨Z613,Z4000,Z613,Z613⟩,(R u27 Z1324 27),(R u71 Z1988 71),Z2812⟩,⟨⟨(R u1 Z804 1),Z4086,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,(R u44 Z2224 44),Z3158⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3651,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1004,Z1639,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z463,Z3946,Z463,Z463⟩,Z1170,Z1841,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z651 6),Z4019,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1383 27),Z2028,(R Z2854 u127 127)⟩,⟨⟨Z863,(R Z4104 u45 45),Z863,Z863⟩,Z1512,(R u44 Z2240 44),Z3305⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3816,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1048,Z1707,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z507,Z3964,Z507,Z507⟩,Z1207,Z1884,Z2767⟩,⟨⟨(R u71 Z720 71),Z4037,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,(R u57 Z2072 57),Z2895⟩,⟨⟨Z895,Z4121,Z895,Z895⟩,Z1532,Z2348,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4144,Z951,Z951⟩,Z1587,(R u44 Z2448 44)⟩,⟨⟨(R u1 Z370 1),Z3915,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1097 70),Z1749,Z2684⟩,⟨⟨(R Z576 u108 108),Z3988,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1935 70),Z2796⟩,⟨⟨Z778,Z4059,Z778,Z778⟩,Z1468,(R (R (R Z2169 u108 108) u110 110) u122 122),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3547,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z990,Z4165,Z990,Z990⟩,Z1625,(R u57 Z2497 57)⟩,⟨⟨Z437,Z3931,Z437,Z437⟩,(R u71 Z1142 71),Z1796,Z2700⟩,⟨⟨Z622,Z4004,Z622,Z622⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u71 Z1997 71),(R u63 Z2820 63)⟩,⟨⟨(R Z814 u145 145),Z4091,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1492,(R u44 Z2228 44),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3670,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1025 u5 5),(R u1 Z1653 1),Z2586⟩,⟨⟨Z471,Z3952,Z471,Z471⟩,Z1181,(R Z1849 u108 108),Z2754⟩,⟨⟨(R u70 Z667 70),(R Z4023 u45 45),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,Z2040,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z872,Z4108,Z872,Z872⟩,Z1517,Z2317,Z3309⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3866,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1057,Z1720,(R u123 Z2628 123)⟩,⟨⟨(R Z524 u91 91),Z3968,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1214,Z1892,Z2776⟩,⟨⟨(R u71 Z727 71),Z4041,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1419,(R Z2086 u45 45),Z2899⟩,⟨⟨(R u27 Z900 27),Z4126,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1537,(R u63 Z2390 63),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3491,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z962,Z4149,Z962,Z962⟩,(R (R Z1611 u64 64) u160 160),Z2470⟩,⟨⟨(R u1 Z379 1),Z3919,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1103 70),Z1763,Z2688⟩,⟨⟨Z580,Z3992,Z580,Z580⟩,Z1307,(R u70 Z1947 70),Z2802⟩,⟨⟨Z787,Z4078,Z787,Z787⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2179 44),(R (R u123 (R Z3050 u91 91) 123) u127 127)⟩⟩,⟨⟨⟨Z163,Z3602,Z163,Z163⟩,Z995,Z1629,(R u57 Z2505 57)⟩,⟨⟨Z448,Z3935,Z448,Z448⟩,(R u71 Z1150 71),Z1800,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z633,Z4008,Z633,Z633⟩,Z1375,(R u71 Z2003 71),Z2833⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4095,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1497,(R u44 Z2232 44),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3696,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1032,(R Z1661 u161 161),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u27 Z477 27),Z3956,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1191,Z1853,Z2758⟩,⟨⟨(R Z682 u110 110),Z4027,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1391,Z2048,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z878,Z4113,Z878,Z878⟩,Z1522,(R (R (R Z2327 u105 105) u110 110) u125 125),(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3901,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1067 6),Z1725,(R u123 Z2640 123)⟩,⟨⟨Z528,Z3972,Z528,Z528⟩,(R u57 Z1225 57),(R Z1902 u69 69),Z2782⟩,⟨⟨Z735,Z4045,Z735,Z735⟩,(R Z1423 u91 91),(R u44 Z2121 44),Z2903⟩,⟨⟨(R u27 Z907 27),Z4130,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u63 (R u27 Z1541 27) 63),Z2409,Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473539 ok2473539)
