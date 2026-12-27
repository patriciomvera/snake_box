import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 61030211084331) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 3187075) (lf 10805813401) (lf 10805813401)) (lf 103916399648923) (lf 14698569923)) (node (node (lf 253969) (lf 16040943823) (lf 253969) (lf 253969)) (node (lf 15503581351) (lf 16644104312) (lf 15503581351) (lf 15503581351)) (lf 34088887451696) (lf 16711884953)) (node (node (lf 99516339626131) (lf 139104060407996) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 126455917625396) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 69825364418591)) (node (node (lf 87421711769747) (lf 3211553) (lf 87421711769747) (lf 87421711769747)) (lf 270246767524986900) (lf 7315529805) (lf 59380406698020))) (node (node (node (lf 873787397950718084) (lf 131407411962027) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235063971) (lf 12482723845) (lf 15235063971) (lf 15235063971)) (lf 8389107771) (lf 121510599237781)) (node (node (lf 1695903) (lf 17248936173) (lf 1695903) (lf 1695903)) (node (lf 97318121824393) (lf 14228267092) (lf 97318121824393) (lf 97318121824393)) (lf 15235326147) (lf 122610379350171)) (node (node (lf 10268893331) (lf 1153061708313116862) (lf 10268893331) (lf 10268893331)) (node (lf 4228243499) (lf 117661166649416) (lf 4228243499) (lf 4228243499)) (lf 360328107062231048) (lf 140202699612319)) (node (node (lf 6241361947) (lf 3211569) (lf 6241361947) (lf 6241361947)) (lf 12819308723) (lf 5436465223) (lf 1062975421309026468))) (node (node (node (lf 1237127) (lf 13429720636300764741676) (lf 1237127) (lf 1237127)) (node (lf 88255274414894044026257412) (lf 16643981317) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021045) (lf 47834259308566)) (node (node (lf 5570207763) (lf 1071986469257216176) (lf 5570207763) (lf 5570207763)) (node (lf 58827831877675) (lf 17046839422) (lf 58827831877675) (lf 58827831877675)) (lf 55531042086981) (lf 51133398294557)) (node (node (lf 18143619751945) (lf 3252619) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (lf 7969930299079227113608) (lf 1153043565163249872)) (node (node (lf 14832607389) (lf 3162439) (lf 14832607389) (lf 14832607389)) (lf 3825639449) (lf 16040714443) (lf 131407143526599))) (node (node (node (lf 368645) (lf 16980484269) (lf 368645) (lf 368645)) (node (lf 8412526040113757855876) (lf 12483354682) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705583) (lf 136903762043093)) (node (node (lf 7748434236364146507923) (lf 140754200363224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053937981860438178) (lf 109962437656616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172895966150788) (lf 139103053766813)) (node (node (lf 119309428007061) (lf 3244303) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550840499) (lf 138553766936676) (lf 12550840499) (lf 12550840499)) (lf 129206375243971) (lf 15504023779)) (node (node (lf 12819112095) (lf 3162463) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 5839167571) (lf 136904835915945)))) (node (node (node (node (lf 548883) (lf 61030076801099) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 1089543) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 51132995625029)) (node (node (lf 647175) (lf 16040911023) (lf 647175) (lf 647175)) (node (lf 31338833174565) (lf 17046757502) (lf 31338833174565) (lf 31338833174565)) (lf 32989107322912) (lf 52233044189267)) (node (node (lf 117108525703317) (lf 8523726942) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 139650057355316) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 14967070927)) (node (node (lf 120407060603027) (lf 3195173) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447603) (lf 14027432139) (lf 130307766132963))) (node (node (node (lf 303109) (lf 1071986469458690218) (lf 303109) (lf 303109)) (node (lf 15235113123) (lf 14227767301) (lf 15235113123) (lf 15235113123)) (lf 68723570860077) (lf 8117540287063797563540)) (node (node (lf 139273) (lf 16040927409) (lf 139273) (lf 139273)) (node (lf 97318121808009) (lf 14630920282) (lf 97318121808009) (lf 97318121808009)) (lf 14161633475) (lf 122610245066907)) (node (node (lf 14429659287) (lf 17249067257) (lf 14429659287) (lf 14429659287)) (node (lf 7449600047) (lf 128656283091016) (lf 7449600047) (lf 7449600047)) (lf 114912455614661) (lf 14967087321)) (node (node (lf 6241361941) (lf 3227955) (lf 6241361941) (lf 6241361941)) (lf 12416508055) (lf 6375989323) (lf 56631493189671))) (node (node (node (lf 40134926082057) (lf 16980484331) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905424130211) (lf 17046683653) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 119311441748167)) (node (node (lf 3422773267) (lf 811091) (lf 3422773267) (lf 3422773267)) (node (lf 10994736874783114616866) (lf 109961363914776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111478853827) (lf 68725718556701)) (node (node (lf 252219172996677640) (lf 3350935) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 11879702701) (lf 136353804124246) (lf 11879702701) (lf 11879702701)) (lf 8560262142083443753096) (lf 1153043564894748832)) (node (node (lf 2214846487) (lf 3162443) (lf 2214846487) (lf 2214846487)) (lf 66524279119897) (lf 8781650092566125297862) (lf 1071984270166999206))) (node (node (node (lf 630829) (lf 1957999) (lf 630829) (lf 630829)) (node (lf 56628003266595) (lf 14228185172) (lf 56628003266595) (lf 56628003266595)) (lf 12819325087) (lf 14564384921)) (node (node (lf 46731190509587) (lf 1153058409375531192) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703019) (lf 125355600674856) (lf 3288703019) (lf 3288703019)) (lf 56629748359235) (lf 16980353229)) (node (node (lf 7969822190145161576596) (lf 3178773) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466531) (lf 138553901154406) (lf 1466531) (lf 1466531)) (lf 129207314800843) (lf 15772475619)) (node (node (lf 14966579355) (lf 3342687) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 6107619411) (lf 15638241449)))) (node (node (node (node (lf 1335429) (lf 495455339819909162) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 1089553) (lf 3422871587) (lf 3422871587)) (lf 855787295844221082) (lf 50583239802948)) (node (node (lf 9961593105864873607174) (lf 131407411994831) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 2066251531580122365960) (lf 11275477032) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 5570601027) (lf 51133398278171)) (node (node (lf 7822122132367603810436) (lf 69826371108926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 8486430125394151096454) (lf 17114587351)) (node (node (lf 120409073901723) (lf 3227943) (lf 120409073901723) (lf 120409073901723)) (lf 103916265447573) (lf 14027432133) (lf 125909316706469))) (node (node (node (lf 1351813) (lf 1941613) (lf 1351813) (lf 1351813)) (node (lf 55528088969251) (lf 14630469637) (lf 55528088969251) (lf 55528088969251)) (lf 8389107765) (lf 990910679573102740)) (node (node (lf 1187977) (lf 17248919761) (lf 1187977) (lf 1187977)) (node (lf 128105521225897) (lf 15436226662) (lf 128105521225897) (lf 128105521225897)) (lf 46734143692867) (lf 8191345281055680184474)) (node (node (lf 14429708439) (lf 17249050873) (lf 14429708439) (lf 14429708439)) (node (lf 16040468655) (lf 117661971955796) (lf 16040468655) (lf 16040468655)) (lf 114912455614601) (lf 17248805081)) (node (node (lf 10537361557) (lf 3277117) (lf 10537361557) (lf 10537361557)) (lf 855785096216887446) (lf 7449862223) (lf 495452590436827174))) (node (node (node (lf 110512261243017) (lf 130307900350669) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517413531813) (lf 1187975) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429847708) (lf 122609976533143)) (node (node (lf 10403094675) (lf 1859795) (lf 10403094675) (lf 10403094675)) (node (lf 102815948431523) (lf 125354526933016) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 14832853205)) (node (node (lf 101715631349911) (lf 3178765) (lf 101715631349911) (lf 101715631349911)) (node (lf 1466419) (lf 126458467762266) (lf 1466419) (lf 1466419)) (lf 58829979639883) (lf 7181475939)) (node (node (lf 4228112411) (lf 3178833) (lf 4228112411) (lf 4228112411)) (lf 66524279021593) (lf 14027448521) (lf 15638257893))) (node (node (node (lf 1679505) (lf 69826438324303) (lf 1679505) (lf 1679505)) (node (lf 11342766243) (lf 14630838362) (lf 11342766243) (lf 11342766243)) (lf 17114325167) (lf 14564368585)) (node (node (lf 46732801155093) (lf 8389492796) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703013) (lf 138549740404776) (lf 3288703013) (lf 3288703013)) (lf 56630151012419) (lf 9298154428528259072156)) (node (node (lf 1269787) (lf 3162391) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 139653681234026) (lf 1482805) (lf 1482805)) (lf 1053962173398221003) (lf 15772442787)) (node (node (lf 8191210140627843104918) (lf 3309933) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576115739) (lf 6107586579) (lf 16712016073)))) (node (node (node (node (lf 1597575) (lf 131407546245291) (lf 1597575) (lf 1597575)) (node (lf 3615787041520735256611) (lf 11274616837) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1548349) (lf 50583239688212)) (node (node (lf 1302663) (lf 140203773452495) (lf 1302663) (lf 1302663)) (node (lf 252227970163572744) (lf 12483436602) (lf 252227970163572744) (lf 252227970163572744)) (lf 3615931174303144902723) (lf 414381199000682522)) (node (node (lf 47830433718291) (lf 140203773386943) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719399) (lf 136351925076026) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 122610245099727)) (node (node (lf 981886983952629915) (lf 3244331) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163571348) (lf 15906480325) (lf 130307497435301))) (node (node (node (lf 188423) (lf 68726792478797) (lf 188423) (lf 188423)) (node (lf 55528894308389) (lf 15435874309) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 47834326425623)) (node (node (lf 1204243) (lf 17248886961) (lf 1204243) (lf 1204243)) (node (lf 8560118005452542083208) (lf 16644186232) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042021443) (lf 999919527894007962)) (node (node (lf 13745439023113) (lf 3187075) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226791) (lf 128657088397396) (lf 12819226791) (lf 12819226791)) (lf 128107132035269) (lf 17248788697)) (node (node (lf 12684894365) (lf 3178821) (lf 12684894365) (lf 12684894365)) (lf 104465954029718) (lf 14966989007) (lf 128108608643271))) (node (node (node (lf 237585) (lf 16980484325) (lf 237585) (lf 237585)) (node (lf 6641602578041397330052) (lf 11275395112) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341791) (lf 999917878962077846)) (node (node (lf 12013723795) (lf 2039929) (lf 12013723795) (lf 12013723795)) (node (lf 129204361715875) (lf 138548666662936) (lf 129204361715875) (lf 129204361715875)) (lf 125908377247941) (lf 121510733455565)) (node (node (lf 88520954912905) (lf 3293453) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840803) (lf 139652607492186) (lf 3959840803) (lf 3959840803)) (lf 12175328519692063703115) (lf 6913024067)) (node (node (lf 6375858207) (lf 3195229) (lf 6375858207) (lf 6375858207)) (lf 12416524441) (lf 14027432137) (lf 16712016103))) (node (node (node (lf 1417373) (lf 13503516619794991923246) (lf 1417373) (lf 1417373)) (node (lf 15503532199) (lf 15436144742) (lf 15503532199) (lf 15503532199)) (lf 4228358193) (lf 119311307448473)) (node (node (lf 83418980840616371454885892) (lf 139104127525053) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7315234853) (lf 116560312827956) (lf 7315234853) (lf 7315234853)) (lf 98531217785703672605851654) (lf 52232909938719)) (node (node (lf 10404224882845128286226) (lf 3195163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661834773) (lf 6241755211) (lf 59930162520101)) (node (node (lf 10625473221738958618640) (lf 3285391) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 270248416591036442) (lf 14295916691) (lf 9150634525732254580904))))) (node (node (node (node (node (lf 286725) (lf 59930565173323) (lf 286725) (lf 286725)) (node (lf 725166411895472272) (lf 3219847) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399583387) (lf 14698569875)) (node (node (lf 385041) (lf 16040943791) (lf 385041) (lf 385041)) (node (lf 8486285992611741450374) (lf 16912449543) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34088887451680) (lf 136903761928345)) (node (node (lf 117108525670547) (lf 1153060608667254972) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992683) (lf 128654940913716) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 12913148743045081579550)) (node (node (lf 102815008792731) (lf 3277089) (lf 102815008792731) (lf 102815008792731)) (lf 252230719546621972) (lf 6241755205) (lf 55531914428452))) (node (node (node (lf 1089541) (lf 131407411765419) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 12483338298) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 119311307415701)) (node (node (lf 1695919) (lf 16040960209) (lf 1695919) (lf 1695919)) (node (lf 128104984289447) (lf 14362001425) (lf 128104984289447) (lf 128104984289447)) (lf 13624729795) (lf 121510733439131)) (node (node (lf 118207768879251) (lf 140203706269886) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468971) (lf 119860189937736) (lf 7449468971) (lf 7449468971)) (lf 40136872591368) (lf 140202699579599)) (node (node (lf 2214830101) (lf 3309873) (lf 2214830101) (lf 2214830101)) (lf 12416606359) (lf 6376005711) (lf 1062977070777794724))) (node (node (node (lf 1368199) (lf 13429788191944845393964) (lf 1368199) (lf 1368199)) (node (lf 88255274414894044227608580) (lf 16644087928) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 139100906021037) (lf 51682885550102)) (node (node (lf 1812127763) (lf 1153052362329948336) (lf 1812127763) (lf 1812127763)) (node (lf 58827831894059) (lf 92369177608216) (lf 58827831894059) (lf 58827831894059)) (lf 97926090784102505085681668) (lf 68725718605901)) (node (node (lf 252219172996694036) (lf 3260675) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 3288719401) (lf 125358687682646) (lf 3288719401) (lf 3288719401)) (lf 8560226109437932765320) (lf 999920078052524192)) (node (node (lf 8117414157133615939732) (lf 3211591) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8120639541) (lf 14966972615) (lf 127008828350631))) (node (node (node (lf 630789) (lf 139104127590605) (lf 630789) (lf 630789)) (node (lf 1368103) (lf 13422362631) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 119311441764505)) (node (node (lf 1220629) (lf 140754200363192) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 116559507521576) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412670172896167501956) (lf 14832804045)) (node (node (lf 101715631349897) (lf 3260687) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170915) (lf 139653278580836) (lf 12148170915) (lf 12148170915)) (lf 129207314784459) (lf 15772459235)) (node (node (lf 14966595743) (lf 3244383) (lf 14966595743) (lf 14966595743)) (lf 136901614280857) (lf 6107603027) (lf 128108608430249)))) (node (node (node (node (lf 548899) (lf 61030076801067) (lf 548899) (lf 548899)) (node (lf 3422855203) (lf 1106053) (lf 3422855203) (lf 3422855203)) (lf 102816351084699) (lf 51132995624981)) (node (node (lf 385055) (lf 17114718415) (lf 385055) (lf 385055)) (node (lf 22542605918217) (lf 10200743953) (lf 22542605918217) (lf 22542605918217)) (lf 1597507) (lf 52233044189259)) (node (node (lf 117110136316053) (lf 8523726910) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906250925) (lf 109963645616186) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 17114587355)) (node (node (lf 120409073885339) (lf 3227941) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995749) (lf 13758980293) (lf 128108474425541))) (node (node (node (lf 565253) (lf 1071986469458493610) (lf 565253) (lf 565253)) (node (lf 8338730055520019054755) (lf 14228168788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860061) (lf 990910679573217428)) (node (node (lf 270353) (lf 17248936145) (lf 270353) (lf 270353)) (node (lf 128104984289445) (lf 15301640209) (lf 128104984289445) (lf 128104984289445)) (lf 15235375299) (lf 122610245001371)) (node (node (lf 10671546515) (lf 17249067257) (lf 10671546515) (lf 10671546515)) (node (lf 11879702699) (lf 136352864600136) (lf 11879702699) (lf 11879702699)) (lf 119310502125765) (lf 14967087313)) (node (node (lf 6241624093) (lf 3277107) (lf 6241624093) (lf 6241624093)) (lf 12819259559) (lf 7449731147) (lf 61029808136231))) (node (node (node (lf 79790579942186610048679940) (lf 15906726093) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413499043) (lf 17046741118) (lf 99517413499043) (lf 99517413499043)) (lf 851282596235411612) (lf 122610110881943)) (node (node (lf 5570256915) (lf 811059) (lf 5570256915) (lf 5570256915)) (node (lf 10994736881380318609451) (lf 116558433779736) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907571876035) (lf 12839352759550854397980)) (node (node (lf 88520954929301) (lf 3178761) (lf 88520954929301) (lf 88520954929301)) (node (lf 11879702697) (lf 138552827412566) (lf 11879702697) (lf 11879702697)) (lf 1663051) (lf 1153042465383121056)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (lf 3825541145) (lf 1712209) (lf 1044962122311188646))) (node (node (node (lf 9887797121271134814212) (lf 69826438324327) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10846892702916925472774) (lf 14362001415) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 17114325179) (lf 136903762043081)) (node (node (lf 46732801122323) (lf 2072701) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 126455112319016) (lf 3020251173) (lf 3020251173)) (lf 47834058006599) (lf 16980353181)) (node (node (lf 7969822186296669536392) (lf 3195157) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466515) (lf 139653412798566) (lf 1466515) (lf 1466515)) (lf 129207314768067) (lf 15504007363)) (node (node (lf 12819095703) (lf 3178861) (lf 12819095703) (lf 12819095703)) (lf 34638710399027) (lf 5839151171) (lf 136904835899593)))) (node (node (node (node (lf 1597573) (lf 486447590205374506) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 1187973) (lf 6644097059) (lf 6644097059)) (lf 855787295844155546) (lf 50583239802900)) (node (node (lf 1302673) (lf 131407411994799) (lf 1302673) (lf 1302673)) (node (lf 252227970163589156) (lf 12080021521) (lf 252227970163589156) (lf 252227970163589156)) (lf 6644342851) (lf 52232909905947)) (node (node (lf 7822230220957683957892) (lf 141304358887647) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8707709976289488486564) (lf 125356808634426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466154191170060422) (lf 14967038111)) (node (node (lf 120409073868947) (lf 3309863) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 14832771277) (lf 130307766132933))) (node (node (node (lf 1613957) (lf 68726792478821) (lf 1613957) (lf 1613957)) (node (lf 55528894275619) (lf 14630821978) (lf 55528894275619) (lf 55528894275619)) (lf 8389107757) (lf 1761367)) (node (node (lf 1319057) (lf 17248919729) (lf 1319057) (lf 1319057)) (node (lf 6789194545579406164104) (lf 15704342545) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530236715075) (lf 999920078253867162)) (node (node (lf 7895918115861830975622) (lf 2105597) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11745452199) (lf 119860995244116) (lf 11745452199) (lf 11745452199)) (lf 128107668906183) (lf 14967054497)) (node (node (lf 12684861595) (lf 3309885) (lf 12684861595) (lf 12684861595)) (lf 104465954128038) (lf 4058707078566841499718) (lf 56631426072614))) (node (node (node (lf 6198790635083801870468) (lf 130307900350637) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905692598437) (lf 10200743943) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022027194524) (lf 999917878962176198)) (node (node (lf 12013707411) (lf 1859763) (lf 12013707411) (lf 12013707411)) (node (lf 129204227498147) (lf 126454038577176) (lf 129204227498147) (lf 129204227498147)) (lf 117111747322053) (lf 14832853197)) (node (node (lf 119307817394327) (lf 3195149) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959857203) (lf 128657491050586) (lf 3959857203) (lf 3959857203)) (lf 58829979607107) (lf 6778806339)) (node (node (lf 6375596059) (lf 3211601) (lf 6375596059) (lf 6375596059)) (lf 12416622761) (lf 14027448521) (lf 136904835916005))) (node (node (node (lf 1286277) (lf 69826438324271) (lf 1286277) (lf 1286277)) (node (lf 127004935774371) (lf 15301640199) (lf 127004935774371) (lf 127004935774371)) (lf 17114325151) (lf 16711885013)) (node (node (lf 46732801187861) (lf 8389361724) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094042157) (lf 139649252048936) (lf 4094042157) (lf 4094042157)) (lf 56630687883331) (lf 1826911)) (node (node (lf 50031738724379) (lf 3227927) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579237) (lf 138555109113976) (lf 31339638579237) (lf 31339638579237)) (lf 1053962173263995074) (lf 8634112179769926238370)) (node (node (lf 1318945) (lf 3342701) (lf 1318945) (lf 1318945)) (lf 279256166205636650) (lf 14430150867) (lf 16712016041)))) (node (node (node (node (lf 1335443) (lf 130307900334251) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 11275378728) (lf 11208532131) (lf 11208532131)) (lf 4094124085) (lf 119311307530437)) (node (node (lf 1433735) (lf 140203773452463) (lf 1433735) (lf 1433735)) (node (lf 97318121824421) (lf 13422362641) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 423388398255423514)) (node (node (lf 47830836387863) (lf 140754603065566) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 138550948364346) (lf 4228259887) (lf 4228259887)) (lf 40136939708425) (lf 140202699612375)) (node (node (lf 1286173) (lf 3260715) (lf 1286173) (lf 1286173)) (lf 828761849185206420) (lf 15906611405) (lf 1062977070778040516))) (node (node (node (lf 319495) (lf 68726792478765) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 15436128358) (lf 55528894341157) (lf 55528894341157)) (lf 95509714816837451367415836) (lf 52232641372183)) (node (node (lf 1543675923) (lf 15638077617) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123400) (lf 16912449553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412161093) (lf 1810525)) (node (node (lf 31337759301653) (lf 3195139) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040452263) (lf 136353669906516) (lf 16040452263) (lf 16040452263)) (lf 128107668906181) (lf 17248788689)) (node (node (lf 14832378013) (lf 3195205) (lf 14832378013) (lf 14832378013)) (lf 104465551376534) (lf 16040730831) (lf 128108608643239))) (node (node (node (lf 368657) (lf 15906676941) (lf 368657) (lf 368657)) (node (lf 8412490009117514285188) (lf 12080021511) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341883) (lf 999917328870719638)) (node (node (lf 14161207443) (lf 141303956185305) (lf 14161207443) (lf 14161207443)) (node (lf 129205167055019) (lf 139648178307096) (lf 129205167055019) (lf 129205167055019)) (lf 7822338331541218279556) (lf 139103053766869)) (node (node (lf 101715631349909) (lf 3326221) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840787) (lf 126459138850916) (lf 3959840787) (lf 3959840787)) (lf 120410416455883) (lf 6913024035)) (node (node (lf 3468267126628559306774) (lf 3244381) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 16711622825) (lf 1712333) (lf 15638257865))) (node (node (node (lf 1679517) (lf 13503584176538449985582) (lf 1679517) (lf 1679517)) (node (lf 11745419427) (lf 15704342535) (lf 11745419427) (lf 11745419427)) (lf 4228358177) (lf 136903762026649)) (node (node (lf 86321931657363) (lf 140754468831452) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 117659824472116) (lf 7315365933) (lf 7315365933)) (lf 98531217821735768159698950) (lf 69825364451407)) (node (node (lf 10404368998033204142098) (lf 3244315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 29140480991253) (lf 7315497035) (lf 55531981545509)) (node (node (lf 88521357631641) (lf 3309935) (lf 88521357631641) (lf 88521357631641)) (lf 279255615845777434) (lf 14698602707) (lf 1925227))))) (node (node (node (node (node (lf 286727) (lf 59930565173291) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 57349) (lf 1335331) (lf 1335331)) (lf 105015911276715) (lf 8043744303020015894674)) (node (node (lf 647185) (lf 17114718439) (lf 647185) (lf 647185)) (node (lf 1384489) (lf 16912539772) (lf 1384489) (lf 1384489)) (lf 34088887386144) (lf 9150562459341049888920)) (node (node (lf 117110136283283) (lf 2089087) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 136351522422836) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 12913288357382577569822)) (node (node (lf 120407194837147) (lf 3326241) (lf 120407194837147) (lf 120407194837147)) (lf 270245118056103956) (lf 7315497029) (lf 486444291670442020))) (node (node (node (lf 73733) (lf 129207851638955) (lf 73733) (lf 73733)) (node (lf 12013854883) (lf 13422362629) (lf 12013854883) (lf 12013854883)) (lf 33539064504349) (lf 121510330671253)) (node (node (lf 927837191354318982) (lf 17248936169) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160359) (lf 14362484822) (lf 128105521160359) (lf 128105521160359)) (lf 14161600707) (lf 121510733373595)) (node (node (lf 10671562903) (lf 17249067261) (lf 10671562903) (lf 10671562903)) (node (lf 4228243495) (lf 125357748158536) (lf 4228243495) (lf 4228243495)) (lf 43985364631560) (lf 140202699579551)) (node (node (lf 6241394717) (lf 3162419) (lf 6241394717) (lf 6241394717)) (lf 12819308711) (lf 7449747535) (lf 1892455))) (node (node (node (lf 1630343) (lf 13429788191944442740780) (lf 1630343) (lf 1630343)) (node (lf 95119098552483) (lf 16912449541) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 423386199232135190)) (node (node (lf 3422740499) (lf 1153052362061512880) (lf 3422740499) (lf 3422740499)) (node (lf 58827831861283) (lf 98966247473176) (lf 58827831861283) (lf 58827831861283)) (lf 97926681079912863791333380) (lf 68725718605853)) (node (node (lf 252215324504653832) (lf 3293443) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 3288703017) (lf 126458199326806) (lf 3288703017) (lf 3288703017)) (lf 8560262138234951729288) (lf 1153043565163249824)) (node (node (lf 1302559) (lf 3227975) (lf 1302559) (lf 1302559)) (lf 31339638497305) (lf 16040714439) (lf 131407143297191))) (node (node (node (lf 368669) (lf 139104127590573) (lf 368669) (lf 368669)) (node (lf 56627600613411) (lf 13422878792) (lf 56627600613411) (lf 56627600613411)) (lf 11732696719070832476190) (lf 14564384969)) (node (node (lf 29138736029715) (lf 140754200232120) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944578930204834) (lf 117659019165736) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1630279) (lf 16980353237)) (node (node (lf 6789122479188201341064) (lf 3293455) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 128658296356966) (lf 12148170899) (lf 12148170899)) (lf 120410416439491) (lf 15369789635)) (node (node (lf 10671579287) (lf 3277151) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 5704933443) (lf 16712016101)))) (node (node (node (node (lf 9518817198302440767492) (lf 495455339820105802) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 139269) (lf 6644080675) (lf 6644080675)) (lf 7010609527555859234970) (lf 46734814781461)) (node (node (lf 647199) (lf 17114718383) (lf 647199) (lf 647199)) (node (lf 26940786663433) (lf 10201735192) (lf 26940786663433) (lf 26940786663433)) (lf 4765294659) (lf 52233044189211)) (node (node (lf 117110136348821) (lf 8523595838) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992677) (lf 116560715481146) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 14967070879)) (node (node (lf 102815008776339) (lf 3309861) (lf 102815008776339) (lf 102815008776339)) (lf 103915996995733) (lf 14832738507) (lf 128108474425509))) (node (node (node (lf 1122437) (lf 1062978719843958954) (lf 1122437) (lf 1122437)) (node (lf 1351717) (lf 14362001413) (lf 1351717) (lf 1351717)) (lf 4094074925) (lf 972894631594852500)) (node (node (lf 401425) (lf 17248919785) (lf 401425) (lf 401425)) (node (lf 128105521160357) (lf 15302008932) (lf 128105521160357) (lf 128105521160357)) (lf 8338874188302428700867) (lf 120410684874907)) (node (node (lf 118208171532435) (lf 2105599) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702695) (lf 138551887888456) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 17248805085)) (node (node (lf 3394471143134332141588) (lf 3309875) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 12819259543) (lf 6375989319) (lf 60480052543558))) (node (node (node (lf 79791760533807327459983364) (lf 15906726061) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 1187847) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022429913260) (lf 122609976631447)) (node (node (lf 3025491222364862709779) (lf 679987) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 102816082665643) (lf 117657945423896) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 12839492372788972978204)) (node (node (lf 101715094462613) (lf 3211529) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879686313) (lf 139652339056726) (lf 11879686313) (lf 11879686313)) (lf 58829979623499) (lf 1859683)) (node (node (lf 6375612447) (lf 3293515) (lf 6375612447) (lf 6375612447)) (lf 8120639529) (lf 1513254010252525584) (lf 1071984270166769830))) (node (node (node (lf 1286289) (lf 61030076833871) (lf 1286289) (lf 1286289)) (node (lf 10847144907794593103878) (lf 14362402902) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 140200551866543) (lf 119311441666201)) (node (node (lf 29139004497941) (lf 68726792364093) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009387) (lf 128654135607336) (lf 4094009387) (lf 4094009387)) (lf 56630151028807) (lf 139103053717709)) (node (node (lf 7969822190145161576584) (lf 3227925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824099) (lf 136355146301546) (lf 12550824099) (lf 12550824099)) (lf 981897982156300482) (lf 15504007331)) (node (node (lf 14966579351) (lf 3195245) (lf 14966579351) (lf 14966579351)) (lf 34638710399019) (lf 5839151123) (lf 136904835899561)))) (node (node (node (node (lf 1204359) (lf 495454789460115498) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 10200743941) (lf 3422904355) (lf 3422904355)) (lf 846779546229620890) (lf 46734747664404)) (node (node (lf 1433745) (lf 140203773485263) (lf 1433745) (lf 1433745)) (node (lf 252224121671548936) (lf 12080783412) (lf 252224121671548936) (lf 252224121671548936)) (lf 5033746499) (lf 423388948615282762)) (node (node (lf 7822230220957885309060) (lf 141304358887615) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1433647) (lf 126456320278586) (lf 1433647) (lf 1433647)) (lf 8486466157489772093574) (lf 17114587343)) (node (node (lf 837756402579759250) (lf 3162411) (lf 837756402579759250) (lf 837756402579759250)) (lf 6936804533563976614036) (lf 15906513101) (lf 130307766132901))) (node (node (node (lf 1105927) (lf 59930565189709) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 15301640197) (lf 29140078370853) (lf 29140078370853)) (lf 8389107741) (lf 52232641470535)) (node (node (lf 1450129) (lf 15906513073) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123428) (lf 15704662122) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412128323) (lf 999920078253801626)) (node (node (lf 1253401) (lf 2105593) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 125358553464916) (lf 12819226795) (lf 12819226795)) (lf 119310502125705) (lf 17248805073)) (node (node (lf 14832345243) (lf 3309887) (lf 14832345243) (lf 14832345243)) (lf 104465954128022) (lf 14027448523) (lf 60480052314150))) (node (node (node (lf 7379382255801213173892) (lf 139104127639757) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229469349) (lf 10201653272) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 999917878962176150)) (node (node (lf 14161191059) (lf 1728691) (lf 14161191059) (lf 14161191059)) (node (lf 129205167038635) (lf 128653061865496) (lf 129205167038635) (lf 129205167038635)) (lf 125907840344261) (lf 16980353243)) (node (node (lf 101715094462601) (lf 3244301) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187619) (lf 136354072559706) (lf 3557187619) (lf 3557187619)) (lf 12175256455500821782594) (lf 6778806307)) (node (node (lf 4228112407) (lf 3342673) (lf 4228112407) (lf 4228112407)) (lf 12416622745) (lf 1712335) (lf 128108608659657))) (node (node (node (lf 1417349) (lf 69826438291535) (lf 1417349) (lf 1417349)) (node (lf 11745435815) (lf 15301927012) (lf 11745435815) (lf 11745435815)) (lf 1144019321196232862) (lf 14564368537)) (node (node (lf 83417800140907063963435012) (lf 68726725247036) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315267629) (lf 102266661453876) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 52232909938767)) (node (node (lf 50031738740763) (lf 3277079) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579221) (lf 139654620758136) (lf 31339638579221) (lf 31339638579221)) (lf 1679437) (lf 1876069)) (node (node (lf 2214846489) (lf 3162479) (lf 2214846489) (lf 2214846489)) (lf 279256166205636634) (lf 14698586323) (lf 15638012073)))) (node (node (node (node (lf 1597587) (lf 130307900137643) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 12080021509) (lf 11476967587) (lf 11476967587)) (lf 4094124077) (lf 119311307530389)) (node (node (lf 1695879) (lf 9372022478413690945710) (lf 1695879) (lf 1695879)) (node (lf 101716168335525) (lf 13422960712) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 122610379350227)) (node (node (lf 10256524826167014998022) (lf 140754603065534) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7449485359) (lf 139650460008506) (lf 7449485359) (lf 7449485359)) (lf 44535120453641) (lf 122610245099679)) (node (node (lf 1946378261) (lf 3309867) (lf 1946378261) (lf 1946378261)) (lf 846776247694688404) (lf 8707854109071898132676) (lf 1062977070778040484))) (node (node (node (lf 581639) (lf 68726792429645) (lf 581639) (lf 581639)) (node (lf 88253503491431971867082756) (lf 15704342533) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 51682885648454)) (node (node (lf 1812111379) (lf 1153052362330144976) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034107016) (lf 16912621692) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505183301) (lf 51133398294605)) (node (node (lf 18143619768329) (lf 3219847) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040583343) (lf 138552693194836) (lf 16040583343) (lf 16040583343)) (lf 128107668971721) (lf 17248755921)) (node (node (lf 12684861589) (lf 3227973) (lf 12684861589) (lf 12684861589)) (lf 1515577) (lf 13893198023) (lf 131407277777063))) (node (node (node (lf 630801) (lf 15906676909) (lf 630801) (lf 630801)) (node (lf 8412526037914533249156) (lf 12080701492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523341871) (lf 14564384981)) (node (node (lf 12013756563) (lf 141303956054201) (lf 12013756563) (lf 12013756563)) (node (lf 129205167022243) (lf 98967321215016) (lf 129205167022243) (lf 129205167022243)) (lf 8412634141899923931268) (lf 121510733455517)) (node (node (lf 119307817394325) (lf 3162383) (lf 119307817394325) (lf 119307817394325)) (node (lf 11289668610479358230546) (lf 128658162139236) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 129206509478091) (lf 7181459523)) (node (node (lf 10805829787) (lf 3277149) (lf 10805829787) (lf 10805829787)) (lf 16711622809) (lf 1712329) (lf 15638257833))) (node (node (node (lf 1679533) (lf 16040943847) (lf 1679533) (lf 1679533)) (node (lf 127005338427555) (lf 15704580202) (lf 127005338427555) (lf 127005338427555)) (lf 4228259873) (lf 16711885001)) (node (node (lf 99516071190675) (lf 140754468831420) (lf 99516071190675) (lf 99516071190675)) (node (lf 3984766962290204688420) (lf 119858847760436) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 118210990497987) (lf 69825364451359)) (node (node (lf 10404369013426501156891) (lf 3277083) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33538661720085) (lf 5436448837) (lf 59930162274341)) (node (node (lf 10805829789) (lf 3342703) (lf 10805829789) (lf 10805829789)) (lf 105016045559979) (lf 14430134467) (lf 61030211084387))))) (node (node (node (node (node (lf 286739) (lf 59930564976683) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 1105925) (lf 2617548835) (lf 2617548835)) (lf 105015911276699) (lf 1744981)) (node (node (lf 253959) (lf 16040911055) (lf 253959) (lf 253959)) (node (lf 26940786663461) (lf 17046683655) (lf 26940786663461) (lf 26940786663461)) (lf 34088618950688) (lf 1794139)) (node (node (lf 99516339658901) (lf 69826438225983) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 138550545711156) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 14967070935)) (node (node (lf 102814874558611) (lf 3178789) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524872212) (lf 7315628109) (lf 59380406452260))) (node (node (node (lf 172037) (lf 1071986469458690250) (lf 172037) (lf 172037)) (node (lf 15235080355) (lf 13422862408) (lf 15235080355) (lf 15235080355)) (lf 68723570860085) (lf 990910679573217476)) (node (node (lf 1187857) (lf 16040927441) (lf 1187857) (lf 1187857)) (node (lf 101716705222821) (lf 14630469649) (lf 101716705222821) (lf 101716705222821)) (lf 15235342531) (lf 122610245066955)) (node (node (lf 118208171548823) (lf 17249067261) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (lf 43985364615176) (lf 9371950412022486253726)) (node (node (lf 4093878293) (lf 3195187) (lf 4093878293) (lf 4093878293)) (lf 12819308695) (lf 5302214727) (lf 61029808365639))) (node (node (node (lf 1122313) (lf 15906726117) (lf 1122313) (lf 1122313)) (node (lf 99517145063587) (lf 16912523388) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 122610110882003)) (node (node (lf 5570224147) (lf 1153051262549885104) (lf 5570224147) (lf 5570224147)) (node (lf 10994520702001000833058) (lf 102264782405656) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681115943859833552900) (lf 68725718556749)) (node (node (lf 252219172996694024) (lf 3326211) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 11215841098488869093392) (lf 128657222615126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8560262142083443769480) (lf 1153043565163184288)) (node (node (lf 2214846491) (lf 3342663) (lf 2214846491) (lf 2214846491)) (lf 66524279119913) (lf 16040845519) (lf 1071984270166999238))) (node (node (node (lf 630813) (lf 9298226494919463764140) (lf 630813) (lf 630813)) (node (lf 56628003282983) (lf 14227767303) (lf 56628003282983) (lf 56628003282983)) (lf 12819325103) (lf 16711885015)) (node (node (lf 46730922074131) (lf 136904768684216) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 119858042454056) (lf 1417261) (lf 1417261)) (lf 47833655337027) (lf 14832803997)) (node (node (lf 7969714099905612644488) (lf 3326223) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1532083) (lf 136354877866086) (lf 1532083) (lf 1532083)) (lf 129206509461699) (lf 15369789603)) (node (node (lf 12819095707) (lf 3318163) (lf 12819095707) (lf 12819095707)) (lf 1116994424494424216) (lf 5704933395) (lf 15638241481)))) (node (node (node (node (lf 1204357) (lf 495455339820105770) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 1187845) (lf 2886000675) (lf 2886000675)) (lf 855787295844221098) (lf 51132995510293)) (node (node (lf 647215) (lf 140203773485287) (lf 647215) (lf 647215)) (node (lf 26940786647049) (lf 11274616849) (lf 26940786647049) (lf 26940786647049)) (lf 5033730115) (lf 51133398278219)) (node (node (lf 6641530511650192507012) (lf 69826371108926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906218149) (lf 117660227125306) (lf 15906218149) (lf 15906218149)) (lf 7896134315035445444742) (lf 14967038159)) (node (node (lf 120407194820755) (lf 3211559) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447589) (lf 15906480331) (lf 130307497681093))) (node (node (node (lf 1220741) (lf 1071985919098699946) (lf 1220741) (lf 1220741)) (node (lf 29139809902627) (lf 14362386518) (lf 29139809902627) (lf 29139809902627)) (lf 4094074909) (lf 990909030104334484)) (node (node (lf 663569) (lf 15906709713) (lf 663569) (lf 663569)) (node (lf 101716705222793) (lf 15435874321) (lf 101716705222793) (lf 101716705222793)) (lf 1613893) (lf 999920078253867210)) (node (node (lf 14429642899) (lf 17249050873) (lf 14429642899) (lf 14429642899)) (node (lf 12819243183) (lf 139651399532616) (lf 12819243183) (lf 12819243183)) (lf 110514274869385) (lf 14967054545)) (node (node (lf 10805813403) (lf 3326259) (lf 10805813403) (lf 10805813403)) (lf 12819161239) (lf 7449731143) (lf 60480052543526))) (node (node (node (lf 79791760605864921497911300) (lf 139104127639781) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229436579) (lf 1105937) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022429913244) (lf 118211661586583)) (node (node (lf 10134659219) (lf 6577340466) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 119856968712216) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 12839492372788570325020)) (node (node (lf 119307280507029) (lf 3227913) (lf 119307280507029) (lf 119307280507029)) (node (lf 797232803100295312) (lf 125358956118106) (lf 797232803100295312) (lf 797232803100295312)) (lf 50033081278531) (lf 6913040483)) (node (node (lf 2080595991) (lf 3342667) (lf 2080595991) (lf 2080595991)) (lf 8120639513) (lf 114912858317001) (lf 1071983720075411622))) (node (node (node (lf 1417361) (lf 61030076833839) (lf 1417361) (lf 1417361)) (node (lf 96218610196643) (lf 14630469639) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 136903762043033)) (node (node (lf 46731190542357) (lf 8389492828) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234859) (lf 136350717116456) (lf 7315234859) (lf 7315234859)) (lf 56630687899719) (lf 139103053717661)) (node (node (lf 7969822190145161560200) (lf 3277077) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824083) (lf 138554169589866) (lf 12550824083) (lf 12550824083)) (lf 1053955576194228418) (lf 15772442819)) (node (node (lf 14966841503) (lf 3244397) (lf 14966841503) (lf 14966841503)) (lf 33539064487963) (lf 6107586627) (lf 128108474212521)))) (node (node (node (node (lf 1335431) (lf 131407546245347) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 10201636888) (lf 6644129827) (lf 6644129827)) (lf 855786745484361882) (lf 414377900465750036)) (node (node (lf 1695889) (lf 140203773485231) (lf 1695889) (lf 1695889)) (node (lf 252227970163589128) (lf 12482723857) (lf 252227970163589128) (lf 252227970163589128)) (lf 5570617411) (lf 423388948615282714)) (node (node (lf 1237015) (lf 141304358756543) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 128655343566906) (lf 3288719403) (lf 3288719403)) (lf 8486466157489704943750) (lf 17114587295)) (node (node (lf 981871590655615122) (lf 3195179) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163571364) (lf 14832738501) (lf 128108474179749))) (node (node (node (lf 73735) (lf 59930565189677) (lf 73735) (lf 73735)) (node (lf 55528357437477) (lf 15301910628) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 52232641470487)) (node (node (lf 1712273) (lf 17248886993) (lf 1712273) (lf 1712273)) (node (lf 8560081976655523119240) (lf 16643981329) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505150531) (lf 990912328639266970)) (node (node (lf 18143619768341) (lf 3162371) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 126458065109076) (lf 16040452267) (lf 16040452267)) (lf 119311039013061) (lf 14832836817)) (node (node (lf 10805813397) (lf 3350935) (lf 10805813397) (lf 10805813397)) (lf 101167016493206) (lf 14027448519) (lf 495452590436827174))) (node (node (node (lf 7379454313395251101828) (lf 139104127639725) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229502117) (lf 11274616839) (lf 125906229502117) (lf 125906229502117)) (lf 4228341807) (lf 972895731106496662)) (node (node (lf 10403111059) (lf 15168323762) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 136349643374616) (lf 102816082649251) (lf 102816082649251)) (lf 125908377215173) (lf 14832853149)) (node (node (lf 119309428007063) (lf 3260685) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187603) (lf 138553095848026) (lf 3557187603) (lf 3557187603)) (lf 12175328513094859710530) (lf 7181492323)) (node (node (lf 6375596055) (lf 3178845) (lf 6375596055) (lf 6375596055)) (lf 16711622837) (lf 14027432137) (lf 128108608659625))) (node (node (node (lf 1679493) (lf 69826438291503) (lf 1679493) (lf 1679493)) (node (lf 127005338443943) (lf 15435874311) (lf 127005338443943) (lf 127005338443943)) (lf 4228358201) (lf 136903762026697)) (node (node (lf 83418980732527781374738436) (lf 68726725247036) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094009381) (lf 109963242962996) (lf 4094009381) (lf 4094009381)) (lf 98530627489893313900199942) (lf 69825364451415)) (node (node (lf 50031738707987) (lf 3162395) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834789) (lf 139654889193596) (lf 33538661834789) (lf 33538661834789)) (lf 5167996997) (lf 59930162520133)) (node (node (lf 2214830105) (lf 3211631) (lf 2214830105) (lf 2214830105)) (lf 279256166205571098) (lf 14295916739) (lf 136904835670185)))) (node (node (node (node (lf 1597603) (lf 131407411962059) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 12080685108) (lf 12013838499) (lf 12013838499)) (lf 4094124061) (lf 121510330785989)) (node (node (lf 1433759) (lf 16040960233) (lf 1433759) (lf 1433759)) (node (lf 128104447402149) (lf 14227767313) (lf 128104447402149) (lf 128104447402149)) (lf 14161584323) (lf 122610379350219)) (node (node (lf 10256777031044682629126) (lf 140754602934462) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (lf 43985364631620) (lf 140202699612367)) (node (node (lf 4093878299) (lf 3178801) (lf 4093878299) (lf 4093878299)) (lf 846777897163456660) (lf 1695823) (lf 1044961022799544484))) (node (node (node (lf 1122439) (lf 68726792429613) (lf 1122439) (lf 1122439)) (node (lf 88255274378863047984037892) (lf 15704563818) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 51682885648406)) (node (node (lf 3422724115) (lf 1153052362330144944) (lf 3422724115) (lf 3422724115)) (node (lf 1400875) (lf 17046683665) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 68725718605909)) (node (node (lf 31337759301641) (lf 3227907) (lf 31337759301641) (lf 31337759301641)) (node (lf 8781505959783715651750) (lf 139652204838996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443769540) (lf 17248755873)) (node (node (lf 14832345237) (lf 3342661) (lf 14832345237) (lf 14832345237)) (lf 3825639465) (lf 14966972619) (lf 128108608413863))) (node (node (node (lf 237573) (lf 16980484301) (lf 237573) (lf 237573)) (node (lf 8412526040113556504708) (lf 12482723847) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341855) (lf 119311441764553)) (node (node (lf 14161240211) (lf 136904835801273) (lf 14161240211) (lf 14161240211)) (node (lf 837765199746654370) (lf 102265856147496) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670170696942895236) (lf 139103053766861)) (node (node (lf 101715094446217) (lf 3211535) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482931) (lf 136354743648356) (lf 1482931) (lf 1482931)) (lf 120410282221763) (lf 7181459491)) (node (node (lf 10805829783) (lf 3342685) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 1728595) (lf 136904835915977))) (node (node (node (lf 918828892453732484) (lf 17114718443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15503515811) (lf 16643981319) (lf 15503515811) (lf 15503515811)) (lf 4094042145) (lf 14564270233)) (node (node (lf 117108257235091) (lf 140754468700348) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 125356405981236) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 69825364418639)) (node (node (lf 10404369013426366930962) (lf 3178785) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 270246767524986916) (lf 6241787981) (lf 59380406698052)) (node (node (lf 10805829785) (lf 3252619) (lf 10805829785) (lf 10805829785)) (lf 105016045559963) (lf 14430134419) (lf 61030211084363))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc44734bcf979e28e2000cc7f14820f3c0004bcf993228d2290c2550fd21e72000c521022e00045e78a489853218422388fc979f00a4013802518c2052451481f3185230e450e8383070e305c1a888cb083210c45108a45124e2f3a614ca0f140e11cc23584711442029438a892d123616ec3a386bb0dca3154522463789de1eb2000c029004e00041c18387182e0d444658419086228845228933179d00062908c611452045c50e835f000228e461c8455121a1bdc51885f511ae1d343b08c29146900062908c61145228741af811b022e30c44af893d134e000461c8455121a18dc37b88cf14621d342fa88d698730d7c61c4001943a0d7c001800111960d74614845b146a243448586f710d628c451e85f5186b1d8c46b4521945a31fc52081170a420f240148027004a0e1c1c1814908f630d2506c2550fd225c63b188470f39148663f8a41079e28b408b8027004a14844b88a49029207cc64849718a4231fc52083cf143a0d7c51681170056009c0128001140a05240f981c9023e25cc4a08961186228e461e8a290c3231dc30a8c070d7619942ef8a31144a1c1c65345218a4224b4524452198fe29041e78a1d06be28b408b8063141a00ac0138025000228140a481c9023e25c44b98939128227444b08c31147230f45148c770c2a199439885df144a196c27285210b9a31062d18c78987b17cc61e865d08aa19541dd870f188130c61af8c3108aa30e61dd83b504c60f4c61c4c91987628a4388802b004e00946548c9093c328044f04ca98cca185430c8a250bbe1aec653c65b0e8e13942e5852096ff2dfc46b496793d22526048894912cd324661d8ca898ff329c08b8c7f126a3242658c42707e931fe653893518fe19cc6464bcf941e00ac0148023179e23f447f81b51062166c03f878510ca28d263fcc7f18f62874014802511ca0f6c50c82990052009c23f8386995f234c4144cad83261ae263ac5fb18e9329e5168667194d32ae4668614994f045c5168935194e32a663b8a28994f17cc32b84e5005600942918c731449329624d8510994721d44844c778056009c63b4ca18de6243264fc85b00fd327642388c09883283c5038023050209fc62080a499370f6c3f988e6993300ac0148c22992f135c3cd4b9190be2e4264ac367082132461de83c10796287450c8c031922238a649c74f0f59324613182790fee1fb451c8a25146a13bc647c74f0f6532366308a28991709e43e44c8986ce11ac2084c878b8a2312642c7231132246a641c5050f8d320619c80a498ff009c012814898fb199c63dc3d711c931e62d2890898ef185460385df146231d6383865498e71fc44704c718936189a3dbc86b0f6d31be269862692ef28044bb4c6d921a16c44854c6b86c21042634c09102f6257c633ca0312f1319631e85af1211318e220841098c300ac0138c58979f283c0118bce98bf17544614c5d8e2a2f1a62dc4d900fd31662f0861498af0d7c1eb83b498ab10844794c538e3215a435c4c51899a189a627c86500fd3136442891c9897142c32d4c498cc22392623c3d71885301e0158027180d31163338c43926a2392620cb7f0e26195261fc5f30cad30f62f9890d0cba1bcc32a4c3b8be619743888654987330e450c4c35919a30d261cc029004a0a5261bc71d0cb530c65068a05121a242c2d88c30986b00ac0138615145217cc32e86550de61c444868a48986717d461943b186be0f4c1d84c338da21aca618c877012130be442891a985b0d7c1e983b69857199c5fe4c29805600a43c14c278e36196a612c4ed0f59308e3a78782979f23fc20a88fd0dd6166c5e74c2186d60da40104c1f93fe264260ec41b07e5306e3f288e298331f6c44287cc982f0d4c60ac029004e0e0a602c5051809304e26b85489823213c47e4c0f89ea18f42d887ac981b14143e549c593fe2712605c757119d30262f486f509ea18f2603c5e30c2930162f9865f0cad2fee015802517f5300e1af83d7076d30063338bff8fb22ff649a88e097f7148c2d0852697f313d43ab886d0f592fde4be899b93f2266a5fac353084e0dfa5f9c4bf0f052fc63a7878097df24ac34088e497db178c4674bcd8b1a2f325f5c5f30cc219525f4c317058d2f9e3cf879d0b32217403f4be58f3e1e742cc84da97b717145ed4be385ba20ba5f0c87d105d2f7e30a878301c608b41ce4bdd8ea220cc4064bdb867a02925ecc92912352f5e3b6802097ab15ac16e802097a71d4440a4bd18b1e2f3e182807e979b163c47d440191aa10043594bcb924a247a5e4c76711ad2f1e4928bc59116246a5c2cb8500192f0e0718612978308b43d04bbf88de1c944914bbd924a24725ddc1930d652ee625c877e976f12fc3084bb58ed2235a5d9c00d04762e4a5d8c6df00fd2ebe2228854975b0db41b78020975720a441783110b1e01fa5d4c92511f92e9e4248900974b249447d495380d607e44a98a0313012e8e4af8ba180d624f44a94b9f927203ac5cec93700192e6e3b7856b10592e663b7877100412e5e0798b95801a2e4e0358937140225425c7cb8f12b92e46430807e971f28044e8485590ae215403f4b8d8ad21c7c3574b8b91a62de25c4c43111e12e1e2828652970b024449d8a0312bd2e0e4af80909703128424e882696ff17f42ff802096fb09cc3e54b7b8252195a5bcc2790f95) (ReplayFast.packedGroup 6 0x24ec55e883311e924ee1168239152a18cc69e8a8d07a208c43a88a4d141e029c0498a5108822a646978671153a01241af839b01c604140a48145026607245c984e709d6003449d83b7127a098c4af8297068602425c9c0490a4614942be8b929a4f10641528a9104722a541c48bdf1a422ae455a87510d76349c2208a991a5e34a46a14d3d821632ca694c6bb04722a5411684af0b0634a4071810b17262a32697c5ed19f534a61cd88d50c5d349e69e8ab49a2324644614b9387a208c411b8a4d141e029c3388a9d009212cc0a4800d03ee2e4a5efcd2115720e241528a9104722a541168ab50ea201b45098aa10bc234cc68c8bdf1a4e0e6c1cb84bf01c6106454e86130cfe2a3408883d1017234ba5efcab5054a2a4411b823104722a541c48aa11a661d442f08d19045a293450780a7012e01c40368a1307aa2a3469486bb1a220e745ef81110972007405c80d501a200342b789371272254403586c10d6e2aa2694cd331a52184c25c8d229a232ad411682a5152208dc1188239152a0e243a88aa10bc2346469983bd1a222af42208a99119e0d6c20c83d5151a1aec6978d438efe35064188d31926623ea697c231046e293450780a70972183c00689371272254403581f71a5d34465508d330bc21d445268a0f014e01b450988330efe33bc25c8a9d0cfe2a3469186130d9201ac4a88939126e003405c8111073a106469d4cfb86b6233a1c4c2a5152208e454a8aa51a620f545528ab50ea234445508389157a20cc677866515390e261528a91047208dc1188aa51a6234445508a8d152a2ad43a883890722199454e8cef097e20c469486bb0f7b24cc48143899a420a94548822d047208dc1188aa51a6234445508a95151a2ad43a88775016e02d405980950126199454e8cef097e20c469486bb12661d1c69f8cfb1186192c388838908821fe423a87bd077534fe1af839c9a7b2af469dc83311e134c61528a9104722a541168ab51a622af441988f1083234d2698cd310cd22a3269cc5e50bce2e52698c2a515222ad432e8d309a6f038c6594d3586be0e5a698c239152a08c411b822d154234cc6988a511426038c691839b09160d8c1b280209a671d4441a84c10efd34c605b80b31266199454e84bf0c32185435d85e30e8e1c1c5544d2f89120a3c0a44d2b80da284c1cb839f06ca0442694c7510efe186430888351a5534861528a9104722a541188237045a2ad43a88d2107ae34a4552866f0cc22a34550877f106220cc41a8abd1a361aec696c6190c2234ae2f28d229a532ad46938aa1156a1d443bf883110662af468d86db0c422aa41cd85e91a31349e3a885e11a321854071839a99f702dc05a8cfa9a43348433e8a9c9a4b0f5c1cd4d23949a283c05380e701de2e52690c4bf1a3f19cc5504d1d8ade12ac46b4d1b925e23ea68cc351119d0a961528ab1045a02d405887dd04f20ada687c1f701da050a5d1c45507752646501893a8f632e8c04842a5845a2ad43a882a50f622a541198d0f158221ac1428a4d016a02c405387af0f5a098c15b87f5153a13b4484890b064a07644a0c09112c225044c8826a9a2f2054407857b0aa9343e4928abd1a1720cc5c447b1956a0f4c3a880b501620acc13187af10d63402152c7a5045a2ad43a880b7016a02c404b80950f6220c44198837106a1df446188c7157a21a444e87f511fa23ec1528d0b05650a9620c8a9d050a1d441de82a50f5e1eb410384ef09d22a9468786db0cc62aa45468d17119e34641e98a949a330d441a98a9908d60eec325891e9a2f293450780a7119a17c40068937127225444c3806b047a344e07683809a1f1aec55086110bc61b545544c5981e231623d8c22d156a1d443bf84af0f622a7425f8aa11a1e2ae46898d1707862a5268bc3bd06be0e6c0858d15879e2a32689cab50ea208b425787b1153a12fc55080b50162345415982631a25345655a8751045a12bc3d88a9d097e2a842598d151a2e344e68987b29a2f21ac560886f10d2081c1428a4d141e0f4c135891d152a263c22a846b127a2a6449d835308360fd400680bd070134563d68d1389de344632e8aa49a1f02d405887f307b60af23d8c0b7016a02c43fa88c5056e150c434826309ca1ec2686c2b710d2342e13187ae9a130f0c1a9841b06fd341e4a8806a9a0b1784681c0f10c2534064968ac099ff0c8c1634b9d92722e7267ec4ef0c7933ee41888c699f310c44794cf786a633d6078838099e71d44678c83319df12fc3bf4c538bf6314a676c09110f225944f389fa99d7196c32a86650a2133a650089c8889f12742c584e0889b113c03c844c99cf17d43594ce591fe23f4671c6ef1721338613c82ba99bf17ec2f986f099bb222413e87c899b72f342b64ca98a1a32a266cc59b00fe1bac4334cd78b2e136a66ac5fd0a161f1c32d8889110e04c40524cd38cce2d0a668c59709c1333e44488c4999b21645564ccb8ec21e7a664c3c5198f01240a446e18bf61ae4357865b01ae1b840ca4bb18dc22ec2662c67f0e91330e28187c6998317743a54c3f8cc630fa65fc7db0f9132f62ee854699770d2c4624cb9918e0cc445e4cb784e20eda65ac8d5076932ce1af839a9953221c3e34ca790621e6a648c7dd0f9131fe51e8833146931e6186807e98ef0f8c4724c6198c228b261ec263076d30e643f8bd89863)) (q (ReplayFast.packedGroup 6 0x6c00f860492f31aec6ab80f1152a257e1eb8c1a81872aa439c869d0d76030c37b86f50df22b044af891b12f219fc0cf8a9c92c32584048497990d22a8446c85e90c66293405b80b1014e283c5468685110a36bc5588d570c222fb43d687af01ce12bc24684e5042200342a1893f0fea27fc548896104ce02424afcaa901861bdc56087390d7619c43728abd153a02dc05a819f1b6d20262778640833f21a44428daf1aa9030e55485e90e72293405386bb033e2b0434a86971212243431e863f065216bc0ea8495018602444af8a0312f2272c4048aa10dca36ac55e48099aae18440ce857702f2155c1f88809119d0fbe3e8879a833f2aa42f4806d00e2067c1f786f10cea34521f7c3bd016602c435d86e515420f3c5468d570c7e038c08b8164833f2aa42f487390d3a1aec0cf86e51542355c30884af07de19fc6dd8a9c87df18fc31e84e511b218cc05b80b1151a1a1409b85431236247c22a84830832227c47e419f955217a431f863d149a029c50786bb157a23bc47986950d2e15ec20c819f05f6169c24a8171018601ac4a88c8914022a6449b89c907de00342ab8dbf8ebe233a6dec09112c627e44ba811c9b77246c6d8c88519fa2ac26d3c7e91521354e1e88d53152136962f98b86975b00740c986209043150454e440b94a2284c410881911ae2eb446a856b1736102c35c469d8e5a1a746d28da7154a1aec6d84db58ce623826d8cabd016e02d46dd8869110a21fc6d78ab1156a36c46da88c69b7702dc05a8db69b7311ac48e4db7918636d641888ee9b631eb447784ef1b6136ce55a887f118536c64198a9d0fce2ab26d7c88510fe2ac43ab8ab49b5b1f6c3f38ab10e9e2ab26d5c0b7016a242447788691062230a6d4c10b02dd369e3888da58d3a2af456086f30d7602dc05a890911de21a44188da38e5a230a6d0ccf915291a76372869c9b3f1d5c3d64d9d86ce103a6b2c4e51ac9366e05980b1077a0f3c54681290cc605b26ccc129187d365e257862c91f308e45f8469d8d3a1c4447c4d95992a2a626c9c41115313646418877e9b1f03c41c14d8d84720dfa47cc8f91581362e34a88cf1212152c3a6880910d236164138ab491f31a743838aa91542178c3968d850de61aec05b80b50d2e2424486817110d2115422d8a9906ce104447c88c29b131da44134d8781c6185a6c2c69d00e201b438386f09b0721643ce4d81803600743b94d7f8bc233f2688c0b70162025c52880711426145c270854297af2944509876b17ad1a7634e8aa1154a178437986bb016e02cc05887291a2218f46ab861109ca038c25781670a822a3454e80f109de12fc54a8ab1155a35f61af8d7b8ec2235a6bcc41911e535c611c83869adf1784379863e9a232a8437981171ae62a9234ecaa50de61aec04b809300e201b434e86f10e4e35bc49387291a2235c408b8aa11ae7178431f4d71954202cc0588d71151a35cc0b34d71954223546b888fd1aae038c0788a95073a01bc50983d310b2096a6b8c0b3016205b45468d5701c603c41cc8a949a231a74038806d0e521bc404980970e4e249c6b788d515422a9437986bb11f234446b88a8d1aee0ed448e809514a2341454a83bb07a6221414140df812601b406f81969aef024c52880db026535c65508aa50bc202cc0588d771ae2059c08b863e9aef2a9405980b11ae635d61ea816e9ae7038c6ab4d11816e02d46884d7180da284c06a81129adf007c00d869d0e2218126b6c0b7016a21fc42488c29ad721a44604d698e161d1a6b3c5e10c21359643487ac9a3f19f468f4d6390d2242268fcd1f1539358622a890c9abf21a448d4d1f956a0a946ad8d1e9abb0f6c1db4d5b8ea22fca1c6cab5054a0e34546867515421d4433f8bf315392f7e1c3841912010e36152838d17bd35661f088e29aaf17843094d558c6e2ac26a9c0b501620ef46704d5184fe1f3a6a7c27f0f95353636a88fe871b2ad44198abd12660e32310c56f0d710e361c68831156a20cc47e8abc871b04d40718ab50ea202dc05a806d142635244188833157a0e342208a991a962b044928ba511861aec3108869110a2a840888ab10c26035406787ad0bc2178c2728aa5184e2aa26a5c0b7016a116c48588691a8f24cc461438d871a2ae420c80e3054a351a6a4c2a517bd351e54a83c9070d2f7e55a8b938ea21e021c6c1350eea02dc05a806d14262f7c5c98831125e231c68d87d90c420454088838d0036007406a8d358ee6235a5c9c2a5156a1d445c94d2f90d61eb25efc2a5156a1d4455e8833172719f43398a9d154212fc3c2493b87ae34d249cc4ef0f650e2643587ae854b2ad41528a9107122f7c49d8b931a8e2a3411c8a9508320ef411882370ea234ec55e8441153234bc6a48751149a283c05381f70ce22a7402489389a93120c244845508b60a1c5608925123a21a444287af1561351e11c83d515293486143848097270a94548893b04722a545c983d515192e4e1528a9104722a541168d3f07120a94548893b077a2f7c1188237156a1d445268a0f014e038c6908119172605240fb8671153a24e6694800d126e24e44a8806b1a8b20d469ec4bd0efd34a625984e70a452e4e1528a9117262f7a693c5eb173934861de81451727012449ec671153924ee1528a9104722a541168d3517be0e246908ab9054a2a4455a84191a4e) (ReplayFast.packedGroup 6 0x6fc3a14e5f91aa104272ec74f166926464c8800c995f32bc20749bd93fe26f272dc419081d396607183809377280c4dd4e47845a391a72bc0d10362044a112c2250446103a72ac8d30ec61d9c170840e9ca70c042074e5190d2248a727c333082d39364358908971f2e3c0484e4b85ba103a724c7f711cd037e1b780de9c8f098c1594e458bf6235a71fce3f0f59390e3f688e29c8317a45994e3f9192190271ec4d50f3538ee20b840f03662eaa64fc85d193d38e648088ad11fd270650089c09c6f1e043c38753098538d613c83b29c6709fc1dd4e318d5e0c440d98bcd00fd38be27786429c5b1c044864d4f8eda353a715c50f0b6e17144604e2988d22f6a713c6ef0dda01fa712c6e90dd601fa711c07b00fa112a710c1ef08e9387e1cd8397037a044270ec421162d2f965f28e1b80661e7a70cc74f19dd35663f98d589c2f09243ce4c818086320270ac5e30c21384e446846d123937be3f98dee9c230d2c44688c49c1f2234706c4711239382e01780330c59382611c87809c0f178c5db4e058cd631ca701c7e50f45380633388e09bff17ec3594dfd8e22246a6fdc3bf1b1937e62f986610c5537de0f5865a9beb11cc48f4df38d661ad4254856e9be31d3c3a88b6492bb28044ae4def87b6238a6f6c49d0add37ae01781bd172137a601780330c5d379e55886e1157a2ab420580c30d761b4455085e10c2212fc54e88ef0fb60fc24faca0113e937961a9837e9bc711ac1dd4d2d81861b5406186d11a59378649488e09bbf2ad46eec83311dd208605b80b109ca13bc4104d2d957a102c696869d016e02cc35d8aa1126a1d24340867d151a2a7455885e1176e2ab405b80b50fca231c4628831108e21a455a87570c22184c47a880f119e12ec258821505da348a6edc3670775376643e87c6993b02dc05a887d1939375e49a88c49a5b1f646968bfc9ba72a646d2c36711ad34b639c86e1157a1aec67988ee9a3b1f94473440b954a1b8420546218cbe3692205cabd0c42102a5eac09500de284c5288dd297331f7454846218c421aec47788f305f620c406185fb0d3a284c52886d10e722a8432a8653025e04a462a8cf9151a2a6454a8b990a1614146be8021153a2ab410284bf107a34b25ccc4e50bf62ac46dd8ac11426294468e87ad10d62ad45cc882717aa20a26ddc74d1a31347604a8a1314a2025c44e8b991a31102e3108ac1157a030c2fd869d016e02d404a80970d7623bc479883119e61064461889d10d2242c22a8c551b2a2a646e7840b081d33ce05b80b51062230c463887d0fa22ad44198aac98430e7454a46e18daa030a310c0c30bf61a74049809700e218844928d6d1b76247c48d8ab110d236bc3d684e50cb611ac1d68d1d0dc1188655e80c30bf61a7405b80b3012e01c4368892d15421d2448f891b0cca21a44428daf10fe2a745588ab519e62ab43d684e50cb618841d688d70eca284c528802118422f22310c01d01ae18826eac825082d374e1148b9905c13746049806d1b9930865098a511841373e049806d06ce37361b581949a330d7c46b40df81ae1042061c69d016e02cc03680710186037c68c86f09b8f08e41c14dbb924a30ba6d0c0b70162294404b85470a92132428b4d9b88d6112a06fc6e501bd364e558886b156925460b38a8c87e302dc05a88311066230443e8ab481bf1a7405b80c301661d245548abd0d76037c552892d158223bc479883108320fc206fc5f301bd103613987c881bf1a74061840d155a2af435d80b701661d245548a4d014e283c4968ac119f223bc4798c55152a20fc41e8833083210d454c806b156a0d844a88a0101be2574485890d0b621bf40488877176a2ac2206c0c30d3a02dc05987491a02030c6dd806d00e21bc455e8d930d3a1aec6e68da10d761a742068ab90be62af452880970ca6195408b8d9b1b9e371c2884dcf8be6129c24d84fd0c5a2a74071810b151a23bc0a288310092369c3cd440d8be62af432986550a1633e454a87d10ec22af42f980b7016a02540378a1314a2315447788f3153220c420c8361186a23043ce8869049e242c01082e108aa035c2064dcd816e02cc49a87489b9721a44854dc986c230d26c9c69d016e030c05987491a0236ec55e86bb11e610646c94dc78fce304a6c9caa515521bdc6c94dc5926a2ae26cac45508b636526c9c095012601bc036809700e22434484845508b621a454c8367081e10440cb801b003a0b842b68763108e209a6c5c5e919f90fc637b85e907e1037e22a809300da116c54c83670822065c06f80d70ca90fc66c58697121a0d440b8845507e2364a609c0b70162304a6e1c9310e9137062b6882c9b77030c34e80b7016634626a5c7e7192d3466499874899d7216405b80b5125e1f94463497989ca0e2e2f9865281872aa434e80b7016a01b4528809700e21aec39c80c3154a1974332866915421bc454e8a8d0bc62edc55689791a96247c4428daf10b2231c6818a950c22184c68c84af01c60e2c46887650f1a33ac1d3839a9b6f1d8412a87d70f3d352e2f18ac110b223f46818a950882352c54c4b7f88b6242a4bcc859016e02d4461438b9426294447e87a10716093c5bf40c395521aec2f480c3157219cc33e8aa1153a25e46d5cbb7155935562778c929837358c3e349798e72030c55c86730d022a344bc8aa09393))) (q (q (ReplayFast.packedGroup 6 0x242a79dc6bd1dcd3ce625786149e6f0f1c211c35308453cd61c1860d919218343c14f338bca179c5ce4f318cde3bc2797c5f1127d3cb6421806b13e53cae5578a770f613ca62f986631e4f04a432a4f258eba3c8e2f788ce9e43099c1328b849e3f1e7c3cd8f1d861e096278dc85911793c6609483b48847108c78bc23506fd09b614c8297040e09b2789c84f1e26389c47d4f158be217bc0ba8b849e2721943b188fd061a0c0c3d08829105a13442e08cda9e230e0420c89029e1f1f943ce4f0d8b8a143a785c7610fa61f1a784c7d10f8d3c1e3c08b83106a2e82782c46308c21ec2781c8d307690bf611b841d068a0b0417e4f018cf63bc277fc11707693bf60bb8b949df725b44aa4ef993f621e277bc6771deb1f7c4704ef3909223ea554caa90032005400b89d8801b131400689be9de30f744724eef86a6233a771cee302f13bb625c84f885fb20dc17e4eeb87ba238a774c36905053b9e26086109dcb233c3a78b449dc7319c5c14ee18bd218fa76fc3cd07862b7276ec41b14c13b6e167882a9db31c8c39280189daf16e42e185469dab0b7471d4ed383d2065a768c3d100920a62767cc9f00fe13643d04ecd866e0cec1154ecb84fa1f3a764c2dd1cf220a2763ce79104d3b163f3879a9d87028c2df882f060a0b7a760c7db0f8d3afe02280410cad3af62e1851687131d5c1c44ebb88b6243275aceb51d732dc44198b629d6f07a40ca4eb596e23ab45b14eb39be23ac6419877e9d5f282c4fc8ead8ea21dfa70dc0311c353aae018802f07353aa63b8836311ad3a9e45288ad104d3a962fb876f11ad3a8e0f681329d4313242a04e9f8ed61f1a02bc0b100ad3a7631681bf0c4d3a6e1b285f911ad37ee09783b499ab0bfc4144a7180360d945384a8980f60652542c031005e0e7a540c04500861f3a53ec7a114b3087452c4a7984722fd253ac3dd15a129c60828a6d87360e64186825a94d317d42b585630d3e13743134a658fbe239a530c3531bf529762b584ac860b209c182882e94b30c0412c4a55846e2fc2528c76b19a900865178020949f28ac52e4a47948e2962519ca4314a9284e5258a50941728fc5274a07944e281a501ca1f1405280650b8a0093ff28ec4ff49f9946e27e24f6ca1b13d9279e51189e693b328cc4ec40a5942602924e6ca131399272e50889ca807f00b401f4035941200d24dbc023136d015e016805680a700b40294055805a0152026c0a90099012e054804a809f02a4027404d806e0132025c0370095013e01b804e814b282c05240198032029200bc0170149005600a80a4804329b40104a5d94d2008252cca8500412956540802094a32a240104a4f94fa0082503ca650041280e52e80209403295401049ff94f200824fcca75004127b652c802093cf298401049d994e200824e6ca510041272e52780208137026c010409981320082022c0450041010e0218020807f00fc0104035806a00824dbca070041027604e802080830104010435d936e0d72035c9b700d500364db800c930b26dc4c2409193ce02424a2c9e7128926be4f389cc92af27e44ab494793f2251a4a1c9f91285258e4ff8962927f27fc49f498b93fe262a4b9c9ff12e525b64ff896c929f27fc4a749a5940626924d6ca0313d926ae50189d89353280c4e549979406265a4c4ca03131125ae501896a92cb28044b24995940226521aec9af06b9269e4d5835c934b269c1ae4965934a0d724b1c9a906b9256e4d6835c81232594048495792c60242035c95b00d525564aa806a928f255c035400d928e00324a2c9450019250e4a1800c927f24fc0064be38ee22f8a74cc75117d9335600c8cd49c5701147154bad8c062eb249bc029126d343e1e08d0e8f6f1d5c3db4e29808a38a2719c3691c65318e1b08c6299bb1db466e4be18ed22f821a3c0ad068d07e605581f881ef009c07b40f9804e03e2120c029048108f6014823c848700a4121423f805208fa08fc039023d047601c811c84d700ec135426d807609b227bc03d09ed13ee01e84fa89f300f427c44c580561312261c02b0985131e01584c6809b0094026404b804a012a2e6c0af0b99013e012804e81eb009c07a4c9d8fa23272652c045194935b64928d6c99af00cc66b4cd18066334228bc0450a2d143e022850e8a2701142894515808a1452288c0450a21137e01984de80af00fc02b410f805e043a088c02f0221044e0178112869f02d41a742038166080a029c03f00a5015601f805497d30ba45f44bdb808a2f6a099c0410265136e01984da822b00bc08a426180620982141c0430505138601984e089bb00cc26e44e38066138a12fc03104bd096e018825a84bb00c412e42598062096272bc02f1cad37b62c58dec889f00cc2274e97848e094417049378e9e1d643ad800d047e24dc50089869d2b0d9c71a4e9380fa114a748c5690d5d3a3e28687ce9d1b22fc2dd88c69d1715a43b48891104d3a2602885469d0f15a42e44e8580a205ba40cc8190f393a0e37b8b329d030b3419f4e7f89aa1e8a73ec1e9082139ee2f48b309cf3212c426807e9cef06a4479495d92ba024273ac55d104d39ce18282e09c7f13bc71f4e718e22247a6cfc4ef1b3d39be2928527091a131a736c43911e539ae0768439070139a60d4838092b301ac4f389589ccf1bdc732c5e90c79398e464877e9cc3) (ReplayFast.packedGroup 6 0x289c879c4bf18b1433e07880130022003c3f98dc713d91fb6008800f00260d7c50190db145643b450090cf148e0d44469803300621e7c3f689ed2022109c878c36713cd43be3a388db0e8543b6008800f00260d7c5018a85219e291c1a88681086224d447090eb8fca436451b50db91aa310e3398e0a950b433c03a8073077a310c50f83611509310e1de83c1142e1a0462150cf80ea01cc49890db219d43a637b8a4aa1b724c40098011001e436c50390e78cfa31ca86dc6e5145628bc86d8a370bc21aec5db50e58742247a871c35f143d438644580a4a1bf0ca43d850dd8f66046c79050db91a600cc01887e50f3d43660098011001e1fcc6c689ec950b114454250d781e6435626090d389722e52868c5bf0d6d433e47f835f06ce112a866c8d50cc2382a865c2030e66078448f50438cba410a5c9c23b1725214e429885100fd43260858398a18f01ec03c8866a18b10641ce50c38fe21522860c4f309ea2e1285fc447089201fa63cc8fd11f61e740e08c78a17b062c35b50bb84021d2a85cc847117942de0788614a16b126c28b50b388620e02858c23915e542be2088303082d0c7e18f820f058d42b66358415066a39ca855c2550f3941ee3a688d120f61dfa854c43503ee1222853c781214b232c1bf4a698bea41643688fe30d6629a435b50a383c6080a850c46b081d2ece1198bb29bb31da46ec509f886e20fc478509d8eaa0d54467509b87ae0eca84cc03d1742424284bc4270701425639188991245424e3b5876d141542462d681d91705423e2f584e70c81423613c83db0571422e07283570701316e315862d0382316a844c017003201027fec4e709d63ff2843c6fb19453d0e1e38f42a10b21f43e45083805e00cc31847fd8ffa2102840c5d50e8141fe32b907d8b86329283dc4af0c4d41e626c83eea0ef02bc0548527153541d637d8908a0e71bdc5a150718936136a837c5e30d2d41b649988fea0d71b943688b56a0d30fcc175c20905d60b22833c20d047d41960788144a0c70fcc400890aa0c31b243638f04a0bf0f0467a505d8bc22b8a82dc52d0936137282cc5f50da218aa82bc0f11ee5259e4b38702a0ab128c2de850ea0a71c4c3878f52a0a300dc01d8a7304720a52827c0e30cea18aa826c0b3016e102c3a34c4f90c6313a825cf7104722aaa823c4bb0a3d41068239040a09300bc0198a2b0dca18c2823c0b3016e1a743a550458dca410e2f9862aa08302cc05b8748a07f00f401c8640a07b01ac4ea4b9f973e341a641c761190540ee4ab8b8313ca1c0c2f18ba1207312ec35e8610a06f19c436885f51f492e1e3328b86a06b1eb4464863ca06710ac4794fe586d23f92818c31d064e0a5a817c2f911e140b641d88f0a0570d6c1fa50298bf63e32813c75b04ca1eba812c62720471274810c58b09b93f263ea8fc8a03f13bc28f501d929e255280dc4e7201d4066071862ea02f0c6c14b4fad8bea1b6c3154217842e3eb280ac6bb19f1404e3ce87a10fd6136a808c3c519e9403e2f5863ca01b20fc5d0500b8bd2233a804c5e10c79401e024900694cb1a0c53250079e96149425884faa00b3adc35b50038b7a15ba7f5cfeb0d5d4006423879a9fff0c0c4144ffd93223f4a7fdca5910593fe63018ff786d6235a6c1c7d10ec2360a7facb6d0ea22d7a7f9c3691fe31dc446b4fef86d22f227f6c0490a453fae0f486b69fa301247e84fe985021f3a7f3c54b104d3f9613d83b29fc706c4068810e9fbf0d4c7ef4c838faa320a65ac129196a3c9a7f0c7550ea6161c5ca4c6986a60e041fa83f301d6074c6344fdf884a39a27eec58717413f6e27285249fb3106c1fa4fd7845e0e0a689c353084a344a7eac42911e20bbc1f94fd388c611845c14fd1988216bc2924fcf907e29527e6c3f307ee0d6c0bd4fcb952a005400c801714053f263b08c969f8f17cc3164fc5843e235a7e1c1d50396051a7e0cc6702f53efe365894713b93ef633d88e49f77006400a8fb9802e27b27dbc01714653ed677d80f69f67190c31e80c702393ec605d85ed0c7d3ebe4358b669f5b20141644fab804e009400081449f53135c3d14fa7825205aa7d2c4d70c4d3e8e6f284231f4308bc5ca4f9f89a2189a7cec5e701d6184a632c6ff18c93e6e37f8ca29f1325747c48b829f3313043d84f978ea22c0a7cac0ef02913e4e47f88fd10ca2ec27c8c4bf0a453e3e3ed8c829f1b19b47934f8b81de039c7c4cd07096a26427c3c7550ea626427c2c5e50bce26427c1c7630f393e0611182de9eff17ec3378f269efb03cc0758d0712aa2e744a78265009a0a527bdc5e116993de61b4836b14253dde094866d0a0a195a7bac27f0a1a3d4a7b9c4bf0c293dc605480ad05313dbe25f861111922fca7b6c31d064e0a4a7b5c493119d3da630986191e66130468344b58bca12d43084f67895e1e827b2c4bf0f0d2fde0bd8bf705913d8e3a88b469ec312fc30c4f5f8cde285a7aec26307113bd63418ef49eb71dc47acc2d310513d5e1a984251eab03cc1c04f53803200540214f5180920a5a7a7c80f0af6205278ec79f0f36086c78e4f478ec2211c7a34f4d8ec6214c3d04f4b8092149a7a4c7611e8f1f443ce4f458ea220d44074f078ea221cc7834f43847237927a0c2390f0d31a61918c689c6323fc47d8e310d65215642a88fc9e7f16fc6f64f3d90e6)) (q (ReplayFast.packedGroup 6 0x44cc2bc8a11141200cc01780230062348450f839d08324664525886b121624246978b7f08be11742d689e712ba461c52388f111e620ec41c86bb1a0e18bc3648a2aa3334664889c07500e611ac238847308a231740524d2180260044007913313da444c3b18a3f0e9a1e945088a0900463484517919d1496466422a846b08e211cc51180a5083634241a983f50b3e0fcc2418481045e233c06581c7062e17ac5c2519d8ec628fc3a680130022003c89989ed14222824011886b12162424697838908be18d42d684f31e42466e1ab88cea33324b42bc8011123a247c7af888d03da465e14183ba9a43004c008800f13da444c690886910d6292c8cb892d1239465e0098011001e1154235847108e6288c052841b06a61c8c1f98bc710022e2452351938af2464a690c3710026004400789ed11b215e43d782631a42464e1d983bb02520f9a690c4551216292c2358a230836348468451138af20ef41e39112a267004c00780110af200bc018919308320e745018431148e21648995193a32620c48994319864a0c628cac211040e0dfa18cc3190901464e0098011001e44cc42c88f1148d46462d085cca31f287c8c6c579005e00c4862518b89622e52867c4bf219e33ba8c4c7151235461e2bc802f00624616220839ca3071c5405251819252247a6b7c7151add45fe47d86d513b145f65088a0900461ecc3d785af17062e842608c230efe08c42c38f850c2145ee35f88f29df73bec07a51798bc61afc30951778f5618f278bc42d1e2d45d6216837f22e70bc424040cd81d603328b8c41908213f1e3318fc6a2df0b6c20b516d8b5a1eb28b5c2db08da105a8b4c4310901459e17084149f4308d47d05165885e3d528b1c92d1235458637f84eb0c79457e4998a46a2bb24cc6a6515b933e0d1a7f0ca111412008c6b387871fc21e0a8acc74f13fd455e019802f0cba17cc31451558e0e31d432d866509ca3e445135153942228248a8c90d18da259a8a7c991212145362188cf4a0931b4431745bb8c0e01d403986e52092249c47f891b0896432c48f874708da11bc2dd80a4a2971fc4474514985c2451e44483330f914516438895ca28728ec8a0c7d1199544fe4dc894b009a03c4261513d907a3d0489dc58311dd44e605e8178a26f12f42bf851ea26b00cc01685dd0cca1522899c033006244c63f487a2a25f00cc017912d8db644ae2fa862e9363251c4d851298bc618543bd88cea24f003c0098011149e19d482451258cc2382e2f98e0aa1eb004c008800f0cce1a0433e8a2f21ea2802891c0130022003c5278673209144866348fbea23f123c2aa511d85b6029288dc5f51bd1446632d865f0a21445e0278144a22b03c484b51139d56287a888c3bd0565433608b81292199443e0098011001e1aec36a89d9221b178c309510b8092289a884c9271235441e2be857f1acd44168818483034a068c6ab51038356069c6ab50e391aa438a880c48d09f143fe385891ea1fb109c47850f1886203ac1c050e38cd21952870cba103ae2e0a7c4c23b085a0dfa2bcc00f0022004c878800f0022004c8708a2b0af2292c1af8a0308363e22870d0e121c5439616d88288af324b42bc47ed8db618ba2bcc7ed21ca15e452583a1123915e60098011001e234c5088033004600c487e8a370f3e1e843f487d11062211c42c89ed13fe28fc52383890eae21ac40688f111de10cc48482671a5e242c21a8579213143f63f680130022003c1de835106be0d9c5018a2321c2106c76e8a2b143633d41ec8a16a1cb004c008800f21ca292c4348b7f21e143963f680130022003c1a88885111a222c43f89ff014a28fc3ab90e50026004400787250e4228bc80589d8a1f7150c50347778eee23ba87cc60f070543de43e8f8e8eef233c3bb86108fdb004c008800f06be280c3f68a4f21c3004c008800f21e2004c008800f006600bc46a862f0d76106c47990e1148d43b644387c8a1b317742a447ed80260044007835f140643643f64fa783de07a42094d6f8e2e02923f6c011001e004c1af8a030fda28cc1e183511ade33d45004d6f8022003c009835f14063e2452587ed14660f0c7d38d6f0cd200826b7cfa7005e00b48768165022e35ba876c1f309061154399891e9f4f00bc016816b022e3e9c5178d6f875a35bc48f4f8986ce288c22d80130022003c3f68a3307860d445088a0900460e041bf8f5707e60fd4485890d18da1204075820905e20c8c0e98c690d1a3e22875c1f302c9438646a8033005e436e372862ea19b35cc5174f5f911a43823f6c7ed21c5261e799898704792a163e4832d069d1fb60098011001e2a14523892f0fd9386e3a9875517391fb6007801100261fb48668a2b11a63d7c70d88e111c628dc33783bd140203c486d83db1435436e1a88dc69ebf003c008801306a23d7c87590d9883643c27afc7ed077a0f047af88e4950b10c48768a3721b62a141a890d8a1db1f9454250dba1b60ef43f683c1142e3e9e017802d1f4d436e54287ed00260044007866f14020f143f98a1a950b1fb40098011001e2a141de88e70cde0f0450050cf91921852542c8d31c3628dc3f690cd14560d440098011001e2a140788a170cde239c1f289ed08623632542c35121651fb61a880130022003c5178a8521b628ac1af8a0321da28043f68a37126a433c470867d21eb) (ReplayFast.packedGroup 6 0x284450480130022008c0079187148e243448586fd10ee2e0c4ae91e5107e20f468391ef886a479e36288f2a3cb348451b874f1422008c4788a550efe23bc21a8583174145c600780730f4a478c0cb8013002247948b88a02a3cb003c009801113b215e48c38a4723ca10428b8c0130022003c4f683951486348451b857906e208e48f383dd224a280451580f122e20e1a8f6cd21146e2844011858523d712e48f4c4b51a0d479e3d285790022464c7278282a3cb106447986bb0d7e455c52751e38af2004404f8131232d478637e890ca3bf116c87551dd82620eea8eaca4f23aa281a8edc11b23b3046486051d7887203b41c351d58cbe382a8e8c6bf0c21473e2f491d6a37b08e46e388cb17e543d64248a46a1d721ac485451b991e146c14a50e98b963aae1a088c09adf12cc3a98782896b2824011835706aa2e721cac3951446004400780131d56280c20d83531a4228dc8748a2b148615e48758a071ade12d41da83b31dba0e0450d80f104ea473c50b44b59446004400780131d56280c20d84b521ea28cc6908a37148600b401884551e86286c15e90fb868212026b7c4b50026004400790e9145600cc01685d30a8613942808503145e27fc2f090fa872b12d42bc802f0026004400780311ade0e5450191d1004243ac89a8a06a35f11a423380a4a1d712d40098011001e43a45158a431a4228dc0168031097e46f450d82b904f20af44ff83410e9e33bc5f982330476470c078837d142e43ac8d751d19ade00440078013006215e40178395140612d48748a2b148600b42f091d1144e46f450d82b904f227fc27790faa3a343a451585e1096a15e48e884e50c8243ec08b8a3b076a0edc140850308d202928e8c033005a17742a150fb9a4228dc2bc8641191e30f608b8c3c9d1b348451b85cb0bba289c25f901e9adf10642bc91d11d1a292c23589251add3a36008800f0026461c50184b51a4228dc8748a2b14862844504802d004600c44998e8d1092475451391bd14360ae413c82bd1476098c1a0874f0f5e43ec43a8c8f09022fcc43b8a0109d2117c1198961211624fa8eac033005a004c2ee91350a8622f42e2887d0a2d3a36008800f0026461c5018d21146e43a451584b5006600b40188a3f0ea23a344188cef1c12281c50d85dd057209e42a1826313fe45fe2728c8e9d1b00440078013230e280c49990e91456290c25a857922fe0ed422a846908ce120405283411d1945fe49980130022003c8bf81170bc6475451791d78dee18fa8eacd21146e004c008800f226a04a451390571401474e4198a3ea3a315e4017803100ea01cc1cd8452a35731042e644b58af200bc01884b52355473e09280a4a39b117484c51cb90d220a28e3c60b119e02fc1058964896b290c0098011001e348451b90e91456282401191c114361fd43ee8a2713fe12fc3a7877f17e60be411991c301d603c407991c70b02161c25a8527173a47264a5804aa38f284450480231742341c4a68b9d009647162748522a387284450480230c2a18644668f330b0e459468351c19a4228dc5088a0900260044011800f047246f450387db13fe23e461184c1097246fc1ab8355173a24fc89f8387085a10bc4aa513f9a4228dc25c84c104722844504802301e244fc7be82f5053146fe6908a3704722844504802307063c5c0788f7ca37b348451b82391422282401184bf17e63dbc7a088c911961d543a985870c2a459478b8b9ea36b19fc2a050f5926a43d28a5c67d229543d68748a2b0022003c0098eab1406348451b90f511c935be48e83b3123e0cec6b751b3926a19cc47250e98022003c0098eab140643a48ab911b8d761b948d950e98026003c00891b51402348451b8eab1406181c5218a11004628bc8748a47086234ec505911b08aa120c0fb91bd149633e45c491b9213e20f47df51bd88e611c40528d6f112a458a88dc00f145e15e488d8a4b076a3a8c496891ea237004400780131d56280c6908a3719f22e2484f86bb107a420c3388a272376446c4ec51bb9422282401185e923721b148b0845d2307117c3d850e9802600440078eab145e46d42bc912f13b217a48c183b5022e3a8c31f85bb21d1460e0078013002244bc4ec84552372292c23985bb08e2460a8dcc6f7121946de23589e6a36b19d4008800f00263aac501860721061aec89391b399f2291a8d8c431232946be2bc83b5022e04a451791a58bc22022521c011001e004c1de8eab1406290c1df89ec9487469452187f3077a46b2755c5791d5546b649a88e2a11b1f8484651a5877a15e40178031235944768d2911ca35b0f0c8d5c39b143d43ee6908a370e9e15e4019802d002600440078031057a0ae41a0834b04c61ecc27290eb076a04a40928a2f014a13bc2ea90faa1d700bc0168455075e43ac24251a98bc219028d3c6af0b8e209a8d2c8950e3e248a8d1c1cb039a24328d0c923114a247a8cfc1290cd231d2692c2030e91348601980311a42290c69288591c05467619c82829a4b003c0088013148e34845218d25140600cc0188e03228720c45c44d258af200bc0188d249a4300cc0188d21228546662ef85790f9e0eec272864f022e1904517513384c60eea690c0130022003c2bc8033005e00c469087a11062216452388f1171210641ce8a1e9a431d8c51f88d10e9a1e940098011001e)))) (q (q (q (ReplayFast.packedGroup 6 0x4c008800f13da1d3c0d68a2f181e290c2bc8a111412008c647864104c6099c08b811917060eec790845509020d141438ba1096e308a621c28b0af200bc0188395026a0f9c1ce84191a4228dc2ef81ad145e290c24184551886323c3208263022e0eea621cd21146e004c008800f14860a2c2bc802f00620e5409a83e7073a106424181d90912177c4f6874f035a28bc60784e509de18ec5038147226a0a3433887af1fc228aa145c395002600440078d3513b20a2c5278c431f16280c1f3913fa24e19d47ccca47202a420a7c5c0130022003c2bc8033005e00c41ce862f08321aec37288f3148d0a2e6908a37035a28bc2f480130022003c4f6874f148628445048023201a28047cc8239046e08c450f8c0f221e0a2c64787af09e63e2c6ab91790d821af45238ba11a0e461c5c18b9d14460ca419190db22170d6c1f94f8b9422282401180e721820d0c19482970282121a145cd21146e08c411b8a111412008c133828b1706257488580ef1f161af45d04f999a4228dc0098011001e27b461184b909822fc4418874f201a28040d68a2f0bd2290c5088a090046303c887913f0f5e46347cc8f6d1aae2e0c3608ba0a27f06b45178d21146e443c2f480130022003c4f6874f181e284450480231e42039c08c8d5722f2473c35d91c5148d443e08d910e9f33039c0778295052604e47cc910f8df235ca806cd21146e004c008800f13da1d3c1ca8a43201934d66908a370026004400789ed0e9e0e545218d3514563a34806c3d51406382411c910f18462fcc89f4e8d835a28bc2f08d21146e1a1c0098011001e27b43a78a431402303c8a9900d0f5e21a48b8811b023245f48aa823117e20a54149883102720d047cc8d570d923a348af88c2a2fb21a443b8a4b0e16458a8b8cd21146e290c0098011001e27b43438a01201a46340d68a2f0e9e1ebc43491530bc2303c6b986f322e23f840fb917d10ee458c525518d868a08dc1494fe1835a28bc6908a370026004400789ed1486284450480230286051c07780e71f32121c1498329046243027cccd21146e28445048023068a0d0c1478f991fc145c637980130022003c0fa870103b2292c241892321b646da806d153035a28bc2f08d21146e004c008800f13da1d3c6078a4304ce09948aa8d73201a07d40ec8147051a121a806c26704ca45542f08d21146e28445048023170643044d580e71aae1854885814309820a2c0fb86cd201a2fc28aaca111412008c8ed5153835a28bc2f08d21146e004c008800f13da1d3c6078a111412008c3208c8f0f5a046c08c82671e422e0c25c849913521dfc2bd87ff0ab144d6019802d23a9442e6908a370bc2185425c874f1422282401181450292046c08c81f71e420a5414b8237068645f27afc4ef1c1712fc7f64de98bba430a69ac6d11bd106b6019802f0026004400781ad0bf634d48248a4e9a6b348451b80130022003c0d685fb233e28044f68d3518ea4554332910a9a6b348451b80130022003c1ca8a43035a17ec7af8a4b0e0e467c8a98e0b230e291c50089ed0e9e1e9450880730046045c1d383a9026234d41019135144e12fc5f9804919de3d2c17c8145107a46ac077903ca26b348451b874f002600440078665226a1774329874909ca140445c8d2f014a0cfc16d8a0aa2a7004c0078011140227b450183e7224a28ac078910ea27f161425c913f096a46fa887cd21146e08e447c8c23070e0e0c17d842f23d934d68f185fb1a4215e40098011221e220469a510f9a4215e40098011014a220c69a4f5f835a382c3d2846b0e363d7a705c1ad0d0e18cc0098011001e27b41ca8a43144645c450f83d51402443c7058a4aa21f436c22d8b7f090621dc0fa91529c17004c008800f072a27b40d69171143e0f545008d21146e382c51585fb00e61c6c8878665144e01248aa83a70262247c0ca87390d653d7e8f18f5f124545c68c68a22a21f17ec6908a370e9e1c6c329865509ca0e9c72887ac835b45c451181ad21b7106c8c741ad8026004400789ed13b245c451190db1062348451b83951486463450f83d5035a280441f82f505f2291c14c8e0b09121204515814108b6443c8e2cba5149506b60098011001e27b44ec9171035a288c86d8d21146e0e545218a11141200cc016802307aa280461182311c1628ac2f186150c2203bc07385871742341c5ce851b140e19948e284e523ab17742a051c59a4228dc3a78a111412323c24c8267050e153c5c184590901146e02491c4835b288c86d8d21146e1d3c52180130022003c3be918d143e06b41ac8265119e178c28d91d4a31b348476e8a36835b288c6908a370e9e0e540098011001e0f5450081ad149e382e32e8e0aa1b7348451b874f11f2287c5f88a550efe08c48c68d21146e004c008800f072a0f54500874f006600bc4788a47035a293c2f990daa383115448f41ad9a4228dc5088a090046178c26084b9119e0d6c49f89550d8205cc0fb80ef035945c60078013002227646908a3713da01d48b8845508d646bc2338a4b0b3e0d3c8f28a0304722fc4008800f0026280c4f68395148620c48e083dd224a280451580f10bc6348451b82390e9e284401188cf1846184c1c3858509721b0421691e8a38300440078013140627b41ca8a4307ce243448586f310d23ca451585d5238223028f2cd21146e) (ReplayFast.packedGroup 6 0x13045cf4031801e004c0088d21146e0e540168a1707aa280c1ec89ed04720f745198d0913ce06b451d87690af201cc03b80310822065c050856d10fa0bf2018c00f002600444ec8395005a285c1ee80311496290c6908a3707b227b41ea8a03047201d4039841908a60e1c1bf88cb1c121e0c51386f70042449c8c980f3144647b2513cd21146e004c008800f072a00b450b83dd14660f54501803114960f644f68a4304720dfc4658e09106223341c380bf13b234240d68a3b0ed228445048077121a242422f845d10d2209c2a5856d0d2a1a6c2cf81a91dc5287e00780130022348451b8395005a285c1ea8a0307b227b411c83dd1466290c68489e7035a28ec3b48031149615e403980770de6287c769841112121064434837f1196382441888270b7e15b250fc6f3002600440078395005a285c1ee8a331a4228dc1ea8a0307b227b411c8a431a12279c0d68a3b0af201d40398a1f0832114c1c3837f225e232c5158e090f06433407991ed0776288e131918c943f1da42bc80130022003c207841105b607a435580a511220bf64138831171243d2018c00f002600446908a37072a00b450b83d514060f644f6823907ba28cc68489e7035a28ec2bc807500e611ac4428c4d124624945238453086242846448ed303d200c48e988f0806311ac88e402f911e2472016c02d143e32fc0fb81f5144e461c51190db05fa290c6908a37035a284450480230062292c22d8c6d1216120418e8949170627f443c8ba11a6600b450f8a27230e288c0098011001e00bc527912f0dca410c4ec8a2f150a3f8637b8eba997f00b450f8a27230e288c86d8a430906116c542ca4b0063289c0168a1f0af200bc018839d035a28ec44291131779289e0168a1f0af200bc01890c5001e00440098a4705fa290c1ca802d143e348451b83d313da28440118d3b141632fc7f090a911e220f43be8a851742289c806c9d31f3301247a591910a452a160d68a3b0ed20e540168a1f07a601d4418887d0fb62a147cc4fe1802600440078a471a4228dc69d8a0b035a28ec1a0887d11e220c47f08f99140d3f860d68a3b002600440078a47072a00b450f8d21146e0f4c4f68d3b141621f465f828f0ed220c441e877d1e96148c2d084e50f9e0e948068a4f1fc2209a806cd21146e20f417e8a11004623cc364903d0b993f860d68a3b002600440078d21146e34ec505876905fa15e403b88d70be617d451789d90ada16fc47989232376292a65fc1ad1476004c008800f148e0e540168a1f14860f5c5198d21146e0f4c4f68d3b14161da42bc807500e600bc01888f1106221f465f83411f32289c024829504c60e7422888d710520ff48cc4f99835a28ec3ed8f8b8bba230265fc0130022003c7688293140e098c65f42fd802600440078d21146e0bf452387df907e12d621988f085fb004c008800f072a00b450f83d313da0d145218d21146e06b451d91871446436c17e84811416115422d8a4b111e2ef2019c1e5026500b60168419001e00440098135096a293c3ef8033148d0a2e0f2819680670a2c836402d801e004c00884b5149e04d43ef8a472246003c0098011096a293c09a87df148e0dc40d68a3b072a290c2bc8033005e00b401883e704f21f7415b8341091212040f9845507760a2c499862f2086234475187c911f63da645187468fbf0dc40d68a3b072a2e246908a370026004400788311066282c43e87690fbe3a363ee8c8a8fbf1da443e807500260f9c89287d91bb21f24140834f1182177471544b581e2348451b8a431a6a290c07884b51d1a1f7c30a4e8d9a4228dc11c88cd07051f7e6908a37096a0e541b88135050a0f9c0098011001e12fc503867d1a4228dc25a81ad14760e541b88135050a0f9c009800f002212fc50387df006600b486c4a1b8cfa23822ddcd21146e28440118383070e23342178615098247aa25ac1ad1476290c50d80f11a4228dc019802d0026004400784b50706459411985bb098212fc25c8a071d1a1f8c01085050cca15122ddcd21146e18548e18e62835b0e545218d21146e004c008800f035a0a141ec83d31402280c2dd8a2b01e234d425a8383001e004c0088395035a0f4c50183d9140216ec5158d21146e290c14280f11a6a12d48b2914d0e9e2844504802304663da47c591c30efd3e2e6908a371422008c260894713ba44a436644b581e2348451b8a110046233430a84c1097e12e425a894b1a0e013c0fb81489d1b284450480231a0e2e845ce894d0232445a69ac42d04760e1a621c5110cb516ee6908a37002600440078395035a0f4c50183d914020a143a78a4314222824011828b22ae420c5178671144e13bc64787ad064e16ec4ec912f148e10c4845919504d6263c4c989910bd6423c6078cfd03ae02422ddc011001e004c5018a11141217a46048cfd0de61bdc37c8a4b12c216ec60f8a47236209aa145c0130022003c88d41ad872a004c008800f18860f5c50181ad149e19cc8918f98835b004c007839518860f7414581ad0c0e3a32621c28b0bbe06b451780130022003c69a8a01188618f467e84e51f1534d60098011001e0e541ea900d140644fc5274c4380260044007828b035a28bc1ca8579005e00c409a83e7073a106462181f503ee34d427284ef1f17281c89a867114563a3674686049a6b0a2c2ef8d21146e)) (q (ReplayFast.packedGroup 6 0x18ac8dfc6d1018546ee52680a7012a024c50780970bbe17e42fa85f71552273437b91b9239e081431e845f08ba47626bbc633012a024c04b8ab11bce18ac2fc85f50bee35dc55489cd237211547194d75816602c46ba4bd5821618aa50fc78311960e0a0d6c933157a06b43d28633149a02dc05880a7141e025c35d80c311de1b44418883315422ad42f086130c22287c25784bf10d22a748dd8540835b24cc55e8f9b120a2f5454a874f0c66293405b80b3014e024c50780970e861bcc393890d1212115422f845d10d221ac4ab895d156a25d40d68a9d09de38bc3d98fb321ba045c13183b1152106b63d28633016e02c404b81ad2363151c85a8548835b1d3c3d286330eea293405b80b1014e283c04b80710fea22b454883cd1f9e46c48dd8541095e2e043c1877f09c220f42fa862b1a0e038c0858a8d035a42a28ddc517094e46de2518826a3631d3c11882650f06323c257882097ab18cc5ea893315792f561b88905016e02cc049806f00da025c4758431171233e469d845310621aec55a87430de61c9c484890d10d2115422d8d951532373c355840f03262f5441351af88820d842075021970240828ccc3b7233a0ed28c9c1bf19ae463e00e8110a30f0b74416515987360e5c0de9158a2fb0d841cb9171887a10fc03f515f86c61d9c1cd83970f3a1e7c0de859922b30c4403f50dda06a18f43218875119217ac2f690dc87c70f841f18052a2af0be41bd806b1a0e233c4f98779041a21043ae8b9ca2ab12c4307838707020be410583571729453e2f9914ea2a71d9c3d0514f8cc2189a89fc59b038201fa797c5ef1e5d44d61b090c8a25f06bc0cb5129910e1c3c2e451278d2a41bc48685ab03a202f40ce832912ae25845c1897d127e3e1c0bc912586b2233a891d11d0dd638945c8844311f93b8e34d869503a20684771511d91fe23ec2228b90a23717743388740a22f1f74889c2770f9134f641e8d3ca1eb1b4482150db921631b48d1831d170543664798fd511e20fcc1fa8c6d090612042c38ba1062e071c5c150d1805600a43c350cd942a2a2c4ac50bf8f921f1c27f827f0089422603589f31081420e3bc90a4a0a704140868196a07b17d48688ce69b37036c7514a01951a005c00c80151401191e46a83b3076e07ac099460580de01b46cd40d5905e235c25480d50c3a1a9c3238604a01f0e6c06a8ce49767249c5d94f93891a403a007c00f217d3dd600790529ea7003c8444c4f801e313a429c00f10a52156007885498f3003c63c4c5b801e316a718c00f1c613c4e0078f929dab003c7ba4ecf801e3d4a764c00f1d9d3b1e0078f129d7f003c7644e8b801e3b5204dc00f013539e60078ec68133003c04c4041801e010204ec00f0139010e00780429c77003c75f4045801e0112540c00f1501389e0078e26993f003c64f4e25801e389270fc00f1c7535a60078e7899cb003c70f4cd9801e339265fc00f19b12e460078b909763003c5d84bd1801e2f425f3c00f17cd01fe007807e9757003c5d54baf801e2eba5d9c0b7016635a251bc00f11aa011401f89cd149620c45d98d2113f23a2c81e8a37197e18bc2a18deb116223fa51bc00f1766420c47f88d514963484850862f00860114469903d0f9627fc4fc8831007e2fc41168a37021a280c47c89ed11660ada51bc00f146e292a841cbb3210540f67458bb3149623544e6903d11fe433429d8deb0c5d43365d9903d11fe420e6908a4b139a420a850c59909b9420e46a885f1bd61374317503d915a292a745c00f149627345c8800f149623545d986270b32348426e862b008a00fc0de88ff1d1622b42a34e8b9162292a690c8591495338e37b8908997f003c4698043008a12bc29d877f0f9645625d9c00f149627346714b9f83660652542c8690f9d292e3728d309487246432d4a3f86020b7a51dc1b5032d28de4e68b90945f1da43e7490f8e02117c48748f7886223da515c4c109722eca513c8cb017e242448587ad0f5e12341088325229d287e47788f31212242c0d382fb0c2216144ac89f110821ddc1bc81d9119602fc1f587ad0f5e16b410883250122256a50bcc0f09e628462ac84988b771d3c05280770af216ea504c5dd0fb6150a306c6410b5a18fa03bcbf114aa01da2ddcf2117060a4c17a8ba08af3099c7b687ae872b046c31f81cd02850bf60f98746835b0a1c14787b30f5e05240a2831d03924762052c23700ef08c45ca40738bc2185411c802d09720e0c1c388cb06ae440c3c0893f05f62552018c00f008601041a883531bc6279a016c23306aa0e0a011c0f12379004e09883b480230f6c3f988e8801f348451b80130022003c5218395005a285c1ea83d9140627b411c8023147e1d447048833106e291c8938d21146e1e0c2dd860d01e647b44674023801e004c0088d21146e0e540168a1707aa280c1ec89ed04720f745198d0913ce06b451d876900460e948d788910f9e16f417e4023801e004c0088d21146e0e540168a1707aa280c1ec89ed04720f745198a431a12279c0d68a3b143e00c401188311d1601d403980a480eb1da444990e480e700b450b8013001e00441ca83dd1466348451b83d913da0f5450182391a12279c092819103fe07c2011cd21146e08e45088a0900260044011800f17121e043c38a4711961d543a9912f1e2e0dfc1c18a2b085e) (ReplayFast.packedGroup 6 0x21a46d386271542364c5568cef10662ad43b48fd69b271d843b18d929b4f02dc05a807118e21e2c3c788c09043208455a87eb1572205c560813b154a1bcc46880950126025c3838aa91b4e3e94556883320f5369e55a8aa11ad7178c35f88ef0fff1a543ff890890431fac55c8817158204ec55286f311a602dc058809500e21da43b187710ede27344108db30a82152432887f50506369a410c81715821bcc47588d100de01b431580d1020a114c6ca890c902f208440b88eb1bae2ac46b58a9d106223bc82686711541375e03780710ed21d844334d6b925a1bcc04a8093012e1c2c5eb8d8b1551205e6b588169b63315454c4d6b8de602dc05a80950126025c388870b125a2a9455488c30bd236c240bcdd711a22a7440b904d154219c43134817902e2a743f38aad125a35ac477504d812a024c04b86bf0e162aa26ebc4a1095e23443a680711bae2ab46d984dd102e1fd429d8a910c561dfc3c1883304722ad454a8771020a27326ebc78b102d236e0c98a98902f02dc05a88c11226231a3f5c0b70162025c6bb8817155a1d843b187651bae2a7433587eb0a2e150c3c788da9baf205c5568761156235dc69680b7016619cc49a86670e8e375c5504d118d7e23ba46dc0b7016a025404b88c1118e24a444e48179aee19cc82687751aee02dc0588071154236cc40b8a9d0cd61fc46884817902e35dc46d904d156234b405b80b30cce1d1c6ebcaa50de635fa40bcd77016e02d468f8dd7102e24d44634dd7816e02d46eb51c38cce35da826cd770ed2347a688cd11094e150a7fec419070d3f5e3b8876f139a144409786569b6712842704d77926a41026bac1930d6d35ae05b80b5106220cc6d94c7189421372609c4a121412f5e552871120992e6609d8821158125463598aa8904324b482041ad816a02c413c83d9057504ee0d68ab110421f4409d463986aa3f5a09dcb9917ae18e42f585ed119a23242ef81ad156220845568de71aee304c54e813b15422434484832903aa0254049809712a23f2c63885a50a3e12bc3ee86291522038c6e34c71949a029c5078b8312c226444b982331f661e0c1e484af005a038c3144bd7835a2ac45568de71aee304c5eb8a9d17322434484832910d2075452680a7012a024c507809722c218f44b084e509ce25443e78fcb04f24274548893f078e08e405d8357070525460d68ab1155a379c6bb8c13153a2e6409d8aa1121a115408b835f07760ed41318279077a0f545488a8d1aea012414b80e308fa052209dc117016602c42f084bf22c2184430a895101c606a454a8167151a04ec08d81390a4e15fc1af8a4d014e283c486890908aa0ca41dd8b8304c609e45d0918d15212f5e5cc811718262a740d68ab1149a029c50780710e9a23443b0876b17ae2ab46f384dd017235dc3138aa10bc212fc31e88cf12a21e0c48684e704163ff45efc943134d20866098a9d035a2ac405b80b500e220843a688d10ec21dac5568de709ba35dc3138909154221a46d08cee9043304c54e81ad15622e6408b88210c66025c5ef8aad1bce35dc6b58aa1121221a43e3850f0bee31c26b5c117149a02cc05880a7141e178425f863d0c22185427284e701c606a47d88167151a04e4293857f0f96098c13c8a911aa7029414a4bdf98262a740d68ab1173229340538a0f17be2af46a98d77121a24240ea8869065235ac41888f111de06ac8e18aa10bc21b1c8b08b8308662e828e1d1c3238b17dc7cf51c38c66025c28787c69ad702dc05a88c09aa72f7c55e80b7016a1aec47788311aa635ac4844d5397be2af45cc86bb11de20c4061863b0da22a846a98c1b895e1e6a5efc859182606b45588b99022e208431980950126025c3cd879d095e08b48e18fcb12a22a84268850f1836038c3128bde9837025404980971f5a2aa437b8c1a92a302cc05885e10c2a038c0788950a3871e74116879b095e045c4108a9d016602c403890ab049e2a448e18aa109b6178430a849b01c6059c5468049052a098c3e551c389a227342fc81050c563eb40614821816602c44104b99a3862a845cc81ad0bc22ac404a8093012e18fc8e78d7715521aec6f386d50c221d8455e84af194e23ba8e1d1bf1732304c0d68ab11aee18fc32185df119217b4272890910d2471413c87c715221d848e151c590d21f325ccc1ad15621f4460981ad1562379c6bb86430c7e35cc2ef88c90bda2a845cc91c3835a379c6bb890d2386189a6e3c3c71b8d470e54e8aad149a029c5078071095e13743c184a1047208c454a8ffd153246ee1b088d6982706b455887db1825369e6b083ba982706b46098de71aee2ab405b80b50162151c2a484e5095e18f4464890910d21dfc6d0c831118135de05b80b30de61d0a609c1ad156202dc05887d51826151c2a48aa109ca12bc6a9c5e1016e02cc31e86f30e861aec3084821877a05b46a98a8c835b02dc0588821035a368454e8d771542178431e84e50fce151a6d0ca4d016e02d40538a0f09de33f43219035119217b42f5886910d621d448687b3156a07544238f211b4e23026bbc7a50c661f9c6d048218126025404b86f7155202cc37980b70e861b4455085e10daa2af435d86ff0e0229340538a0f0c2212bc410861311de23cc0d3858505f62e845c188770f6a0c9448541ad955a06b48204d758eea35d45468d772376))) (q (q (ReplayFast.packedGroup 6 0x1b843a3802f11fe2b0437980d5152a110475d8a9881ab2ab437088ff083235044189041214e2124152402f8dc223fc5eb8093012a025c3708bb3155217a405b80b30e8e35044189041199a347c55686f30c7a13946a4838d012a01bc017888f145e1814235827f074a0eac13c8f8104b603541cd4d1f90b235025bcc7d716f133366a08ccd15623504418904117e235b41524ceba082350467588491a3e2ab26a0c6e111f5204655a8095012601bc4858b7f08aa365454c8dcf0326103c15f82e1101e204411287570a962ac46a086ae9bbf27342878d509a8338cc2fd83b302ae04ca40dc0b701661d0c383813b15491a7616e89cc871b1a7455e838d1bbd145e48689091a0e117422f9144871b0e34558876910362ab4152874d0f021a7455e86e11a810e3640d8aad071a2a8477d85170d3a2af4370874d0cca2a747becd4119dd3bee34e8abd1bbf24cc8204da78736033c6724cab879233d40788caa9a87129c288451790362ab41c68aa10e9a29340538a0f154a17846078517153a2fcc67784bf09de33f417c8d670c2a1eb43d98641226e06a419390e08a2f025c3d2851710360e340388db3016e02c42a0881b155a1a7455e86e1126623ec4188849054a2fc228bc4a70a2d343617a848094e30f4c159438d871a12bc40d8aad0d3a2af4370874d1a8525461f383b6871b206c556869d157a1b84468862f0c4e0e3449ec8491a61206e3b087630d3a2af440d80b7016a025404b88591182231c492889c90371d845588763156a1a7455e874d016e02d43c487e7153a206c20584ef0f5a34bc4348ac1124a230a40dc69d1a622af23f5c1f509051a7640d87670eca27343f5869d018601c404b8763175a2a64410c6bb18a9206e3f5840b12a224f455086bb0bc22ac455680710c2212fc54e8db3016e02c431980971bba2ad43b785170a8219fc5468d03152a184c071881b11a601bc47988ef08321df41ce882104b525463d287611bcd24f68df87ea902f064c20a47eb902e02cc05b87eb0e85206e3b387711bbe2ab23f5c81711a20254049809700e21fac3b187650ece15bc4e686af155224f4552881b151a29c455080ff12a218ba538c5e90eca1d9c4e680b90ec62ad43b08ab1014e283c35f86131816359c8bd88ef0b0a440c1bc883b1df5206e0498095012e234440b80710fd61d8c3b2856f0d5e2aa449e8aa50bd21d845588767139a01bc1708ab511d6234c036881b1542302c4a8862f01a204147e583531532114c20a49518ec22ac43a684d7153a13bc3d688691b4d24f60498095012e234440b80710fd61d8c3b2856f0d5e2aa43b08767139a434c546881b0cba2a8240dc5e30d7e1d8455888d30e9a02dc05a861301c603c454a861122f623bc2c2841905f620c41ce878d04aa23045488869204e1eb42468d228fd7205c04a809300de025c556881b0ed21dc43b78ab1139a02e43f583bd12a23f2c12f8d0d127a2a848ab8f7d154a434c54680f122f22aa45388a9906a6425a869c8d10cda048c6214f7da13e434c0788f7ca2af1b1c41e88ee9efb427c86980f30bc229340538a0f22ae12fc25c8a2b10423df4548515781e61d3452680a7141e1dfc8ab8782a1a7178452680a7141e00b46ab86150d921b1c8694d9382c2045249ec097012a024c4a88fcb00de206c3b8825f1a1a1da4558876f139a205c468874d0c5e03440678ce71552364c55285e9119e0d4c49e8a98a2331b0c4774d938ede1da44689118927b234c3a685e9127a1ecc31e82630dee0eec2358ac0927b13bc49e4d0d955a206c3b48ab10e9a02dc05a80b100e212bc638877f0f0614ec418823915223434460495190361dbc3b889cd11a201c44a88d930c5e19c46384d938ede1dc44e68aad0ed22ac44a8881711d6234c04a809300de01b404b8071154236cc8e9825b1b25474e4a8881711d6234c04a809300de01b404b8821045a364e1ce841908a229c48bd8aa894e323445dd48218e9a02dc05a80b10f022fcc4188a708fd72ab43b48ab10ede1dc44e688d311a21d3405b80b501621fac4108951073608b43c08783106212bc3178aa117e629c654e87f50a8635944604951902e234404a8093012e038c06881050d662a848bc8aa89043205c46988d1012a024c04b8a7114da2a8407180d122f225423f5caad0fd62ae43b48ab10ede1dc44e680b90ff6205c46988d10e9a0254049806f012e3f2c12f8821107a20fc6c98a9105060f1c53c82390f0615e42578e7723a612e4550862f019e0eda8e9ca0f014e255452691d304ca24fa73bc4391cee0e1a8e9ca4d014e283c4aa8d07127e26541aa82cb0431364e55889cd11a21d3405a80b1012e0af415987f504c62a7428887b309de2a94097865a90431da4558876f0ee2273405c881711a21d3452680b50162029c04a8093141e025c47787810efe23e411d8233095e160c54882b304c61ecc2468b9d1a0e1b243628aa1155218bc06886b290372ab43a691d2902f1d3440b88211b262ab440d876923a72ad41528fd790661e0240dc817158220846c98aad0de602dc05a8ab112122434651886910d62ad440d8dd78e62230a40dc45511a61d3452680a7141e20c440d88ef11e21dfc3c0841903560bdc2c1840f1e0a2a626c9cac10de6364c484482190422a743f58ab9102e2b0409d8aa50de623443a680971212) (ReplayFast.packedGroup 6 0xbc55e80c30c0e02dc05980b1012a024c037806d012e04ec552840b10361d0c55486f30d7e178c0b7890d02520f540b384531cae36520b7c0b301622f0c0b746e1833e2b0422f8bd715721b844864bd781861a046bb4a2787ba239a370c19f1582030c04a8093012e1c0437e8aa508162aa4334881a833f24b40cf4213876a3ba41dc419f944e2f5c06190410cfe2a742f0819f04262ac43e88daa8427067c51380c3208219fc54e8bd7005e2af410986e0944f00bc55e80b701661aec82687468dc302d405b88c31062178470c8aad108e1e5455a8c0b0c2623d41a880e306f2106461042138186410433f8a9d17ae13bc4348daf0f59067e5eb80c3208219fc54e80b7016a067c46240c3805e2af4061821315821b8437980b70166289a691c77709891b861098ac1018600bc55e80b701661b84513c7470d76247c2358db08dc3084c560802f157a025404980970e164134554906f22f605c420c8c891b61084e0619041042617845468633005e2af43038a4d016e02d405980a7141e1b843a386f3121a24244348329118623144188a270d0a1f6c6d687f50fce2ac45488aad119e31943c08fcf11f223bc68f863f04624184048811912b5289e1098a8d0cfa1f943f987d9153a2ab45488f5f15611b8630380c32082084c3198d2d0d0a17840178abd0d76293405b80b5014e283c309861111de1b844188ab1118e230c6d68869144e233a370c7a5071a1aec6f388ef0c221f543704ccd8446105a061c0c31b892eee30088d681872a341e780c287e325240edc9e90e09030e10985e107e224b4109802f157a2a3446c8093012a025c06186bf15521aec2f086330c0e0e3452680a7158204ec68f87310d0a076c6538bb31706242c558831d10d21f6c24090bf0842180c5dd8a9883b7181c46c82130c662b0409d86850a322a342f0802f157a347c0ed80c30d8e1b2452680b7016a029c50789bb174210cc4788ccd05ea20fc41d8481155a2ad422e87e7193a25844608ab110d2348a695c0f1070d348e46585e1149a283c3d687af09e60844262893f017e185268fc11b0e0218fa0edc2130bc2076c1f8cc651a01076e1098a8d005e2af48a68a950bc2233c46c8093012a025c06186bf15521b1c36486bb0c66181c1c680a7141e24b4560813b0e621a146d681db15320fc42198ba1194e242c48688690e022ecc55890bf1a2b180c5dd4ca7949a029c22e845f17050fc630388d9042618cc09d86851b5a00bc55e8a8d01861b1c36485e1071a293405b80b5014e283c4788ccd118221a4485890f08ba25845c18ba1107e20ec5568ab5215632743cd8a91156212bc81387590c2a039c49f41db949a029c507842108b643620bfc24f0739030e06182130bc22a34319802f157a181c1c680a7141e24d44968ab9158204ec342861301ce03bc30888f311de3154257858505f620c44a38ba112fa05fc0ed8bb315621f6c1f8879b15592ece52680a71f362e0c46dc45d10ee242a0edc11b0e02468c22f81da8187340410986f70bc2030c5568a4d014e283c46d40c3805e2af410980b30d0e030c05b8633012e024c48287270e861bdc2f08607071a24d434287e71ad62ad430888471835084e552821323862ae2370c4af194d084e5468213155a0f3c552802f157a293405380950126283c04b86e10de61c443838ac115521afc2f188db8c26184448484b9224d1b8668f840b154a00bc55e80b70166025404980970e86199454e84bf125a2b04370883d107e34ac5d98bf311b62aa4675c6bf1c29236e0178abd154a02cc20580b70e86199454e84bf107a20fc5d98833156a29340538a0f0bf61acc35781710ad633ac7b086150d9223b446685e50bce255449f8205041227341fc88da99d700bc55e80a7141e03bc035895913aa26348d58f4b047a081410589cd119e064c3058db0976723243a987551a461852370c4bf19de433c47888ef0f0e1d4c3aa86c705ee348a109ca8d08162a940178abd149a02dc05980a7012a024c5078097042619943a186f30e221c1c5608aa90d7e178c30980ef0c2245ec477906f0d2a2424486857719d5084e1098a9c8d3b01ac4f443ab8ad61a72109ca8d0c0e2ecc1d58093012a025c3708aa51a2a084c55485fb081600bc55e8d2b152a0e3435988d706c23742695ca4d014e283c2188cab19f22e2425d86c922a9084e0178abd0bc61afc1c6861301e22a54308917b11de12bc25d84b105f61e84691822d04aa2a440248295042608444674d15805e2af452680a7012a024c50780970de61c443838d151581347e2058aa5005e2af452680b70166029c04a8093141e025c820874717ae1994379870715822a7468acaa90d7e178c30980ef0c2245ec477906f0d2a242448684bb19d70bec0e885ab21bd2ece20c8a8d08162a940178abd071a02dc0598095012601bc03680971a2a2ecc8bd88f315521b2436387070bf61d0c3328a9d19d62a548dd845099d729340538a0f22aa32aa5d9c419176533364188bb3805e23c455e46e190622a940178abd071a0254049809711e210842188a99152a0d8447786bf1c8a2aa2302c42111e10eae54683bd07920f4454a8a9104aa34aa152c433090100be499802e81ab15ac357402fa08235044188ceb157200bc1e78a8d0cfe19d454e8aa110b2212455682a51ec900be68f80b70166)) (q (ReplayFast.packedGroup 6 0x1fa90ec82d104e0cdc16f521b805e005c00a801913cd4866413882b0ee2485e19a82de8b3700bc26b8fa50f361e7c74e859b061e01fa90ac5bd094615b2909c01f0ace0b82908c02f0ac601fc36b81850d65483e3f087c8981b1f8c606520d825e0eea905c2491d99482604f80a3240f143c902c01d0265480e44d8922a16b079485a48b18e8a22c43a151298a1a17548945201829647fe0db8202a3ef07bc8fb51fd897e147a8fdc7511a7620cc6ee88730f0234f40d582f7128e2e844ee8b830dfa1b2a8fcc7d50f9147de0f386b2a3eb062c20a51f3865e23028f8c5010ca547b61a682baa3d71fd42a351e990d62c0a8f2c47308e23f2a89cc6990d2a074c89c51e38e2a2f128edc7f5118d47661a488c2a3a71d4446751c38e1e1c4c7e5412d825a02628dfc8310b9622f21c6c38d230f00bc1578052a2ab0bfc1a7514d819205e289bc2bf101d449e3338652a22f0a043e45115842a0b22870c701121a075432250df921a242434a83290b5633b2758c7511d6143662b4856b0a1d434e2c6856ea1832c4c11c8adea17f1ae435781b5032942d606b8194a13700bc48f904d1235425e01780151ea52e5e2f28233172d424e13a83b2a12306f4229507987b6105c1118282a0c300bc00b8019002a291a826c1eb17b5411619d8d76a08304c432a4d77805e35da7c0c83310fe2d1a795c02f0e4a3b6400b80151e43010c02083ba9e2f0f2467a4eb38ff63aca5c9c837172537ee1b58dfa9df700bc0d8807e814b00a40524a2b805228aa774c03d21813b3e01d8f209d970d4c88a4ec3879e4532750ca391e55398e1df8f169caf216c83c4de78b8e3b0a697c7571a5d377e44491169ba700f48484dd18eda3b2a6e7c771230d223e4478a2e9b8b1974822421785de085a609c3331f0101b62de806c8f1f1e3c6094a3f843a28fa6d8c769212536be2a285b70a9136b60178017002a00644ff4cc399862a026d5c5031d81365606b8032950300bc00a8019002e2a026c2caef04f22d9a640c02f190135de00b8ece9adb12bc3d14d6b88aa242a6a9c01b049e33926a4c49f0be6136a6a0c36d11ad34b641d88390f61340602483cb053133ce1af812907aa0eda653c01b021d32761af8ce51b4e006c8cc4c2782162ece1ef839a97330f4c1cb4ac187ca239a179c2f705e60a4a55ec7d10f912ae63e988e6956b087412d4ab1888224024d8c9b108752ab633c862a954b0b744144aa18bf6309a54ec27107652a6600d8112949b120c244831b068d283e00d821b19c92736731861090372574408c87712160c9405946e1803a043a1c6d0c3216a151a09dc2f505f6122205bc2f3068d02d61ea839681671d3c3d740b186be426a053c3671c89025e41987511a7602563c08419045a0e5a049c21b04b501b62518510805f02d46e2806d1542025454e86710dc202cc05b8743149a025c0498ac110361c9c2f98fa5155a1bcc01784e50ca214145588c8f04c63aec4868a9900e311546ed402f816a01b45508095153a19c437080b3016e1d0c526809701262b0440d87270be63e94556802f157a0e3405880710a823a842a384af0ada36b445688a50efe20cc6c24095812a29345604095939a2ae4408802f157a025454c842100da2a840538a0f08b62ad409d8aa4956b01b4550809515321b8405b80b30cba1d0c54ac6f31d752a360d28482949b24b405a49cd926a02d209dc13b0cea120c4788a8d03ee31548dc84810b0e0bd47df4095816a0254680481180da2a8405980b1077a0f3c1e18a8d152a19d46d44095816a37144e686e100da2a8405b80b3012a2a9432e874307571bcc4844095816a00bc55e89cd0dc201b45508a4d014e02540498097027619d43988a8d079e2424485890f06ce1bfc37b845508ba329c4ae8aa91356267c2fa86af176620441d588f30b0e1b2c03290a90352069466383468757029c5078419086a10cc2078ba110720eac55a481180da2a8437080b50e622ecc2fa86af005e2af4485845511e2106440883ab081d273605a8dc5139a2e64552806d154217cc64e49cd816a34040368aa10cba273455a88690a320e3404b886b06ce2ac446b85f90bee377a4e6c06d154221a44e68c9d871a3692610c5e917af1bdc67e4bb38326339a4e6c09700e217d42fc85f70ada2f8c4e64a9183523efa05ac0b701661b843a380b50e162b040368aa10bea1bcc1c6890d08b6374a05ac06d1542410432e8aa50126025404b8aa90bd200bc55e80b701661b843a387270ce62ae43388a9d0cea2a34379838d149a02d40538a0f0c7e33f431e901b02322ac427283cf110a33cc46287cf11de23c43ee87d104c606ac3618a91155a01246a946e180da46fc550419f921a030e0ea863e80db00bc55e80c300da19a433f8aa5153a1784205806f033d102e21a81ad8d9223ca0cfc0c300da19a455285e1033e2b040178abd17ae2ae463286e1026a29340538a0f081630844a38ba112ba260c6538bb303f2242c558831d090e0f340d68a90984310cc52680a718ca23c44ae883f107611745568ab51216327443b8ab08817030c036867f153a19a4552819f15822f5c55c86e1005e2af409a80a7141e252c4bf89d11a0e07e40b783cd1522012c2058ab1035b1f740d6440b89de46ac292416f886623c417a848880df1b1c25d861080db067c5608bd71572) (ReplayFast.packedGroup 6 0x2d0c525884910c200cc2fc85f700422c3c20d85df12a2389c1168d089c4f2c3c20d835311aa234411582bf05c63b3419a8bbd169a116c1f9495186a63d0c57282731dc90a2e2f985f90bee0084145824d1c4e0ff2145c28b10b22344480861f0f410a2e14581c107fb2164698428b91a2313c3d0861f1a6100ce46c85f30bea2d045518a6b145a23440198b4305162d344a884191ca211541fe890b18da243489188690dfa2d2c47888f31062161c3628829168e20ec43987b09ca323642f9803316860a2c5a68951083217e42fb8021154628b446a88d11ca2066c22281b31696105c47888f305ba08744188587168e1e747a4883b0fd22d145d08ae510d60e2469790eb1212099c6e94e5191b217cc0198b430516254420c85f50bf217dc01088d51f02105c89181971da62d2c0f281dd11e61aec728821b0775394664f88d117ce1e84728861b20a722dc3a24f8191a2414a4a8c5f3169a17e42fb80210bea235446889511f02103c829c21d05a23b227c0c455121621a47c0841503ce065a4a8c5f3169a17e42fb802111aa234403c905308aa242c48688690de6487c7c0841503ce06bc897821b0492093c4a8918988ce005a4a8c5f30bf223542ea87430cea04cc4a8512f91aa23441158339225e005a7c0c2dd04462d1c8758f80a0a717cc2fc85f700422354468840f0822089416b82dd043a06d40c181af168e005c89785c720a544be2ea8e50a0a71bcc2e189090f9e21ac5a24e5191a21d0c3a3861b0f4222b43cf428b8be600cc5a185f90bee00842fa88d505163944829807f08d6103c20882d70306005c445871512453e0655e8b449ca311ac20c85f300662d0c14585f90bee00842fa88d511a2394422281c1036606e45a5841711e2087441887a10f3a186c496891d114e1d2a728c021193e01fc7c0824d06062d1c7a4822b082e2d141318ed30eae39443d7428b8be617e42fb80210bea2354468807b00fa3b2410d821d08d60eec1458416a0a701e4168840f082a11bc0cb4f8185ba20a46e788950ad9396e4c181f89477240440dc445088601fa176c54d0f6100ce2f98e5b169a17d45a09053154629ac51685f911aa23448918b4b1036106451d8415081e079c22a8197225e242c636890d00f6066c43486f30dfa00cc5a387511066377443986c30d16257440982ed1a0d00ce2f985f90bee00842fa88d117c620a490a856d116217543a388ad0f8e00cc5a2481b954629ac5168d3b11e223cc5a38831107e20f436288291a0e21a443e890b12122d140ec86fb1035396e2f98e5b1696249492b8cd90886389a72dd0530be617e42fb80210bea23548c4888b111a3e0400b88f108de396a8c4c8d511a246245a3882910962f8c2b685bf22c5462669d8419082a103c0f3846d125a462400b50538be617e42fb8021057e0b5c16e8b470ea2414c5a69259169620cc4078869125a247448d846f0e2a005a92cc5f320a62d342fc85f700420b447139257924a4472829c5f324b2495c46888690be617e42fb802104460b745a3886b168a1f3c3e487db0a1e028459087dd15ca21c42fa821d154629ac51688d50c0e3f5c69d91fb047210644868afb08aa31ac829839ca4b317cc2fc85f700420b745a38751057e203c41992579696448e4999122a47f17cc91f83c315f548fe1de85f30bf217dc01088d524ae0edc323810b247e495292bc27124ab0f3457240338be617e42fb802105ba187446a85df11a2495433a80b31216098c22a841700660eea92ac74f10d220a4418884916961e0411688cf11e210641bb839d15f5494e27786f7164533b64858c6d19d9343617d8d0ca2e70bdc8b952519102220c00a524fa49e1dbc3b889eca49f209c416833711023ee289fc8d1170d2ab607f8aac805f00bc89f43e3805e0f8a8acc02f22b145f6017917ca24700bc891511d805e44728afc02f22bd003e017800e9eeb00bc7ba4f53805e3d4a627c02f189d214e017885290ab00bc42a4c79805e31e262dc02f18b538c60178e309e2700bc7894ed5805e3b52764c02f1d913b1e0178ec69d7f00bc75f4e8b805e3a2a73cc02f1cf1005e0178016802b00bc00a4019805e006276cc02f1db1389e0178e26993f00bc64f4e29805e38a2712c02f1c49387e0178e1e9ad300bc6b44deb805e37aa528c02f14a133660178cd8997f00bc65f4b91805e2e425d8c02f17612f460178bd097cf00bc5f34053805e014a02ac02f00a92f6e0178bda80ff00bc03f4bab805e2eaa5d7c02f175d28ee20a840f03ce28ea926c5e1119d492e11d8bf105f60dfa924c7db110e491e28187cca48b00bc6bb80150032005c02287cca4871d3c3bf5241805e1b7436c807ea47f23542fb85f90736091c0204fd78ea23f5a911c5f306ce30ec388865d025e04c449186530b8a425c9118337082e48f60d98196a4770f6478c52398782422a91bc92d1ce148d63b28767146548ce187839c9f6f00bc00c8fb6a46326445d083551cc548be48e9045077542ae017825521561e7c2cc9158a45b24d47025171805e45c2915c30d03821142914c311061e0e7a4b5c96b13013eee017891d123632140f784711f75489e2af86ae9ed322847b44fb9805e00647dc504d805e0edc3e5904d0f9148960da90b4a44711b42078337124539f60f78e7ca44318ac317867109b9487e01786e30dce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f24935855b26594d2e0b5816d036e044a9a4c7570f5d4d1e59c8757166d4d162fd8652a6872c3c2f08b0c8d63007c00d85fb0d62065403d84db0a7614b4329526b814228ec0518475179228ec050801f003649ac0ca807b265b1f9c26d4bc99476007c5e4526b8e3e1ad25e4c44f01460284996847494770db451d85f5179249aa9a0c22111ad4cfe486932ea67b37c499b533b96ba2d0c5ad8b25267313bc69753378f063acc581823915d949ae51d903d07fe240493585bf1b9e12bc235932f266b1bcc6b0526b947640f41ff890108d6062c20485f5003e115425786af0ab615a42da84dd00fe14ec3ed87f50e8249ac116824b1be24c6c990533396da43ac5b3532f9d6a2dda98dcdf112161e0c9894faf9f5e2db2989cb5d10d62d6a988c92d0e8128ee00f8a3b0fe21f9426f4a3b8e124c44997801f0fce136c2c5859100f61fa43cb836d0036115451d931b0d6a4c4c1ff8869114a4c7c3a381f312164cc65ba8b7716123b7c961532f8fce1c7c445931b26254c463849310a64b4c945845311803e113c270859109be14ec98888a50e814c869908b76a65b1c7c4459310a6571c24357532987122d72993caeb26462d6a992caf316c64c8e11c8782a6432bcc5b18eb91c122c2298fc397073a0f54088531d8eda235a6f8cdf116ba1d5c5ad531b8ece029a98cc397073a0f7c08853178ea21e0a51dd3150ab628ea98ac6b507fe2402989c7970ece0db400f84db0b16164435a85c90812144c3df822aa6231abc2fa84e109be164429685c88a6f14dc987c59109b54c362bf8fbea6171b4433885dd20b247fc3a15309949e3c5c500530780fe158c73c530586c220a44258d6923eb45c48fa530383d6079420b530196d21afc5a852ff86de105a06ac60101a94bf6468876125f7195c32a85c31a854be60eb8146a5ef099c97ac86f0f5d4ade00b92b6972f12fc6998bf31f3a18645cb86108ddf1bbc47f518586c24612979c5f5207a37b435b52f19cb218ba977c6db0bea3c4c47d884f189e06cc0de903d0d6e37b431752ed9102220c84b52eb918622f419582ff0fd20d3a662c5dd19894ba63f490aaa5cf234c1cd52e58ec21f5c1248be4a58f09441cf49b58ca619542868127212d11964da84649f8f042c7e352c58ec21f5c3e44efd82e63bf2941c50525054a7e09083e69db311cc38b8922922b1d843ea859a9227245439287231db2245c4898fbb1e56234c5404fbb8e4a1c8c7dd8281253e234c1b492c70f9d4a7e14083bb258a19446e84fbb86d60054140920c9db3245439187251db204bc1b5801508e248ba76cc9150e461c94442891d1f7611ac23891e525b2486c94f8a810ec23b744fc49159db224546174ed980364ac476c847108e64a8276cd2b106d6248c3e2920c922b2454491920324f238cc963865b1db22354967c043077524562388473122a4a7c95092e5013a1dac96783af0f9d4b967a987b8a5c70da404c52e181c6410a96fc1290cd21964738891b08e62f6a5dec88d177947c632f91f0a5bb268c52652db84ea0eea96cc47108e6006296bc62d1d3a043a96ac27507714b4639892d0a5a71f8c27f8b8aa5a31cb431352cf8032141c76c52479132491a521c7e304f214146068d4f17161f3446892c524f2290a966c125077132464428c90a59715ac41352c98eda377a963c50b008949e60989278a58b47741dd920d24f24a3495e8040a3bb11cc8ee52c38862120a960c3d900ae059a95fc50d1c52119c23487b896f31d845bc52bd8a161f3a95dcc05025e4a3295cc32f11854ade00a801914254ad62e381ef067a005a959d173068a0a627cac1f71f294ac609785ff0cb54abe07380a4a55b221c4449096a557231445e830b069d4aa64c58954a54f1c940988473013e38cc3e28ed90cb617fc04c52a58ad6487289bd137081d4a8e1af83d31c694a86285850d002a011294fc27f0eda005c44c8e8ea53b006400a801700414a6e1af83d324dd1ee69228a810f72234432d5299925a248294bc2811daa196a94ac1bf0221464629191910a4d4a4e0298546a5230d7c1e99092a51f01fc26c8626a51b1db43b58040a5173394088807904b54a261e8804902894a1e1e8804905294a163e4828119854a0e3f187cca50316dc287527f869e38aa93ec675243e18aa93dc24f073549e644c889b212d3b6676c85fd0cb549de28086588e7f015c0b5873f02c949d62358922a4231c34908527391060d2c460514586ca0d8c509510790e64512823d107208d49c6709891d1116425a937c279076d49b635f8698a4d701fc934c8b9115a0c4a932d2650d65499e2fa8ce724cb1abc0c5856300fd3f76218916909062e2467c82f521b606947ee526391a220bc1828c12a4c30f741ed8052a4bf249c738525d87a60d7c8ac525b879e2b52851c74b21461d0292cccd90dde23f447d86ed001d48fe18182e2a25f09243cf4f81848e0e5a786c8ff11f61bbe42f800e85171f2478687ca806748fc2f986ef169a0a2c5a58033161e17d45a08aa314d628b4772c42108b63154302848309021b0c3628ed39a1a2e8486d4e518d8a1ec2377c92d0ddd389e46583f292a307b40f78e328ddf17cc2fc85f700421bbc48f891b067a222c23980168ddf1c5438b8e0f002d0b6616c8016851717cc525885f17221bbc1458afb001e41b2145c5f30516) (ReplayFast.packedGroup 6 0x48668b8839c9d234e3c74893570fee48649b793a51a8e28ec22a93a109924ea29d0d35708aa408c9c8d2170b8e006498a538f8e1648629b7c4670fed486674885f50fee351c51d84af01aa34549338ce70d5e27e416a83ff20464dbc9c788290e9a486488d538f94264e0622a8dcaa6df11ac3fb52198f0608b49344e918fee351c51d8455089e4d546ba8de71d22485c48c85c700324ea290bc8271056234420486b69d230cf45c0809a9bcf1abc35a88d1081220b23fbc7f72432134451d93571a8e1e2c9ac8e911bce115490b9315802a4ea290bd21926ae351c3fb878b14761c2c74841cf839e1ec2748d35919ce3a440ca8079242e20a443f8474a433351c3fb878b26b228ec98a81ef1bce006490c536d8bf64e0298acd470fee1e2c51d80d524331f9c7fb4e918c063a4400a502183ce026430186b29fef4e6498a84da8fef1fdc51d8d4724324d5c23a8a3b1a8e48649ab870b155b17d435786b320464da49a647f79476351c90c85f5067a0cd419793591fee2e0481088d30ac6026c29d8539155a18ac082810326da1fdc12e90a312624e429b6c5f50c5634c40678105065e0cd419c83b727220ab41f35219889e4d547fb8a8926da1abc6f385c71b6601f490c4a89889e2a2400c86b709c2234498ac07d24393fde19e8edb2431351e51d8d471fee4dbc48083ff08861114979807f0b16135426793150de64e829b7cd471fee1e2c9c785f526de4bca9d4cca114254e3e51d8d47271e3fda9d3c90d14254e8e68a93870d5d4e3e3cb846b271e1f9c9d153a5802a16fc6ba53a38f160d9c3798bbb27431e2c05393991aea1f449ce539f86ce2eea6bac6031ae94e765278021140e35fc4ff538fa71e11542578d15270e1abc35a85df11aa18049b1936d07fe291c5098043149e26dc4e5803500820edc30a83bd01c63f741ce8fcaa72b2ca45768b65168e4e5456a539ba1d62c541a9842720c643f29ccc58b093a136a9bed097194a196a809c58b093a4cb27fbd38f202611d451d93631a8e1e2c9be84d11fee026a9c8c10502061134189807ea6fb4e44379938f202611d419c833d0146351c3c5845527324e6c9be87cf121a4e2a9cdc70727214e6680993910de64e3c23a83391a8e11541af870727320f541db8117121a2cfc6b98b4ca7331e2c9c78475067a0ce4051937d0f9e1e5c22a84af27260f4c3f386f3121a4e5e5978af315b62d345b5939589de3fb29c9c35f1b4e0eda9c8d38f202611d40518ded14764d8c35753659f562852809cd470f1628ec80985f50e164d92809c70b20254e3e0508ded26a94e369c5890b23d23f645108a5f152e3f7458d4fd986a63f629c5cb3f163a2dc45a68b6b16120d4c3ab924c982f305c5105389967e2c745848adb16ea0d4c76150139a8e1e5c3c58a3b08e64d9446a86010c06010c01f8041270e0edc35a9369032a01ec0d981af09b6404c1ce853b0fde059c1f3536591ae1acc35780dd270d351e6a385f526ca28ec9798193270e1abc9ab86f308aa119c2358709121a4ada9c3cded093a0272860d0c115e94e1632e937ea3d347a4580538396c62d345978d5516d54e0638c8019002a38ea9bfc6550716425c097850700894df62969376a6f34dec31553659a8e4d5c9b28475067a0cbc9bc8dd725e64da482c4dd78e5e375a9bdd36925e54de66a385f5014637b435753778936143a9bac0d702654dce5b7886b16d14d963859364a6d70f7c1cc53659a8e4bcc0f393690bea1abc2c5849d269a137245cc8b90fea097422683129a8f34c451d936b1a8e4d929b7c40711ad4d969b78455095e4d9422784af1a2a1abc30084df148e282c4fc87db1d654dbe2279355095e4dbc00c801520c24dc650589f910663aba9b5ca3b1a8e113c9aa8475089e4dbc544936aa6df1c7c357936d8c02180c04e536b8e161ad2544c019002a2a242705367973e24026a3d367065e0cf49af8d46a6cf113c51d936326ce1aba9b4c0d117914d9e197833d26be12bc4618455122e4d96379933ea6c71804301809aa6c33b74578535f8a721644271531b80f601f422850058a5a126c26f4a3ba63628ec802935723114d762188afea6b7092c189531b947640149ab801726361e5c6408017066a1d9c1b4822aa6af07bc0f38ce6a6374c6c04f90050bea006c9ab853b0c562f249795357813e401400f801b09ba01ec0ca92f2a6371dc49ac50059476007c802931b0ece1e5c9ab8017032207bc35a8ded0ac64cb29abc36d06724d4e16b822aa637401451d801f095e113c26f852d263607bc8c4531b9b9e0db422a86b50d5e064420488d1002e320419e846d04563744116931aa00b007c00d935311a21e2c270844f00f64014357535394764d5c3f39352a6b30cf419a8828a6a728ec9ab85390a5a007c25784e1089e4d5403d9353002e0cf441393591ba208b422a931aa6674ccc5ba531b9be21e0c98d8b62a6b3006c0ca86b5002e0cbc19e891711854d5e00f84df09b61d9c3cb807b0b164d4e9a9935583de079c35a53538036005c6408195066a1adc46a822aa6a311cc2388016a69f02840518474979306c40ca4a3b814228ec0518bc908e924e65a68b6b12722cba935cb7716de0e245b44bc9979217d451d80a100361c7c357903d0ab606540d8926b269b14ec3154cb186a632c2935c5f5003e3fbc26e4bc9803e)) (q (ReplayFast.packedGroup 6 0x44a171c5fb186d044e94f809f00fa0b8c03d8f7b26361c34a0a86b502e2063c0ee8099263e1d0c115811327161a14131873f077a4e349ee838927c93dee0f681e50d693b267bd8b3e85bf056c3c58ff727b61e5ca0f85f5234e50844148b8d28460b7c6738ec90c564ff490d845b26293b26398872f28390b7e16f8ec9059e4f4aa11c5f5234e2e3441492b714264ff419582cf0c56375c764818919cd5086434888324362dfc95b541f82b61e2c7fb85f5253e235aa0ed2eb1051506e3868ce7112a0774a0cc8a5282f229c3a34ff782b61f9c3c5939909b63fdc413882d1d4e164444082d9282b1c3435a81dd0e8d504e084927ca34f15a48d3537da6fa4ac446b8369013550461e18b0897330d7c5cc540f9fbe3efa995c5692655503635986b70e3e37b2a05c3f907e607440bd540991aa0eec6bb940500850c861fc83f506420b22a03c19500f606bc26d853b0a721d0aa02c8d504f60eea16fc0790312026c16f5403a55208f2a00c615035218429ffc0cf00814ff69fd8563171a20a41679400a7f7209c19b882ca7d709bc11553d596962cf45838c5915b14dd6122822aa5c7063c04c529f86d64b8a928d3eb04ea0ecc1dd83d926e922e649186af05cb17046f6415b85ca056c9ea893c82b70b940ad88d10bea334427084df089e01f4413882d1d4e487444088b905b13ade21383f89c77195c0678e3a971b1dc4556c2d91051056e9e782e502b64ef43fa807b00fa162c26f93e30d6e4ed47f58eb70036494441582df0c560d2c6eb4a899fd6158c44a870d19cd22560c2818f151201fa296c3bb07664a7c020415b85ca362429d83ff112a134c315815b0a5a229445cc70d27d114b63868b8c82b70b946c4853b0a5a1f6c45c83ff112a18ac9da856909a614e455686f328064ffc9fd844d0ee220949fe825d00fe49a4189874b21460d240a5815b0425500e44192b71d76486a9fdc82927fe0b64a0082cf27f64182a00c07f05be040c04d53ff821a041403f8f5b14263aec4f353f38cae235c097877100814ed635793f30d6d362681187f910fa362244ac4e1089e01ec03e86af0d6e07a475b8dcd216a49444158c13077514b6172852d0b2e416c26e8539112a0ffc6689241277a4ed29fdc0151f72486c7db8fcb13f24fe62108f42a76b21fc45c91a10e421a7c76d93ea971b1acc5568efb01a22a267ad80988a5b4fec3fa852d11730d7c1b4836b1406291c4f689f913ce10847a18a328a5b0ffc17291a10e4221fc48e93fb0a7614b49da87f5171a235c3b893fd1512134c315807f26d21adc9fc882511714fe65ea81051d464b3a544c44f151220ac35b833327f14ff603d84e10c560424086810307ce4fda9fdc3ff05ca21fc81184dd104e20ac35b807b00fa234c60993f9a16a0eea99fcb4b16d233f459642e5895e4f6c17285f50c06334427084df26be113c29d87db1a624cfa9fac8d507760ecc1ea8d9aa67f01ec99f93f4a7ef0ed41d9804104f6425a9fac6b5032a07743a142e585ca4f5469853f383d24da29f3c7bb0ff20f4c9c8829f07711eee46b87bb07750b969ed93e705ca1f6c9f8c4af267f4cbc379933e85cb4f6c9f393cf07fe137403d807d0e0e1c246f6870d0de64fc43fc86b71d6e4f4c00d834b04ea0b9419f886912124e0a9f8c6b7216a37349e9828107754fae00a8f531aee0eea99fd3eb267d4fbe98d839ca7db18542f08b4316963acc5a353eb92124f749e5886b1d662da29f4c53b0a721d029f3d3cf279b1abc9e6844ea797116c589530b97aa1abc9e5930aa7cb116c58a53e3a04613742cb86aea7c3116c58d53df9632116c99953dd88b62c5a9edc3ff27b31c2c8d053d784722c1a9eac6db19a128ee38f872114754f4e00a8194a7a31c2c4968741279f1b4466853cd8d5e2ab49e5c0a11bd94f2611c9316a78f485c4798ddd1c394f163f884e2a7871c242e453b986c24ee26a3c7e51a8d459e233836722cd4f0667c8afe880b0b5441643ff880a0ffc9cfc4a1273d4efe2e48018a77b1fa43fa84dca777235c1b7836d1c753d8e7b18b42a76743ac41c88731d410ffe1ff86d127654ee61b6825ca573234c3b892b8a76f20b4414856910d2242c95b4e878e364ed45ed891a912b1c7c44a8e86a76b1c6c9a2521986c248629d9c3ff271f4e3c66853b188121ae23fbc1eb212d10163fb840507fe07bc384872d0e563a4400c53af8dae01fa9d6cb3d0bc22d2a9d5cb3927562cfa202c7f70c02127420283fea75743ac59b53a1837e07041ce539187a632ca3fbc3ff0da21fdc1ff938f8fce335a9b8cb0d268618429b7c3d519654d5e0f581e701320dac07052b981c2026290bcc5516251fde1ff86d10fed3a4619e92b89b47196485a86b89a8f1fc426e4a3ba0c2006400b801526e124663a687cf1be122a66b38b348fef0ffc668935f0fee07bc4548709003122a6197833d1b451fde1ff8cd10c02113c202c01d080a1ae2353cb3d1ace2d2a202c1b503ce06521ffc4551476351c3fb8e910f161e5c9ac86a709a24d5c20283ff274a027498a43ffa4ce339c16a83ff1052101e4548312880b17d420389191052101446b44078bea339c2038c348d4f3a443f3936f03de1fdc6a38e910f164d643538a3b08aa4e649c846a79d221e2c3fb8d4726de246490b88290d4e101461a536f8fee351c74890131bcd) (ReplayFast.packedGroup 6 0xd2419f822711ad22e60a983ff11714e5e0a981130f1635046c4535386da50f2802c18b08a53626666815302264e8c3798f3f1aea27fc505870b1c9a284a666cccd0fa21f6c3ee8d889d4f054c08992651ca7110c4804ccd82a61f4408987db2046053c3ee8d75199a1db46a04ccd895e137a354c36d0eda4d4c13ec27d002d1646168822a82a717d40a993970fca054e089912302a5137e50189f913da4f2450541538bea054c26f853b089e4d7c30188d1022633342c88dcf104e3a9ca1c459187fe044c0a985910bea138403e814f09be1fd4130853b00f64014227935f1be21aa472953d1a7ae2bc2729c5f509be1fd430184af140627e499189ec999b17d426f853b26be4f422c8c5f502a61f6c26f41538fa2180c46a83ff1e42044c0a787970b2214ec2fa8537273217ec8918513287e136c03e807b11aa23441ff8ccd0bf617d4a1f868511aa2344229822526a64f0c452874702a60eea2c8c7d10f2e180c46a83ff0fce394c79081130bea4e6426d859100fa01ec2fd8513029e0ffc354c453287e23544688411044a1aa49a98741114a4f0a729d12302251eee16e8416829f044c1ff8361029e1eec2cb8625248245c472992188f77053c2fa811306c21eec9f3943b0a76188c46f84dd0736235c03e82210fe6096aa1dc14f0bea18ac08281130f764f9c1b083ff0fe2408c9f194410e3250eaa20c7bb0226053c2fa93e717aa0ffc31587f120460414a1a8c56a7cf0d843c588d6a71f242450947bb829e17d43dd853b0226188c9c790231aea0d841ff94290cba50d49f3538f8f2e30de26c92188f77053c2fa862b020a2f54089836107fe30dc9c787db20460b7ca1a87baa71f17d43158c37020a2f549c790230ff201549f18feb0e12510404d83d3284951061b08247002e0b5c137834b081e0e44159538f8bea18ac082810d06c214e4269931122e201fc20782d505a2282c9d189ff14264e1e3798e4c986f041408685f506c213648b8807f081e0b541688a0b27461bcc3858a13121221ac3e889fe829f4e3c61b853b09be1e5c08983ff270e35d41b0814f11be1a04672414f87fe044c9c38c370a76137c3cb814ea73b2ddc5b48b4b16de4ce45964ccd8e121cc4666414f85be1a141b0936f07aa053c1da4c37a73a137c3ed8c36a7eb39345b451c7a6262422666c01726a63b3419688c2986f4e74270857500fa044c55884df07fe4e1c6ba836106e212bc16f943f0fea471c6668c3711a21dcc35782270e124fdc1dd83d5286933361b0825b01260874207838f076530de257811306e20ffc9c38ab11aea4e74270857505be50fc26f87f526be471c03d9005262250fc16f8d7506c2510461b86af0e1250f45058eb3148d30de6ba8361263e3c8416f8361186e1aa466693f4986f50fc35a87410806229411593c3186d51066f88a3515562d6c59a8ae916c627e45a18b5d27da4c4c1028909249a1c0405f92f71dd234ba8e3c3e91b9e493c52789ff13f226dc4e58a4700421d3c6b385e10f061b2430a8237238e341aa1fc1910e1a1ad29f6d3ed166950ee62b83d71ef64fda9cec7971e924e729a9d353002d4e76089836107fe4e1c6ba87970fce136c03d85910f160b7ca1d86f30e121c349ce943d802e0b5c13d822aa8770b7c28986af0d6a1d0c3a08191040622949e1936f02964e32a1cc8690e820eac50953118e164c42a1bc87f260d4e1e1b0858b089e45c43cb840f18d648640c98efb05aa0b449c354359ef604caa19c5f5276a18aa9edc2810765044e08993db0ce6416487f93cf0bea1fc4a18d023276950ae9ff9198a84f17d49da92f31bda02849b453ef96b62bac76e8b0099670d7c1eb8cb311ae088453653db822643fc9cbc7f109bd43fe3f2811282b724ac87f41138226056c3f386d119ad4de62728d2ea1eb23cc2108cf915e9413e210843115e937360929096822734c408946b19d9e1eca16fc5fb0e0e1aba089c15b0fa21fa43f3811305be0ffc82790f50e0e136c03d93990bf61ac435a90b51b9a196c1dd851101460a0a827d3db02b6044c16f93ef0d0e12bc3f387d10fd217d4a13904f27be12bc3f387d10fd217d43439427209e181c3f487d10fce12bc343942b0bea19d49bc414d876605341dd504f963a2dd45bb8af31612109c1a983c70702413c9cb54278c0e509c9ef9429285550be4358636a85741dc9ca942b1a5e0e2443590eb007a0c94a1684ed121207644ab84ef13ca1c0aa16c45b161550ae51c8b1515d64f9456983cd16d210843028c550906343441c81f71f7d50a633a8bd4a84f2afc5248b1d16ea2dc45bb8b6b15e62cbc5a684ef08420f3439f88f1107220ec47985231f7e0a34a03c1a509114fbe0ad87e709b64e649ed87d10fd2044c16f8797095e4fbc9c59399280e508e379942192122434a1093dca80f1ad4a0386030d5d507e1a98c0aa7df4fbc07193690d6a508ca0f54259aee425c1dc54238de60d7c98d839707aa24249ca890d284321ac9f2541f967e3b2430a53ef86be4fbaa0ec65526f7170c28850f5a6f643d2a0acb1521fa2c022bfc57f1e95503e9b2940ea7fb2c5c1c48b14a71b180ca04531581ae010261bc27b1aed044e0ad87e90fa24f6c16f80a11bda1f9c3c58797186e044a7fbcf4b15a530de2fa8fea8e7f2dc45b587571271044e0508ded1ef6144417184db0b22))) (q (q (ReplayFast.packedGroup 6 0x13a42768dd308be26447c2903b01d2184a203c1130fd21f9c36986d700fe1aec2838a89080e144c1b38601094e235a544d17106c2095c1ce87a101c61d943b393ff15124e7c22a93ab1aae2d345a290eb168d4e7e1b083ba880f1aec479939708320d9c20388bb215e103c3528301273e1d94256539f881e0b44544852c8a0f1f9c36986d700fe17ec283917106c2095c46b839d0eca1d9c9ff865b195b01b465680448a0f1f9c36986d700fe1aec9cf806d11e64e5c283840788aa101a283c50711e610646ce45078bf61ae40c982d1059a01142838f20a73f17ec32d812f264743fc0535269861a104a87fc7650ece0102203c40719f22c22203c40712153c86300801903221ae2089c3ff02263c842cb86d10fb6138a790c7d107fd368e59b8d6716891e2e2218ba887ff044c36a83fe8a77223449043ff8226165c991878b09c2180479086d7089e138c29d905b0d7612bc1ff8da324d10ffe99181130b2e1e2c27187f521fe36cc22784e10dae01fc202801d0d760ffc257933d22e20d842078301263d4cf699e86a6a6e310c4582533da67a4f0287fc1130b2e4c8c3c58db3014d2a2654482828f17044c36a878a9d0323cc353478b8f1643fc24e86011e42044c991849b1d014d9e62a8b189d031ae435d84af1d0249a63538c5526e13a060da90b50cb522ee46a86a3215d1e5e1a48e808f171e5c9918f210226165c3f3939909b60074300849b0d7206d40c8807f11761e2c2218f13116e22949b3926891771e5c8b88361263d1e2e3c580a711754e5e67c8b0291774c8c3c587e72732044c2cb8f2109b6180435c81b500fe10143cb86bb095e1a9c45d8869273e4e5c6b38b36a73f33e457d5397a71e367c6b38b1ea71f359c59c538ba6921ed42778b289177044c2cb8f210c021ae40da807f0322126c35d88bb26fa00641668d7906254df62ea93c2917722ec1a493be8b7348641b083010b714d9e16693bea65b01140208658a64f1f949e25321860620b2544c3331511493e1af8e449e43044c36a8f20a34f22348ec4f218226165c36b807f0e561cb48d38f21249e12bc1a488c310d24c8438586f312124cba990d1a71e42044c396872b0b2e1b5c03f834911862224927870b0e0e4c8c37984cb1a7e044c2cb86d700fe1a841ff9320a6471b44089532186ce42ba927d1a70942044c34f93fb1e41469e08985970da24cb4270516b8ce608a2829c7190e3a0062790c7090e1a00620a6cb2915da2c0c59c802315a9044e089849d0c0205343574eb1a7963ac49f04ecd96522bb49438ad49d4f2ba45928f4b15a108a68298742829b044c24e8601003a08a40a686b71fd64d9a6eacb3b0bc22d226a3c58711e134fea108b2f169a2dac5cfcec919f90536385814c8b230d2c2c8414d822608a4300849d1fd612840a68b9f09364fc4384801911123fa25cfc4d10f2e007424e86010d6e3fac5cf93b50fa20b7c37994211a7e4e2a68dcaf904722b8a666cc1f04d52a2619683128b7345c4207459184ea0cfa203d1e910d610c45b4440396522ce45b28d7f168d08a69cf811282a716e42e388c2829b18047f591a727f60062089c14d02a6101c0a68d1b0225053e4948e128227100c089814f02a605341148f3f0d6e062c7498d468453100c0a6815302260ffc2c8836d081e08a46d245918fb21f943b98da4880705340a98403080f1abc2c58d4688070ffc0898dd5029a1f9408987f1204635d44fc87f313da1f644ff84af029e3624501414d87fe044c0a684071baa1bcc0a9859115124ef42c58d750d6e100c415886910fe4e3a544c59107fe044c0a684071baa3b346668153029e2a226eacdcf0d561eea544ca8911a632bc6ba8f20995f234c3558dd4951312bc657844f195e1aac1b3841705b6208c7538a892749164620386f3029a054c08983ff104a16449de807b00fa162c6ba8feb0086010404d809d1c96401646983ba9c9750dc9838d63256d20961b68e4a8b233b34203814d0226053c1ff84af0b221d34469840f082239f44128193249e280c99189f88b2333347668407029a044c0a783ff095e40142c88ea6a00b1bcc25790050d5610441b78ea6a00b35d44138d6314253b360a6815302260d9c61a4caf8d6e100c41647bb86da1eea2c8c72106de064c8b593a4880f054c357858b277a16440a7814d0226054c93282d50d6606443578569199a0ffc2578ecd081e32bc9dc84069d9b3454200830d1d4e1dc47458ecd002d3a9e50189f913fe27b46c4c23918451646089814d02a6499416a878b10521e5c203814d0226054c35785690d66064493282d50f1620a482287971d4e0b9c68a8ccd0802164452387e713fe026c4e58035029e280c022878b105221a43ba87fb10fe284c9db845d19f22e2448481d90b0e21044f5937d12ba3e6c010414d8226448c0a645398a722baa51dcdf11212471c8f48783264e08e429cc86b15d905360a98113029a3cfc7f58d8906da0ffc29c840f11730b5c38480168a7314e49de807d029e044c0a9814d1e7e401435b453991724e5c0a7814d199a37c499086f3095e28ea0a6c1131b120db49cb815307fe4f8c35786b30a7614e4227819103161d0c0a68202947737c48e3933727a21e0a0a6c8d70c56089c0a648b98226054c6c49397029e0ffc45c8ba5281a062c1b684af1476223416b840f08a6) (ReplayFast.packedGroup 6 0x1e4c3c488470fd21f9c42e885b193e062c9de840306c245c40a88e7d11721052201c6f303160d9c0538403082239f48b38455287a34b4920903c880720c420c802f037a44ac20188f116ed4ef645788ad277a0d8490c93a1036e1d1a9dec18b277e4ef422a80a71a594efe9208ce6a77b062c45788ad06ce104401793b983721d1a9dbc4ad01354ece38f8bc4a75f2cb42778b4aa753110c5d8518988d24622074d12301d1205e1b78816a7470d9c20a539fa6b207bc4f65307a48218ba934c60121c31acc357818b0abe01fa725c6bb0a961aba5c7c1931a2a42bc998457fa66214f63a3853d0e8903a608987e901d215fc3b18e4f21ca4adc5c787631c9e439495b819108d21eec3d08a5924d209622bfc57f01d21d8c87287e9022643841b087a104ae093c1418e4b03de07b473e838f0771392e379876321ca393c00c801527521154725818b087e31aa870c76314fa20a41d5c86907552e3e1b087a1049e43824f6c0151f6d15fe07487630fce1fa4089857f0f42095c1278361171e27b4870cc350c02180c04c49ed8ec6439414183611c9e36b400c9097002a4a744e589ed140e00d42778f9b186a177c2fa90e11746293c4348877208e209c983894926621ab421f89d5235614940248a010402041c0e1457f81d21d8c8728e4f0fd2044c3b1857f0f414e2e4348f5a97472e8c485457f94b220a44168869121611549c5857f0322235420b457f94b215fc9c5ca59002e09641868d9ca1cb220c87253318da64eba89ac06d0cb5310e00c90971885393e2b48881104d2e3e2fd8b8e8aff0644934921081d315fc3f38b2f0fd22bcc5ba8b7116d6292455f80e90de62e7c7278b4d0e7e13bc7179035203633f443685ed1d9e072408d81d515b64cc41e6848320770f5420c91349c9f1c6438e92b706ce029c23387650ece284c0c98e4f24192e7e5b586f30e0e2e7c5a6457f81d21f9c3f4811320764e2c9cf86f327463b345b48aeb164e2d14379890d0bea181c34386d1285218bc56980e307a201247e1857f02914e8e1b886f30e121c347668aaf14ee2da45758b2716ca2cdc5a28dad0bc20c54632806f121224346b981d5220e25a49d1813527661b249db53b39aae23cc0d380bb01e94e8e53b8aaf168a35cc0ea8961183e2b4c1e8804904da3e541a28ea0a71740ec07487e70fd24e2c9cfcb6716562db499c8b48a717044c3798403273a3b345758b2716022d14379890d078e17d430386870da2189c317867501c62b4c0248cc91f8615fa91ac6d10c4d3b36484890d194621ac5598a3d16522d1c576901b09de38bc7668cfc880748d4484890d08062da45938b3716022d1419488710bc235cc03781d527161b24750902d886e40b29c5cd5711e603cc21b8ea0a46b24244358402a0771c1c0744ecd83aa23242f686b0995b095c90c4b8f814e1d943b38cad03b74ac40ed4493a15e4902074c0e90bea181c3f387e902261a1c3688c331a2a1abc313862f0322152c33a865d01c604cc7f18ecd09262afc5438b6b16e22bcc5978b4d15b61d5c27783d10092149429187ad25ee05142d2857d02362e3c2e64ecda46a1e8412b824f1df6157c51944938fce1fa43ba80e3273a124c5758b27168a2b4c1e88049028a052408d857f80920f445b28a77155e07dc766903b220e275c36585830afd40ee485890908ba11f437f8961183e09b2766c8f311de0bec23d890b18da4eca249c0e31d9a2acc53d8a3d16522d1c576939515aa3e6c277804921ba14942be91ab13a2274c4dd84c707a205140eb895d092621dc3d64ecd86c21d5c435838921d620541318455057e0ee41c8840e8a0f159400c435da7424c7a0edd0ff0cb5055e76f903a82a331ac20a833505c103a60748d150fce1fa41f486870a0e05441b8836102ae2dac5b88af30e7e2cbc5a68ec90eae303c1328cfd18162024062835d03ae076a0abc7e90fce044c766815708aa242c9d58c6d121a4e2c5b48aeb164e2d945a2840b079a21cc2f0870100de4e7a9c5c90d18da242c8758877156629ec51e8b6f16522d1c576840b09de1c041e6904712ba4e2c6834ecda46a235c3d08601049e28ca0abc7e90fce4e8c131815712164eac636890d1d9a2da45758b2716ca2d1420583cd10e61784380806f1d4245cc1a282929d9b0e2443b8ab314f628f45b78b29168e2bb420584ef0e020f348d4904712ba045c68383b522e60f54766415782ae2da45938b65166e2d142f0840b08be1174632806f276f3a849d2c43320594e8e1d983bb07aa1a1409981df04514e7e750938b88664c8e68688f082a334b422a836702a134b69998edf20764eac55f8a49150e2dac5b88af30e7e2cbc5bb8b4d16123b24998840b0eae303c1338b8900de33f40e6895d1a1a341a0a8c1512646290453f8ab716ce2cec5b98b6d160a4ccc5a4845f08ba3e6c2058d2d1711054639f826302a14c8e76f903b02a2098c0ab8b6916ca2cdc5808b45171220ec41c840b0bc2117c22e8c651d41055e1c48b470806241c9c5415187660eec1f3815702a208a281dc90b23d22a248758aaf14ee28e47ee8b6895132acc53d8a3d1fba2dba283c0e90bf61f9c16f806d1a2a4c8c32d4407a3464eca074c6d30dae01fc17386bb0fce1fa42038a4515062aec59e8b6916de2bc45bb8b2d0eae21ac9fa939d0c6634bc97b902721d6)) (q (ReplayFast.packedGroup 6 0x1eb44858dd3091a26ec26151b5a6621d02758c9090f5a242c725c5ad03b2259a51dc86b146a2aac5748aff166a2d0c92685e112120d5c6328701071234bc2798ece82b308e47eb415781d237c4343815702b22aec5b48b6116de4f8457893f526e62c1c1c48d2f27a20fa422e8b931c1216b4314cdd30f0620d44cb89a9091a0c7c2aa8bd282b303a40ab8edf1be21fe451d85f502b22acc53d8a3d16ba2d945818aed272e4cdc408845f213e44f421882390d7612bc1c380e3035218a45d0865f17063e6c5a34159947603a43fc933d10d634bc48484e50de605622a0cddd1c962f720acc5f51866177433886d1223608a445681dd035e044c101854102b218a251dc0e91dbe4f0c99e886b16fe03a476f93c3267a055c51d835106ce302c9e38eb10c122c3251dc0e91dbe4f0c99e815708aa1fe42ee93c514760e24697826309ca0ecc1dd83e702aa46d29e2c5fb0cca1c1c8cf88d718ea194c1f38d81094e04c428093f6a78737c45ae8b0315da2ce49cb9337086208e49e0c60f070d4cf65808d0b16b528ee07487f9095e0ffc99e8a3b115a1aec37993e8a77b197431353a7822e051a9b1c12f09fa01129a4d25d26362e62983c3cd079e2b0a97ccb1510d62c5a958c1052255472e5bf8b0ca2cf2dfc57a512181421c346f940e981d2423e42c86d51a613fde090804097831d643d645338cb614cc32a473fa1fa2fd44188bc0839f109c87e88310f2903a607487930fce073c3b188470e7e2dac5978ff70f42095c127921d0ac615ac03f91451426405c301818902022cfc0708117249e46945a64ff796ee1fa45ba88470f262bcc5848b1d084e0d4c3b187a1078e08b41bf473f8f261cfc0e788470ec61e8412b80e9049e48742b1807f202e15ac3f3835f249e3fdc3b18847049e116c4858869105228fc9b18d189fef2c2c58a89e7161a2c3c3018189020213bc7fb80e0a02f17d408693069c7f0624359473f81d2073c423873f1c7e2dca203c94913aa101a71fcb0516320d4c213876308b61e561f9890b057e472a39fc0e9039e211c3b18e4f0fce1fa43c9873e898f075c263473f8f2a1cfc71f494189de242c31b87b508c2118c3ad89408e7f1d8c39f8b7e9fef045c8d44ed3884e0d4c1f94e3f8ec6288454b8b1b16162c5456f8af5161e1cfc1e38f9b09de18dc71f89090f6a232c3ac81d71d9e02ec85947958d0e18cc3ca8a8315762da458d8af1165a2c1c22d83c7233e2b64024890b121a31b443b896723464be23cac6870f2a2abc5758b01162a109c1a983c7233e2b4c78b8cf921fa108c2c3940e8f2b17ec3b187950e0e2dfc43488270ad601b4958865b02622e340204a7d878e0f4456247958ec61cfc57a8adf078e2c2c484890b03b22a5c52f86330d0e467c56380490f1a259c62084ed0a491e3613390168e7f21a453e88288afb0f44024811b0c86131e0e68146880f148c292857d0b99073e3ca80e90fce1fa42038abf14922a1c5b58b1d16ee2dc45798b2f098e1cfc5a682671b3e21b43c6842111e623c42c3883b10020fcc1fb88cd0342073c404478d969a099c1318b1d150e292455f8455084223cc478858710761e3408b81d507722e0c1de83d517422b6c45cc1a9034a331a3c6c4ef0c82423c71785ed03b23b3a263c35f16d61d5c3f38b2f0fd22bcc58e8a8714922afc3ba85fb0f1a34641de83d50eca1d9c56d8a130842012405c812f11e223cc97b8587107622e443684c7090607d4766c1f70f61131e22a8459241a2e0c4a4826313762e844ea87b30816464427484c691731d5c9a487ad04c613b427483bb1d9e11543f5440781d2101c45c4d2d8bea1b44a1444078f2a03a420346b196322d9c8ef8b6c880f1f9c3f4840715d62bb4570886b1a5e24246cf84e50de634b457244078fce44843f487750d622c9c5b284070f1a2d145bf887110e6108447988f10b0e20ec4008ecd121a0fdc38081a11d413b3635d8871147229dc5578463120e3f4c7829107203626ec36489d1166e131c8d585f528523fda3c6c35f0bf634643b287670f1a50ac9734407877a0f549f28ad316fe1084302848303ee343463684068d6344843ba868722ce2acc53d8a3d16523b4c5a384ef1f363b34380842111e623c42c38b7f10ee241c4a489d513be27cc8d588410a3e01947ea86cb11960d6c25886b09da728f453d8ab306be17ec68c87650ece282c0979199077a0f5470e93dd15aa23c44798481090607dc2c38ed2a2cf1a1c43587571a5e0e2487592f7121200f427285ad08c61bcc69691671b3e18d42798a251536302c1ad8ecea2cf118c5518966a2432c2c58a8b1710d634bc6cf890909ca2c3c3798d2d8bf6076c68c47938f260ffa3cac0e90fd21f9c3438795157e29245b58b75163a2ddc5b88af316120d4c21383c70702302c67c90fd1e6e182c7ef85871f7d1e5645c93df0f2a2bd48f48b7e8f2b1a1c6968cf921fa161c3ca912123be2bb2890c42706a6116c79b83c721d6242c4868c6d182a3f7c5598a7b224134b65108a9716162c5456f8b1727fa21ac9cd8d2f1212367c27285ad09d21bcc0ec8b0f1d9e17ec1ab865b1816045c09480c125122b1a3cac79516c922e65b48b1b23be2dba40ec6bb21e91e5622d939a8f13105440e8d750d6e2354300841508220b7422a93a68807499435a88d5103a1052074c0e90f2a) (ReplayFast.packedGroup 6 0x3f3c64c9099098610d46118e81050e501a1f5c74f235e32643fd88a907d62c1c2dd8b3c87d71d3c8d7919b07d546be01e803b0f65466e3438fcf127a31b43a78eb11022326437985190c523ff48d181d723362bec76f91aea3371d3c7588fcf193208e40d687831742341c4aa84b913863d3c799919b127d46be64c874f0cca46bc3d984e5268946be7ee8487051a467c0a38ac4927b1d3c75888111932241c0ec80b30f5a00ec2d6862891532a4c1e3904a8c533ff44b343eb902232643a7851915f2299c68d8a9f078e44f43c19337120e3f72066c0e902ae1fe45ad8ae9019a05f636a893c819b2d84066817d0e9a236c3ad875911921a1c31488a907d543c622e890a91533e6c9278b428c531d3437981c523460764380890b168621a433283cd09064d142108c750a0213f4589812f00820b6498243eb966a29cc5558a350a32259c4b0895707d626f449f898300ca01a4262861501ce07e41e6816e82fb0f343438519146a2aac5398b3502fa242c43b8c6d0c520a941f5463b8ac61672152c345054918a6485887718da29cc55586f30d0e2d0c4b386652346121c8cf934515a213943d98441851a131a1f5cb3514e62aac51a8ffd0d8e22a41aec58511dd05f648381d9204e1ebc3d682670b5a374c4b389bb1f0a3ba427988cf017e355c3148614819b2d8459a8aff06ba06b43ad8759119623243a683c714e62aac51a85190d0e1104483845b03b22c4c87883eb04ce0c6c3c687b50526029c11a8b430c7603344a58d07009a1b1c68240cd92ee2e740be80cc835b10e40d650f19f36029c5a14441878e29cc5558a351fb90fae3ad8759119607644b090f1127d0d7659a8a73155628d434383c71fba241c22e81d90f5a4f5c2d684f312cd055e07487f91be2055c1ae8b5d07d611046318d918bea19c491a4c63895e36441ff444195da2d945ae8df126163aec58b890d06c2110422a91af18c6062c0c9931f156b0c0455a530b96722dbc486890910ee328c51e8a7b15663f3c75891838816460a1f5c35d16ca03a45ae81571be21fe47a283eaa26f343452a43eb96de1bcc57683eb205317d498543eb90223f3c3798a3d14f62acc1b88b391d620fac1de83d115aa0d7c89b8c6d1ffa40a45a35137947a29ec5598455120e3c643d68b470b5a3ff21f5c51907d53ff63808b83174226ce364910311e50fae59c8eb110223f3c51e8a7b15661a1c20583eb00d62e8463689c717061c045a389b31e9f002c13284f70f653ac6260883d0efd26ce636840b147a29ec55989471742341c5c18f332346075c46784830842467c4d38ad5017e050a1f5cb39147a29ec55989070f5a3ac484c84c10d8e4e3a1aec15701d20fac5758b5b13663d3c5b4835d12193d3e51c8a77155e3f5c7598ddd1a7608dc2c185178356145a4d9cb5b1be21a1c4d98b691e8b1b544998f0c86bb11549f2835f088246bc631819303162e445588bb10db60c041ae49b3906628e45578fd71d66377469d82f70462160c0d5895900d626744e7849717ba204c4398421058d125e2d4911e87d7055c07487f910d63d3c1f58909092e21ac5bf912315bd125e5478a1915e210ee7eb8eb31bba34ec697881121d60bdc2c181ab21310fae6f88519079a21ac1b886870166242469783eb11d6125c02d80590156017405480ad1ee212241af8b7f045a106421d8a97230a0e5c4d980e307aa05248664497a1d607642d6826504ce00ec4358dd312c2265c4e28b7f092e3d1446743eba1d634bc43580b304ca099c4848371226e3ff42fa86f30d0e0fac2a08aba87d707642d6803b1ba625844cb89c5092e233c1f58f45a78601a41638f44892f16b431a849709ed44de87581d90b5a3264132826710d634cc22a803b06e21a1c9ef8b83015602b455d848906be2dfc4198419226e2a5a9efc03b1f0a233c9e183eb87d20fac69d93e0a78726a44cb93c29ffb21ac59e8a9f1d6637742c193369e9f21ac0ab80e91be21a1c5558ae91ffa471c69792f721d616b422a8dd3279626a48d782bf102a3d3c24a85549ffb03a4574886b02ae1fe43438ffd0bea2424379930b8ce21b4498586269ffb146459a8a73155628d44358df1121234bc97b902721d616b46e981d913763e144b088cf138a3ff477489669ffb2cd45b08009017e13dc3198d5727da18a636384c482af03a46f8815711d618a45598a7b147a2d745b28b0315da382411c83c71062044c7fe8b390b7708e41e38783097238242c2857927be21d42dd845f27cd16ee1e3895d13d6210c032924b06ae16ea9f3cd0d108627ac4f8895d12b2468c2178482a7bf08e41e38783097215e49ebd0270f5a1ebc484890b0b5a07646e98ecf1f0a466a314c0e902ae18a49f7912316293ff636d912b1202038c7fe53c983ba4f160d782029477177433287408c5321ac0ab80e90ff2242437986290bea1b6c71886b3115a044c313912b0cf23f8a314c38921d60c9443589091a5e16b401d8edf1be21a1c51d8c990c522a4c56e8af91ba6409c22d8d33132e26a47c288cf278726940048555101a205441b831e8c530c940ec85ad00762e4c3148a8f15c625740488d331a0e264c079802d04d518a65c983250b5a412c22d8e09047218a251dd0eb08aa34bc272838904c621ac48486f31be228ec9e5934506ce0ecc33683e6a67b1b4488d53379212)))) (q (q (q (ReplayFast.packedGroup 6 0x27348b28f171296341c9a2c04b0b02149a985cf53259733e457c4f539af2314e1898817045a09145f98a068557044c15582b18bb63d4a155cc5305560ac48be46b1887a0d343584de7940600d44db89cb148e293c1e18a5c98a70d848b886b100fe4cc40c580d51a2a105416e8041008630b2358c2d504a20c4a2bfc00f11fd03362bf8c5310c22ec442488ad019a4474358457f819a15fc58c8b7318a623e641886048aff03346f380cd18a622b44188aef01d22d7c5b387f9109a35a4425857f261623e4582457f81d21fe45b38b5f15de15fc0c593310f122c149a28b728f130d848b887888aff1bcc0c593310afe06e42014c53819a4b2c358912318a54b2e0be8c53819a314c6f3cde716ce39345b64de795de2db45b3886b16fe2c640748b5f16e61bcc1f492cb1bce2d22999c0ef02854b2e5b38b5f16da21ac5b98fcf0e9e2adc53f86ff0e024ccc22e8b83132e4b2c81382c6a59720cc4074de796ce2db443585fb0a81314e07487f91bce314a89bc3670bea44dc99b92cb1102220c4f68191215e4efa965ce8b14661dbc965513788d2119c4f6856911024ec44154de782263642629c0cd1bce03a45b387f9226e4d325c7c19306de2e3c62984170e3a0b6c00a4e8b8ee20db4745534d81d203345778b5f160a2dcc5b39345877e3f3c59d8b730e9e2adc53f8a411d62328c996533786de2e3a89bcaef16be2cec5828b730e9e2adc53f8a41077e44dc5a486ff1d623f3c996cfdd263f11748c14de781d2044c3fc8d911bcd499e43a84f50f59379e06680e916be2d9c6f387f89f6f098c1d94de795de3edc6f391779d762c6289bc70707d53bb6234846713d9379e2ee8eed22e2493c6f3870d0e1227b49cf82db0ee21dbc40b8a329f6f45dc5b98b3b0de63f3c55b8a411bce2c649b386c90d8e2e8422d86f3156e29fc636890b10ee2e0c38083eb1691379e8b8924f06c244dc68a80d51bce28cc2b4877105ba439420a81911f6d44de99882d51736205c20a8a330d4a373a0dbd24124cd055e169935a819b03a43fc8157019a44dc42688ad115e35a492081b6a61749042fa9017021a4d320dbc6710e9606dc82c5137a26e0332976d01700fd493e1b091711d0144de08980e91b221fe25e4c84b0ac6176426986d90b39225605580ad090d16ee67380d5256244ac44a8bc8819b055c07487f9019a16ec5758b5b02fa44dc8bbc5d91dd944de5b48b37079a3aec58a890d08aa0d9c740841922e223c44798b01210608e49e087828b77055c0be85ba9f7300547dc45bb819a03a40ab87f90b762cd45b08ae90bba3bb45398aab0ff60f3475d8909162621d443b840b121a115422f8367170625744d6897f1d0210648b888f111e62bfc3638841046a04ec1c380f103f116ee06685bb15e22b8c5478a571432242443a88770fbe368c48648a999463c1448646a781a20e722ddc3cd02ae03a43fc85dd1dda033445487070b7602a40568a9f15460a5c2f09177121116ee75d93050e9e46bc64c85bb167a2cc4586913b1f9e3e6c484890d10d2115422f8b8306ce2e840cd8d6900fe0b5485786ab105516ee3a791af19321fec48686a71f9e16ea454c0e902ae1fe406688a9226d3a06208840f031648d2454ce81115144de75d93050e9e46bc64c85dd1dda44dc59e8b0d22763f3c4848ca3121a21a422a845f17060d9c5d0819b1ad201fc7ad90af05aa064c5cd8a4ea26f1d3c8d78c990bba3bb43fd924f1f9e16ec89b524f8bba3bb4353d3050e9e46bc64c87fb194624346d185bb8d4e16ec5834da3a276460a066c15702fa0332144c0c50285033606680e902ae1fe41448aeb1b462da28dacf6d12160c6c19282929b470f346d14eed9096044c7a94da38de614641f587df166e102c51c8a77155e2d1437f87010bc2368c5d08ffd1302270c1a1845d090e242c0fc8327052e050409e86151dda46a26d1cb3709821b1c6d14289819a03a40ab87f905122bc4571881122762a3c52b8a190de61a1c3ef893d07d631b47fe8ae494bb204489d840b0fbe24f44ac8ba118da268c5c18347039a121a1f5c5dd0cca31d409892ed07d6213445691b488831dbc52e43eb8bf64d1432a850109fa04bc5c6932c851303a43fc85dd019a1d3c379815718c60fac1b88f53249e0a2498286a7079a1102982c26710ee02ca353c45527c20d848b8840f104a104416a825b1df60e72220c74f235e326489b844116961bfc59e8b4b0d4e1c0488287b08d4f2cf426086a71e9f161c3bf444198da46bc37986870c6619948cf934512ce2b6427291a30f66110424342899e9e0a22927c3cd1d030d7c05680ab1d02121a7a7d13b10223f3c3a791af19321a1c49e8c6d1ffa18a48d183cd1e9d48d616a807e9e9f3f3c3a791af19321464205848709062e84683842113863d3c79988cf12ca02fc00484f70f660a1c3c0919b91da184a7a9c84b0ac61b4c2ce4e81815a02ac22a845b09122a5c20c840f104a104416a8193266203544e54289a27620447e78c990e9e14643438289079a31b454f91af1d022cc43808b8317422a3621a8a8d11e53a066368a9f235e1bcc34386330cca259c0e291a309064d1420c842118ea140427e8b0d025e01047a9846710490a2654f874f235e241c0ec80b30f5a16b46e98967137618cc27984c318460a24740513b907a44ec9214e81953e) (ReplayFast.packedGroup 6 0x2d945948b171a0e255449e881117e626544c582eb047a0d641f94e4f864a081c84c8dd31c973e14a0046ad8d0e1ab45418abb16d22dbc9ce8633071234bc6ffd0eb064a392a356c2e71be20a1434386ad12830df44a08a5d11e21e04868877f03560ddc2c188cf0c122a7c7df4a5d906620f44768ab3147a2ca459c84bf0d9232ac5d0894d929a274c025919092832c045818af9152624f4875437d9bba23cc5948b3916062fcc25f837d0c311ab603c86f3050a1a1c1b0843d04a2073c35d8d152631073e6ee8ab314f628f45b28b29167212fc30c80e3073e0ef452e4021804235a442688af115a1bcc07480cd0fea073c2fa9241277e1abc0d890232255073e37980dda6621d043a38201035e37fc34240218d5a1bcc07480dd059e00840e785f5248248449df41cf8d5a03a40108b1316c203343fa8b2516b629cc55580dd02261bcc1428b351c9e2bfc1a9842719f23c5c35d8ad1056201fc10082290cd22d0c37f85e1119e1d340e789071281393e01086ad01ba1bcc72752118d5e158c03f8185031238fc4fc4e4f819a03a4167811305624cc403f89cd042a27e24e6c7f5048e0d8c71f81fd030a08a435985fb1399008606e81130d5a1fec37980cd0fea0a141648021148a2a0c5b48b2d167a2c6c3a78bf31ea60be472783711df70d4c11986a7119e3ccc2c389eb1085393e7a98b3d165a2da43a78bf305f22aec52287fb0d0e0ac49c7807f0b0e066c79642c98bea49049df86af0ac63bec89540218d5a037406687f5050a00841644de7a13e341a164c2cf02261bcc158933100fe08540cd86f30d0e393c6f387711c7e061435985df0bf60b241a988cf039e1d3c9f242c996022bdc57c8a93143a296c1648afa9c9f1a1c5868af51442297c54b8b1513ce427c89d88111c7e341c49e81c518da2572010c0dd0d5a00840664e3f8ee2393c314c629002d2ecea008958859f007c3b792a480430dc408986f30fea0a14158933100fe03541678021042b180c71f40218de64cc406a8113056201fc3fa821500422ecc45288a70e821d1c6b2c2010d092ece3b88e4f06c6091c3fa8b8d03fa08a44e6c685020e2eca010ca4f13fe00d450389cb136e0084164c4bf0e9e44ec40886ff0f06490c17c8ffc842b066c99880d50ff617ec16f932b0d6648440b8845b0c0a10843ef8b7f107a0fdc1fa8869064608541648b8d133a272c4db89588c53220c5c642cf83361bcc3438b0b161a288452f8a97162a12fc3a7913b10221e0c92182f9127a2564636898d1ffa08f458782050bf638fc4f340dd8d5a1bcc07480cd01ba2d845898aab146a0b9c3fd818f166a0b3c57f8cf921fa06b43639088859f2c4c16780d522222dfc9c589f8859f1aec90b40dd8d5a1bcc074818f01b90ab63b7856b095a359473c418f8bea01f43688c3301aa506c9b4922081bb1ab437980cd0c52037417387fb0fea0a145228a8316d22cb459e8b1b0e9e2fcc7a9818f0d4e2c1c2c383530466210c4678f3313d5063e58d80d522222dfc9c58a4681bb18a435680cd139a0d3403c86f3268a180c359932b216a063c06e93d3059e1134189829f055a0eda9a2c6f301aa0d343438285089a09146f3cde713fd091612282d30625273612886f301aa0d343439111139a1dc416983631eb64dd44348263121602cc9f2511184a2180c35980d127212736142803f13fe293c01a89cb136e010c8888a5c8c530b9c35687fb019a1fd414286bb0c522074353ca4515062da45968b3d160e1d3c25f8bf30c2208cc2f385e5127e3ccc4e689ef1296186442180f1268918a634380cd050a1fd435682e706e24e3c128834d1af21a9c189876f059e393c3148018a71f29145418abb16d22cb459e8b1b0e9e12fc5f98d670c2223344c38207041202cc48385b110ee0fec0e989668d4f09441a682e70de61a1c6bc831305a60b3c98586030d4e1ae42b480150c530714314938198aa2c52314c62926b731545864629a6b61d3c8d78811193223bc41e84bf20ee18a449e8c6ca6b7315458546a786ca1a9a985cc5513cd1ab637980e9019a1fd43568831109a35a40db818b08063d4c5b04403906223bc47886bb0832100a7a9cb69165a386459e4a0383164cc49dc84028d5b03a450180cd0de6044c1558aff16c247d415886ad266201fc68a926503163d4c4fc46ada3ea0b543568cf90d763454359932b13f2064498542ab8de60aaa5cdc1bf00fd280e0668b9b0bea181c37991f50fea1a1c3688c3326563454932819105ce1ac498589ff006a26dc5018a071396291c9a6c74f17120f0c67c883d1f7e2a3448381d908ba1eb431b85ad12cd1ab646a88d1105220b443486ad1216115420b51f58ede15ac72790e51e41314e1b091f500fd2e6e08986f3019a1fd41588c5317364cc403f80d51a2a49940c589ff1ea723449ad4b9b966e2c9c5b484bf05aa0d345cd8f531a2a4d344ff4f5385aa2e6c35d861111923d4a629c11305621bcc06687f50e9e0aac629933100fe035468a9265031623442ef85fb193246bc9ad8a031396291c5278021213e44ec4088c651ff94d6e16e87bb270220a2629c74f0de60a1434382d5069a2e6c6298d151bce4d363b8824506da09c4115530b8ee2439400b4c5385aa2e6c35d930b05ce0a145228a8315762cb459e8b0717e612fc62983c30466184420c88cd1e66)) (q (ReplayFast.packedGroup 6 0xffa10ac02101d2033410a8b6716be2cec5b987f516561d3c65184bf17e63ac43bf82f9156e29fc5208909121a21dc8c142158ff6008407480cd0fea0a1410a840305621a9c5928b61166a2c4c57f842706a63c5c5688d7f233e2d0a353c7fb08061d3c3538a4515062cb459e8f5316362c1c5f982f91df51a9e3fd86a7194622a45338a9f14522c3457c8353084e44ec67c8941121a3f4c7828997035206841c28233064122a63a78ca3097e2fcc014913b19de41dc8d7890d107e28cc49e8af48d4f28945318a9b16162c7c57b913b128206b44544403955e28e45938b5b166e2da4580909f035a24244868329060a341c4fa88790b5e16948fe43059a7a232403742b18fea0ac45928b61166a2424486886908aa3a2c6bf8b43171e27e43b7856b060a39e4413882f03160b6c829840285631fec3fa82850e9e0ac45228a8315762cb459e8f53160e12fc5f9823b04661a9c2c3884313d627c47998bb285631d3c3fa82850d0e44ec4088ca3121a0ac464c91af14ba2a7c57c8da3a13e10c41e18d3999f2117c7df8a718122069496e4a5d99321d3c25f8bf319de41dc17c8da2946706b41198d071e66233c4e6c37b0c290ac658f8af71536298c512909f1b450856010821505624f8448642b1842a0084074855b05624f94486455b9d762c4a06ec0dd19dd0ac61588215004203343fa81cf139a01fc0cd8ca31212243443b855b1d762c322adc74f097e2fcc014913b19de41dc8d7883f1e0a156a4e6c2e71946242448688771d76156a49ecf050d631b24819455b961a288452f8a971b450ac610a8021019a09163fa8ebb16150856010890d08aa493c0e7c84b02260ac206ec83f1b45008607480cd0fea00845af8b2b16e603740e78b3b127a2db20e7cb6d16be2dcc0dbc4bf1d6503760108b730de603742fa81cf160a06dc58c821524824efc06a86af0ac601fc0c28189146638fc41890fc842b03a43798214836f1bcc0db884d226d073e06e85f50de603343fa80e9039e490406a86af27c6158c97641cf819a1bcc06e81cf01d20856426818e839f0df40db40dd80422dcc0748b5f16ce03343fa8b2b1676091406e8b05213e2c6421384bf0e9e23cc3638783156e29043fd8a7f0d0e073a06ec0cd0fea1bcc06e8021019a0914379855b059e044c99882148ab700841228b73019a1bcc58c882101aa44445198f5b055721a45bf424580422dcc06687f50de60aac12280dd915a22bc42680dd1ad1091612291f502260ac4998807f24ca34540c588d114661eec16e8e3f03c250644144245a3ea2c14066834d048a156c67c46ad8c3218440798d388ab747d435d8d15080228cc7ad8e3f114a229c0c8874703c242ba155c0cd0de60df415588ad115e10ee5018d6885570aac066437d909a1ac2122c2d5102e09145194215856201fc4e682151465073e25f874f035a08cc6838f3319d2233c1ab8b9d09d212642d48558804303a406687f5050a1a1c0108df1039e2aac5398b5b26262c941378b5c839f00840748df1019a1fd41428687039e2a0c55d8b6916de2cb49b9826f871234bc87583250b5a374c27481d912c226a460f8d17041e09aa0e7c1cf004203a413780cc862710f41288361072d09be2fa8df10de61fd4137883111de1aec18988670b1e1aba189c8310f0208b4189893d0d590c4e03e925c84df318c3fa868704de0c4c1be855b1066505441990d11a7621ac21d90eb101e0fb454b455b8fea2c5c4a08a5c86fb490480b807f06fa3f5c69d822d0ab50df6895810b06fa0d049ee925b1c3a12024a0c83f085310a4478437da56217d437987f506fa091c9138a0a86271fd4631826f0d0e0b9c1a6894114ba20cc7eb8d3b045a106418982bf101e47a4483939a94bb2d945948a5d16052506128837d1a76156e20c8b9886fb2ca45b285f51a5a1b4402a86270cba2d1c2778c8f04c629c2137c5f50de61a1c49e8b6516520df492093bf1a2a1abc870818b0322282c03f855b002e0d2c13789411606427c52eca3d14f62acc303934c9283091c895810b00aa29c21bec93d06fa1ab249ec5f50c0e1bcc419854121a221ac4388aaf14ee47ec59346ad96ca2ca45818a3d14f62acc17386070d0e4d321bec43d04a22e620e7c02101d203343fa8687039e2aac5398b5b26262c945ae83891a5e367c6ff41cf81d200846f880cd0fea1a1c35681cf06fa29145418abb16d22dbc5968b3d16363d4c1c48d2f21d62fcc25f8d33106e392a1becdf1050a4a941be8371254a37c4142893d1fae34ec6ee82f7242124f69528df116522fcc67782f92631073e01080e91be203343fa8285039e29145418abb16d22dbc5968b3d1ea60e2469790eb17e612fc69988371c9d073e95281cf06fb0df44a08b29160633bc84f8a5c839f4a941b88687039e1b2449e8941906643446778a9b08762c9a49eceb10de64cc468a8687156629ec51e8b65165220445f98cef05f2255449e898b18da08f47fe8205168e282c2fd90e0839f37744798b2908322fcc11681ce8d5b37c417386ad128229145418abb16d22dbc5968b3d16362fcc25f8d33071234bc8758e4b864a081c2d690991c963f4a4a0c2e71be20a14343894105ce1a1c98cc3711be20a149e39211254b2cdc59c8a9f145210ea908d21121a233bc54d8b2708762ca2908c6c91d6220cc4768ab3147a) (ReplayFast.packedGroup 6 0x1ca03bcb630e9e3ac45438a49157e3ae420588cf018a01da355c361039e0b6c20a8c530d56062c1ff45bb8e121c3495b86bb0d3e1b5c99883ff156110ee33c8bd488032dac3a787811c8e24e211ec74f119e0d641ad8eb10d92341c674843b173a3acc50b418f9e6633ec5ce417d804203a45b18b6b0e9e063c11e84010daa2c7420c8b750b762c24a0883531e860e0457980e318c6492c8958b090fea2cbc59f817d163a0d4c5438a49157e2dc4467860b172d16ee7a2818e887712e430488cf06b60d645ce4401a246063a11ed15d031f00840748b6316d62ddc0c784191a762dc4200931b047a113447988f10bea1aec41880d50d5e044c8a285bb22564ac44348823103e0e4c509822b04c602ca200cb77083234ec5b88a33080222b44578311087510065bb84191a762dc406a8d1514260b742008e3f03222976234841694672ddc1f5c41905931aec479418f80422ddc0748a5d163a18144188eb9047a044c0c782c8847b03a40108b6316ee2c74302883f107a3ae42108d3b16d61d3c5438a49157e1a1c59f840b1a0e25544bb898b07d61fe45978285097e2fcc5c78a3304792e3e00383590412502a1f5cce9167e1d3c5438a490d0e0fac5a68ec9249a303c1ad83590ab22e7425c84f309312976074802114ba2e3c074802115622ddc75c88f1035610cc5c48b0916d62ecc30380e900422d8c5b5874f14922afc34390291f7e34f45974bb395622ddc1f48b630e9e292455f8687167e1b1c683899519d232645b88b630e9e2bcc97b8bb299332cfc5bb8eb916c61fd46778b2e97672ddc3638b711d722d8c3a7932f09721824605878104160b1c407881310da15525c7cd1501aa284c16e836d104a10540f3818b1ad238fa52ecb770d762ac462a8a5d16392ac65bb8eb911dd297636b93311ad2297416a91f51102220c40b92b71426064454ec36d0829297616a91f51eb6205c5094a258daa23ec45793b9172124f636a911c92030cd420846a78db6336428bcef311f62e446f581b325e644aa1ffcd6911063b6a156cf35119d09be0788618821f1b6c2fa911d115a044c4808ab10c4e44ac2228663021e03366c0836f11ad031e4ca831e80430ab401080c72246508a063c2ad004203343fa80e90daa031c1378b5d16b64f2c875426f87d22d74592931316b62aac6f88687071234bc99d8e4d21d60c942d684e91ba617ec4cb89a90d5e345c2a5831f05de2032063c0e9019a1fd401082ad0daa0ffc13780c716ca2c9c6f88b3719de20c458a89331e8a240c580841906a64f94831426f855a0ffc07480cd0fea008436a8df1050a1a1c353893d10d6145c2fa8ce7279a38c489588ad03624da448090b523ee10648d783891c9a098c13783b9015602b41de84888a2f1a1c43591af0a2e393249ec6a7055a03a401086d5127a031e2fa80c6927b37c47be8b388d4f03343fa82ad16520ffca1690ea87ff008436a83fe8a2f09bc54f8403897e41da1ffc93322390ab60be8020848b106c1e1848081bb2c3c1a98afa818f24cc718402181d203343fa8021018e03749ce933b1be209145578a7714722c9c5b28d3d042a377428b8d3a848b37c4142824519460ab42778e2f022e00e489d9035193208543c488111a5e323c486826308aa07541dc809117060ef41e989a3174247a49cb84310563069452642ad9c9a2d1a122ce4d165103760638021019a1fd407480dd01d20ab210ac83f0f0204fe17b88f081bb471c09f8df101ba2c9c5b28cf1166d04fe9b9890881bb37c4484890d194621ac43b8ab314f628f459480dd167104e61b48a9c818f031c0109177019a1fd40638b2b16ce03a410a86d10bea073c0108b5f07fe0ac458286d10e9e328c55b8a7f1212243443488770812117c4ab89dd16e6181c3438d3d19f22e243658831033644dc201807e818f03a40638021019a1fd410a8b2516b629cc5558a35055a2d0c2778e2f022e40d44868ca319fa406c43b845503aa101c46488cd0bda255c4b087b3127e25d413182071f6604e409f83b907060f4c57f40c7818e00844868245042a03a406687f5055a4f949f081cf121221a430382850d0e1d3c64c91af0f12318c353913b1946242448683291b4622a675d8af48d4f1b442fa8627225604346b4807f0b76100e1a68dd6855b1b4416f90230805031e1228215004203a406681cf05621fd42fa86d107fe0ab40638b6888071b442fa93bc818f2c1c55d8a83148a1b44484890d194621dc204865d0cea2d2c56c84ef1c5e0f2422f863d080e031c4b0901b027200b449f42ad8fea17d436883ff0c0e0a143438909121a0ca4204865d0cea0ab45578a7714722c045a28ad3213e0f2467c8b890b0e3efc3538e6b119a3192156c909121a0ca40e7874f194644ec64c87890806427c1564789815e02a455184ef0a490ab622a86d10bea4cac0e786070d0e0d9c740841911e223cc4188fbf033601fc15690af28364942201c74f235e11541428a9315f62b142778e2f03aa02442038367134604fc09e8e810fbe106452643ff87fe408c85e8d6885630df415842458042033412280cd042a008420187f515ee2cb4593874f2276318c84f86d115ee2cb454d8a63144a181c1428687194624244868877081219d456483c90d4f10c469c44098bea189a201c37d039e0ac6920924f18a601fc20490170f12))) (q (q (ReplayFast.packedGroup 6 0xe3485ac8c7118a213444e505d961a2cd41eb83db1fa5414e1e28022a06706dc8d64cf586a6108460a8cf515b6294c5458eb388b63f72672c3c11fb9191e1af86030c02191c7598ce4a03f1d3c25f8d55203e1dfc43491bea053231c198889c822303440d88110958319bc5604bc386a223345e183988b6b06cc0dc8df30d6a16d43a34a25825e46620dbc1b702ba24bc512915ca02f2cbc7648bb69efb24bc6148bb11e191c7e38f8ad89eb717d436886730c4d354e1b18d529ea74ffc5364e4b897e2cba69bc30706120e723c5c0150f1507761168d36836f05740ee81b71efa05743f287f318874fbc58a41b782ba07740ae87e5036e30e46218b630e9e2c743f887f3126a392c7648efb1dde2c22621c15d03ba310c59e815d0fca2d843a787f1163606dc3f989351c962d2c2f08efb1dde2c1a621c15d03ba05743f881b71c961f943f98c43146a29cc5558ae91ea62bfc9e583bf1fb93d4e3f28f5a988705743f88e4b0fe63df46218a21152e2c3c56f8b0d2686297c5858af5097e3f3c1df86111f361b1c9964c438e9e1fc462187f31fa610847a98a6195ca298457d4f53897e1d3c49a87f30bc23ff47a98f5f18b22b727fec6811de13f4e5718edd15f13df60db815d0fca1fc47258f5b926a1fcc77dcc7b07ae14cc34086030c023bec64e4f539dde2b127a7c397045a2fca77dc6471d67086c0214cb3a0ba2b92299c3d71d520d7c65988d723321dbc9ff41b782ba24d40ae81b70bea1b4433987410c4e22bc08941b782ba1f943f8853316b62d9459b8b27036e2da2299c15d0fca14cc3f987f11c963acc5a58b77165a2d84277937319253ace7598b2f1df62c2a759ceb31e6b4cec5b14eb39e6a12fc0db8b71147a29ec5598aed168e38747e78eb31f3623c441e8f4f18f61a049ca4f4f9d0e0efc9964f35961a2cfc4318b7e9df73a045bf41dd8bea1b44619867322d607743154e4b8cce17ec63a865300da392a76dcb4d10d62d1a759cdf10c6d3a1e8f48b089d032ca44358b2e9c9f4c4c5b14863967221ac59f453382ba24a448d888d10d24ecc299891f0fca1fc4239935125b236b494e8015140e35544fc46df90c61b7c47d4e4b8d5e489435c46ab81e61aaa723c2570f4138fe12a93909c730f3c5624bf7836601fa18bcfcb1a12486a0e3c48109060c5c0e38bf69c63160c7a74dff95fe1d3c5804d5f87aa04ca5cbc2010e851c6e38d891e971f1084589491797560c0c228479383c207ac0b6471f967a2d2c6828b0682bb00840ae87930e3e1c8464c8021122e4f623c9cb8f02bb0084385802102ba46820eec1dd26d10576010815d172e1e4c29987e71abe364623984711b21368e2c686b89b234ecc48d929d002a36b400b801910d2282c6cf8a069acb3f2c213921a9abf21fc4238d3899cf339c89581e726d134e63b19359105228fc3d04cfb911a247264cc367193133c65578789153532662359271245d1e2e00b801913f11a8692b8bb110c21e2a0aec0210e160084558815c8a7b20dc52a44938d42124a0aec021172e057438586d50a79318e76e8ae298872c7c5908af714271784777481f962a2c3c585934319f914f648d889f174905765cb881f00421c2c0ae853d0d764f1c9d98c628a7b1774385853d262219fc9d990cb00f606bc6f9415d80422e5c299870b02ba2da45b08b2d1696357c6aa415d993200845cb85330ff21c2c40f8df1278e1aec5098c430d661ad446a860112364ecc2b788a726364c443a3868502ba4daa621c021103e2e5c64c8533278e1aec38593b312364684453888d03ce4c443a380151aca0652509d3c70d76284c35985df0c02180c46793b3234247949a88030942705c49d9891b2342223422a81e71f9632c490d45338e1617ec7388a130a663a1c9d9888d0cca310a64cc0210e162e5c2fa86d118664cf435790230c5e4da40f381dd282e2482631c91b23421c6e446847320c114ce38d81eb03ce14cc35c4c53898e01241a345338a6644d2519c015003228ca5eac6d51de52ece43f891a973f20a44698416972f24b40104b8f80422ac623591a094674c2c5234a138e36246a220c601088124f662a8b0e9047048c020481f80421e56496887f0e16246a355c0eb145518ee9da912a8b771d3c5f88a2b0efd145e084905888030f0c580417d88b6106c1a98794821f17ec1af8f2719e63c6438c871d190103a603589df0d9901de16e822a80e71dc41154021804201dc3fa8b2f00e605f437980e916ea2dac20085f50db638e420c8517115a22dc08985bb1612504497888cd06a633f458e8b4d103618ec08745bb9e8a01ca28bc6db0a2d100601080770fea2cbc5cf817c80ef0084074807315e601dc5b1423d9bd623ea03bcf45161224cc76e893d163901ce039802102fa1c2438692b706961fd45978b6b0e0e2d342778b7516ee1bcc0748b630e9e16ec81a8c6319fa21a42ef88cd1d9201dc584941108624bc203bd4290c4e01546eb883107a61002039c02100e62c745bb80e90ff205f45b18b6b0e9e108447988f1107e318c3838d91169a2c745b58a8714922afc3438b3f1d9208f2039c0e90ff200840be8b6316d61d3c6318b771b221c2438692b70e0e2d3457986f316c61d3c59f8ec91ae618f42798077039e01cc8b886aa80e72d8c7588af316ea0f345438a49157e2c249928cf90c1e) (ReplayFast.packedGroup 6 0x29cc55587b0a6570114020865a9c9319ac724532988ea509215dc34b04ea0aea992cb6916c24c663a78bf2a5ef1fcc5604d418ece3502480c90108294bbe46388bd06620d3a976c83316054b960989096a5bf0d2c15d4ff186da3fc2960c41b20bd4ae66018c8118ad390e1ed8e42a1a71ae486986b2a5634e9c32d52a5a6522d6a8f2c7190e3a005c8f2509386ce119c849527b8bf6194c03686aea4e30c442294cb7825232da936c59909c549860208043076d3dfe33785fb1efe04a405387191a86195a7a7c74f1e9d38f642d8e3ca4bb01e412b8be6a4a30d848b8917d0732095c083807e9bc735dc84b83671bc5493e85782e0978313cc5e0524b895e148a917c7e5147d484e3a68da4a0f311bc48f4d5d86ce3572800c8fb275223f269fc56b1e41330627984c28c1b183427c4c2986ce0ed483c83ba97872434484845510d23a2a5ddc76f17751a0e1ee868318612ec62b582dd013129d653a8bb1126a257a5d8ca7502c61c2c37989351bd237bc3f88efb1a7d29d60b1870b16121bcc45446ef924a30a45d886ef174928fe3b190008ab7233c6bc8bc28a6f0f6496a417d82fa1bcc38687090e16330429b8b1524361d3c3ab8b13162e0dc4917855a8a6f28fc36a89310a6e3bcc6f84a3f8e161bcc90986f30e160dc43a7875714ea156e925855b0fca28fc9ee890ca4972d8c5b887e5147d29d638587090e1a19f43ab874f0e9a0dc449a87f111d2492c53a924f1062211c3028b6ea49f19f449a87f111d2177465c88c70f3a005c18382a704b129d63a78b61155629cc51a8ce514e9492e95b8b6316e248be4238cb8998305f438586f31982484e58a8ebb16d533060be870b0e121c343799213161e486c58e8b0d06e248bc36a893111f623fc188844b03723304585853710922c4c97c8d54998324c4660522fa45e35fc585522f9636450c65c522788b62442660c67d1981484e0be870b0de6484c5098ebb1699489682f8ada997324d43f885dd1971488e19888c6a43b417c56852139d762cfa906c01500324832908c47119f724a467d4a07802a006400b8a06a41b005c527520b925e37ba530c41b14c147ee20d835320be3b7456151f5925237ba759c309118514de49787e50a6e238269ccf9d0b7506de2108eb282fb058c5b391f50eae2db43a78b5f0e9a2c640db88471a7205f45ba4e898cfe177474451f99a0e25545ce898b01d60e041c283bf047d34e6423892d10fe248445e88271a7217749cc51f788b23f628fac16316322cec5098b48a3e303cc30946478bf6191a512c01b1449479638e936c9f7711c47dd515f8ede457a8e3c5e324d946fe1b5920c9d8f4bbc7635193926630a47128f0c98d316c46344f0790e23c1a86dc0ad21b538de8688e36940701e45014a2586d628924c3c029130d05461b08150a30717cc9bf51778be64e127ddc89b1f751ee684b87b89e571c8c79550ad86c242b22dcc07d0b7145ae3129426a04307bc810515f91a24ae28aec6012719451600f92e4a26f1d5c97b5135a58205a288fc46b2445145e33a8516821f0f5408743ff80f20ffa0edc8d103b53ade1a98eb69aa31db46a851118be647c2884c76123f1438638892dea1971d9c9054639878e18e276ac2811da93afe3b88ebea17b1c2c88444098db6102224bc577092d41761b1927aa067028c909501f8aee447a7fdc6252325395e3b08e569b3719346cd402f862200ba7c1c0ab015a12227bec84f1f053c4e42c88fa97ab02f4190438d8f360e343ce46df9be2233a0b1c163125e2f540b185b59efa24bc36a8d4d11f6388c2da8b908a6f24bc78988590dbe23ec3b28bb1061a0c247018537118d1b7e36f885918f1058e0db8c2b02c5380612a8b989a4f17b46934de1849e457a5ecc5970f35058e0db8a2702c62c6c583841b06a62cf40db89351bde286c578901115b128fe51f8f5e955f1a046f0416382c606dc513c9351bd1286e3408a26942b1d1c9e286b482c7058c0db893517b2286c7758def11c60ef47af8e01142a2c5451c8a77155e2c045b58ce515a538065878a2d154629ac57d8b4d19ca2b3250aca15163a2c2c99c8b16942b28547004f5f8ec6211c3cd879d27323fea50ac421142a3acc57b8b031d0e367a759c35320bd285656d845b142938065148a9f14ce2cfc7598af89bc30f944744d6590ba1e6a672c45b19c928565628adb142a294c5458fdc943724d450d4c39860e231a5ecc935036e056c5ec8de127662234340847326a2479496c8d6514020054527803120bd28fe3b188470f361e749cc82530492487238dc24f17c90e369cc93fb147e20b20b1c1630cce06dc5fe416398722cf40db871b16962d845b4893502c6407c5964163926a19f4474816307191c6e61c892b12364ecc38d4de987ae238a6c8d053161533d65808aeb15a6414c5934c39926a06dc700903320ba24d40db83d707b60f7461c8b1315ea2b7c563905314362c2a61cd03324c20f741ed83d720ba30e45ad8b4516022bac569905318b22c9c257867d1bd130e681983d708420f6c82e8c3914ea2bfc5748cc586a6404261cc935036e238481983d708420f6c530903307b619f41eb83dd20ba0ef461c8cf5158a2bdc7af8adc987324d40ad8c391b21058e49a85dd198a1d040b190c30a8e126c9e7438d926a17743a4874103764cc410180a1013e)) (q (ReplayFast.packedGroup 6 0xaf61a682510579444e4768480a1ff3dfc58350ef8ece09343ce50c7869a0af418788c0a0f72d845838e0915e1405e76f8380867f0a0419f4f7f9fb22c6a77dcb6d16be20cc5b94ea389fe14fa749c2770f993a061b09219087a0c0420a4e7386d24c7272fc471124527fe3a687571ff227fa6d8c3bf1585368e83d8d9d8d7637723c7c78f0225224e44991129b032f9478f825900fa136a6bac27907b6413471a4d5d926223824a8c15b0946058a220d28b14d9073e449882e8087033402189510ed61db43b481cf032207bc6a641cf819a1f644a887610ed6010c3838709126a286c2208de9039e037c287888907c70a043e641cf819a010c4a88541039e1c243b087690eda1dac469867d11c2239c4988d5d0f82011492281931aea240479f856f0a920f8c53a4d5d8a8e14fc01f844f1ae9353604f809906de280a5e8ccdd002d254602180cd0fb22e7c5e88cdd12a2005a67ac8311e912e7e2e185c70f8d280e92784168e5f0cc419687c88a831cbc39a88e0839f1ca439688e0808703340e789350fb2238433e866711c635343b487610eda1dac4688b9f1406143c6d88043148e27e43e688690a812e7e49a87d90146027444385d5266e4aac1d283a71ab9073e0668b9f0fb224d444385d502b6231445e830b26621d1c3a081cf0d6930a62869126973f03343ec8935173e2f4400f8cdd002e064486985fb11c219f42878d4e97a303343ec89391b492ec639b88e0973f24d43ec887d1bb22eb49328e5f0bf62e7a5d6c2d5109a20a25cfc8e10cfa143a352cfd70d49280e0c98a031a292abe3e288c094eb01ec7494a158b8216f46a842d185a21052501cda3175924e63008603102d22ee0b18c8117b61f2240bc043008a1f2a3b9c019002e4caa352cf651651145659f8b2f16122bcc56d905316c5058e3e590450f8d056e2e085bd0f8d0336066870b02c611ac0ad444188821452323ce81164d145684b936c894324d43f98aae88830f6c84940cd819a1c1c0b187070bf6449c916806d0d7224d433380a71efe350c9e483eb8baa1d22112cd691055033606682218cfa24d4639417d8eae203a066c8d9019a05f453a414d829a2d7206fc7090e1a4e2a066c93501be400411080cc839f1a049e440cd844a24d40668337067a0cec25040cd844a119c1f582250146145406f893508821cbc47081cf01be37c4112809f0146400449a83671ffa23949c283bd019a3a8c1dd826312724a940a6838919ea2cda220c3eb044a028c28a912301be24d43b981cf013e028c891893506ce3ff49c280cd1d460eec199832d081e105c32388c2839f0b6c0e786a5264e2e7c0c984408ee7231445e832b06921a94863886724e2163c2cc840f102e234c46a836d276d1a964258d6909c6062c97f844089430d9c7fe83bb1b2a105a1f5c22508ce1a9411280a30a2a037c99b84a126be110489180df266e089404f80a3200224d41b38ffd271a04cc8ae83bb1b4a0ccc13d87730956103c1f586ae8943027c49a84a126620b341a488c3005e3672352c6a504491106745844101351a9604f9123126a0d9c7fe8467266e04cc1dd8333065a103c20b88bf0c8f062c9384225a002037c49a822504430d847fe8efb07ae191c64e8da504423602112d12301be40049ac8c290d4a229c434822508aa24d47fe8bb12716170450a86bb12162cfc80b8b628d4b037c80093591852448c49a83671ffa2ec49c585d51176230c1a7830900f20bfc35248bb8baa448c5d889351ffa0d9c50190c717a249c4352c203082a43bc35286a326fa36942538512844b40049ac8c29126a4cdc11288a721fe128499888bb06ce3ff46d281330776089c141422581be40049ac822489431284340874097a339cc5e8801f002e144c9be4a03940635a2112d123266e24d41b38ffd176249a49c581330baa0eec25088c3050600bc11253598de61c24386937e985324d46f4912301be40049ac8935176230a422a938b0baa4aac434890b27054e3659e8b61165a2c1c578905315b14e2e5008fb90f16281c90690531f9530a65d88367126a4cdc09983bb18520a0c6bb818b044a175493884530612231a9acc9351ff949a61a782ff0612103a87fc0a126b22272800c9351bdd3d7e187825e9cbf4cc49344d93803e3c7a250c7472792080c35981b91cbd037e3f29123126a3ff47218de911c2238c7af84a10de61c24386872926fe119c9c290ff2002037c6c953859b364572800c3671b4a43fc3b28193200235d29bfd37f2419128649a8e431ffa1f948918bb1270a028c2ea92ab0b82285436986d72662327c46383071c062f9c25084daa70b448c5d887e5126a390c6f48f5f1ffa4e1422a84672312006400a8a0b256e43ac6d65385a66e43fc099915ca6ff4a745038d7f1b59214e3b182d510a620b29baccf516b54db61b383db1aba32041da50018ade42bc80052cf9aca1e6c2c7807ea4cb4cc493250ff9a820d9c6d2876521fe4b3a9b5d1a309054d6669f8191266e1eec04c4d3f813e028469f534d84ae0e725d8c191013e0d9c2348c29082e42bc99b8411024a4cc4934943501322ec411191210162400603d84529a9b24c436a8d4d2002111440d8595179a1d1c3a0943f0d02080a6c0ca6d11ae3604945534590c62cda6c9c36f032600540708901037a364a99eca3d14f62acc3d8532f946a) (q (ReplayFast.packedGroup 6 0x47ae2ee91ea975f1d3400b8019002a01146bb888f0f96282c3eb875113f1215e5d788569c0b233c0188fca9933425c6bb8c031f96005c00c8015139626dc01a944314020f0470289350ce637bc4708fb90fca27e464c92b724c20d9c89183bb20c211547ee52618032005c00a92609933006400b80151932498676e89e69c0b24d400b8019002a293ca22926107b6425c6bb8c031f96510c50080f107824db494e8e05002e006400a8a4f1f72425c6bb8c031f96281c8de878b26ff1f94615536d802e006400a8a4f288a49841ed9443212e35dc6018045007e4dfc9b6944127154dfe31992b7019a2aa437b801700320054022803f26fe510633e9440a88b425c6bb8c031f96510c5008019002e00544948c9900624b044f3544387ba2fbc93053298dca3bca930c019002e00549308367265151063f88cbca87b04241008166a8771b9431554398786157aa1bc6710dca3e9266dccdb104d50d689189e6a85b17ac3ae88cea84f199428286589f3f19d47cf53cd86be42aa9e2c12702462f4402051bf8ca207b40b150cb80a615221d2c8cd07920e021d0c3a507421154684841b06a608b41f98381057e038c9ab876d0455205e5bc850b04f21f5c3b090ed273a46fc40b83691c66432c9725321a362028476b916b8e821d240dd82029f5b17142a3449d806618aa204cb591f5a45ac204402f805e07043b7849ca38f00bc0e0876f0f4212762cb849d264201fa691c5f709a218bc01787a090072a9c16f8abe86f3178c8bd88ef0c220bec0d385851a0e251c035896f137e27cc4018d2301ea0de49e293cd119d348e00480bf1a45200e2f186110b0a12fc2588841278a03d405f80bd119e200c8e353c58c2216147ce93c51739509600480bd238e41bca11c5a90aad506e3399058a6fb107c9be5419a42a209aa0bd249212d505610d940e92732344300893904fe0a2aa07ca6d019e110298ec36326393b2676482df1c8339049c88b30a81b2c4c58d8d3b162d3ae675c8b76a8172d3c5ab883316a54ff68bc861527ef2cb425f8b60a7eb181458e4e41a7223902513c7d9144d4fc63978ccea6db3c24443936ca7db1c4c333865483f704940fd810702c94dee3888740a12342bc848841085a30db4168507f8cc217cc83f8beaa5af17cc31692d7019e00745f5937b0cad215e47f88571c494fa68528bf2a69704a49a553e78ce62ff29f1c21b05154f7e13c8c0ca7b321646a553d789d213b45c253d3891a13da93bc70f24ed110e47e88fb088638929e7cb9d085e341a9e6ce1b0eba21029e2d09d06aa36fc42053c38fc2238a9e0c769276b1f846ba41dd83ba1852311c52b09b6143c3119042a767056c2b74ecd8902120c1a18ecca72f13fc26585429b4302cc5f888691b414e462f185e116814d7e123827105714d561e4835701ca0e0a953cfd704662e4c3a88ddd1a7638c41bb8439119e25547978fbea41b02fc0d38b94a2430d3c195832f081d42f6374800e945728ac30a4e718d7e3412725cb1921fa2c1266ac933223527fe16388128f2b2cfc7258b628e434e4459d42df8f2a0b7a385c84d19aa22fa350c2570f39157e84b8d7726bd11b63638ba085bf24b49d9892d254e1c2c16f85fb1ce24ed43b942df925a4a9c16f872114150b7e16f90bd125a11b4953870b0d421c8448d891f2436483400c8d77212e005400b929d1b5a21a422a8421139626dc01a855f13fe23541db83bd249a23c4546835b06b230bc5e0893e8d4324b435050bd925a1c2c5504c2f907220ec4aa4aa188d6247a505c019002a005c50546ef83f2121a16fc92d276624b416f92a70e424182350c70b185d0b7e953870b217a1b5448f912117b61a8455082df0b82425a350d121254e11b43508c5d211e1bbc9cb920ca2431c2c48f86d503ce4d545e69120a77b106c7ab91f8a54f1c2c4968471123d434e738833d123537d644d891a8e431c846fa50bf8946143a2afc01521a642fc00a855f0add477695391dca773064486953b790ba2302784c7611e1132461398c90a76b17ec0f581e7249e2a823b9c0150ee54ec60bd83f8a753177c46752d988e64b6400a9260a73f1db4536430186020b82283c35f0a0d4e7613c92c48a0f0494283539b807a00e48d48a6aa72f4a7400a8019002e486c3c58fcb0bc24c9c50553958eda09cc8765391965612fc5af4abd8ec22af29c7c8470ec6306a9c1cbe704a601fa6afc35f0766357c1dd537d883a2e829b6c7d30ec2058a9afcfcb185a3ee26dec0391b794b561de92d51dbd4d663028b0ca66f1f443b09116a6572ce459a8d3b167929865308afa9ab72c2c8608d5aa64f1d447774e938fc63a4a34fd2410d3e0ffa459c8b3065620a2988c14715154bfe13883baa48f09e492352b183ce493e92786b8a54b0f6402882baa5172a4c8258a8ea4e301448d8453b98462d820cac07f0a760652919c02f246549965b08c9316d144be3f7912e9acb1f543b08d64a49f16f425190d28abf01ec2af80990329454e1279152a48b1db43e4515d96de1d445b0512780a6150a729c7e3056911b63ca846c99cf095c7a6453b8db6215c729450787aa0ed2236c5f50e161b44357846d125a449c2ea8ded19ce247a236c70b186606442fa86d10d5e24b489385db0baa15bc283846d0a75449e4968c330da24c443a3867527911476272851d2561) (ReplayFast.packedGroup 6 0x4adc3d28045007e24344858c6d023a11b494e91b913b200840ca87a709de4934503878b149d06563d283171932005400b8019256e24344858c6d023a11b494e91b913b2008443b89cb006a1c045c18045007e26dc0ca8a070bba1e2c8d88a4f0cfe49348d48a010eb61d6408c8990832b0c5c95b8c9913da157c7dc83cd121621dc6368019002e005401a89cb121a0474236929d0e02255c4c190eb141646e44ec895d0de600fc4db9097126e28043b98a4f18661b442fa8d2d0cea1abc7e5943d0ac63f740ca8a468ee70f34882904703f2341c1a2848688db0c5c95b88770de6006400a80170abe3ee402289cb006a425c32c87730cca19a42ef85fb140e28044678aa900921e9c37e8406823b0c5c95b8019002a005c2af8fb9121621dc48686f318da01144e58035212e11b43d5811d253a19643b986650cd217ec5038a0115521bf449b411d802e006400a8a33149e32642af8fb9062e4adc485846d0f562334465887710d231b448690eb0f4a01144e5803f136e00d48dc8701235227645c18957018a00844d489751d9e047449b8a070bba150c95584af1266359c24c90610d8e1562519cc990abe3ee418b92b7121611b43d588cd0032005400b8877121a1bcc63687a5008a272c01f803522ee4a748dc87010c8227644ab80c5004225d408e878b140e24de024840688db232c64c8317256e006400a8017121a1bcc3d28045007e1ecc2368a4f22ee4a748dc84ef13b2281c010878a88db32644f688cb0abe3ee41e68317256e1ecc00c8015002e242c43b8c6d121a1e9402289cb007e26dc01a8937253a44148dc84ef09e61c044ec8a070f5e2e0c01085dd1f96150c8c984af20c2359c152846c926f32644f688cb0abe3ee41e68317256e1ecc46683510032005400b890d0de601144e589b7006a425c6bb86590ee60eec33286690bf611d45038a0122462aa42748049250e41848bc917b2566082c037920c909f328c43a85ad0f691ebe465835506ae24fc767896110ee1eba3c5c67119790c5e84b82df1552006400b8015062e17a494e85e31876293a211c55f1f7232641e689ec862f006400b801505be2aa418b90611bc624dc52786bf14650c5e00c8017002a0c5c4fc874f1c0a006400b8015062e27e4211883110922fc4505822d18160d444928f0d27422e42211c927174a42f447e4317862e005c00c8015146e448c5234317802e006400a8a37148e32644f6855f1f721e2c52782df1552178c3ba89cb136e00d44f383cd23263f2c18b884f0062108c11784af119e18443ac86bd2779213e00b8019002a1e2c5278c9913da28dc52382df1552178c7e58317006208b4467874d0eae1e844278a0a946f005c00c80150f16293c16f944915511e2e3c59061126f378c64c89ed05be2aa42af8fb90032005c00a89cb136e00d484b8d7713ce30ec94e85e9181224dc36186c5079a108451b8d5f06be115496c848109060a941ea83431a0e28040fa895c946f006400a801713ce108464c89ed0abe3ee41e682df1552272c4db80351f960c5c0189441084608bc60588cf132a1d6477e8320926f006400a801726151e2e2af8019002e005451b82df15521e9484b8de313ce4664493855f19323b1c505875724b23f2c1f38c3f1ddd157e00b8019002a01146bb855f0f1650e46d6938b2612495c66d92b70032005c00a8031193227b48ba837105be2aa41428035175e17a46f189e7062e106c7ec88cf070202f449b4baf802e006400a8baf149e336ca2392b6a8731f5c3b087caa4af0a1464c943913d9157e9848cdb256e0b7c5548285193227b400c8017002a495c830855f139626dc01a83c3006245d467c843117122a34361837f210625541198f2f119d495e00b8019002a2ebc52786e519b64adc00c8017002a2ebc527892524b23f2c66c92571de62e944f38e23141637ac3a88775003248842ef8eee975f336c95b82df1552178c64c89ed26120a1400c8017002a00d484b8d771bc6279c2af8c2d078600c420d88cf062e0e048ba8baf01d65112984ccdb256e0b7c5548019002e005498490612886293ca24c6bf1bc64c2aa21ccdb256e510ca23d29d212e30ea984ccdb256e378c64c845519b64adc14289ed212e006400b8d77002a279c1dc855f07760f64018841b2611510e142855f19b64adc00b8019002a510c6f189e690af215c221544399b64adc00c8017002a00c464c89ed2886291c22a90971aee106c1dc83bb07b24c2651b9308a887336c95b82df155217a422a8285193227b400c8017002a00d484b8d772886279c2108605077230b42af83bd07b20c5c0188a0105f2233c8458baf288b24dc6d6544399b6378c95b5441939626dc67c803108622e2436286c306fe0be46834cdb8032005c00a90971aee498466d49d793ae161c68386cb05f234aaa1ac5e90dee3b8c31e84950aad336e00c8017002a00d44db89cb193227b466d906126da4e2e142855ea6db0f0c7ee526188aa376e22d8ddb13cd336e00c8017002a498466d886926d9498622d943499b724cc00c8c9913da24149308dad21d6282c42491931f960f0c9c58aa92372243494e86f30ee6234466d538b92661b540108903117e106487d536d8032005c00a8b7f2869498600b8019002a01146bb87dd1b961f3261fc0170032005402290970bd2178c94e8c3f149d))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x190476485e916b2102492787310d4d0ade13c87dd0fda3de415c83bb148e44bc09083d91ca64a3409592ad0f9a13940978b4d01ae033c3b688d1022e280c857834b2412097c15b85350a5e18b476486409ca73de41dd81170f961f2427289f9026207940f68b4d0c82177c2f48e5285731fb47bc912f02420f6c5ba8b631612291c5b8875104f21f7415c87cb0f9243b445d8e2907422c72729d24f16b10e861a983bd27520e8215cc7ed1ef244bc09083bd161209e43ee88d10eda0ae49248e5313f200541a58467163a177466788c1126620c487e8b769ca74d5c23480e3163a0d4c20d8380857323443f68f79225e04841ed8b75077a2c2415c846907422c7215ccb63225e2c243f68f7902420f645238b711a162ddc02a876d04f21f744fc82b9056e0d2c891847485731f747af82a7126622fa090c2790fba38d493781eb209a4ab4946876d0f9a04bc0908e5325020154863825f0571394e13c87dd0f9a492400a834b0576394c2988f5f118144be3f68f7904f2291c3ee83d325364a8c826928d019e0e6420c919321a72ddc75c88f08fdb09e43ee876b0fda0f4c1af904d25451fb65b18b090fba09e43b587cb0a161f244fc849b094a377c00f8a4720021fb45ba50bd87b24b323f6cb4d16e21d441e18d0b16ee42f458e83531dde106c76485e907022d6407187eca17b0d9c71483bb03ca280a85ac01f0eda0a2a855c95d01f3267c52640bb828e052405d80f89b2743b43e5828b26ee364a453c8a7114a1d2c0f18740a12f22044418014a10b34d41c1802d070e0d5c21790d4a0c33c8c6bd500f83c2077c1dd44b7932212dc5d04fcb86c210527dcc8d11f6b20a42e0882c9d1f22447474f4591a217f42fd858f905220bc2c7856c9e4717fc2fe80989a5710c46954ec791a245c41c8862b0b2e18b2757c46722dd1bb640d892f0dda44725c5cb8b24dd3816392801499a738646694d158dba0332081c1030131035606a8d15013137de1af83d72332027c0f582830161378e3b08ccb0f3a16648ac4ddb8bc645e4308806f01de039c8c54a9d85ba2a726e1c87708c2242a6e0d215105536b63ac8f229aef24b48f14d5f8bf217dc04c88d109ae44ba6aec4ff099214fa692d36716e5336e3b5850b197b194c3878657237e194a64cd21f251d313e0ef8742987f1e743cd825709b201fa60cc10d0dce18aa5f6cb9f02c5026e3eb809a97b723548074603a1a228d2300c6030c02026204ec1ef1bed026e3b090aa8133026404e809b00292ec643e8769109623042c48826975f061435b4ba58d7e2cfa554cb3f15031afc67c4a4f9096176c45e4a4784f21f744ec4a378d022ffa519cb3b0d7e2d524fcc88913f1282e3a387450bba1a12503cf750cb5280637b8b5693f3221c00a49ed8cba194a4f3cb8312922e844fe913b10f127663b4908493972b345728b211662414c5a149b792122dd24bac3d51e3124c69bd8c3b0e221b9c0988d24923319c47d248df910a3e3a447c92d0e22248242bc67f00a247aa42ac67528751ee60ff87428ee708cc003802d06fe069c7da46eb88e211cc92380148c774e7440b827916f22f6c0f583b70a164a7a2afd2410c75137e4848329121912ae11c943b01c60e0a222c443189e1bac22288fe88db165c63c43178cce35720cac4730029011647f86eb10a900fe1b8841b06fe01148fd8d1a80632b9c76e8b4e804324c477988490dd21bac71286d511fa0c2418180351106220400a8317032a00fc8c98031161224c442b8af51de61b5457e86e515f2212437486eb11fa38941848303006a21f45808881110642d446f87e50fe21fcc57f8af700422984211c6f71afd008600a91c31b8607fc9e481df022a457c0108dc0862f1b5437285df1c82199c38993ed007e077c6e141959262212477986e90dd61b5447e8e2506120c0c01a8881110621f401886e510ae233c1a983dd07b62c345638adf007e42d43f287f11b222c4a022d21d166900fe49888a7176100d64158bab118612ac2ea856c806324c47798e25109223f418186d510fe31745d2882910561ba43b7856c804317f432a4019851612943e540178e22434a00ac03f256e0b7c55480170032005402280211b5a35dc44784230abe3ee460c8885140e3c2448c89f9006a291c49280311f963c3492c86bb1c0e293a018c92500622fb411c837f149e106466c4035993227b42af8fb91aee00fc95b80170032005402280211b5a306450388851e1227e454088d311a2223c48c87cd05be2aa450589cb136e00d40ca8ddd1fae20cc69e8d3b1f961aec0d586bf045a08dc1188eaf0832341c4aa8a4f09660e745ce8f2f2852038c4678a0100e30314944403f804236b400b8019002a011484b8d77007e21a40388a2f141501c664c89ed00e2418400a8d77002e006484b80211b5a498448686f3007e21a43dc929d0e0201143e6855f1f720f3454682a5139626dc01a91071a0e1f443ed89f9140e1d4469e41958fa205644fc411d8d8e20e4477407180e200846d6887d00e200846d680151aee005c00c8045145d01c600a8d77002e006484b80211b5a49842af8045007e21a43e687d10fb627e4503890d0de61ee494e91b913b224cc7a286a709be12fc527403f96fe242c03889e68043006400a80171aee008422a9097062e376c95b40218032005400b8c99062e) (ReplayFast.packedGroup 6 0x1f3212fc7e107b6097a4e5c5d30a8d1bb6a0d8f5b0da23f8c9794535819a272c1f28a6513960f9406687e105be010c51285350dda322c23a88d31c6914d63f080a304ee483c3e6876b0a6a143a512c9cb019a010c44489f90ddb0f943f082df04f21bb409290bd1716388495849cb819a1c944e585fb0fc20f6c7248e7300aa097e846825f19c1272e39280cd0fc2272c02a83db04f2423467090b504bf0c1c12f49cb819a24be33e8bfe8e4b289c066466f8a163a7a2ffc1bd061a0e4c22545b588de0052011c02325ee008c02b866f0be617fc1ee934a87d72c345638b0b15be414c589402398561fcc1f5870f0e26366c2da85f30bf617fc2fe8f230b6e00843f294092312008a16cc5fb0bfe3c8c16c92b50f7648f441243eb98020faa376c8d511a24ed21f5c93507d516de2db8db1158916de1e083cb15b90fae01085b50be6199c47283db11c217f42db865902620fac3f283bd0bf63c8c468892f00f209849a9802393962ef43768023144a1c9462a4a25960e2bc48298b608ddb1bb4563492f840608a43a485db0de10fae33383eb21011c9635f8a3114de2a9c57e8b5919ca2c421f5c6670e4a080c1f5472583760faa2dbc5110b6e02848b545b59e4616d449493510d4f1c8c5e245b58b6a1c8c8c045b5a3021c9467d801485b33c8c16c8f448883060c20b42eda6a214346a842a781c638fa0e7c2731819037e2a882ec807f1da419a8fe9217e073a010c92f007e31f4891892f007e3cc401080df0fe21f643f982a7139619842f988e5197e4b5a01fd12308821a9c06f87d90fe60a9c497803f0b6a2c4458a8b0f144a2f5c0a68c5c944b24bc0109259161916d601080df0fe60a9c2da9193139516d635380df0fe60a9c2da8a25169e2b9c76e8afc944b16d406f87d90fe60a9c9f7892f029a0a9c06f87f3088200fc2da8a6117ae3172376cad115863b7456245b5925e496228dd0571585008601080df125e383c28d91a1178e065228dc021125e12ae7078408807f037c3f887f3054e00fa010c0df0fe200843f982a7224600fe8c98bbc8043464c30380df0fe21fcc153892f09563cc40108aff15d22b441df9123007e008a010c92f09563cc406f87d90fe600845808aeb20a62b4a010c0df08821fcc49784ab1e6212fc0108add216e2b0a010c92f09563cc42da8ac5125e110498c8a5b15261d3c33388e500422c0c69983cb009212fc30a8f950a364aba2dac4bf1b1112ae30386a701be1fc43ec87f3054e24bc2da84ab16122d8c5798b6b0f2a36222dacb4f15ce2bf48298ffd159d12ae89180df0fb211043f887f3054e24bc53086f71ffa33f49ba403f86a60f0401f444181be1f6435384ab054e1fcc72085df125e3cc437685b507ae0d7c64e8a2526821102376c6a70956037c3f88db5054e36343f98cd9119208e45f980df0fe61a9c2558cd9125e390479886ed078a0a9c4669123007e2c326dacb230bc62c7a6c6cb4f0bc62cd266ccae70bc62b8a376cacb0bc62b3a255c4ab0cc2177c49782a701be1f643f88f0118f64b5c37688e5197f41fc1d18cd911ae388c63844ab925e4964339892f119a177c35380df0fe60a9c47283bd197e17a45a78ae709562bf265fc8cd0bbe2d0c57284ab15f531765848b63163a3b745794a61968629845874bbd964a2bdc5858edd15c1272e59a8fd316191a9e06f87d9125e1a9c066423d99b21b9411e943a8ddb24bc3768cd88b6b2bf42f18af88b27272c57d402395ea2c345898adf00462c2a06fc92f21ce037a2a0c0a1013e22720a6cc5d177a383c0ca40df925e2384333892f11c60f7449788e3077a32fc47f84191e1a482c2c98849054e36d488e8831029a037c2a08aff16260d4c01f4541877a150457b8b1f23f62c2a2a0d0731b1a43ca06fcdb5125e482c65f8f0d0b26447442482a70b6a033492b80df0a820cbc6674d8d9b1a2bf474c8af8a0e71d44930907319de2be2930cadf06a62b72879cac315c62b948798adca4af24bc7758db52416164c5c88cbf11fe06cc786911d10be212415385b50e1a033406f85410e124e149f886b70ed615ba4a8c76b12a136d64978db4a48f116c588520995da2b8499c8ae481c3038404c4cbb93f232ec00a4bbd977a10245e54f979f2e2bfa65fc59310920a9c4308cbea0e70d4c5869053158d04ae58e83531611010609580409c0741cc5a74593925e23ec47e81c111c21ba403f83090e6e231a153c92f0fca216490488e311f623f40e0830900fe165c2c98e03054e4bba236c46d11f5482642c87e5125e231c470873711f526be2d482c7133a26bc04886fd092d38f63f38e3ca38723cc34b841902e2104a8c5caed10662ba28b7c4d10f41457e3ad88cf04221eca897c02d1a6a4f3c1c347bd8dca1ef2869ce8b1e451c6e00f87670e353de6267807e9ebf0c1c1a740cfa52a0074067941d1c750fbe3b083ee9e1f0d3c460436586c60d9404c4c87820e321a729c9331c4a4bbc48185db001d321e1ea8398958327cc422486591fa23fc4328e248203040404c47158a524c3a204c71508111fb64e48d408e63045c8e747178ec6211c78745358fc22b02204c71700290dbe1b780988573143c9408c86856f170c0f6801481af1f7452382790fda3de48978b0905720eec08b8e5311a24a34097812b01ae2d3495687cd09ca0adc58e841b21a6)) (q (ReplayFast.packedGroup 6 0x38d613c92490fb600544fc834b1f1537ce13c924906d61f6c71a926f03d600544fc832f05763a4c29888c09867146446c890b121211543798e03279616261b38191215e280c61993311c6650fc6f9812503be162434287429f7b4b4c4198a7b15662d947de8b16a5a729cc5558b5b16263ef66e18966996b2d6c4198b6497df1a041ee8fbd019a32d41ee8bee996b23ac75c8e4f1212242c3798e0308aa32d21bcc6bf06f13ef649a8fbc998b462c2138cc497db27e4337812e9273142c286893897170f645c5412396fa195c329812702462fb25bec8d116fa3c8a966c50b0a1a4f125c5c129171649bc2858104a56f4adc5ae883f26794ade41d8833265d4ad6419883f156646045b2419f8e02067a959cb4710662d0a958cb3910662cd2957cb2910662c9294ed29d255e2bc41e683bf1df64ab458352afa3164a741e683bf1df64ab494f4f01926a3c02956c935062d4a7694e918b07964a3a94fd2ed15fd4a7657883cb15b14a3e56a883315a14a362048920a3cb1f6c2e988bca2db45b40f2801aa2db4c540f2801ca29f2af49e3514b8cba1434329511f869a476a87cc59709b9435e651887522d929c64088a709f3b24cc9944e51a09a0eca703c4bf11921e0c6778239047608cc799894b1a0e161c2c086190a4e03c40254df98fae05726cdc66916f535d643a8c2497fb1bf422f890c8ef71dec87c47e19aae18447ce90d687ff115440b425f8fc235d45fe8a1b06d20d7c02a825e859f0b3c5ff83fe859f1a046cd8b0d059e0ffc5638a270cce2bd46828b0e8b37357c2cd4d9b98ea0ffa68ac1f5090d326e0f5813298ef3aa404c42cf87fe0b3c5868c758ce62ffa614c21b04b12ff61b593c0859f0ffc51382ce925f039c30a43178d0231da167c3ff0fb20ffc49782cf161e199c18b85fd00462c6c35f8b110e0e31d461483ff127304bc0988bd0859f2ff4340892f251a2b1c57a83c10bc20ffc5108a9714be1afc3638b1105be2c7449c8fdd059e319498f42cf971220c417387df205a2c4c58b8761059e366a497c92f07ff326c0668b11161a0ffc01087e516361afc49a8c2b143637a45878ac71a0a2bd2322c1170c89326e1ff8beb8ce62f263f28bfc972b4f3471f8de114d31d9404c43ff87fe24ac9088409123e447c48d469f8e9e34f46b78fcf23ae422c5ca43ff9c0e19cc1ff8b0f163a2c54703893500422c6c5898a21152e297c63d8f011bde238457a85b715be1fc45c48fcf107a20cc58b8fdd19f23e6c716845d17062e843628a6916210ffe0108b1b162a2c747038b1314422a5c52f866107fe2c4449a8c7b1e0237bc57a85b715be2e247e78fdd107a33e4843845f08ba39421ffce070cc2326c7038b1300422c6c58a874f07fe2c5c4198d9d229e12bc3bf45338d7623ba1ffce070cc214cc3b7856b286634549208e7907fe425c8f2813117d514ce70385f30a662bd47f9866100422c6c7a9812f17d61c6438e91e50a22425c5c48bc910621a7c3f8914f1bf214a408188c1069201fa703c0cd1c0e2c7458a8b11161a4a3c5858423161e199c8a5528f8cfa452e0108935163631ec9474ef1926a3bc2703ce07253a24a48a5529d80420f5c58d80cd16224a56586928f8d7e43d2703cb13019a2c44586802116361afc7038b0aa51b008458d528184660ab484e52598fea384292bce311dcd415e5859057158d48f613c836b0775486e2d8831d12b9483e7918cf320e609d47ba520d8bc61a5c34a942502f202342ab520b8e26049ca1351fb8d9203bc309435d8d8e0d746b351a188160474683931f220e242a538ca71230103e60d280f8a30344ec40887b09c5b117c716511f88e6222c90d4a858de61944542890886f30de48bc511d86ae03ac1c142ad9192233415650f38812247a25bcf870f021dfc11984b6a1df1dac3b693fea16b326487780fea11b01040c080e0a10319d431591c501fd41ce3348f269d9b0f2c7664c699eae31a2067cf23019d14b6082852ca073009c906501786e2405a7a9c10527e5281e7918a069c770d947a94d2b878234aa49cc5fb127122ce19888b2996f0da465b4d4d831a35326fdcf231c75336e1b18dfa990f0d7c64345fd8bfa336a66ac6e519a93abe16f911e92eb0d9c75745f986be25d21b5d2d30209065e2fb836a820b0da40cb4099820a02620c3c187013106060c08098831b063404c412f825e026207dc0fb013103fe07f809881fb03f404c419383260262069c0d30131036606c809886d717e404c40d181a202620cbc36b0131036e06d8098817302e404c401d803a065a00dc01b032d04ce00d81329ff32bc49438b2c9fa72b2c567917b15b13d160f987429e1b178c81c4ea382121b9c26b86309d370dbc61a4e99837206bc54e4e4983061eea6fdc24f0455225e495891f123a225c2044db59d363a9404c48dd8e8623743a34db1a6022cda6cdcff91fe6026209ccdfb027202620c4c1890131363682788f09b1309249f5455f8bea15ac268855e99f717846324ce18d8e10c4996895d027625fc4eb81f886df0db41b74cd989963a8a65fc0151122330a62ec66524ed30c646488ef0c121dfa5dec8d3076e089c8cc4a6582164dba530c08b011a21e2091c123251922ee45d90ed173e0ebc94b46ed83de22ea1f2c67718610f863f985350ce624d4474853507ca0f843764a2593f2) (ReplayFast.packedGroup 6 0xb8e1f1809d25660b8c09b851910621f74746858911a61dac715850f0742289c1ed812087c7027495982e311d60b7ca0583e308aa11cc238846b002a167c1f585890b86458a1f5c5e911d6462c94e83eb0df218fc9e381c911da120a1f1c92d1899027617188eb013a142c08283e30f7e3ae44918fbb1e551efe04e850b020a0f8c49c8131077609e48c587bf1c661f0c27282e3026e041409883bb04c60ed41de883111d630cc94785f9253e10c422d8d4d281930ce024829721d2149249cc7c307c6027428581050a1a139409b88eb1daa00541dd83b3062a045c49c8129077a1f643ee928f1df6462c02492890a4a051c7e18581188230ca3e1c3e3013a142c082850d09ca04dc47587c31daa00541dd83b3062a045c49c8129077a1f643ee928f1df6462c02492890a4a31b448681470b02131c619c1a3256d1f0e04e850b020a0f8c09883bb04f2462c71980b91e4604dc48686f30f86063461947c3813a142c08283e302620eec13c918b076a0ef463681c507d74f1c54688ed0b0e1f0a1f1c09d0a1a0b8c475845507d6005423984691d720f8c3ee87bf23164a7466283432226453a1f1c09d11d614341f5801508e63ae40f381ef026211542858105026e0f8c13c827f23163c8c05c8c3381c2038c0988655038a18cc475907327da19749478efb25624a2408f897322f231b448689e30e050f8e04e88eb0a1a0fac00a81e703de04c428582e30f9223443b6924f0caa4d5ca0580e30cba0f8a1f5c09d08aa0b8c41888eb013e0c54140847108ce0cbc75c83eb186633163ee88eb253a0b8c546914f18da23b42c3936b256d30ce28687c9127238d445f88d10e7a19521f5c8eb08e24cd475c409d90620b8c6a88f2307d602742e9cd51025e0ebc3b587ce813b027432d86570e1e375c197801487d70b8c6a88f230ba6196c1f58ba38e1e1c4c00a45d385c616248c5813711d64a746a88f231b364a3c0248117026204bc0a3876b0f9e3fa41318f75002a0a5c8bb912908fe4ac42b2917b281516263ee82790f990fae14090051fd10b8e17183eb2566142c082858885c727e41f592b30e2623ac09882e30cb6502c2f98f23256238cc35f8469278d162647588851d7227e41f592b3026221a43e28ba287d71624513929f11d6221475c863313f221a409b893518ea0fac1ed93c287d7146402b83eb024a1a041ee81ff02d9162647588851d7218cc4fc8889110e21a409b85191df630cc419890b19c6242422a940b0de616249ee43eba562462c28c928f20a633141f580431c0624221f1d17925610e864758efb0742221c0518eb91c5a174c74690ed0f8e462c13f850919a204141f14db39cce502a2e9c8eb1df60e841a080a311a61db43b585d31b66462a2e9c76b0eda234c468888711d609e43e685c30ba6045c98a91cf249e502a2e9c27925360eec94f845522d10e8644388eb253a0f3c1e193951d1a4a3c94f876b1fee4a6a09bc831255e1f6c1d08bed256604dc051888723ca36ac28185d31aa23a7c460892d11d63ae4469929d231638b46d9ccd107c70d3c18482ff24d2105422a81932372502a09bd2af026e23ac27f87db0ed6058c5f692b307c64a3c2ee867f1b6614fc6ae84af1bda4ac46b386bb0d7e50fca0543e391d613fc3ed8e9f110a3ae45f692b3111221a43b58163074204d46718053281624243798a091bda3c846d94137a55e1f6c09b8ed913f20f8c00a4ed99b661f6c6a784691a9936ce0e28bed256623ac1d0929d2316334475c88851db133469e3858711da23aca068ebb08b61bfc54687c389020d0c95b444f93f232043e64137820a4abc22788eb07424a748c587db106204dc2ee8cd11df61f0c1ea929f1b6638cc1dd82810f8a005445e88c1125a0d3c75c82ff06123bd40c684129deb10c477a88331ef73d0c58b4ef594e628d455593cb1fb936ce33f85dd0fb620c46d98e3593f247cc00a4db3a53e10c40ff81ef05921d0a3e1c1050cfe177422787db076a0edc13f87c319021bb40ff84690e8605a435d80fd21e9334649a8ef4826f4abc08281370de61774272844f17da4acc47587db106236cc45e892d1d72243431e84550bd20eeca0582810e1a005209bc5dd0742014c94784e5020a113c5f692b311d64a743ed883119a236cc45e88c1125a0d0475c8137256219c471a84551c660ed41dd83e70502026469b834e9c6b46e4243940b03e61b443a141378bc2190480491fb02361bfc1ae92b708ba121c2408137233536ce22788eb10d222143e28ba31d7133462ee867d126a31d4668444f97da4acc22784e50a0613fc6d94cd1a18633443a04db3822e190432186f30bba1f6c47585e10bd24ac4a0586710da21d0c0ef8bd127fe4162227cbed07421f6c6a78db3024a01040298e9f110a23ac75c811725661f6c3c58a092562113c2578d67239e1aec7bd940a9b671f6c6a783a1106227e476087cd1d3e0a047fb801500a6174c2a188c1069e01f43c58db297db1f6c2828d4f1c6a04c45f64e358fb614146a78f230cca195a1d0c83104f20dac71a83a1256604c49ef85050776234404e43a1874222144758eb910d220c471a81c51be60f4c94f83d9251e33e42c3890b1212115422e86ff247a4adc08b8d0e874323ac4188e351be60f4c94f843107b63bec1b582791d1a1d343b6876b00820eec23483a12819))) (q (q (ReplayFast.packedGroup 6 0x384488f88bd0812222c5fd801525621afc2f18cf9253e0a8433292b30c264934071835111e64f1c20c846f081e3a5c1ce42a191d603e475c8017255e1fd449685dd1c22102441888bd1116005488f8a910e9207f40ff81e103be01fc6dc854905420abc1dc42e591d603e475c82df23de502a07cc8d9002e4abc4a9805f1be223ac07c815d0fea435ca05918b17fa47bc61940f9802e4abc2ee895300be37c441888eb01f2462c94e82e521ae30cc22f91a31216121c4348eaa85cb017c07c88eb253a005c95785dd12a637c44188435081623cc95886bb0d8a0694338940b0bea12241a088c110d224243d686f309ca1abc172853e81f303e41e785b3251d03e6142895311b6017c6f887bf235e435c34e845f01f24adc947806500b210d40fb90aa8d3b254c46d8c7f0f7e22545468d0d17424adc4d091a30d3903e61ec828501f24a7c00b83a3255d03e602f8df112a6435c8d788db18fe1efc2188cf91f064db422f92b712ba019407c45b3802e4abc1de83c3253e0e8e028935f0bba19fc7448549093603f47fb816a826f1c3c888410f8e26410200bc10f002e23ac75c813708be243437e940b0746467c94744e391da18421d1c01700be23ac75c80231df604dc22f890b1c9e20fc4a990eb079e2a341d1413792a623ac00b8eb911b6017c6f88d75235e043c31987bf256e016421a840b11e64ac436285f32816259c383865d1e4e138c5f7928e821f005c4758eb9021e146402f89531be231fc3df92b309de40fc4678f9b0f12457c344933b1a5e38b44048e67170603144d489910ab212cc24c4017821e017c47580231df6254c6f887bf05be502c4968017256613bc46787890c6e303c344880919fa331443480c50df2248495b8dbd08aa10d40fb83cf0905005e4969237002e1a9c0ca410f91d604dc08785b31d720b7ca0585e30cba4ac2344c7b3064e1eb22d9c05f1be2254c09b85df18fe1efc6ba88db0b6623cc17d8435256e020422f8cb5121a0e8c3799073251d16ce47580231df6254c02f8df1026e35d4629940b11da236c8d78633233e4a3c1e78bef1f06259c22bc45f26d504de02f88eb00463bec4a98df118fe4acc27785e90bd617b4a0582df0f1246bc31b87b31d720c9c7278d751c5a20fc767918112c2101c21a894f11e6012c1e78a70821f043c476863311d6008c77d81372562178ca0582df233e1c1c75c928f079e2dec6c54137821e23b435d8633119a177c47587bf09c634b409b8d8b1d720b7ca0586c50d121a3c34883f50e2224b422a845708b2194c3a0888f256e13942e588690b65362e09b805f1f0637c44a991af18fe35d4772942108b64dac7de4d2d8a32017c475810f0d76254c6f88eaf1d7235d4629940b0e0e49ea629c7bf0d8a1a2426f890d08be4ada5f7c8ed00be3e0c6f88953235e31fc6ba890910d64c4c486883f08be0e8c45c8a7096f723ac02f810f0bbe254c6f886530caa139408b87ad10d249d475c8e4f1a5e20fc1d181f70352050a087c5df00be23ac4a98df10f7e043ca0585e3256223cc20c82fb086a10842188137253e0d9c559928f16f61bcc32984e50f661eb443483270b6249d495b86fd1d712dee47589531d5e3ae472683a295670f5486444e391d6008c77d851900be0f3c1e1928f253e3c9c2718fc6821f23cc47582df1d72254c63f87bf05f610d4218929f021e4a3c1d188331a5e43ac7268aab23990e8e4a9805f11d6008c77d8df1079e35d48d78c7f0f7e2acc5ae8ba1230220444d0845f03ea2434629848680472fbc959851900be362c6238d2d00460e8c79384e3a0fa2dea1d1cd8b188e2fbc9598519004634b402f89351b7231c4271907f11ca0e8c46b4db980f6176c2cb90a29b172fbc33392b29a5b3bc4623929f11d634b4a058bef2566146402f92d715024ac2696cbef2566017c4188d2d0199198633083dd07ae4b5a696cc2b0227044c7ad4bef97de4a7c4a984ef00be37c43df88eb126a0c5c6f78c7b251e462c94e867300924ac4066940b1f2a34b437a86f9256e099c3d94d2d9afe254a5f7d00112a6017c6f888eb23164a74696803b04ca2fbc9478d8b16ba24d499c8eb905be502c2f488cf06a60b3c0a78db388122a826c5c43112a631fc419823915661a7a5f7c05f0c662fbc780805f11d64ac40668e41176e1afca054d2d80be254c2778df10f65334607f816a99931c8c7024cc58de6254c47582df0e22502c6c592b2996b20ec72690eb213234ba619c05f1be2254c8d78c7f0f7e4adc95a913716b92fee90f911a952317748ed4a898d8a39b24a9c05f196924e64968db88d3b0d1c24343eba27e3e3a1f1c69d0e050e862f184bf23a104de58b8833162502760d28cc880bf027495988eb07c63ae409b87bf05c6462c94e8e2d00be4a7c1d08083068611742438a8d12160a941938873052e28f4024895287430e8471687bf07d64adc3e1c43511e50e8647584eb074236ca3dfc83d10722d721f5ce2d11d6161c1f5940b07424adc20581a503524ac46968cc7251d0e862758cfb1882149495880491a5a4a3a02fce2d19f2412c2c383a108ba0fac02f8cfb22c22fec46690b31cc62a4202fccf90b0e412c828843112ba4adc4dc89d100be102c73b81a5235608e4244828f1cdd0fae2c385e90d8a319495b43a199f2161c4758a8d151231b44858873256d) (ReplayFast.packedGroup 6 0x6de67c86bf154e266455b81b701e22a2c340825f17922aaa12fc4a11dba2a3a0dbc607019a0214041808100ba016402d842706a60e041c283bd036e2a2c3408ab9265e08e454783e10ed2097a4ccc6bf154e109c1a98f17151626642f0919f154526664cd8a8f06a6109c35f90fd1062236455388cf133203ac1c2822d0ef22aac6fc8f390f4526661a988cf21fa020c04080591a2625ec4cc817b042e3ada689c353119e016c4c58d0914f31de4833499b8d7e200c87e8083010201642138353078e116c1c08ed3196203ac305817b119e25f44cd8216878b0f1421383530702038c808908b14f2344c7d18a6714e600f42918a6309ae19c4715ce2b19f112462488f6a9d5744e430b4e9f89963b1274bc35f19e6467478c4e8384a20d7c1cd8ea50131145680085149ce30f540884e6d8a2a2bcc1e38b749c9f0f3c56d4e3586ca235a306c2f72806341c05289c1023218343204e2b8d7618c2708c76501f9169e27b85a70b5a1a52702c7552249380e4a3895512fa24fc2479138975f18040e081bd175e15ac0704ddb82520eec71982811bb600526e6d3db1b9a0ed26edc6691e46043a6ebc0ff0c5936ce00f877118ad32d641c8cb49b17041446b4d2d8d7e3152691cb530d7e2ce2669c5d709aa1522662ce83166132e61b788d6995f17d46d24c7f912e20a2126c24d00fd1a7e08587f68a2b24d428a867318f608845978af30a2a24d4584869f1ffa2b6a34fcc7516d64f9c3f28b63047200845bb8abf14922a1c1e2843106fe0d5434f4c59a5ae12bc611451598fe316449a822117923ff428a4c7f988e316659f802116ee24d411086670d022d347648adb18b203345ac86bf18fe2c246f487e50f2a184263fc0211ce22dda62cc2210d022b6c3338b3f0fb2289c28a8761169a2c246c98c59095e3c72639c8691d3d314e6d283671d4a065c16e8c571f72314a62dc3610ee23b1c04c839c98af20a441685c10ad9314e53a8c3d881e11a4619c46700292fbe051809f0e4d2f5608d811917092f164dd84c48cef19dc88446eb8dd64a8a33bc677122a135c0cb821b19952eee04c839884fb234479187c70f92143413e4b7b8ed61db404c4ac388be07d49614a9189ca399a538c455237107760ee8782855f0f5c15740d586ce2eec06a4a69821218c2294c5290c6103562fa8da51fe603540c989750d6e40f400a9021195d27d643e882892a712e43c1494f886e40bc852492b91aa189a494c45d1e7924865fe895d220e41d248ecfe321211fde3fb825718b618b41cc84d106c91fde1cd87f7073d238e07b800717a9225e8a3915511811fde4698d2306c91fc69448c3d250d1efe3b38a688f13328432d42a188120a8234eccb7241d1a0e36289548cd72234204463f867a1fda2dac91b1c1a1022011c023125616d42388473081200547fe85d522d516d6495891f24221022011c02308e211cc00a840912562f12011c14f004511be88b928c87b71afc6ed4023859e225c33e86810ce624ac010846f00462dbc5b28b2916722b541ed87e511c60ef47658de916050f6e2da8b5c80470f6c237892b0ce61a0401182cf05be2d4431f8b01004236c45b488970842257c4a988f48c7f00845b48b371ce22b4a1edc021059e241433386731d9219f434082df0eae0f6c1eb8eef14b628745498afd160e2be45628af70d7e413c60588f506b220ec6ed43db8f4a1d5c33386730d0219f444b83db050a008416789051d9246b43f2941f0c7e02c41af8c57282a327231fd38d15f22bdc57f85b5802e38621edc021059e008c34089050cce19cc764892b05be0f6c8fa8eef15ba238c64e80b106be315c3f2941487b70f5c1ed8add15e22b9c5718e711585008e44b86670ce619f4340892b16422cc4566846f168a16d401187e511c60ef40a782cf1d9637a457d414f9256053c87945b58cce00845a5446f92563132011c02319a50b963b5812e855f0d7c04b42a18b6a247a00bc8eb002e4abc1508efb055e1a0c94742af91d60a8477d82af256224d447582a11df6005c957867718e50abe09a8017255e23ac1508efb0fe2017c41882af05ca19ac49a85dd197223a446388bd230e3eb444e42e591d60a8477d893511d60a8477d805f026a005c95788310fe2177433e88c711d2461c99042af91d60a8477d805f0c0e0334a0586bf19f223ac1508efb1252005c95787f11bd24a7a150c01712a6017c6f88c7f0f7e23ac07c8eb905be502c17282a123164a748d7846f055e4ac435f85e322f631543088613119e0bec683806b12ee27d44df9139091e40e4262820b204e20cc2bc85ab10f50abe15788eb05ca03e475c82df2816005c95789530f7e177449686710c7e1aec3a0937b08124acc18a8c090b664ada31fc017255e0abc33888eb01f23ae449685dd026a0b9416f940b12a61efc9e38931256630242d992b7062a36ca2d9c5e90df2046c31f42af85ca11bc02f8df112a623ac8d780f91d720b7ca058017255e31fc9478379256219e4157446f8f7e02040418085256d0abe47582a1253a03e475c8017255e20c42ee892d08de4a7c2188cf90d761d043a5840903e62234157848888df23ac07c8eb9125a005c95785dd106211bc35d874108122234748891c88df23cc81d93c6855f0d0446142a1802e4abc3fa88eb01f23ae416f940b00be37c441885dd125a)) (q (ReplayFast.packedGroup 6 0x23cc2c380e505f200a40db835314fe116c7698cb1041206844ac89471a0e27c44ee82eb119e3ccc33d42eb85f21de4402884083a319d43348dd482f7039401490fd084e23cc2c382f9036e341c1a987f3119e3ccc7df40cb81ca43f417c842711e6161c0db802912b226744aa898b128e25f41a9823f1a760c84065817b01160744175428b9fbe00161a981b701ca00a421388f321fa161c39f88cf0bbe0be44ac899d0702182c7df828b0d22001453383c50641085e07290fd05f2109c4798587005206dc1a993f908b60f1c65883811fbe4224177860b042d0a2e07290fd05f2109c4798587005206dc4cd868284bf007c850863082cb05940b4867f00ad085e3488fbe81cb0d4c2138385004e37940db90fd11e6161c0d480e50eea085c12f8947211225f44b7828b0792233c40283f307f2074405e846102f50a2e237803116ea29fc0db842711e643f42c38353070a009c07287750352097c8448d07106237941de845b077e3b4c65890eb15de0b1405e8b671b0a1fa45ce8df30c761d84245828a85df43f41a988cf08b62014769425f9a120d4c7ea846f0062116c5ba421781ca0d4c213838511e606a487e8de5006206dc1f485df0c16030410b82e710760bbc7ea83f903a21a440bd897b12da03dc1e48b6d16762d543b1855f1b15085e060860b0352161c013894712de097a072c353084e0e1447981a9004e3794072860b0182085c12fc3c101ed085e21388f321fa161c23781b706a625a44b78977128e427c1778fd516c60fe4231869102f503961a98427070a23cc0d490fd0b0e009c6f28031036e233c10b83c901ca29fc5af8e1b1bcd085e1a988cf21fa005c3fd8427070a23cc0d48587004e37942378031036e0dc412f8b5f14e62d8c84482ef1faa3b7c52383f916b602f43ad8759128625144be896f133a085c230d17b01ed097e21388f3035243f42c38027036e0d4c84f909d128e25644be896f133a238c19086bf035a109c47990fd06a6182c07588cf02f6074412f421788c2118c10b93b084bf3b4c658825f042d266e21388f30d8a43f42c381b706a6266c51942eb85d63b4a519c73f119d1fce0db842721fa23cc36287f3185d26668bd8a66878b43f4303883b084e34ec47986bb0b0e06dc1a98c1517ea0e047ef92f11f7e038c61784af1e4a18ac4c586750fe6001401b8a53078a08fa3f9c587036e109c1a989991336233a237c92d05be00c41a9846f10fe2db43f983c11a262b5c4428b9e8fe7109c47982df006211bc51990fd10fe005c5b686bb10620d4c5fa8381045a038c7a490430fe5344e49685b4973f43843f9487f925a21fc2da446f973e109c47990fd0b0e24b40db8353078634244678c1507023f7c4a79083041a1d344aa90890ff6302c3ae8805002e0fcc1fc8455017a24fc53b88850fa211ba4ccc75f107626625cfc42711e643f42c382df006206dc1a98b9f14660f0c6848c1507023f7c17c860b1f7e2554533899a973f109c47986bb125a181c5cf87110cba30ec3a281df2402410a5cfc2df00622e7c21388f321fa161c0db83530786342460a8fdf05f23efc4aa85e914d6266a5cfcb550bd22d225c2c7570e9e348c4238b350d7e2d3a3f9c7f316a92ae653f8a41170929e633a8ad08fe72d243f98b6693333c94402899893371a4479782091d6d266677e83f88fe717a46054031804600c239fc2f9255229e2242d17b167d00c6018851487c32e7c376425f811605ea018c3531712116c67c88311da632c415f84850eea005c39f880300622cdc066874f04be2cca018c35319f22e24418845b1da60afc2428775002e1cfc76e8cb10342161c7ea81b700621a1c1f08a191f7d0f8601883530bea33e435d84270fe619cc473862b077a3962018ccf9171220c422d8ed3057e12143ba8017100632c44cc877506a60dc41f4803107c2310a4ccc7f327cd1cfe21383530c0e417c8bd873f019a200e3b489f48e7f109c475803109423f4a242ccf908b632c40d08b890b0e20c41a98fd5036e23ac2428c1517ea256411689f110821fec00b8f490e7e181c06690eb1b611cfe5c4835308b63f5467c8587036e32c40d08485182a25644f888411da6201403589df0cf733e422d8cb103422e242c38353119e1a44365448586e20ef41df84850e7e2b8c2db8ae90cf6347239fccf917120f0422d8cb10342161c1a98fd5084e128486689f120c62102242c42706a61214250921d0a2f24d47214485877e0dc42db8ae90d022f220dbc1b7156e12140118abe890b02b4055842708b612120dbc42706a606dc07183c307010f863a7825f8d22233a0dbc3c307c22a9c02e80590106021402d808104be4cbc0db8a9f06a62fd428b88cf0bd22a8c80a90428a2f1de487e43e1836e2a7c21385f511e61aec315912b095e19c483b425f884e0f8447986bb21fa20c40db8a9f154e17d446c825f078e0f245478a8b1bf219d47cf8517216a416212fc1b7153e0f8455390371536109c40188f30d7643f441880850106020402e805900b60d4c1c0825f01c61d343b0876320863a8499e942f15450f861f085e9154606dc54f842706a60f0c67c83810d764b821f0d0fd06a6233c3a6883119f21aec1e1825f836e2a7c6a58a9b01520214041808100ba016402d842706a62fd41c0873f045a038c2578f4920863a8455184ef0a45) (ReplayFast.packedGroup 6 0xef41e783cd14a61a7452b40a7814e24b454340a7807600f449980a70f6e29ea053c03d0076323c539876308de29ac5418431000a297c0538da514de17cc4cc468389a204122a2cbab05ba245a237c46f007200f43418a630a8a46a45334683807600e401e87b3119220222a2c03b007a40dc2a2455f8786296a2a2cc8f14e5149e319939a88df29bc230c5e9207d100e3b387651bad0e6e3ed8ccf065e313201fd34f08ea0cf401f430f86be09e495183d325364134877839885430b7416a818d0306158403f429f814230f214dc02116a909765008b4a815b1e7c24d8be4815733244da404f8d8e3b9a012c059004a407402740a980b2009401b87b080b3016455b80ad20022a3a042c8d11e46086c3ce401991a20062041c92d1272384c44582a08103357c7d2405d830e01fa02dc6bf1acd016602c8a93061e3e0c20d8a970d22448c55d4059815a2a3c1e9825d06be02b454783d3010a020c040805d00b2016c1cd8a9f053e02ac99780a91536199414d813108061c3c057c5011b4e194c1238f22815302a405784bf0a4d02ae54580ad151e0c3c05480ab08c10a7e54580ad151e0c3c05480ab053e2aac230ce3f01c6052214fc54515160c3c05480ab274e0a6e54580ad151e0f4c18780a9010a020c040805d0156016402d929b1d4205240718461073e08b4616826305360a7c2ee8da088c30c3c237439b95160d7c0568a8f07a60c3c05480850106020402e80ab00b2016c23085450ce2157c997868325363a843a7814901c60e6c11682470f06065c6cb4683861e02a405593a68abf0f4c3f78b948a8b2a2c18780ad151e02a40558cf1274e4a6a230c0a9015e19742f9810f08061c3c09b84610715100e18780ad151e00549488455112902d623b80b487971fa45ca430f861e0f3c545430f877a09741e18a9284bb02b4547869d06be0f2c4688477061e097433f87f500a24d7c07e849f094a151212ec0ad151e09745558403279911de6138247032d0f2e0568a8f0d3a0d7c05a830f0796097455584030e3638449e64403815a2a3c3eb8cf0879702b454787f5015a0e8c547430f953e02b4547869d15460214041808100ba016402d8e3f265e097433f805102d6045c0568a8f235213948f5425d953e100c54d421f89ca46a205ac10b184e094493e40ad843e2adc1e680ad015202ac05a8abb052e098c12e8a8b090e1a4422a8a9306be4e9c1dd42918ace005212ec0ad0156121c05680a9052202d455d829704c6115422d8691152e2a4c1b083d5076502d612e8285015a02a41b882971ee24a2c1168933043e2adc14880810106016c042805900ba02d4750908f22462a9c54b83cb15460c3c545855f01c603c46e28a9e861f21641488905016a19a4094830f20ee4bf47b343cb8bd2399c3d48eee861f21642ee87e724ee3c6c7be902885230c3c10f8ab7079a2afc1488abb050a4a2c42c846f17510c3e148919315750a4610f8ab7079a1a0c12eca93015a02a4055829704c60d7c243845507660eec1ea81172621087e35080b50d062a4c12e83cb15163c0454f80cd154e45ec1e58a8b077a02d4142841908ee108449d8a97043e11ac55f91b915463a5c10d8cf284bb1a0c54980b5050a3e0c44a84190842115454b821f86c224ec058821b0506028c1998c3c816b1fcc54980b5156e00843418aba816b1fcc549825d016a1cfc3ae40b58fe62a4c18780b50d222aea05ac7f3050a02d410f825d0fa2234c78f8799126611b212ec7f3152602d402d808500ba020c02c808105224cf4142932f02b22aec39f821f04b91fce1af80b48b5f1324313430f816a0efc54985af078e0d7c54940b5816a2adc0108a2715762a4c187869188623e0a187ca27077e2a4a05ac3cd061e02d233bc7d51dee19dc4508fc8816b016c042805d010601640408291267a02d454986911576056455580b515261a443aecabb22863d22348c0b515261a4455b873f878e016c042805d010601640408d83265e08e47b846918d221a860108aba8d2302d4549868388620efc7c140b5816a16be5138ab68abf02a405583d1029102d61e6855f01c602a40558149151611bc05a455f879a43147c1446f88323e0a187c22d1ee10a462af8a27061e0a447a38aaa85232a4c23789d904c608e405680a9077e0a42187c769050a29642d78261061e27d233dc847100516be1428a5908de28fc3cc88028abf2adc1e6846f015a02a414b826313b111be23787d9079a2ada181c3031c4911be05680a9052e098c3b480a9015e21f43ed87cf08c33f6c54d43f9921624240ec8385078a2e0c5538ce315450f165378ce314d50e1637f86fb16810bbe5bb937324c90bae3b186a08517409c1328c8f0b5e13da0dbc76921ed06860d086c50d8625620d0c8f311de10d441e895882f701fc90f8c6e81cb268c1a340cb993e2174a094005806211bc0658b75000a109c1a98e6d07020394579822f1e6e4fe45438029036e43f447985870352251c84489dd0fe605ec365875d23f10016237803101962dd41b88285034250440024217895e18c20d0c46f019600c45ba842706e223cca088fde8197032c0d0842711e60dc476f82170515032e0d0842711e60a1406583c31fbd032e87e842711e6161c0728029036e0d4c39f88cf08b6109c47980e51da632c410486910195068601890fd084e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ae043865d021e295c0538a771b3202ac094850b1daa1d8408283bb0fa222ea01dc2a714fe022452b83cd010e00dc01c803d007602ac529903f0bbe17a40a28a6f01c61b4482c862f0ce212bc2918a628077021c01c814b14a600ec5319037239e29ba01dc0a714ee1d841538a7f007600dc01e9287045a148c25787d10f3d052e04380a714ee1d841538a7f079a00dc01c803d0cea0a5c531814b045a148c32084af0bbe1f4474e8be6852f021c33a80a714ee00e401e89150bbe19020a5c03b006e0a52055c087007600dc828829514b608b45324089811202ac31980a714ee4e744348761010e2dfc1e28caf14bd02ae1538a7f014e29dc3b082790fae43b40438a6b006618ec40b83a70dda197432a4089814e29dc043814b011229ac6cc8a53052e296c94d92a308aa372c2e940898112298c04380a714ee00dc01e85231cce12bc53786d107c6294c1ec80ab0cea24ac93743e3807a022453182a714fe399c53780870da200e432085df006e148c25783cf203205120a5c2a714fe021c0538a7702964a6c52d83c3052e294c1ec926f11aa0d441b3810514be142c24d841b000a3aec53592f115061bdc36d8a6e852f0a9c53f808914c60f0c04380a714ee00dc01c803d0a46051425780e3052e29ac7338a6f225a2a0c178cb89148e0b8a14bc0870cba371431890151505052e1538a7f0112298c0538a77006e00e401e80ab14a60f3c2918145095e038c0a5850b0a1a04c409792c90029052e043803d14d640fc73385df209229ba055c087006e00e401e812914d6148c29286431cce12bc2e586f314de19d43688743029618c2044c0a714ee09e43f1836b011202ac28184ff052e0bc452983d91b9a3fdc3b6904c85e329ac1538a7f010e00dc01c803d079e19c4733814514de038c82c4297811229ac0538a7706d6021c01b8039007a48f49378455077a0f6452991b914de19c43688643028a051c37980e303e614a43a140ab814e29dc3f182790f96353c3e6876b10d202ac6b5923c8157029c53b804113f102260538a770fc609e40438c050a0a0a5c6064087854e29fc0538a77006e00e4533808714ae02ac52983cf2736051423780e314b609e471f929b14e604c40448a6313f24a0a14bcd4f05c902ae0438a5714ce029c53b939b0cda298c0448a730fae2e2a044c037007a3e42043ca6727360a9c53f83cd14ce029c53b803b006e0a54116808714b641442378a531b062a0c540919f14dd021e0558a87010e297c01b803b052a08b40538a7714ce00f422d890b121a21a437983eb14c6148c25f8a730ec23c243e880ac810f016401b803b052a08b414b82f10c6602ac5438a670112021c01c8a0508e617e45298145028e03bc0719185150611f423f890d11e223cc8bd858707c511ce0538a7708aa119c23480150a1a27e46a885d31e461e22055c52714d602ac53180a708e629da055c0ab14ae15fc15383cd14fd15fe2ca8a5b14ce149c535857f0156295c16f8a6f0bc6029c53b803b006e0a541168611095e12fc8a08a728b2b02ac2938a6b014e29dc1b8891288e71c4489f88de8157029c53b87dd14ce029c53b852714d6165452d80ab11a2324479140ab814e29dc391850b0e221a8453180ab08e6294a055c7110cd219540558823113609dc922447385be29bc2f180a714ee03c430a84bf14e61d8440b847311751c8e0538a770e221a8453182df14de178c5be86530cd2294c0788615097e2de453946a18a0a1f8c5be8b868b2b029c53b852714d6290c2ca466d8fc6141433681228b2b299c2938a6b0afe0b7c53785e314c61a84308457f85be29bc0538a770d761afc5418711124e497c47d8df5190a15fc00a859503c21d1a350c0a714ee12bc25f8db714e50a9e15380a718ea29da153c2a714d6149e2938a6688df00dc01c9064854f029c6008a76814f11bc53580a7235e1d3c9bf8a72814f1a845298a7f08de29ac1538a87014e4382350c46f14d629fc1538a87246e29fc05382a7150e04d416f8a6f08de29ac239846b08e2297c6648015178e2a0c21085d522d619744cc455f8e1e41ca153c75d054e298c053803b006e00f429287b7191e1ed42e58a7b14e621a442387e911790a9e2378a6b054e19b42af86a10e46295c53987991e4641cc379873e8ebb1d7452b479987b232da3aec3cd0d411cfe053803b0712242453d88690bba1f9c85c455f877a11bc5358129014e31742af81ff0e2605b43a485310cb1157e2378a6b025200542af85f925a9157e6408cf30abd1c8e01e803b191d0a9e52982a714ae0f44350c0a7007600dc01e82970f6e323c3da834114f629cc4348847117e230c3f38a630b961492153ca53054e296c1e4803b006e00e401e8c8f14e61edc0a28a7b01e21fa43b1884714ce352c531924b147d0a9e1e7803b006e00e401e8c8f028a0a9c539469190b639fa053c0a712662a0a16cc7651a31029e01d803d191e029c52d893514fe11bc53586910d42299c0538a5b08de29ac01d803d0e7e0b7c53786bf11e610848d787b514be1d343ab886924ea2efc8dd8a7b0e460b6239fc059014e296c539835f08de29ac3508a67007600dc502803d150e102c8d787b70e9a232453d88471c8a14845378a570d7e45ec688829505e61064844822d073a16146c346a1926a29fc2378033014e296c6dd91ae8d23) (ReplayFast.packedGroup 6 0xf5c49a8a27185a0c5c64e401da00232445ab82af003a2bf40f28935171220c40d8846908ce425c00a85d51d66052a0d8cc9116ae007457e9001171220c449a836703ca29d41578bbd0362311403f82d5215e00d46d9916d1106465a622cc9116ae0abc8008ae7070a2d3c00e8afd126a2e2441881e5177a06c45a8883d107e088459182391462066c67c93190c852ef61b3830924d2114c0d9897483cb24d48008ae7003a2bf41578c9116ae0efc2188b891062079422a846908ce425c00a85d521f6230a0f2c367126a2094207841105aa0b6c89081b105060eec0f2909718be00520d8c7d910fa22fa00ec3d723660e1480082af06c200745368ea9188a272200ec38520020abc00d843f07264ab48c78bdb19721da464e401b86c20e641cb8ab51f960a7c08881b10036007407e42af977a2bf45a98c91055e2d5a5decc91070a2d4c5ab900115ce05645a742af870a0abc5a7493b8ece1d845de47ed973e362a1c2c93511b20e14642471781b63a6a1c2c0230a2a390c51887e51dd637a45678afd17d630ac5a08e2d12760b3c011851516662bf45188b8919f2102c2c3871712522a0c64d83850a4d1c5e3ba8a3116a6183438b82e70fda096264dca8311422422648c8d90535321614d8b5698df039c0524c69999a14a261dc76127c61e72617ca0105c918867c78621180a1f6c44391be8583217c48140df85860b0406f4c2d8ce6311a058c3690161309e082812f233130562338fe4981b08241204ba19742155a600c1970c5d2ef63b28ff717792f7e12a913097ab0d7c5594bbf87be4b1a5d7c0990c552eae3b48ba88d3f042c34f905d032d2ea6448882e88ef235423b4ba1935215fa5cfc1970be62e7613f8018953f136454f40e5812203921d4c105075203823fbc079276e0c1c5f346638be6042c1ea86630fed2e562728f08832b11c40ca49318cba24c21e5c3d307952e2e2ed859c970704343df8e4700fd2df665489f9157f445c00a4abb8fce3ea255cc105076d22a64548b08956f19e43184aab8ee220b2553c65d16952a8e3b2876701f9280e1b38a0300291a4612a83d30d2245f254fc85b0f452a6e8b88900952f160c2024a9385ee10160d5864282c32a4c0b085f51a7e15ac3b78feb24820b5420283111f4d2a4e0b0801f03222a3e04f8367140711a45014a8b802e23ba0b0c19102c24efc1b78a8788d242ba249cb6301662daa0b0c16106de17d40f781ed09262a1c7f541618bea0dbc05093b903de124c7f5856f00f6064420b8d4d044639f42fa819125e618bc0f681ef02c20e441dc41618bea064497986270c5e07b40f78ca702c20ee2543c191082242bc2b187bb175e01fa039c2dd00e52a0e41d883905c929fe411865494f71f7c20582e494ef16542944a7396a233f45914a6f95f617a457e4a6b9cba2cda533c58f05c9298e29382e483432bec57e8c2115ed016602c81a094bf016455c460d80b2422201bc03700b2183252dc03700b2380a52bc03700b2381a529c05926190de601b805906f1290e01b805917a928ce02c8cb4945700dc02c9150924300dc02c89208fc3016401b87e0940b016401b8ce081bf016401b80de896f016401b84b69403016401b921a93eb016401b918093e300dc02c91a0935f00dc02c89ae93cf01649be49d7806e016469c477380b21dca4dac059006e44ba4d8c059006e3e824cdc03700b24f5a4ccc059006e42124c8c03700b2279a1edc03700b20f6a4c5c03700b240e23d7c059006e1eba4c3c059006e4db24b3c059006e50d24b0c03700b243524aec059006e28aa4acc05913ad255e01b80591d99255602c8037254d24de01b8059126d252602c940287e300dc02c83f0928f0164617494580b236f24a1c0371a4d003601b800c927f0164796493b806e0164672418f806e063a355c059006e1aaa074c05901d116ee02c80370b7524e601b8059265924ae01b8986924f016401b8966922b00dc02c931e880f016401b84068d5b016401b86ac9227016401b8cec91c700dc02c8efc91bf016401b8fdc917700dc70d48a1806e0164883489b806e016486f489580b226c2447c059006e48c2446c03700b23b8a402c0371e5d200e02c803721b91fce01b90da814b00dc02c80a48f6301646e947a980b23ba23c4c05921311d7601b8f848e7f00dc799472380b200dc78346ed806e3e1a36dc059006e31a2336c059006e3c12321c0591f7d18ee01b89908b9700dc02c8f148b2b00dc49f458f806e2e722bfc03700b22e0a294c03700b22582293c059006e2572291c03700b22522239c03700b2255a048c03700b20242237c059128d118602c895880d7016403543e380b225521e2c05917410b9602c8d06854f01647674297806e2f7a02fc05f11dd0606446888e8297230c748834e828b19fc89340b1876e326c1d940a7814e189a055d21f2085029e6dc84dc8113300c0588ffd1935021e41785bf0b1d00f686991ba80772d2c6ab8b3c8073040c0c081c2806f00dc1538a7f0bbe021c81f8032806f00dc54382df14de00e42308a6a807300dc54380a714ee021c3888c3b229649e40988e5f002900de04382a714fe00dc01c803d0112295c1e6803b14d600cc32e80ab14a60514531928901c6365c2914145810e197408780a714ee14143108c05026e1bcc00a8281121221a43e78dd105c9)) (q (ReplayFast.packedGroup 6 0x2e9c5ad8371188623948918b6891cb161c1df8239147210c441f837f214a0e1c1aa83570f0606a44b083e3166e25b42ca80f7096623945934ba78d762d6c5d38239077e42947044ba796b610642188b691c122e9c6f84ba1802214d2472c67111ca2d6c11c83c9059523965d088e5202a2da2472c8e5123223446a54ba191ca1f9c64b88d1286d286e3f384d70ce21774040854904a6014a472c4d7193e239446886711d39239641884d7193e21749ec8b690102042433c85330c6102063f384d70ce2177490f80812195237610c92a5002922be1e78e2d19f6359c293891511da137c4858a010901227e2a686bd0d2903563cc8f22814f23249a386110c26124425d87fd0ebe1d6c5b240879a1a45cc5f8406980d20d1a01ad09f05c900465d08a1b002219cc1b888eb126a088447088e501aa00c416783671d4a00d4468819718a60b746b4889f115e021c3738e9911b900d61b38ea501aa24d47fe86731b4a029c37186e7243e31c46b482d50c5a3f8c20b841508d20c2484b803481ab1b447ad941b0bea0354a184ba194362e1600b8b8894372fac00849e9886233e447888e90fcb1b1454140118112033459b80110fca022459980230a2a30ac110867d9662308458f401181122cdc06689e9126a008c28a80110cfa199c58f8b311c82331467e49e98112008c59a80cd166633e436186c50a2a2cdc5148ae3260a3f3c4afc2e511d32ff484385268a2f2c0c0788ad4862f1bdc3a78803260a499c68f869509e62e820adc15b217d06c63b6876b01fa4e7a044c517126a257c044413391a24bea044c1330a2e24d418b8d59144e181c474866703620d7c1eb836318060224a0748e9988e145a099c517126a31f404f80a30a2e24d418b8d590c0e0d7c1eb92b90266503a3e9c82922aa230a2dbc1ff024a05b228bc5170b6e1f4a28bc5b701261afc2f1851704422bfc5db8af68b6f24d428b82210c0e03340218bff0fb20b3c33385b70e17005c3024617897e3ab22dbc76910fa27646ec870b182643645f045178fca30ac50d85170c2e024c35f85e30442008c28a85b70fa62bdc56e8afb158a01247168f9518aa355c07386f718ca097434b8c6702f11f4e54080928c2f088430380230a2a033402187d30ec20b3c80086171b2609fc78e8d8109360aac78546178c0e03343e98c2a8ba700ac01386168a1b3eec66442ed85da143479185d30cb51c960ca891e871b1d8c423838c8d0302f40ce81788a6b008400e451b8a362b8200ec221003912860c6841084bb2ff426f857e803b1c9425089e916c24f44596825d167a00741ee89e90d0224d447487d926491286250801d84ba2cf40118535003a178c4f493f715b21c9485b8b0680e709c40394725970a1c945a54b8584ba2cf40118535003a178c5968b7717ae289c5b447258cce311a29ac9e916c2097429a8af10e4a010c1678edd160d14d60668a470a691c9612e87249307260c0fc425d93d22d8463a8b6900463c0456c8b77148a24d461690e71bde4f445788b8516964ebc61184af1eb609744014b85926a37bc4f48b6118ea439c61693d10ce63c0462c8b68940b22ec3c1498388e6260a4f4cbeb140a28dc513893513d24dfc3b087d31c86364c78e84af27a928160118b7716d24dfc5a589e9165a2fac9d680cd04ba33f24f4c67d1791278e71f919886c7086c141417f86c605fa4e5c85b17b123664cb857e910706cc8b647fd81d603cc53342eb909a0baa305c9750029100e26b8d4b11a2100a2ffc8d10c5517663fa85d90a91173e1ec8ff7076d15d623089a287d725cc29443a38a06272a165c431070e42940718783095e38aa10cc05107b2086403f8daf099247b41388ff719a1086626985cf0a9102361d1801b81262d541e68b5908be0a94518840b1c5a023410c86c708de25bc1e289c32346120c2108b1108c210642438341121621a448681d70de6237c57e88ed1682181c14282cb00362b3c263814300920a3c30785ff16461e1c46785dd07d62d3c5a887e7170a230200dc3610cd204a42fc83d519e6196495f8397233a093c00d42cb8bbe182c8398143159d08660498b55079a117c1528a3108162d0446f890d2346120c2108b110aea0b944ca86f3090e242c04588ef0ffa177c46488cd0e7e41cc56784c7051e0a3410c880105951ff6518846f12de01ac4f983c51386118443486130bfe1ddc3fe88ce8bff1bcc5a0809316aa232c05f895b01ea002c108820b250e2c8c27b87b307d62d422bac11d0d8e2d4c477883d0b0a2d3c2a2c6110ec6177c6d243a381262d541e6840b16b22d04518803d0de61c0c49389e913c60d0c46d845d130a27145a882a51216121c035886903f21b1c1f588ef16461604803403d81262d541e6840b16b228c475d890d1212137c588845510d2149c1cd8afd007a01a42ba811d22e22d4c4c88825169e3c8c6e4403d88aa2d64518891514f610cc5a788f110762d4c3b1803c8737102c67c8a0517110e16716840b0bc2319467c89871712117450242af8fea0e8a14dc7db110a0e6c95541e58ee21512049c023003b007428a900115ce2364518829b16ae491c0498afd077e237a049c093185a2cca049ca2716a208845918093070a2d3c1af83d71e9d024e648801d20020e14226835f07ae07942ff830d14da024c49a8c7b0cce02220f2d0010363) (ReplayFast.packedGroup 6 0x19ac34e803d168228c404b8afd070a2ccc5c48ebb16220d9c48484df1c5a23ac5f7847107562b3c33a87e50b3e00540f181e903da424489a47e58f4a14a4291897313fa3ecc43c84e50ff63c2407c40978e6a2d64379866b007a2d045918ebb16220d9c48484df1c5a11c41d587e50f4a4a8c5738883159e0f546e6859f0b86148c78489fd169e025c43c48838e6a2d64379866b0d3a00f45a087a51212137c716890d075601247e884070a52148c2728c1f13fa3c241368879169e11e469d47e59646406c5188b5114e638bc2778ca3119217b408b87b304c60a9c1dc83d315cd19ae5ab873516b21bcc75d866a8e6b24b420483ab1c19195e16d87631c3d193646e8afc8c9722fc39a88c0807b285c5ab871116b21c3c5d184710de62424486845f248e00f457e8cf917121aec326864b0ca20b6c16b8b53002e04bc45091c50fc919461b38c3d1106105a326c71116b2285c0498b5715fa2e24418847117461bcc486924706ce1c3c1d592db07760ed41f3826305020ccc13d866916a230f47918657071229d46e08b52807b11c45d1871116b2285c5ab86f312122434923836708be1c3c9488ae70c9a0eec1da828106662d4461e8875087a0e44055803d166519365d1871116b2285c5ab86f31212243492383ab0ca2192c3268ba723761dbc7a94ba796a621ac5a88fe917da35f43a6875f1645285e8c98afd048219ae8918b1088e319ac2388a16918b17743f388c4942f1bcc5ac8a171d762c4250bc4670cd711542048ca116b10eae1d5866a93cb17b446749b1a46a315a335c66b16b1263619e81ef0b8e00523c6c90b03b21d3c6aa881121ae249a2aec1d9064a249a150c5dd0fce22f202ec2db05aa0a8400a855d206601723bcd12316ad1d7e5a78d3d14622d4c00b8a8b1a761de47eb44e3809213bc49b88770f1a242a01bca310ebe08c427180370ea62ee24a6c83d07891de66778a928d3b1de434e88dd166524960cb8c51175d23760498b55079a0f3c5738acf06be02d234ec779077a024c5aa89250d3a2d3c12a83cf159e2e9c3f493cc8d3b024c5aa88dd026a1de449282850c0e0ef4518869d168239041578b23097e359ca0086c70fbe0f144a6492581262d541e68ae691bb0f3c56748af8e9e435c4fa477981262d541e18afc8e0719e43fa88dc8c134974977459b96b224b435345599c621012121c7ef0ec6166a120c41b07d2024c5aa83c304822d649238b7f1d7631b4241848123460c7423989e50ab21c0a120c3e904821bcc1214241800a09045ab4559962200145ab82430de609040498b5507862c441a9841b07022d6492387010902120c7ec81a30fe602f47e04243962200145ab8ebb16b20536492814c84832f2c5e38194841b024c5aa8acf0c0e08b410689b108622e245918cab10621f9c6b6420d8eea15143198acf0816181c1168a3115fa156420c82f708420b942308b11131a0d841218241181a0e74102820d02223c8c6448c3516b2023400d8b53114224242d488148ab31dd41168a3111e623c441882f91e920b941e284610c1a2d444e089d3131a1d5c12182410016082c10390270f66233c43686091f3213da270ca3105f211bc4b783c513a60b94674877d0eea23aca0587791066181c4a4873f050a18442718615119e1aec05f875f1922163c5a081351f32122c0298b230cca17740db8b510ab2139427891d509c201ec851892d0119156624c8c930b5615623afc09316aa23c417c8a3108de25bc1e289d305ca33a441888eb0bc21d7c657877510661de430a940b119e082c05f89490b1e324450b8b5110fa3e6459187db0bba22f449688af16b11d7e17c8461131a1834120820b0ebe4932657ca3111e20be43be84610c1a2634120820b1b7d329e3ad85948a8b1b1c62a8b1122ae23bc08e8b4f0b0a15145a948f78d8e359c2c288f689c71df42714c97969e0b7c5b14c918c2a500407a4a6398ca0d74531407786da01da30eccf916790da63b083690c3a0dac46b43698faa1d8426b8c9106be0da478f4c918ec2187446b467793f22af230ec61d1abe135c6b287d5192223546538677192e487c3184c978cf20f9a30ecd5f09ae35943ea8ccb192230a48848761192e187426b8c9f114604248654ca78faa1d8472884d71aca1f54665827904fe30a464ec1971af90ebe1d7904c9923135c0cb824f1995321643e88c0989f07b46274baf832e2eba232c09108c931f63a8900a98bf1d3c647868918d13166131928698a70d7c5da4c478ed246ea201c67908051a9e3538e13002a332483c4c4590b2360c3e882571ca5310e2c2860c9807300c36186bf14520f12601ca3116661b1c1e241cb8902072c24449b1966603c40498b551362184c30a84b11806232c7614c0396661b240498b55079228c4467820b06ee0d5c2c7895911e126c65188b3301262d540788c03169e0f2446488cd0bca179c1d28e6b070610dc62184bb188a26c43f48ae6988b08b451884af09761e8c1f1806b1062211c2ca89cf16a6082440788130b56407a621c09316aa2ccc0788615119a3b0a601c4bf0c2a3d843648a568fcb1f9435f86c914622a0a3f2ca290fca2cca5f0c7610cf621f444b4bd9854a0d14219845d13061222377c91505ca0f144858a0113021bba5ebc435280d2ef61e88f50974f2a8c97348e591ca2e845b348e5850a))) (q (q (ReplayFast.packedGroup 6 0x120c478848111e6343460187f281f317745ac892d0cca166c9bd8821162101a601e8b3301f201a45ac824315fa0904588892d1541090e59980f900d22d64496803d04862a845884243966603e40348b5923262d5c496803d1462108462a91c1053507368b884d90f42093c1c98c0081f3024c5aa83c30c9901a65998069169e03e457383cb15fa0904588912316ae090c591803d146207345678f2907b22d0471688df08aa117474a8b5106373e6c185c4ef050f149c8e48406839b2ccc0348b4f01f22b9c1e58afd04822c448918b570862090c5918a3119f223c414d858708ba117c0e689590c861b2c293813b05f2276c6208387137a08fe0a08e6e839b10c403281f723ae39ac52683551342262411f40f980d22d3c1218b2316660a1407c8afd03c62b3c1438b57039a10d445c88f2850f448c6228f9d248e2d448758b5283c719d41ea869e839b090c59180f915fa0d7c0348b331462073447988ef083210cc5598acf0092078c1f1806b137a27548d58e6e83c716042c28f4a839b024c5aa824316460d7c5998a31039a23c420c8433080a2acc52985831e962b3a0e6c8ed0b0e0a6c32186cb08be04ec1a282f9039903e60498b5504862c8c0348b4f14620904588912316ae33e45c488df1062161c22e845f01f2190c365823502760d140e6c9df1da226140fc40f98862024c5aa8a3117ae06a485983870c72232c1ab822d050e3d245a8899b0f6501a618581cd0d3a090c59187df0eea03e40348b1114622d443a7913b1aea204418d841911e60a6c321845f035215fc29389ab133e078c6b88afd087a0ea45e189070f190ea65998197039a2d4434e8243164620443a78d7514620c6c20c88f30536117c293899f0afe26ac0f187df2276190c0cd86bb11d601fc22989252852197456784e316810c6e0e68b5101261a741218b2310221d3c6ba913b0fbe01a4588877501f20d9c5998a31063623cc47886bb0536190c418845508be066c5eb88250822103c2bf852706820b5402e89ab133e01fc0f185db050a16743fc84cd1182063484b431b8d3a20443a78d7522761f7c5998a31086a10c44fa83e308c22bf422f91a312da268c5598487159e0d1c02480ba861701a458881cd0eea03e41b38b330ed22ed40cb82dd04fe0c2c20c8c3d142a2ea2185c069162207343ba80f91666065c16e869d06ce28c447988f1053620c422a8fb90ca20eea0e6c0690ef22c42034c24316462ccc518824115fa23741af8ebb061601a420c8421083a2acc5ab906b159e0c6c0e682e5097a1ef47ce88311d5a2d4a18dce2d2346075c5a092e1028507365bf88a11f3a2d4a034c45b18da3aec5bf8483090207343f9831d0a4e28ac4bf899f03f20c6c03482e522e634341748e270f0101a618e8068863731b4271834512260f143a88d448617090457e835f1666237422d8243083e120c0f981f7159e19d41ea80b500ae36a215bca1716ad0a6e9918a8d1a8e190a121c24316a22ccc14d8b4f0fce135c51f8b530eae1774338853f09ca00f43d68d2f10d22d6449688c505420c2c5fd429b807a2ccc66a8b570d3a090c5a886710a3228c43a7829b056e23c4479883f107a1aec321911b151a06945eb892d06362d6486b845f248e116c2948091137a268c52683a904720a1c57e80b305c6241c5e143a985961e0c26180090016256c24842b7807a2ccc66a8b5704862d443a7829b0a3228c420c8421086a10cc2188b1115fa15644778831107a0b9403589bf056e1e0c26180090016259424842b786ce2acc56787fb007a33545ab869d0e9e17743388a31045a0e5c5cc839d15ce014c08682b70a92475455884e516b2324c3d9868921ae0a1c4c8845f1a290ade26484d318b626c214dc77514622d4c5458fd71a7638c45494243966600f41b48b4f19aa1f6c5ab8243148e2d4ca058d3b171210641878afc81f32d3c3ef80f8848700f45998cd516ae1f6c33885dd1aba0da45a7809716b21f7c07c887d0ed2276413f8197048620c463f42438c0a32e458840f981262d545a78a3116a603e45458d3b152e3ab204bc5dd125a0a6a01ec6f3075600f439a8b590cd6025c1218b510fca2d3c3ed85dd01262fbc5a084710fbe3aec71684df16220d9c43c8b330ce2357444185c3056e005471983bb076a48f40f489fd032e0ea24fec0ff01320f9a441cb4f0fb6024c5aa8dd91d822d4c07c8da290f32d0451893910816298a3f2cb4106d22ccc5ca90088487025c39a8b59007a2fbc5a0847107561bcc75d8e2d1c9a328c58884df16a60d9c121828524d21f945a787e7108e192a3f2c6f30cd61cd45ac803d19462d0471684df04863aec58883ab08e239345a98e8b0a4e242404b869d146244ec3ef8a7b13222ccc21a867111e61aec1718afd0b5f08e416542e3832e16bc5d742438a46277c04889a304862bf404b8ae70fea19ac34e873516b21bcc51883d3055e2b3c75d8b110d222d3c3ef8347215227d2121cae7012e19ac34e809316aa1cd45ac803d16821bcc5188431070a2ccc33881e3169e090c7268b5283c723cc89d87df0d960d1c5eb40978cd61a7439a8b59007a2d043798a31164638b426f901b012e2bf421881e316a229cc2778ca3119217b43d982a7232a31a20f1c66b1646025c57e8b890756078c4418ae7148e4e7417141e38e6a2d64379809316aa) (ReplayFast.packedGroup 6 0x2db40bb81730a89058613c836b0ec23942089c3c31c71037e57a8cf9163503362f98da506ce0334070818d002a119c1da83bb25b60ccc61e80110cba3b1c1f340cd86ce089c8c483ba81132c0c76e8aec80630b7c00d4023901e037c406401d91a606c2008c5350112004400e82cf004600c457c4023802214d434e8a27002214d40448b3100460074167851508b603348dc801a802330b429a801d059e181400e82cf0046145429a8c750022116c49a867311c220c40898161003646e457d4161803a0b3c01185150cce31d4615922d17d624d462486611e6236e482d8a950715031e10e83008087031c3db4021904e2e042b08e9d00fd0076021802106ce00740e083dd07ae058448e941a82c307041eb804307ba00740b08467002a0f947f1941a87cb1b4481e41c1803a0f9400e804306ce17d446b86731eb61e3c473414f8382114a021c14f008614d203bc77100ed096e3b8826100ed08862f983671d4a3fc409741a186ce2ed2021c01d18ea00743398bc9003a00440218c2d15fd010e00e8c75008614545d0825b160208840d0425b985a0072021c775003a17cc6d28673185a31d449a82211ffa4b5c6dc8c70803b008400e80890d3e010c3768af880871a7c12d804308d619ac328900106ce0f5c6fb8491240a1c5ca0746ed8022007234fc021003a010c235808920021da4513887d175a1f6457c91170f8e0d3c5d892152286209a12dca3707ba008400e804308d619ac328808920020d9c8cc81251fee1dbc46b84a9093e425c5d6922f104e096c418884b1712456457c466b80421a7400e446b8cd6053e235814e8cd7008400e866b0d3b199c044893517fe31ec0088af88cd7008400e808916621a743358af88d3b010c010801d0a2a0224662869d16622ce4021801b0042007404489351ffa2b2c8e780430036007436280891452046c64d8b888d3b022459892cb0cd724d48738b1f1672289c59b93451b3d08be117863a8ca327247f9464d9cea01fa31cd08704b9166e0138029070d15661678b188a9b14545ba45458aa6153453344e3905a20a42e08c3c89c30f0c7c4449186be0edc507919888e33a2c1b08e1f108e0734413805d18d510a63b88aa4883b1ea41ab89e487f3161449f43f184d6083c0058d1687570a141f38fb70711047e2178d0f2472047a1d4c3671b4a2ed43b6876b1a9a04bc94b83ba85d3116c3f9847f18ce0f141748fcc873709fc5368f23189603f21c2c7bf0f2230da17ec7670ec22a8c7fb83d513c50ade5e2857e85230f8c4b0896d19210a0e3b2916e84830d5c2ca420d907610a207ccf2305ba3ee2046c35f0ed2311c791827f05ba3a3c61e40698a520d6c2ca403d83ae0fc2012c1d503b235ca00dc2b700362d640418b11084224b434e803d18aa1aec0128455032a120c2ea82fc804b006c5ac892d007a247a00dc02516a603e4319801b16462fb45a8875711b643ac72690d7006f117c493401b80362b9c15b803706ce03e4319802516a62414034808d0b3e31b4620887108aa24242d68d2f0a4a2d440248ddb159d006e15b869d006e0d9c034840b01f2006c5a78607007a1fa40498acf041a34ac57e83d304aa2e649e68da708323c0c22a824081f300945a982b700d228c45a08cfb1c5a03569d289f081270354839402580362d3c0128b51108e1d8c3fd82b70d3a01a4518840b0126148457e8cf917121b1c3068b8905ea10c44a788db0396435c1cd4093856e1a7400d8b4f004a2d44573803706ce236c034840b146203e422a845f012621a484b8909204e0a0c31985e106ba33ec5e0887907f22f644dd863b09c6131449742839682249c0989133109d024e1b3801b169e009442387631052209c745865700ba0a0c20883bb022e024c5a0812f02620a42049c09316aa0adc34e801b169e00945a8876300d228c41c291a91ae62bf49298e3d22e103e60498b55056e1a7400d8b4f004a2d4401b88db108e1d8c0348a31130e242c1528afd10d2346441482dd1e462d047168878806f0adc034840b0d3a181c588924708420902012c8470ec621f43e88a471e122f842ed941880370adc34e809316aa01a4518840b004a18cc2f0804f01f22d643ef8a7b19f638b448a803710f227c4486890b16a20c9c5a98a010dde291c5738bbd003503e615b8775007a24b40418bb30e162c4201bce2d13e9006e5738b23056e1a7403480250bc2013c319840b075228c43d2809716b2006c3ef8cfb10f2137c8da80370ddd009615b806914622d042a283ab159e00945a88bed164612fc07c88c90ea218545a980e7148e1bb48068ae681f32d040128b5117da2c8c15b80690a8a102c1d4877517e633bc3af84e1148e08c4573402596820eac15b80690a8a102c1d48afd06be181c01e874f083a13940128b2317e633bc11684e1040a08c47918ae70cb60f4c6d340258e9e2d041d58acf056e01a42a2869d081628c428c80f9120a1f7c53d90d711b6009220ec74f16820eac56782b700d2151434e840b075228c46478689083a2c8c07c89050fbe29ec86b8025922a149c046890d004a131a20ecbf319de081c27043ab87522bf401e8cf320e604a433482631e46196413f917f16a10ea615b84310d3a01a45188cf911e21b24363883f05ca420c94083938e7e233c1ab8961053718541bd878284871774332916a8483)) (q (ReplayFast.packedGroup 6 0x3692539c91521d50e1612a8521070a1e8a537c19301c1299e0c9801a94bf064c20b4a5b81061562529c06b15810b666be82d9184d290e2a586ae8d47064c351876511ad29067e58901018d28de04f80c7053d28c62bf89a90ea22f4c68b84951a5d289e1b38ddf08ce0a041f383b294372284485463fa5464a6c3ee8279269e04c431f8bd1131a04ba38cc71d0e3200521cdc35f07aa17e419c8cf3025238841cd419983d206624edc76d2775239e33383bd077e048438148999132154c34a4899919e41bc1ac88e290db039c4b042ed832a226428682ec803b1db43b5835f07aa3fdc937801c90cf143484a89232406477400a463d93b62b62201cb4b20122cf2054c0a9036324b40d840a990fe02a457f8083029a2c0c583904f1a7502a65808667143a00c43ba887f1606020c57a892d029a2c1c0ae904f10ce2be40408af711e61b0c36286051076251c1e289bd1342274c2018ac510ba17347378319009218f405443198eae0c6497a485d8eae21b461244039342260409a8403149a07e4045863d868e072a201c757006244dc8708afb0bd213bc31b886d0c7a1be42bf40818102239c64f84028103286c040885d1575219e5838af51a5a00c242fc433078919de6408676803b1d8400e41618fb60d7c22483b7076649241d381eb0ec21dac87780151c760e642338df302c2217c98d44498eda09fc728416187a6291c0b08df3245201fc4338449061d02be3328ba3015e005219cccf3067217e250bc2010dae1d0a507c6750bea08f2505c7b30d1231a4003894481272e8c04940218ede0082238c76308e127961e98e8280070d540014535919a14d24c2c7d113c924c63b78c5a8ef7232c3bd4853a1c224c21d6c5e327f90176214805c874f0e9c1d641fb87aa07ea17ec76505f91c9e38789848de301e442946878d0e1c9a35bc6870de115ce34385728ae31a1c2b8456d8d0e15b20ccc6870331006e35b801a8d5f1abc00d46b38d66006a4fed2e30035064e0c9801a8313062400d45658aca006a36cc6d900351b7636e801a830b061400d418b8316006a0c8c19100351a8e351801a8e3b1c7400d470d8e1a006a384c70900351c1e383801a8daf1b5c00d46d58daa006a369c6d300351b46368801a8ad315a400d47198e32006a2b5c56b0035158e2b1801a8c03180400d45fb8bf6006a2fac5f5003525660138a5a8ee71afc90645f78b362562010c5f700410a2e005828a8007000c3b949e5908e2f824f1c01f187512de86884b6933300ac4cc42198cf208624efc3c1158524be2f3892e93b73fe434f423d926608f2311c49b0c4505ee338817a913f1fa49c143af8bc6227a1d6c3ad075d27261e88cc68ffb009c3fe45cf820a173a348c7e70d2126ee082908c936f0f5474b4145828a14fa000c00114850abe1ea82ae93631da465f4961805625824a4c02912911f8e03e8e80801b00ac006436d974645da17ec36505f901ce1b6807287471f6c1d146eb8fc61baa4c6c76b257926261b38c3c930b17cc8a54935910e479248ec3d326bd1e663cc920e91cf19e475148e18faa336246ec7671b11224e4438daa91071f549cb486f8fea4a92417c76911250fae1ec83ea8e2b1d9c66d41cf8eda073a200c4010ca11ae6a08854c8d6b496c37645b789361c5229bcedf0e050aee028867f0b6e0aea253c9f902410aee13c805105750fae09487991e460faa1b5c6b500350aee1b587e324de0aeca0b43eb84f249bc1dc88d3020a142c95e898d0cb50cf635c801a866b13bc81a8fb310ea21dc1f542df84e20ee20e0c1290f323c8c8398d9b174609d429b8883066a0cf44698105094620ba0aec3cf158a3b7c0ae87991e4641cc379871128223a1c484415d82ba29bc57d801b08022c0c3ab83cf158a3b7c14282df1d0e21bc436808315ea070457b84ef119e0d643d98cfd0df231a216fcafb08023b7c00d83cf158a338c5848b031b3e2bdc0e0c7f5254a24b40e0415d960623141e78ac508023b7c1de82df1d0e467c57d815d1b3e2bda0aec15d00a23a242ee867f2362152438485bd0b8a12bc86393310d6a1d0c0d7807f09aa005c9218afe82431f7413c8589258a322c25388d30241231658383c30d3d22e62e29045113a0cf41dd488382520f641db43ab91a61db4140876b075521ee3b28767025d0eae09783ba865f0cbc1dd401180220eaa43cc0111f5d213e00889fc904b004452f41d1802207423fcc0111fe91f960088d248fb300445054791802226da3c7c0111c951c8600887208f1b004477d477980223bb20aec01102b91d7e00893708e6b00449c4452d802214b238bc0111b090f9e00883e68e07004457746ef80222902376c01116d91a7e0088b728d3b0044595468580222d22339c0110d0919ae0088b3a8ccf0044582466180222b5a328c01116cd16d60088b5e8b232c546478b128acf00ac5148d67145914d634a869903a64532235c4f308d62f0228ac19701322ebc87c862c89432c6c9b08b60892317242b3812e82b7056c3e3446b8d1221ea1f2c7f524e10f763fa80510cfe46c21ebcdf1101e2bb45ae8e0916050cce00b88f086031d9424f87a0859f0dbc250405d90520174413422785b6119c2c8421da3c606520e0c0510fea0f6416f85dd0cfe10242db87490e8215240dd85970e061bc20d8c8850b6906360088a411632) (q (ReplayFast.packedGroup 6 0x1fb404f80a11d1a0d3c45f88c10bba176c39e83ef15ae352408747ed93f23a3488b80150baa3d7c460473980fa33d43c64729889a1a1217fc07d0f1a20c417f8f488b93126c2db87c509b60eec2958c4e88a71f443b089f91e12445c661907085ff01f43c68831061a172417f844707dd0bfe418807d0f1a1724342830d05fe19ac34f809f018e11046be824f036218042a6844d8d7e2112220c0a1089a114c1b384408b930bfc3e8876117da32a457387130b920fba220c7790881172609885c909b6352462545c9a63629d426787790e3635322b9c38f0769111e3e8876113f23a34784911719864ddc284927e85ff1f443b0808115261fb20a9c01513f23fa203ec8311a62003e41886bb001e17542b989330dca1b5433585e300fa172449a85b5176e1a720a5d1930ccd01f62b986d50dca19ac2f18e250dda19443ab91230ab201f42238eef0ccd01f6007857302a601f42a686d50d761b94335887905fe1bdc34289330296178c1d788650b690ebe34e8bb70cd50bfe91391230ab1054e37686510eae15cc36a86e50cd6178c71282e71266003c35d88310de6054c38788cf05fe0c241d783510b6a20d42f186ef113241bc2ac8171082915ce00785d510621e342b985c98146221c3b087d1273a23043fb834e8ae701f43c6854d001e028c05088790ae61b4437386e3019e337c7f7836c8ae71bb4007807d0ca2153434f88391076167c37782428a270204121430787aa4942121ca730cd506062fd8da48297028462e81290485033e671868480fb003c2ea80a3106200c4496814d0812222c3c6928d118622f415087d10fd2052c03e833f060e214c14185130ae61722007c83103021cb4395800f0dca487c3c680810d3a033c39c8729234e1022394c7290d091ce63e88c391e911ca62a686ed0ca20b3643c8d9e819f1bcc37687110e2620042a6400f83021cac394872d0de61aec37686ef106219ac16687070e222e8c38985e31d2223f471286e905ce0d2446188c713f20cdc19d86510eae233c1a883bb076604a400787390b69003e3f487e711ba0f9c067800e91fb1534376878d10032b9c3fcce4d0ca10b360c08801059a05342048885266e1e32166c6ed03021bcc166866b0d0a178435d86ef0a9a211471283af05ce16d43fc8739906a1ce2422c6ed108a1a7a166c6bb059920060c0872b0e5a1bcc35d8801059b00c436a8acf059a1532400c6ed0ca21d5c33586850bc21bcc37788310e4a15343438541117a108c34e87e70f1a16d441a88370e711c9637687570cd6178437986ef029a020c34f8559107620e444c418183021c942a646e1a24a063a19fc07d00f21ada0c0c6e1030220041d7869f0d0a1aec37688450da62b3c67c88f318aa199c20c835f0ab2095c3bc9219072e39c485742cd8d3e241462a855906ce1de48578191002a0b341a4879110d20cfc43c48458dde1bdc4798435100f2a0c222c4df12410ebe3ba866b0d0a1bb437788eb029a24cc36a8e25088a153417385590dee116c8c9866706a60ebc40348018dc219ac0c086850bc21aec37686ef0f1a16d43fc814d0daa20d441b854d0dee1ce689188990ab1060637686ef106206043c685b5029a24cc36a8835106e1534891919311fa1564333841908b60d4c40047378cd61b542f186bb17da1c8430844ad803e1dac2858f2309590606370883103021ce439b87d117da0fbc5288cd68e6f00540988e251266053444e82a1108a230c39b810f094b19642528510908b0c244324739829a153404f8ae710f2053418a854d1c4a1b5435d8933088a156422d82e70cd6178c475877512221bec37e852313e621142c28610801f003c9a641818dc219ac37688310d3e1ce456789cb002a2b9c18a81810a9a21e457748dd8e2a23741f34aef8dde242437d86fd0a4e102c54149cb90621b8439c8acf0d3e1aec04f813113962bbc35b85970d3e1f941b3877907760ed447984190ebe39541e983630f412bbe35d81fd036a07c43bc8c550ab1272e09881c50dc220c434f86ed0dde272c0cd81fd036a2a0c0f8845505da286c2a649cb8fa21d8439c8acf13961ada39cc6bb00fa01e466f86b715de04c4087865b0e721cdc3328afd0fa2142c4638cd7060e1e8a57ec0310a824bac46187e506120d9c14f4aef8d3e00543f283670ef20b346bc840e95cf1d8457746e190621b4437286e70dc6487c3c6808115ce3ca466f865d0caa27b4087887b0dc22bbe3e88b7c8dc3144465282830c5a095c3704181832a0602573c08115ce1a143928ce30a991c96496872495cf21a456b88790a9a065494c4ad787de4ddc78449ed8dc61b9c3728cdf13d92b3e36986d700fd2b0e2a385c523612b069cc92ce95771754384874695670644386841111aa1aca558c18b14a73de40c94185830a0daa251c4a32005201e2f18a530d8205cc1fd88070d312a9636a88fa90030fd41f9817502e6200416182e512221bec2934aa3895e0fba427c105109e50aa433c2ed10cd163619e86b30b1a4eca52fc36f002a2f448a38a5e8e3b294438e8b7c8c9f41846bd8d4f0c9e38ca54bc7190d6522263eb8761111209dc1a587cd118216dc3cd4a038fd22a52351c5fb06ce36946a086a31202280c38c81db067a140403642698eae0e24933826907e12a563b38e1695271d94268879a870b1fa41c24a7b8bea) (ReplayFast.packedGroup 6 0x2b6a275c4eb0dea39922e8ce991312174476b8742900328545d547f980363cfc35947ef919a1a622b8c4ad0a1615c42df838a8e6f2dec46b45118aca144232fcb6324862daa0ccc10b0e6d03361af865f1d4a31dc7a9812f0a02033407081990ca91f5e492807e8f8b3a9463b839c8f43195484d86528f370f3c564478d879a2bca39bc4d3156d02c62f9819708ee09c405846e990f23554328455f96c61d442ef88cf0ff6110c1b891230255110e75c8b8916ed0bfe1b88381070e35c4095822d00e62bca061c1d901850b1613f80b080471fec00786e50cd6008c32884430b6a0b143ed86170d390b163fd84430abe110c16285590046194471288610dca1b5449988bd10d21cdc17f86848abf1b942ee82c28887008c3288e2510c21ba449987610fa231e2162ce2510c224cc221417d8abe1de46ed402390d61d5c36a8e2505ce1fec007880d02fa154c891855908b6489c16286fd0045037606e83f5161d154623789dc862323ec47f83110d5e1acc5e68bf6883f15a435742c3801e1bb434e85b50c2e19aa0c6c01f1d7e2f8c03d856c80471564376800f101e0b0c40686ef004615440c6841f2056209215ac813101e21c42aa42b385660ad43fa80548e730d947c080988e53234c3b8876f17751c962b1882c8e1f062c3788ebf03251bc62b5876f104d10363b6840c849309241398076895719a45d18f23095629fa339d3fb1b9e0054300870d0d5d186e2b486f11b9e14822b9c769112215ca304c827175a158c03f45c98bea2a4c54a82428247048c966865481f7062c54e81c30c0203ec2b5801a8b8301443f785d10cfe3a1476b8e608ae715a441345418ec232a2295c07f03161aca290cacf0c02144e2b485118e121aba27acc99021202aa255c6690bf9126e2b186ae889b062c00d44418da217d448c441786e20f1c29b434b8d0a0f24566433781062c6a17fc6f7244d08763b08b790fae4ddc3cd41ef9dfe473a063c6bb221a1b52047d3db25ca0ed201cc25507a64e4a007c00f0072031c03e81ef05fe0cc4335808f125a0872198d07301021974821810f238a194c8ff85110baa1d0a047c0390a9a21e4418800f1a621bb434f8651107220ec3ab86ef14e6102c5bf890b1212023c2d4804395061e24021881485ff194437686f30e2239342a642cd8e1e020432e90430c4e47146528fef1bf507be01c807d03de0bfc33582cd0a9a24b4255432b8fd20d2c45f42cd8d0a1944040869d059a1bb217fc32b05fe1532195c60703de00e43428831001e34c434f865100621afc39242ff807207bc37982d78ff21bb20f7c0390dda20c4007807d1a62194416b892d0a9a21e417f81ef0cd50bfe342808105fd0c2631b869c83df1a7c2a68685107220ec32886ef03de13d453941ef83de194216bc0391062003c03e82d70ab20c0410e854c860321e45bf42d78d0a1bb432880830a9a21e416b868505ff367c34e42d78a9a21e42ee87e705421d1c3a088c70a8219fc19893c9002a1704671836a8487064c359421d843a247a0f7cd2f0a99073629085dd0fce18220aac5dd118622f418487f5069d01f603e878c81b720c452540c7801e20c4698878d1062003c0ca86ed1a621a7c41c883b0072153443c865101b6031c2cf81951a621a7c2a686ef02aa144c34e41558eae0b5c37785f30485031e0ca854d11aa00e432886ed02aa031a06dc1950a9a1944051849b01b5055600a81ef03da3d741dd40c7807206542a688790dda2354328800f0dde20c422689330d3e055400a849b065622dc3f38b7f0ab207343338929018e105c4f48190818f235446880c706021e846a682230776049417f41cd91aa234428381cd018e0c043d082ff0446353217fc8d5201e0eec3a181310c3619ca0e6c29f082e10640e682ff03210cae0ca854d11aa23443ce80c716fe156451b9303061a15cc2204155832a15340aa846704f72dfc2ac4155832a153432880db8eae036c13d869c81b7235446885dd0fce1e6c24f833711820cac19683bb0766036c46e867f025205548d8433791aa0cdc19d83bb0766036c46e867f02520554561444d807206542a688790ca21bb4418844d093614ac34e85dd0fce488c150452b8eae09ee5bf855904f60b5e31b868484f7235479182d7280a09ec7f2812911b9126e0ca8d6b0a9911360ca854d10f2005444e82a10d3a35ac0ca854d11aa19443768f5d077604c499c8684832b24b46bb8e0f032a43ca17fd17b0cd500e6418807d0f1a1f4439c87610fda00e492e82530d3e0bfc04f80c701421c0c33383bf045a26245fa855880731ce4418807d0f1a1d843e887ed05fe003c1f7844d0102395c5cf807f093607f46a78038889b20c403e878d0ec21f4439c87ed0e7a22141f7844d0a9a0284007880111aa1ca43e2900f0c924ddc71e852b0b920f843a146498e2619243a147298cd620c403e878d0ec21f4434f87cb1a9e02143948600900320c403e878d0ec21f4439c83ef09362de43e58d7d1851126e24d8d8a889b01f4418878d0e721d843e887ed05fe003c2ed807f03fa113413c9439049200e43ecc5b707dd1136418807d0f1a1d843e887390fda176c03f81fd0e7a22ac2ee88850a9a0bfc34f800f07de188c34289e304b2321c01c866b0fb211343864039952600e2311c0a102621c4c6a4865b0c461d1239ec7610fa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f641f9838104660304349819d038d0a8606d919315f21f4c5238c631619022606d8089167e24cc1508859154a178c8918b71232604ac1ac8c0b16d50d6623682a086a3075c14342a181b6022459f8b7116c6448c8c98b1d0ea2292435c812b1612233c940829b9a662e4c7ab873f05c903d61ab89610535029e11c85e30ea2474c1aa835717261e0c12f8960811324cc0448859154a11b489180db01ea464c2e585e3180e50841a8845b16fe3a1c15083c306a63bbc7ec91750d1a029a1a8cb17162a2bd497c90eb18160e2422a835104c62a541dd8129002103d6044846d2246036c4054089a24603d404480db23260d6440546d5968a2b4c049c86f01250d662f18df1119e2f3c36a835916060d4c58b435990d643ac8b3835927951b565b284010da9202e9a291ca8dab2f3c5ad93e511462c522e5d4210dee2d1c58791df16890d665fe83590b96228487845cb92420d6612f88dd06232e4c172425f8bc61b048f840c78d763894063861105ce12e43fe40f5a246022449986d523260b04a1086f306221804698906d003e2e440d981b906d62aec2b7408981b6448c1ac825f23262fb42e585e3116a02245ae8b1315fe4f2c5bf841b06a63bbc40583f28113178c47d8b7f01121d444398eef01e923ee6ad8b16916b0fac08988b516262bfc568841b19ed22d65fe8c070bc6237445a845b121621a4746874d1dde20b458148b5a0ae2bd22e5ca2916722cd45868af90ea2116c8e5887110e63bbc6848fd90466172a451c5e317fa2374416ce0518da242c3a888731142233c294857f06b616544f384b90902500475682f505c9097e8c9835922461e9441688b51dbe228c9e5845b04be2bd245ac279114611549ee93cb08b61d4458786f71ae6493408b83510775228e2f191b915f63d8c7778b0e905b036c3a347cd897e3e623a3cb0d1fc22cc21acc9330daa293c89182b9105a464c76f86d5126623ec836883108320d649e5845b0e8e2bd21acc3590e8e175c58947478e8e1d447bd8aec8e8f3824572926124990d6657f8b0315f6287457a85e106b10ae613c87dd0daa24cc47d87470bba228c45a8e8d0f9a1dac15c482da32624cc06d8b35161a2be420d8ebb1e86472c3798ae310d22bba07ac5e315fe2c0c7cb8add15ee34cc49088cf097e3dcc4b489d1280202fc7cc80f484bf117422f85e304be2d1c37b8c650abe242212fc75104be08e47048837106a4a043c184b90ffa266212fc75108ba178c5728a19249a1bdc1ab8cfb04be0972253c3bd02263b7c9378125094d011647d86d52326212449991230ec6304447d80451c4620b47124303909221f43b48829008b24cc779830300890a8643482a10c8d293e2fd870706210b0671182c0905b0c347da882d238e15b240dc9330daa3bca3e9c76910fa21244998075175a3894481881b0bb6293c3ee87d288db216449987d10ec211b41f748ff96721d4459a474792661b5447f88fb172206e455d87470e1a32ea57ec1910e1a1aca577c7dd0daa0c44206860095af2cdc5808f1715a52ade1b3923b08ce024a54ac9090df61bf460583550712236c6344a7f8bf61c1c6d2887b0ca91b6e3ea85051a9e41822ebc90d0db62dfa2cec5d709aa1672525c3c1077e19840e08702946f044c0e08ede942b17ec3838652941f07e409d40b7890e02dc24145cf8ede173a4eec5850b0e359a2cec5630b39276e108826a939b17ec5c349cb8a0a3a4c5d186a0926b12e453b43598ea2243446787010dfe0d641ad877f16fe12e44398a76888b0b9407486f70889249625c83570482258429480252209248e85b8660923f233c4e68bf292331c3400a4905879a0f3c57481c115a10b3e23482ce91fb1b040d1861291bb178c79d48b7a5464a6c0f5803e913b2b8c0e08aca9117242462085ad23f9218638386d510ab17ec357482389620902121c601048509061aa82408a1b17cc6d2417582ea47da278c4f10a9e1262176c8670a1a0bb408289230a1649e432d47bda0aa2f8a387c2330f051b962728c5e8b8f04d41f3425fa13a097c446449580121254446455f81223be2249c32509250ea66d2876d0751154e32986550a16276c41143a99b4a0ea43b5846708d204bc950865a84bf154c31d423d8ac6006c0aac70f0322425a06ec7f90c4d036e0a6823d01ba055469080da82ab283c33a89330dca33542ee874b040207fc5c886870f7a028c2e3815481b7037433a86e501b6065c698889d04bd036e06e885502122e443de841901c6448c8c980db16121ae4095838081b7037450786e50cea189c25780da81bb157c69080dc8abf24cc37286711115037689180dd0bea157c2a686851fc215622afcf9d01ba17d40cb82050bbe464c89180330dea21842af8b0890c3319406d86f7239e3e4c26f800081bb464c8918f9d116e12bc811886101b62d345b1812b18fa2dc206dd19322463e7446380dd121a4f2c9ee80db1d59037637b8b0f1ec6106c22d8eef0d260372463cafb0dee22a2430d1230dca464c00d906d149606cc430844a916f1b94317889d8dca41b46f58a4a83e311a40f8455f8abe2dc23d0c5f30cba1c443d048998e0e22462fa90250d5d222e2ee90a30e9606e4836423d8be6197411e48658bea06f40d988538ff218ba422c5f50d661fe4968482586b618ea407c20b12911bd65668ac71fc2) (ReplayFast.packedGroup 6 0x413a156c5730de2143c0828d5105590fae43e87690fb63b044ec84ff04fe0414156c60117690a6e0ac82ad07861e3c5c2802316de0fac14d45538e0e17ec32a429b80462d84522866915e20a6c0538b1b0e0e17ec2a9478f8f1e2e14156478f80460ab40ac8b4b16de45749d68023118a008c5b080e90576109e9fb891f16590aee1ec82ba81d3008c5b08a4515e24f440538e0923a620d441b83550fc21e0c074860f035635c2156c2ad161109f690587db1eee27e413e42ad855a2bec1fe8023160e2c0c57f8a1d19f6067c3ef89f08753003c2ac86bf084e23d20acc15910fe02a43e982cf8062178c041887f01522a04011915d1dde2c6a0acc159059e19ac33083a9036e1a7433385b5148e414c38143a9859e003c16786610cd605645f6866701e2008c34f83ad0f1e1c1c2fd83a88fa7008c42c473d8d5e15ac12144ad8ad612b2156c023160e005c1568d1115ee124e38389cc859f008c0ac82cf092628a459a8b3d12aa001459c87af1619124e5f68493148e1ebc011873d162600145b0473d8e7a001456f8d91158d1ebe43e8769148e06845d68f230ef7098413f80768e7b008c56c8b2d20a62bc2249c02317da124c5b085a1802e13ee9ae88f0892713ec00b849315aa185c5644493802e0f2447884370872124c08e8a8b26ca0a8615082e489f7008c5228b6f15b24fdc1e480f105362c6c30a83ad0bbe1c1c1d442cf804605645f686330f4a2c1c57f8af9158a2bdc25f8305055a291c3b4887d15ba112c7a58f9909ca16844e88a2f1fd235444e08a0709f6122c09742ad80462bfc58380171f2e33ba150c0f1005a1cfc30a877b0e79056601181590d3e16d4333866b0cc210c41e080f11712003c5238d710e050566011811326ca056452383e7059e0a8459a8b3f15962cf468d84310fbe2e243e991d726aa0dfc41e8b1f06aa0f8c6b78594854305641678a4702261ebc0d682ad16c63b2456d843105410ab60898a470f5e06b41f387fb26ca1f4c1568ae915a22d0c5c48d2b11ee08d430647d390fa1da43ed8ec113b2445c27f827f1362041402083b508aa261a3d7c02310162d82167c02310fa1da4523811326ca2c1c57f8b0915f22b1457d83fd15ba1ebc3ef840b1c5a33ec1ae8a630fb63b0448a831513b213fc4ab89b104fe1064167904e82b3008c3e981591092216659e84312655056606b815890932e14011811310364d945a58b6f22ba2b649d6871f27aa33ec46780f1213a34d42608925088a1174882481b80462e145b0480b80462b649e893d501e226623e9c02302264d945838aff16062c2457c8afb0b271f7c28dce2d19f627c2156c023271a06b42299365055a146c84f804f0b2608e4172819f18ca46d429347af80464e3457f8af9158a2bec57b8add08960c144d984bf09ca139c4978a2f014a31620acc02316ee2d8c579815916e11cf646791fb06aa0d5c4b0429b8ea24a0414d8eee855b32cc11c82ac8e6f21c448446ab8ce21522311c5fb1f19172e251844c86c70ce41b18cf28b1717ec38c841e8a6f17cc39b45178d761aca20fc41f0d66064400a449396ba2ca428b90ce88db2c4c5868cef1615114e53e853688972b1456e8e0b15ed0ff657c85e115f50fde2f18e7a87e7162c2b642ed85da235443340db84be301c06d414d9b5a329c4674023829a008a1dcc35f07a6026a188c87d15790c0e3a7873f125627ac5f887830982210a145c28b04622fca160c275076d0ae64348b9481b7036c5c9875125021cfc467835712c218541bd9316846f179c2f282e5014a270439f8bf30515071e44a846125b905f618c852682571d4441b812a82970f541dc412b846e1e0206dcd330621021e3d880911462265c4d48993063e14f41f84045906e45cc3c040278056009c0148a1f1439008e06d80870cd6008c02291930b6a199c18191230ab20d4c20d812b1dba1c0c0e0905f0cc104ae8c986670ab219443a78a130d09008e043854d0dda008c00780db0cd624cc89185590256194443c814b244e1bcc37b868514761a7470c83fd0b69052e37686510eae21e400791930cce052c430854b1019052e1a986510eae4934342412b810e448c2ac854d0dda008c06d866b126604ac2f1814b06e20b040be8bed038e16d442c8d8307de114c481830d0c4607f422541c797da1a7476e84bf0e060fac491417d810e036c33585e30a9a116c01189330d0a1bdc99385b510b2360c481830d0e7a21a4488414b810e052a095c0870ab2153437680231266293c04389330a9a1bb40118f130b6a464c33382b91dba1c0a044c36702f9021e0448087008a2d8c8c98b090d72036c59f8a4910921fec49988eb22462c74095841b1eae3b7491284e115e6035c0e08b6b169a071c4ee893e838f1d3c3c0877f0b76275c35583570d763c42063c0c308ca0ca424940c192a61eba043c089038e448c060804523261fec40d8bfd07e6236c84388e90afe265c063845b02e6231c51b808682e70d4c20d90691a11021e4cb8c070bc62bfc6ff88dd010e233c4f3911505ca05cc1fb40c78bc6464c4998b1315ea3bcc84e88dd018d0fce9f28b151602244c485831d04890d660628966854303c491c895d070d071e181808881830304022c84912660112060c0db23262be41e187fb166a0a8459b8a6b22462c3422d83530836342475d8eef010e)) (q (ReplayFast.packedGroup 6 0x62c6b48154840b008c07883c916c228d446683a51b1e10dc172873f040a081c1c48b5d0c1a23bc35d873c83831b1c25d826e80df0f240d6806f1a0642dc46784b106aa0d5c120858f07c610dc2fb88f08183008c5b08b2516b628d45a185e109de3e6c0cf806f22be070406083c3129e24e2060c689018107062f0806f234a13bc0d683c9216e0464258858f00020b944a78688806b03cc09f8007006a2d8a0acc22d1a5500d601a8b4300462d8451a8159026a0de4150415980462d840d68a3515a203c48bc80eb0d762b3c4778a8b0c320b9c3fd8c4281d717ec38386650bba1d0c9e486b2806b008c28c8b6116b628d42f081ad006a1d643ad83c306ba253c03587fd137e131430a40358bc2067c5ad8f9b146a00d446d80c18bc2233c1ab8355083a25148d44035804617845b088cf06ae0d540cf8005162606b45ad8f9b01e2340c85b835d22f21aec006848b091a3e4c5e086890f661bcc989932f04c631a412182e7050a096a003c0f3027e03040ac80eb0e9e00d45e78393035a001c940909d0b76105c1e48a57002e070456440eb94722c9c25f80eb11921d543a98f73060a427c3fe41598046291459693f716d21d3c075cbf3047208cc11d891f119a295c39f806712962744356919103563c5c025403582b200d43a781ad179e0e4c84e85e114ae2c8201acb4514722c9c2f084bf035a2edc7b986c701d6247c45d803482b3008c9d68b2d27ee2da406dc74f123d0306079813f01b6056406083c305362dac3a78a49000a4a04758909f035a2c74172873f119e0d5c4b08ab721621e0a14dc3c301e62f3c84f829b06961d3c89d90d712710d2e31981350daa2baa060c02316ee2da43a783c32502030446785e305431c1c31140c18e9e435c33f80c102522ff42a94159827e0f0c0798159054229245b5874f25020e4a150d281179e427c150874f07250a864248b4482b3008c462802301e62da43a78b4b275a2ddc06d813f2502233c933819f0183030414286e510ad0306011874f148a2bc49e880c081b704fc079815900460d2c06d8113179e0a8206dc02315b2008c5b483c90e9e1994319851921ae036c3fd83a900460f24940874f01e2291446792570c2a0d5c25c82410c7627bc4c789c327a6323c34489db1c1235c417d884281b7008c1778b6f09ca036c50a4159804605641a5cb7714922b6c1e482a082b305640d68bcf213e0a841e4834b15a617847cd819f13e90a8684f81ad25020e4c46488cb0e9e013c3bb82a115a50e4e84f81ad1d620e4c17241598046291456c93ad16d22d2c3a788cf27aa499c68f84b90482236c294413f804603cc5838a1d15fe2c24580813f02b20f6c09a844b86f21e3a1edcb0115ee37fc6ba8aff17e6044c0118b0715ee204425f9243107a0be450e83db050a245420583c513ea26848d180b687b7008c5628b0715ee12fc50e8add089608c47a58f9907b6274438385fb0a4e468c28e415995fe2c240798b01027e008c3328b011bfe2c2457f8a1d160e056409485530d7e23bc41f90d717fa102c4fa42898d7e2a2a0acc66516120a240ac83a98bbe178c50a855309fa0ea20acc02316122b1433285dd160237fc57f8b0702b20a143fa8113119e435c408913b23f6114c25785490a7e011c2728c8f22be31a42638fc31219114e3c1924305f2203a144c02315fe2c045838811227637fc50e801723d22a2c5f888f1121624243d686c905ee1e220acc023158a37fc58388cf1602435c57f913b0cca14643198a1d08a62b748fd8fcf05ca27d44e081c523460a2c0ac90970ef621b414489608ef7490c30888310d7e1bc42fd855307533fcc0974159804637fc5838b0121ae2bfc00b91e90efe4f4c3d6413f80462c1c50e8afb07fa3e6c4d9819f13ea20fc09f8bf081e7008c079869f0cce19ac0ac803110fe020c1d4415981e619ac33381590ef6008c334869f02522a042a9477b81e619ac333877b0f5e21f4011869f171233e441886bf05591ebe3bd80f30d0a1f842a6477b81e60b3e007866700462e2434f40f381e600c4054887f0106221449682cf11fe2c341a9900b1bfa2cc2167c2cf01e5143e0548a81006103ce01180f3167a2cfc57c8b3502b21f4c0028b0d0a1e1ebc598450f95f20f0c52381350fc22c7c0118b3d15f2427c5148ae31a3644f473b91b500060b944a19161033e149a14dc2392502427c0d6913d223a0b944b08a0481e7143c1e1829b02b203cc13e880b0ef6001442c87af1625216628783c302b203cc13e829b10161dec002827d10161ebc58590c1209e4fa23bdc02316c22cb49fb92810ef5202e43e87dd105e1034255477b80462bc49e891bd1e822fcc7b78d6f214a161c17d87fc81f7067c53140f381e6143c14d887d0ed2056409a8a47000a318407d8b1303422eb41bc877b0c0103ee28780f310160a6c0028159148e318443e813506f20ab44188d6911e2080436b841901f62c2c8608f64901703cc287880b053521261ae8cfb1271202e54083ea81e7008c28783c305362ddc5a5802316c229143fd8a4715e24f443f08b2d237a2fcc7b280f32106277417d893e8fc321f43b483eb15223b02287c023160e2bfc50e829b02b204d41bc850f0f1f1c1c2fd90728a1f0ff40118b07143a04d41bc8023160e21f41f58af7176e1aec15688311ad223c4100841901f6) (ReplayFast.packedGroup 6 0x1952091c5e90dee338c632819f09be157a033c02703a2000c033802304762d2c019802317fa1f7432e87270bfa0a8437986fb0246195456c81171a1e085c130857f096e0d5c2f89355211602e4467822d083609cc8ae80771635098618a92e4842f10b410b423b804617a437b8ce3237221a422a93e106ce09e42c483bb09ca1912033c02703a2000c01187dd0f4a2ff411d806704c22d2c0198aa7039e2cb415086f30ca6048c32a84e515b2045c68783a90b0a160428f42a18fba2424486886908aa1624746840d021e0eac95040678b0e019a0e7c7dd0ce217746ae81cf0652272a130c5e90dee1ffc44d423b804620dc5238b6e80cf008c14283a9085e06942418a4d08ba267c523892116dd009e01181d1004e2d845b1806709f503de0328235068a398c1c3848906ae07e44b580f683ab17a415080c32371019e0118b61002e21f43b487fb10622ba451a8003000a2c4c02e8a891052209c9ae8cf911be1aec36184550c1a0d9c09d8235068a07548488299070e408c318814114f1009e01181d10006009c5bb8b8900462ddc579909f149244f454483e3047210c4165908306fe1e0c12084b30ce22cba013c1d1004e2e24033421785ce08ec69a921f214a038c10b8784817b2ff41c940678046009c0e880030c0e291457893d120f61e1c3a688c9119645743a884af1b8e21f485380e3034e02f425084e1175a0f8c4de8e370a32015c03340bd8046160c2bb84bd0d2a2cb437b81b71695019e01187a5243e0dd43188b2d000e2a9a013c1d100ce20f441f80051512009c23083c505ca268c4c089770862237c5fe845508ba15fc2cf86fb121216ac05e8adf149a0d9c0fc813521160f9c0bc808f0d3617a457240bd847235c41bf8681119a1a6a033c02303a2000c3038a4515e24f4425083e900ce068c0ce406780ce16142c3857b0f06287c46487550ea644e434c897b017a16520d1c02315e220c417388371a1a46341308b6f08aa098c03b876910fa28bc8db852c833b008c5fe8a4506960ea421790831ae20dfc3c180bf033a068c46683550fde120c34b848f08ba1bec53b43a980462ff4522893f05ca0e4e45090f112410d2e0118a4506e60d2a1bac7db0bba1aaa1b9c1a903560e1a1a5c5510d9d0ca6602812d13f10a2615f898883a3008c5848aff143a2c1c3ef81d1050a291c5818f97002e2a2c7eb8d3b1c6206ac172894919d2002c1058209119e0ad4347881283a3008c5848aff143a2c1c001860703a223bc478904f051217d490980da8513008c0d58b07209e1f7c50e87a50d862ff41e282e505122bdc1508afb00661974393810f13f2005418a828108ce24844c6852d031a2c0a150c0071142338a144cbed15f617a437b8c6504b907460118b0715fe000c4188017106621f40e885f50de204145da41d58bba1f6c44b41d196121e945fe81bb15ee001c57d80330cba1c9c0878015062a01d4489845b15e906ee43e876901e717743ed8c7e81b706ac3c08e3105ee190a003c5e92372338c0cf91610652157a001c0030b6a03cc3358667000e1a7439080230ca21d3c34f86ef01b6179c2f281bb17e608cc2ca81d104760a2436383e283a31b2430c41bb81b6178c2f086850e0e177c078866103a23c9a003c0f30006194433586670b6a001c0dd81d50bbe17842f186850cca1c1c793829b878219820ddc65100460dcc1ab83550e9e19ac34f87830376258441f85ba8377008c46683750d3e1b243094007800603cc33586510b6a001c0dd42898bce258430c41bb8046199c34f909f00461a7c3a78eb10cce06ec37781d50bce17941f192810b2907563a788ce837710e47aa4007804616d4328874f0d3e199c466800681eb1aec35f87070c4603aa060cd2f071243ac19287a8800f4a04467909f035a03d2001c0f3000e2be459a8a6b018206ec57c83c3004628a457c8b3d166e2c7c0258b31000a2c344aa8b3921ae427c89d820513ea09bc2ef8da51fe21dbc05c81d513be000a137c8cf213a0d5c0ea420583362a2421c8d690e0e17ec47981550a2d075603582e513aa163c2e684b309d2147a025c81121ae427c27780350bd617b464788cd027e27d42938407054e03a44a583c9009504fe380890d03aa38ba060c007166a03cc59b8a6b15f204fc06081bb967e21fc3e940c180462cf428c8a29000a255489d909f161a2ce40dd85df119a03a40e08b310cca36947f8876f017204bc06085ef0aa507062f585ed018106ee0118b3d1452255459c8005161a00d45988665037617ec50a85531fe24d8a0ddc023167a2044514909f22762a244af413f87862be2074c4391cd223ca060c06b05ca26fc2c784c30e1d00d640890d7213e233c84e819f06ae1ea44fa864118be251411c83c723ad001e0118007006221fc01a828916c100d60798007006a00c4054887f1502008c6f880310bc6109a01ac0070a1e00d2053c6bf0ace0de201ac0230bba001c01885e3125a21fc0548b6f006a1c443328a3b0e921aec0dd8d030d6e029c56c859715e201442ec40358046001c01a887f16de17740798df10062178c49680a9169603a492c8eef08122a8458d403580462312003c02301e604fc0038a3516c22d8c01a80c10382112c56841c180462d845928005162606b45ad8a3501e20eb438385fb03820814681806f0d7637c412dc6b3040f))) (q (q (ReplayFast.packedGroup 6 0x2bfc51a80030c0e0192102c0ff0bfd019667c8b890b0e00144c38f9b1c5a236c2bf8527135226ac4d6897f1082019409d82f90d9607e49aa8966838700b457f881b004600b45b08aff000a2c4c67c8b890b0e20c435d87fb000619742f9935d146a081430682f9070e043c0e880e3212e17fc3189023104d069e48488ef0d162032033c02327c243ac0334179919e303c235824082ab1b64425823c81af1c6401ac569067900b6013802d015200d443f892d01ae005c0aa86a71b19055643f80a900621d3c5f88155119e17a46858b4682ab0ddc47840d7805a24b40018027015200d43d080230e9e00c45a585e901ad00d60118b6910fe2e12016c023005a00d4013800302aa2f3c0bc8b09000a110c67c8b1d0d76069c2fa820715fa1acc84b8709044e00520d3cb89107a001458e84310e9e08541428a8900b20f8c4c981a7169a00cc32e82cb04662014467837b05fe043c1b681c1a12e089a0d3c74f0bd24274467824109e6323c344826a82f30a140adc81122761d3c10a815b2346117c5468575016d056e3a790d7102222bc048843513460ac44794155805a009c5b58027160210c451c80030c0e001469d909f171233e458a8b65106220f435d81550bea190c57e8207047a066c84b86b30c1201fc38488d3186642ba0aac0271602000c0ad8b450cba427c51c8b89107a2a24237897d00b227ec1f183c50862420c69d8005059608cc4c3880508ae11744678ea106ae090437d815482b710c469d812282ab2424530817904ba153c34d404b809601d621591e6809725043a790d7227627d433691e0805b008c0138b690e9e2ddc5838035050a000c408804b00461fec5838a45005a01d45a5803302aa1b44383825b0345055601187fb0e9e435c4088b07148a2ff42948091100a2674467806706ae317c4cd81d1165901d63a790d7102238b403a402d80461d3c5228355046600b4270837f17e21e0c0d383f880eb1d3c20e8c5e8097008c5b48b77148a4dcc5b782ef1212242c27286f303b21ec44d4804b16962a9c1c5404ba1ae14a460f8ce304d2107201ac15500ea009c0018607179e427c01a8b6b15e61d3c11c913d086233e4165837f06e6197433888cd0c862d345978c0904dd00d603a815502b6009c84f8bcf000a000c0e1803500962b7c102843108ae22ba025c65d0b5d00d689d874f21ae204484f8607044a08e42d786751cee22bc01a89df159900d63a7804b038200d2112d09f15ca38b467c89f50a4e456c5eb41c395d6239467c415582b601d40138003143a2c246ff8b0115ba44ec7e7881103862bd40aa8afb006619740e882170da2226210bc8e923de0b920e8c0230cba0d9c0878137212e00544ba846705b6103c1108ea514ea06cc2a9856d0449055657a8b0921ae2b747e78a1d1c5a27d40cd8435151a35a447984550d761b141b385f502aa08f4857807e838701d458480271bfe2c0486b881115ba3f3c50e815b0ff60fa4827916708b6115c546899082e723341ad819f0f52148c2bf8e67139e284431d415b80ea009c001860702e6056a0cec2e50a8a26544ff4173802e37c47048a1912aa2bb20adc017004e2c245808b0315ba47a4059890907ae099c132924314aa23c45ee890b07da26ba03ac023004e2da43a78b7727a22bc458380030c0e41ec0ad80230ff62da457893d1184616143a790d7102220c4583860700ea2c6c0b98e2d17fa2d2c01986d10e0e055435941738a4627cc421842d068a04ec69a80f702820a6203ac023148a01d479b893e82b7008c5b48c230b0a1d3c5bb90d7102229149b982ef16de242448590270a7a076420e819d124d03b62f48b4281bb0d4c60e40d7804603b2013c02701ba21fc04180d681bb008c01380a910fe457406e40ed9dde0cda06ec023066e008c0188eef0bd20bb45a54075884a3d0a033c02316364f840b940278046019c5248b6316ee009c0e880030c0e1b440028955213e2c745b88075148e20c457988f101da23ba06bc0171b19019e033802701ae1f7400185f503a21b4410b8afd13f203745c2876900ea070c6b4815b0899037606e8002842f413c52383328387197410b40d783a2009c03382850346000c2fa86d115fa27e406e80d702bd037652387dd0ce217746ae85f50da22bf44fc840d032603720d1c02316364f841a9841b16fe3aec1228457063a28044cf9175068d057e3ee8e8d0b1210343b5905514cd019e011802703a2000c0338b6126ba23c40118b61002e20c43688075000a2c4a033c0270006019c24980d78e0e1974368889080cf074403380d7171103b689e840481af000c2fa8831002e1da443e86f11b15019e01180030da217d40e88af127a22d2c250806720f6429c3c388cb22ba10642578dc700ea038c6b486310316070c39986b280cf008c71681d10942000c3688831034601d4011883109424f44001836700ce035a03ac87d0ae61bc403a84291232090a06bc02327a22cb46b784a106ce2914001915d16de1e0c41a84af01ae19d431880e307060d5c4da40d780462cb49e88af1148a0f9c56c863d0fe203b413187231ad60eca033c02300ce12bc3c1874d22ba21f407940678fb619c42ee8d5d06ea18c4029815f089203fa013c1d1004e019c523881a80cf009c06b8067004e0bc40e842178fba17f443e8dd9105e10349508ba3025a) (ReplayFast.packedGroup 6 0xde000809d0e0e17ec01b8a3904d22d9459b843100862c9c67c88f10d92251c8398ad315ae208c655404384d203d467c40378c6600040748043066e0b2c3ab841f04b624243d684ed11b600dc875441f883e009a021c00101d20fa404e80270eea112c2fd870720e606b49b28cf91712236c4c386bb0d8e1abc2a584650eae21ac81680431c99119656a860d05f234aa225c633268a4d1c218841f163e24246ba88db08ae249a20fc66514fd000607480270ec6211c103861b21ca00540008a3904d233e435d898715fa115418ac7bb0c010006013884701d2186c3b190e5002a07142178207013a107c135823b07ae3e6c46d852313aa0c5412d840f234a457c82385cd0a3e12c400081f104dd0c5601388470c361d8c10387e703e2306c18a441f8eea1fec423844b0ec6439420f444b94520194598441f908e186c00a870d083d07c64ba80150e1a07fc09281f0883f081c630898719f2115435d87bb0c02107a1eec5dd07b910be42382070ec61c1c2fd86b3067a1b5c567856b0c120b541b78a5d212d03a607481cb84c2114458440e9818603a404e80df054209ac11282ff0836175a06fd04f01be287457c8b0115ea2bec1fe845b151a23c46e18d0d01f5037e002904f162a28845878b0d06ba037c7cd88f10d9224e417c82f502de34ac0e588db130503a604e80270eea10bc82780e9143a2be45808af508b62a3462a88f10d8e110e68690eb0c1903a604e842f01d2110c002904f162a28845858b0d25f22c5c06f88f10eae1b1c41d87ad09da24e2221c09d085e03a40138847000a037c21cc6bb00d910be2fd8707054209ac112835308363c5c839826e81d302740748af915ea03d462a40e9813a03a220ec457145503a615180f521e901b62fd87070a261abc036856b0cb604c4314812e813b0274158875f0186110c21c40c38562199c0028558813b009c0408607013a2dac1308a4916122cbc21888f3000a2e2458e8587085e110c5a68b710632217441d864301d22a3446680c308c902760138081089610bc221832b013a2c0457d8af723d2367c581432b84d2096c11d83371b3e0b2a04ec44301020cac21786d10bea181c3ba84b726ca027420e84ba813b2c9c5b28ad315d640b467c8b890b0e190c0d4809c883b4824250826704ca01943ab886b1a5e243c20e44bba6ca2d145908b4715ca2b3476d843111b6115c6979239204e266a25bcd41210112861c4806486571b442fa8afd08860cac64f818b10ca1acc384801506ce2402195c7e90da217d457e85c914062a4c37987090326242400a884510d20caa225c0270102181c3ba84a1089628741508af515f6413c87a88f11c5a116c2418587151a0ba61748480889712ec22587fb096d12ee134825b0476089417f81a3081e370c71682451f3634241478406896f305c0028b1500ca2c3a250c6d1004e17d4383833088a3001458e444b800a2c545858b0f25f2367c58b43ed943a0de457c43e59506446417243ab83222a3c00f858c859f19ec52c8f4685931afc2f18d0306f10a8e1358005161907a635f8d0506f107461b385f31b4a35043b2887b109e29ba044c6dd00fd009e013808914b6009c15880050ccd02260e887a5004e0ac42da86670a9a00142ac800301121a145c4800f1066048c221408f801e2e22044c3670be619743938089021e1de404780150756377c1f341d1804e153437782b10b6a199c3af8005059e074434286510ab2000c22186f7171223cc362802d0c71070616482b080bb450c1ec836700060704234812503fe3c0c89a83ed03d20174102c8ab0e85070684b81c10852005410288270546408c53442058ede0812151cbad0c9906e62ee87f500a20f9410c8ed7172d06be34284430bd2153437b8651054606bc33881b88547487c3718791069a213416a8869118620ac41485d50ede15b20d7c685088617a437b83670ca20a8c0d781b999fa1a720d7c5dd21461d2c0d781b91ac21042151c44b08a2070400a82a30baa42ec6b4445186ce11a409281ff226a1d140f483ec8547425c00a84290baa1d2c4618741117a080415185bf0b9e39e2225c5dd10ae446c2e183e4888717d43688220859f009c167422195fa081c289860a83a3009c1588667000a156400185f30cba2e2400781d11b4a08840994439801e23c221bc65d0be6043c84b81c11746460c00a838b0b7a2f8a217c65d0be61b443838a1520e61abc075806c867f308434e402380460cfa213c0230c79100e011840282bb008c0ae40df8046037a0a7c023029d1096011861c83cb008c0f2441780462a9a207c023275d0bbe01182ee8077008c01d4409804648aa1fcc0230fc90eb601183ac87db008c84843db80464fda1ebc02327590f26011915c878f008c29d4393804649aa1c1c02326490dee0118f7e86ef008c87f437380461c7a1a5c023122d0d1e0119348866f008c9b9432980464cfa18ac02327a90bfe01193e085e3008c98d42ed8046337a16dc02314890b2e0118b6e8563008c34f42a180462c1a137c02315b109ae0118b3c84d3008c5b4426180462dda12dc023165908ee0118b4a8473008c228423380462d82113c02315e108960118b1a805b20fc4a64027804600b45b0802710fe1682013c02d15fe009c40d41c38bea1b44357402780461fec01681c316862d845b1802716b6)) (q (ReplayFast.packedGroup 6 0x425c9398827118200542de82a90a8d07ce5148a8919f22e2446d88e90d761b0c4188a8305ca2ce409d927303e62e8c3a14093804e0204000809304e709a4133ca81166d024e013806701260d9c0948c5d002a119c1dd82630676195c1c94093804e00040498135010205de54080f794522b8c21888f30d86236c5fe80f7042d042649b804904ce40c43da40dd945a0b2459840c394722cdc0f48b4480cf030c0e58067038a0004084827305b60a8413482ff06a636b468480dd06f6370c843820902ee29da139c1090002009c3ba82cf143a09cc58042cf800a04220acc0a10e26043c09884a48213019c000822515ea04240ac827701bf17cc32e810e80cf030c00080df04c20a8413482251b86421c0338bfd11b10ade3738be6848b3e6c27982b681bf207406f414d8fce25c206fc00101be053412282a396122c0457b8c2115f5091612282a3059b09a411d8c2104b50a8e0028277962a2c3c6108b0a829b00040138775029a287458482a116022bd4139c45b18aa2a343618175888618120a6c245000209cc16d8269044a0bfc1a9837702ea421c6e18ebb0d2605dc0a6852884e700040d68027049b17cc1668330835b00140acca2105922c3206fc0270eea02040d680df16120a8457a904f02b1037e0d680270102000412280df049308ec17f91b8848b114413041ad804e020400081ad05422bd46968af8845f1cd413041ad804e020400081ad04c22c74106cd2d167d06b6013866500020424002835301021f9c2ee826905fe09ac20d85e3048a120c1a081f30e86302c1658847212e192a084c0270102027694a82248003009c00087610fa2027412481ad02120284386819106ce010c3bc83ab215e08bc567820c8493027406140e98de63d1204ec02700021f443b0809d035a03a4084870d032209241178afd067a1b441c6424983221c340508027035a17741b4820d0d761b4c36b8acf06e623cc64f841905a2180419e824900a606ec441856e84931f441a68253190a37b43d1420d83221c343e8876115fa0dac30084a91c7a4ecc42382490375042607481ad0fa227e4084822f041a1b4436b8acf193e0a8c1a48014845f1f44117420d821227e41068314841f09dc96f420d8fa21d842ea8709041e1acc72b818b0fee01fa084c9f90fa21d842ee820d049a0422106c89306fd04262ee89f90fa21d840848053110638f416787f700fe062c226820d0d6504261b489f9021200544448e93108e327c42d85ca82134924384851104e6090a074c1ad0fa21d8408480e90e1a06441c0822f15fa0cf41c6c6d715810e060ff81910e1a177433f88e10e860dbc5438ace81d304244fc80e905460c521a4c349117e1cec460437f97a2180218ac9f90ec21f4455f42a3835a1f443b085d50e1208bc107824d8fee2b3a117cb9d0c01083e3b086b30d5e062c56040e98bba19fc47080e8841b1c242b740e98ec2224c07441ad8fa21d8438385fb19521c74074819115fa163436b887d108e1822074c7d10ec219dc52f409d839600040138775013a28741508af501d2413c22d81590c0e23c454690f51a1a068e2c3864282b3116c57d82a1143a2be41ae88f1151a0564686860c82b30a841068afb143a2be41fe835d19f626cc0cf8a630cda3cf2074c2a115ea009c3198ae7038a413c8b3845b09020c74515409d80021e94013809d01d20b6c11d822505fe068c20d8ebb16fe38b41a9824509060d0c50087f3122625fc0ac826f285a3794845822e82b304d408481f922ca09aa074c09d0002009c827815901d223c4418800521ea305c5878b0b158e261c7a48e2d08ba08b473b837f0bee23348b0852681d3413c0138369000a0fac07441598fa205640848005071a03a2084ce570bea1b4433a80cb0c563d248408109049905663e885dd06d219fc0ac88470ae606ec6428889069a0054567870d0f71056600280e994422c3458781ad162d027600080270fa21d842fd809d01d209bc11281a308360d4c1428f17202e09ac07186d10cba18aa074c001004e1d843e8809d0bf61c1c2498ae7021e04c432e865b0546142c0028ac702b22f9204ec5fb0cd232f496685528003009c07480010562199c047804386ce1d8c42382070c3643943bc8015215e1eec567860115f900de477880d0d76290a000c0e9013a009c0008b6b167e09845248b09086200dc5a68ec911ee33e447886bb0d92010c5b88757128e2a0c60589e1048201be27990090c82075c6078704808720c43ba87fb0ec6186c33990e50c1a158c2b5801505ce3434386807f08aa392412140378bf61c1c1308b090862292467c86bb0d66081c5b8875720e603d456d8b2f01e20e94037400181d202740008a1d15f20a84580803715f60ff44d9819f11b6298c1738433159e23c441d8d0d160611541038315044100de0008b01013a2be40748027085e47a458187570bf61c1c31982a1143a102c46d890b1212115422f836720e6249c00885a90b5a203440a87b7128e083c6664001813a009c0008037008628e41348b65166e2d1421881ad86ba23c441d8cfb122a261a021c04305b609ac11d82cb0eae49341aa83571c5a0302021c775008610c463081ad171233e446d84570b0e28cc5a3860d08ca33ec0b781351305010e5148b31167210c45c48cf9205a38b42c3864303520e041aa83570181) (ReplayFast.packedGroup 6 0x2302013c7610fa200364968885189a0f8448d4001832a0104032800d0002009c0338367010a02ac05683e7014246e422a81ee815b0d9c1fb87d10ec2322c13c8b791c520eec27281170c8102ae1fb823b15f62b3459886bf1a050216006804100ca000409a8085014309845548b08810b1e940138085013b08ec67182b91ccd02161f6843101ba2e24544859b0dee201c091407993f24a12033c04100ca00040e588c7035a0922020c02700ca00343e8876100f2019c1b3808508d202741f38449076a3c7c2688040813b02841b48e570fa21d8444f8c8b04f2087437381fd077607b47b44085804e00343b0806500f2019c51387d106d22e7c0d083671cae00044fc80150f924e7478485d504fe14243fb8f1f229201fc2238187020620c40708117074e104c20c808511e20982042c8f100f7473c11d4067804e00341b480650fa2395c3b08067113e322c3738869110e27e410e81fd10623da437988a912122e2413040678fa2019a03cc7d106d22e7c3b0867501962a4c7a489e31fee1fb407f81ff2269019e1b48761173e3fbc46b86831e3d0196013800d0fa201940338713015601e403d8a5107ce0dbc009c469002501ee03c8027001a01940338469102d01e6013800d0002019403380ab0fa21c4c056809d018629441f3807b00f220c46c682a104d609bc1a992c080f704c455c407981860f9c042813104fe04141da9357022a01ec03c84db04b21e8a061c22f0ec2322c43483ff121502b62ee86650a0a1a8494940ab8e26027c3e8876104fa19a40ff8127095619648a280ad00ae086c0b38abd153206fc102874480cf009c3e885410ec227e400a816317a2320c3378ddf0e5e009c3e8876100ce216c26d8f1e80cf009c3e887d9118101963e887610be619742fe80650e2619540ef812d1f8a1f443b08f49056e22c2032c7d10a822f4483087d10a822f444fc865d0bfa17cc3b080d301b202ac82186550e561fda006c001004e019c00682b10cce194402880c300ca15343428081067d030e3b182b10a1a0196540866a80a3023c15840238eae23bc406868b1c99003600080270eea003401180df0546019467c86bf0186014459f40df859a0982032c77500ca2dac5248b4d165e10c42f484ef11e623c436186c5181233f437c80df0a5215fc0488527078a27ec541894f02f1037e21883190d12253c30640658862019451c8b45164e33e447886c50246075454140658c0e1dd4028c43119f223c402886c30d8a3eac84388db11d227a44dc89d105ca01942e682f902760534590405188622a2467c8b890b362ff446d88e90d8625fc50782e48047003400080270eea1464040802316120a845808af915f61afc37b835d2372359c804845d08be0912011c08100462aa413040238102008c16d8269047609ac37b91b91f36100c484845d08be13cc3d3852904824932011c08104ce2a040408775166228a4671886b00c900463f385dd0cfe0f7442b805107b2171466990c700fe08042e0400d8002009c006871300220984584843111e61aec35f8b3f0be60cc2008c0010022037c0118a1d05422c0457b8af90d7e3c344798433047d008e06f800104e6037c008800d038a019c000802305b6096c13585e31e1a097c84388db11d214a4172842d01ee09bc334815881ef42dc411905e804704cc54080f70b8e008a099c09f0142009c3f48367026211a45c483b5077620c4138829d140e32943d140df81be0032078c58508661832008c027001a019c00080f100220f9c011c09f026211a410940118cca02043f385dd0e26027c0ff812721c61d0c32c8023029e004414f852f14b228fc3cf876705c103c6332802186ce043c098846925fe3c8a008ccd31736059a006c001004e00341308b09086223cc35d86bf049a2cfa006c067000200340088a1d05422c0457b88db00422be48bd8f0d0866085a010cb01004e17cc0108e871606242469786f309ca27b419840118002009c0088269086223cc35d86bf049a2cda008c0f1001a019c000802702ee0b6c12d822711b62ff4474897f002209ac786825f05ca10b41a2823509123b440fc401186ce04cc01083370596242c22a801082ef05dc544908705524d941648ae301ee2c7c212843111b62ff449b86c3247215fc274888e855333e40f9c6bb0499008632e85f3108e425c0f9842901563264010810282ef04d40998176847f236c10b41f38ec6425c5d641338cd217cc27a80cb06ce36647948129049a30d445c8ba3023f1cac39691d881e300340008027023e03c4139411f801a18cc0338001004e04cc16d825b210e236c5fe88e90a5225cc55b826f01e2047c13585e31e1a42dc17284b1085a090478b4133804e1dd455b8133210e4d941648acb163e10944ef84311712236c3618527042e26e44e8816f05f217340a6c23f070d04ce01380f18cba093437186e7113e21ec099400d80ce0fa400080270102003450e82a116022be4049c6bf0bc623cc4778433086a236c8438bfd042e15fc2c2857b18ce3aaa006c665004e02043f385dd00ce00040498273001a0f9c02985470a0213f400a8c15184d00360a68285010214643ba81f304d609bc16585e301e21d5c68188cf0d7a0d541ab861511b6421c5fe800d18d212343db41f3950217743f380810cca07ca0a6c6650fce17743b18847029a)))) (q (q (q (ReplayFast.packedGroup 6 0x11c3ba80c300ca28340208121026a049c40f8b0f26862c3471688db08161bfc531810388e6396c0b74065825a011c3ba8131020650847cd886b0eae0e24875870123962f041928523023a26cc4e78a330aaa2032020c0010bba1f9c3b1884700ca28fc17581cd0f3a132c03f824f0202180429089bb002a22cc0204133808e18cc0898131808e1dd4a1081030eae0e2487590d70ab9040e9ee8b17147a040a096c001008e17d422086d12852032c0968b6b165e2b6c5a684ef07962bcc024857d0a4a04242d285a3206904b600085f50da250a402384410196181c1e59365008e1dd40908b1527ca2bac9c0860501ee0a940d14121a6ca0484093c45b0205048656f8ac716162c3c71688db009213bc08acf9b080d044e2fd876300d1030e6308a2880d33464000404780d2011c16d8269044a0984119823b0e9e3aec5bf82490de60cdc025826b07ae493470280c2809700042fa86d1038615ac2b18c772441011e034804b16d629245a68b1d16c61d3c2108c551c62181469d8215008e3b2459f8e050d92303c01682e513ee11ac0c7404780962d8c5b5874f042a2c742108d3b0e1631547188069169a292402380590bd2302436289fb119e381423582e501ff0d6c2c740478002181c58e860510622dac3a782151c621aec5a68a490bea190ca14851303362a340d481a517ae2b6c22a814902860d04023811701fe2cbc2778049191e2bcc13183b081ff0004a1480ad0bba19c40bd877102ae428c8d888a50695012e0258b5b279628d458980f701fe485a081cc5501ee03fe30290eb01a73434055c5870c19012e0258a39162a4f94210848311e203dc01687f30901012e034874f179e085440880ab00962c3c9a18b0d081603ea055c74f102208545e780ab0097012c0698e2d115e03de22d8a8c81a7108422d841c81570004303874f21ae204410a8bcf227601a458780ab1c5a085c29488af0bea26f421a88f30d7606a45eb81a528522b1c0a489c9051e0a343c18cc10b21030e3a7926706b6067c92b8dc3018224d40b940ad800219c41714069818608cc134874f015a09ac130822505b6370c86b82ff16fe0cdc069924309720f6c07285e300a2381403488ce81cb1e3c07b80eb0dae35a2069c23304d22dfc19b90eb1d761d3c86b8dc304d6343406988e913d6237442140d3815208cc1348d0d106209ac16d86330f1e249c07b806d04de07d40e981d704b61aec0a38383176e0124466830304120fea061c0ad01862d6c5b18b13146a4f2c59a8c55151a1b1c0ba40c3815a030c5b58b3f14922c740698c551062005c35d86bf0f1e03ac03640c3815a030c51c8b1527ca2cdc2108c55151a1b1c4a08ebb16fe115c6178480818744ec5e780e50096030c00b804b2276030c41880f7104201b207bc5fb0cca043c50a8553212e140427e8b8d025d0396054874f21ae204410a8bcf227602b43198b0d0156085c48a840b0f1e243451583e308c208dc56381f503ae27144678143051602fc4ad40d38e9e3ac447786bf01871d3c10a88ef11e2490c215840509720b9461886e0815b02b40698233044e089406180cb000209bc32e85f304d21d3c13082db1832204486b80510a523aec5bf86f310d20cdc32986551ad213943d98265100a233c1ad82a7091604bc072893704b503963b88f5902f5034e00080ad179e17cc32e8c190c66043c06180cb01a62dac58e8b6315e62b6c3a78fcf18aa181438586bb0d8a1b0c4189097093a189c1f1806b095e27546118231100a233c1ad80a50916026427885cd1e962cbc0bd84d3026e0b4c2b6882a81a7032c0568bcf01ca10840698c5481cb2f3c58a8adf162644ec06ec8111f9e085a065c65d0be618cc36880cb093902b6056826904c20004119874f21ae08946e1865d0be6306406c82851732106417f823908ae120417380e481b300041288247243e1f5a069c60508b6120424186c50d8634341e287f281971c1c08793690d65030e000836314c902b614280ab08420ccc00083d306be17cc75288d71fe631dc394812f13ca03840d9823881572c545108b1d02b62c4a054c3710001023e36186c505ca238c04740a18a123fda047c99506410216369876310a2158c30d867280cb1b4c428859c800717ec3838acf000614aa02ec6f3006d014623191e08087508c3b940118ec229ea002cafd0a260052001c5fb0935000600080030f4a001433388e7077e0f04434888513f21c0c38b86610a9a42f4234827a800b000400183bd0786129c76f80a906ce048435c82ab15e9000e0008003006221fc0548083125a0f0c20086ed0ab20f043ab866121c21a142f48eee8007000400886670536019400886850cce0ac400083bf0e06000c028808f0cd61bbc158800503d2010c2ac405180a21fa442387631526280c3ce819701fe094c93e40038022199c00083bf0e060194342854d000616d4050869d0dd2004403280010cce0efc3818003014219d4158875f000a15640d781c100b900460008113010a2c240328afb1602000409a8edf079a02ac0088af709de04fc03386ff11b60a1a055c001079a3b7c09a80851612019457d8b0100062bfc0508af709de04fc03386ff10220a1a050c67507ba1fd410c86e7037102161e1800080cf04fc19a4065800201943338a4b00a101960008a3707860572020c847212e) (ReplayFast.packedGroup 6 0xbfc1128033004e09ac24983d7092608ec716823305b60fac16583c924ae20b2013c11f0065001e0198007004e05f40c78097028e23ba04bc033000e20c41f784af000200cc04b8007031e05f43e8871b0ec20d7c03490610bbe028a0c4c189000106661dc8000831f0004003809702fa00cc0c4c7d10e3618040c3c76100d105f6000800700661f440a68e5700fe04340be800111e210640bf8c9c82fb0004019800710623d241278c9c82ef178407d4161800217d46738b83011218ba099c7d1029a19ec6098310800f00cc0d88007012e04cc09dc01711e238742108b130ea211b2099c133000e005c47786c50c0623c470e8605163a02f421983e48267001c00b88f11c3a2a2c3018b8f0c0e1d4406d40ff8f2a3ad2047c0010be64c7432e86270a2a1b8c2b8400782661fec04b80330f4a21fc0be80070276016a003c17d10fe04cc3fd8097000e292458e8b63165e2d3462a84210c0a17a441f8e05011e1d4c25984e720361a2c24c408f8d8a1b0c17280ff011d001e43f8097026605f40b087fb00661e940038c5500a21aec36180d30dea4d940918b4315ca116c2108176800f2c2c0038b0e82fb21fc099809702fa06141068133012e05f40c286050ff600cc3d28c5500a21afc47691cb08b63aec24085b1063a157a0c2cb0b161a0e84589417d812e00cc0bcc0010be621f43b4865d0e4e30640878d6902a6142c556851482ef31b43ef895680b72cfc3ca805b169905d658f8b3f000e2cc20b3c8b7000104ce04b816102ce04cc4188d6911e2000420c819b08422c2c5868b1308da2b7c6438305219e3d943a98c6f158d04ce019887d0266025c1564133800200cc04b816710fa1da42fd813324da12b471a4133800204cc0194173800217e4679827f190203f49ab41678066058e2fa815682c3291c01941338ed21bc471a40a38266028a0aec0010faa1d840ab860104fe093c88488190e29055e6298000829f219411c40f3800218041238bda812f000401980f30dd6025a0a6c0010ec24972051c61126b5027e051809f0d0d052e0c487f8828f1afc9ac413b824604cc49e41318002487c0cc807e81e700042ee80330fb62fb4096811f0262014c0798761130a497471e888300f2224c03f856f013e0d3c09b83f7026623bc41883ef118212bc434861123962cfa09bcacf0e1a0612079c033023e2fb4079801711e238749fa80c30c0a2c345878593162503ce08f812d17da1da443e83eb026623bc41880f282671afc3a38b3e82630004019835f0bba1f6c00e867f07aa01e4224809f03fe141c0928e2102d21d0c07e86bb09fe23846ec8a8a823f0004096835f0bba1f6c338811f00a60dd43c583a3025e487c30f86251a6e48cc46b87c1118104be000867106be17743ed80ad0eda09fc5e8900f189e1d0c1f08e32825b000413c83d302c1026600085dd0fb619c46ae835f0ed2276403c827f015a065c04c89bb243e35a469b8c84823f00041b4835f0fb60aec08f412790d23c2208fc10b07aa112453640f7861e000207ad2bb0c41034e000867502162f54a14863105e2127c26e4033832a00ca049c26b0bc6302a030c4ef18120182032d2e9000101862d98108808f0de4565403380ca018413082ff044a011c019826104d646e411d85e304d20b6c0498227210e43ac0288dc316fe0b2c293857f10d2211c069825b1e1a279c2418481068a23f417240d380021d8c1af87e70bba28fc175879d1182132c127834f065a04bc197403380ca0184130822504d2011c00083cb044e3f8411d80330cc609bc84380511b863aec37984170102194c12d84e5126d0196030826105fe08940238065000209ac13082690126089c8758dc316fe31b41658869108e1d8c08986f1104e08ec2b18e2d0082096c20784db234a24dc8a980b91289024e0008a0d066e2dfa032c06104c20bfc11280470002098413483cb044e43ac6e18c6d0596211c3b181131a9608ec12d840f1c5a078c49b826e80c30194023806116d62c74210848500021084524877507962bcc62a86c30d8a18140f1808115b62cbc024813300c618341e2831910ba15fa031c34505f20a62030c065008e018458a842100c645ec59b40639fc231540f98b4480c30194030809300c501be62e8c8080c7018c000806100ca011c1e5806f0127116c07b860518aa421c87580511b8634342c3933c80df019451092f9162e2b7c011883b107244dc10b406180ca011c3ba87fb00c2018c22d842101ee45ec3028c551452034a031c0651442024c5864061808e1fec0328775210e2ff446d852313e601bc093860500c2018c420406f8002211c3b18d4b141a09dc56f8b0b0be6198c5638049080e139432e810f0716306412690971746047c64c4065808e04b40328b1d08422cfc5248b6b02622dc43ab80f51d922d3447886b11506278403786e081eb2dc42108a490f1e2b6c47886b118aa2a0c07a8b2f026621740be413388b21faa098c00108422cfc5248b6b0eea1fec0898a0d00823b245a68af3165e23c462a88090b0e1b2408b860d1a1a0d1417c845505263404131814b15b5048600088470ec61bc4413836511ae1804127915320261e72032c12d008e019451c8b1527ca2cdc2108121168a0d7424180f71c5a0ba2090c4211472044c5b288f101ee2a0c4858457114101960008133025a)) (q (ReplayFast.packedGroup 6 0x4d40038361016a05f40c7818483471afc050418f8002001c1b080b5026a1e640b480ae830b29241bc8b3e8143178c050415d82ba09840be8007000a1e3c0b4832a82fb0abc000417b96ba2c945a18e2d086617848b089f082e7180c59a88ff01b5006e2ed8742800b00041b0837d040e053c5678601003600142b18a9a82cf1c1c42a415d8002001c1b080b5050a1e3c157815d02d2059c07f416980020f7c3ee8e95253600741d3415f95fa27e40af41678152005c4788a8b035637c499d808b1d621e0410a8cef186225245948b270416302a0aec00106fa081c039852103e1053e0008207029d01ce000824700e5053e16e8a9d0ee245c4425872482770004003820718d61154234890d002a1bcc01a41338d7608f2003c195000d0286308802b06f10256000809511e101d62f9865d193100e609d8000800f000401c8007077a0d7c099814b260e007403a87d1029a37840a780570142373433b83a703fe07ec0b28c9f00fe03f426783ee814300043e88de106be221c9a78f0901420ed20a7c0010fa2378400e85dd0cfe01e447081ff0277049407e816880eb000400383bd007204cc0a59307013e032c00e81350f1a0d7c0a7805700ea04ec43e80331b9a00fc0ff812503f60edc0b28d6904fe1bc407e403380020d7c9a787090ad20ecc9318032829f000400e835f077a1f6c33f889300f211246e681ff024a11540b480fd09fe372c3e3414b80020d7c3ee812d04f24a8c94d934f209a07ac227801d240d04ce000835f0072001c1de80d3260e3c6419c8cf3269e388413f8f230252312c0b940d38c7e000203ac0390f4a0614061807506f22cc458f8b3502ea07544a083e48083089c1e8826e8073001c1de8039260e1e3402d9255013e032c00383bd260e034c49d8133026a32347cd83cd11b62b8c0ae837915c200043f385dd0cfe38f4020925d284201fc3798a1681a7001c0998c8d01a504ce1e68aea81a7001c7cd83cd1c5a236c56f8ae315d215fc30289b30059027e000835f02162f54532867503c629b4178830d0812086c93e807f01a617d410085dd07661d0c04f8e2080b700041af8363067217e4094866926de0e5c5d1847503c21e4c32a8659020e0bc40ac853105da192201cc00106be001c1de8285007209a413083cf04de02d41578799029e09ac12d823b081e08cc7cd813f23521d3c5054039800e04cc01c805b028e393c0008007077a052c50682550d6a3d749c9414b800e0f3c0618ac7159a2b4456589410295016e000803902660a1400383bd026a0abc02d814f80020d7c09cc2fd00c9016e0a78139015e016a0a7c0a901862c545b58b5b164e2cdc5a293e508422dfc4a083050bc233ec4d98e2d1d4238141488323221504e609c8b4d16c62cbc7648b3f09de46943a78cfd181e1a241a8413991b604e459a8b43164a33ec0ae41398152236c00383bd0e9e44ec86b813908b6108475d814f02ba2cc4515840b097e074c22983f482bb38b4185414f8fbe030c58f8b21029726cc71688ae827300045869343161612fc0ee4039800204cc1af8007077a1e640a587e900ca380412a8e3f1aa600e43b2887b05e20d1c0de82750272281c03f8bdf269e350c29782bc8297000400387991c9e04cc0a58bcf079e011a0a5c0010152001c3cc81470c660a140a5879b02760f3c48288db158e22743a784bf060a3aec22d8421081635d4229892703a60fd20a5c0e50cca1ad49bc8a1482670004003835f016a393c0a383bd024e04cc1e786f48267000400383bd024e0d7c05a82850da202c4099879a828f0f3c5694133800e0f3c46d8acd1c5a0c6a058c00101620d7c05a867105c63064138824702f60d341594127800202c41af80b50cba043c60c80d9072e08e41a682b304e209d41b640cb879a089a057c0c306f219f459b40a7921a029c37b8b30812f2bcc1e88ada81172f3c53580da80a300040578c5c80670cf435781b51cf1001e01981b1000d009e0458327177a07e2003c00704c200cc01387d100a2025c000800700661d8468c8b9f0e363c8c12440978066009c0288189000204cc3e8814d1cae17d403f810d0dba18bc268814b04fe05fc66e923f0e2901460008033004e001c13082ff00a246e411d835f0db5014600380270066098411287d1029a1d8471e807f02ba01e409b8b7f0946049a013c00704c2089416d80330f4a08cc17f802704b62dfc75d8869012e09ac1ed80cb1e1a01442f188a3176e500416589130d1a1da4193831d06463a3424083fb044e0bcc46583a919dd032e0198007044a098417f8233004e096c04b826b1d762dfc16d80cb04760f5c7168f7301c6051c1658d331059051e000800704c208ec716822516fe096c17f80330f4a1fec0b38913044e0d0c7b69031090208b4024841904de0f541cf40cb800221a412d86330f1e09bc02a80a3044e1f741e9858925464a6c107891d03d64a82051c049098e40c451540978002001c1128261004e3aec3798033012e09242f9865d0716142c98e8514812f000400382250466096c75d86f30bea012c36883c92852015400080070bea1b44a14826f044a2dfc165887305fe31b475d82db0066032c11d8e2d0afe025c1138049126e34a431a8e05104a233a04bc0010fba0c3c1e982bd029d009e003826105fe00cc01391b917da08ea013c00704c2) (ReplayFast.packedGroup 6 0xe14000425397be0002128cb83000103360668000849f1f14000424b8e520002124ce010001091e16c8000848b1ce400042418736000211fc3390001007600e8000847b145400042399b6a000211bc471000108d65068000845f0b8c000409b81360002112cb7b0001088e5df800082ff05fc00042218d22000205ac0b5000108764db8000843711dc00042198f7e000210ac9310001084e5ea8000841f1e64000410182020002106ca65000103f607e8000840b17e400041fd9832000205dc0a9017507ee61f800083f31c6c00041f383f600020f8c0a9129107be71f800083db141c00041eb8fc600020f4c55b0001078e1be800083c30c4c00041df8b7200020eed4290001075690c800083a74a8c00041cda2e200020e5cda7000107168be8000838702a44d241c18152258a0d8c0a912c906be05489a6821b0434000410b821600020d2c35f0001068e1cb8000831f0e440004185873a00020bdc39f000105ae1cc800082a30d840004139887a0002083c43f0001040e1c78000814f095c00040a1849e0002042c255000101ee1238000809b0f4c000403d87aa000201ac007006a04e4026803d04c202841668001007a001c1b08035020602bc050826b009a178c334805704c20c1c03d89b710b6038c79c9152809b000401a800700be02143b087d1009a49740834085800200f41308007006a00ec3c7832b010a0c1a01ec001006a04d40538a49007a0de40f18b3e807b000405380a1006a001c02f803d16d61f440a681078e36041a01ec001000e0d8401a81030142029c5978af30002017c59f8007060e1e3c0428b4d16e235fc8d2913710ba00f2083c107159e18041f781b315621fe2053c007006a029c09cc0010fa21d841b083d5060e378c42d818f0fd902be000866902163f1c2f984f509b232b2053c001014e02840038361006a040c09a83d505fa0c1c0f1885b015e26dc1b18cf31e32004c9a9822308aa3ed40d193aa814f00040508007006a029c3b087d124ba041c7a483ef049e017c5678601273206cc3fc844d14a5041e0008847193e10fc0c5810702fe42b2053c0010142001c1b08035020604e405340c382a20002053c00100be030c09a8007060e0214053890b275614e420583cd054a05ac0bacb4501aa17840cf416b90ee05dc76d40a78186117c06a9209079a029a06acb45166e2d942f08c6501a9029e22f845d0186057420580a702d32c8476d8b4712122174493415d963e2cc443193470c6d05460a786011b9104e601a85fb00020bf4034410380020f7c09c40cb8002211c3b190e505d63c3a026c7e70ec205340268acf0365029e67d810302ed028601a803b000d013600087e71c7a49748b8807f0316041c0bf81508077000417e8e3d060d00d60ae8035044e0984050803b00ae09ac12d83db046604d40268bfd075a038c03d8669047633ec8dc86f7239e11747d88944809b09ac3c783d704762edca00804c807700d4050823302ba032c113803b04c1013616d80070d7606cc1658d330256111201dc51904d604d400383e9035a01bc13483d70476236c3a78c65033e149c2949257119e252c026803b014e473c0628944807702a411d826b05b600ec6b380bf09720a9c4b1820b0529029e13488db0afe26ac4cb800707d21aec36681b30356069416583370912409c5f48a308143000401a815d04c2042c05080570cea017c03dc00107aa05ac08b812900f502860278006811b2cdc5fe81ae80bf000436885f5285100d601a815d02d205ec02f8b63165e0e8459f405f800205ec09a8007030a029c3d280a111e62cd420c805f1bba02340ba40a7800205ec1ea800706c2029c1b18d79072d0616000817b07aa001c1b086bf0d8a1b0c06e8a29166a1e943ef82e5017a05d467981290672004c13f8ed5140d05ee00083d5000e0d84085867514ca2f545368ab5061a10648b8921f0c62408c2cc8aab066505a600083d502ba00d4003878f036204c43ca8b3f1d9203fc30886bb036504c6061800702621aec0d9801711e205cc0bd8001083230c4352822d05ee0e7c07190cf16422ca467d819f13e1022e098808b037d04c60e080068117001c35d81b3002e4cec6f888f119de022a01ac03502ba04d400381ad009e01bc0c280a7826a03742b3837911e6029c59a8b370866117c0d7406f80020f541b08cf31e3204a4009806e81bb1afc3618a2915c62cd406e8b36809f00045328bd5061a10fc0984035800e05a428c815d0f1e06b45e781bf16c62bcc59f8ec9169a2dac205804f0e9e3f3c0358461181e273c4ce81c3040e053c0f886010e1200d20e1cb631f9e1d3c00383e9002e2dc475a8781226e407c11889fe837f001c0df81c191e62a2c20c8207029e25d4300813a837f2f3c00386bb0366005c47881ab02e61b1c0df81b99be22d6c5ae8433037106fe05480171be22f3c00383e90f0230c43bf82150dbe12e41f1820b138a0a5c06281bd19f638b48d488af09f106f65a38b450373435c53941b5906206ec00b41ad835a00020d9c14f0c0208820d8c0010216001c1b083d517aa29b420c814f066506be21a88ae835b1f6c00e8079031f11a428341698002042c2fa8679087618b436e86d9099201fc90c824b03261f8a0aec00702ba063c130817d00020d8405a826b0bc61e640b4823b0dee0ca20c7c00102ba))) (q (q (ReplayFast.packedGroup 6 0x25c3a88ead095e12e450482b50a060a2204bc03515aa2bb45a3817719f611741a1890b090e40c409e81412352440430a408d804e005c01a8003008e180c54588f102e61b1c0d5802b08660b944ca83c513a61aec249816701fe152c0388ad115d22d745928f990c1e4a244e481c908f6286a038c035000e0fa4352805d0ea2204c5ee820919fd017656a8aed0f9a2ca2015c0270006011c54586bb000e00ac07f805d009a04c202ec7dd0bf61c1c0b38afd12a227e42068242808f009c00b80030f4a00d402388ef0c0623c40d5808d0d86025c06a843305ca01745798b6315b62cbc5a68b711d6a17a47eb84b323a608c4052898b00e1035604b8027002e23bc35d80030be6197431384af1d6a034682182250cba17cc0fe8727006a001c087815316fa0054101850b1daa08a4233823d150a38ca04bc027002e00d402388ef0d76014c0018671074604ba046c027002e23bc35d8003000e022e2fa80691ce608943b5819310a5017605e8123168d011e00187dd004e005c478841901ed00ae0968002804f000c3d280350ff6022c02e930726ca02340158047167e2cd457181230fbe2ff459881b7163e01248f7809711de23c436183c507c626044b680bb08f611fc48580271225025e41e8049005a0f8c4e9896d1f3202ec3be8d0108fa1fca045c007000621f401a800500ba014c045809582a200a43b482390f7a3542045c76910fa2eb490f8671015a0e8c0c6405d948e000a002c007000a01ea021c1910fb6492451286a909fe064a014c7690be639cc11c400384e6000c00b804300ba00a406888ee805301740018df1002e010c01a800702a20fa430381a711de23c43c086c30d8a1064219822d00520b941f181850efe26f4071808b15e62dac56d8b71046244dc402819d0dbe002406292890985022e04a80bd16c901760018df1002e010c01a8097260e23bc478843303562f3c02e808b167e2bcc5b58adb0cbe2dc47648b4d0d8e44dc3078c0f078a0e542bf408b80ba025c0df8519011501760018017012e00d42fd805d11de1aec4788df10e0e03ac0b98cef1652191c01b4097800637c400b86070bea23bc4788bcf01b601766f8801716b62d8c5ae931300ba393202cc0eb1131000e3fd8043006a0164001808d07ee025c0158a2915962cd459b8ae3166244ec0688316812f00d40218b3f15e62d8c5248b6b15b6025c5a686bf1ace355c3a784c1097203bc07380a50f0215e48878c09005a15fa046c0070113081c0d98089159d000e02c87fb00862f3c00180d111de23cc17d802b167e023459a40d181ba2e92001c007040e000c044c13905aa4e8a02cc00700b2010c03d87fb006a4c1c0638bcf00a6054406b88ef11e620c417d8419086a03543388089243e0b542718989082a1d34468876f0ee2092c10a888102e20344116882b0c5a152c25786990f0603b206ac03500c2035404a85850b023a9a06bc00700b2010c03d87fb006a4c1c0638bcf00a61aec36180d50ce21774117808905ba212c6b481cd1d321744456874a81ab018446d82170fbe2d0c6108b24819b0bd417c8d0080c300d45798adb169a0184597409597fa22ba044c6710bba08bc2149097114e2b0a03dc1510bea055410381cd27462ad41274059800e17cc02c806b8cba07f42f98007006a019e0a88ff3019a3a9411e40598be605440aa8207039a24049d1858b05aa0222021c27300b100ae2f186bf000e0fa44798611086a10cc015917911de1614035846f139e25f489c848f0085016604a8df1002e0164142803500f623c45e78a8b00ce06ac35f86c7086601ac4e780d7037203543bf84b90f021ad415a820903e1035e76480d716c5035604a801700b201ec4788285179e019c2198a8b0d8e37c40dc81bd02b638b406a40d78f0209c4467407b812a005c02c8285006a001c0a8804d0026424c00a88f108322f3c54580670d761afc2fd87190d5e1acc2b28111032601ec0bd409580b202545e787fb050a019c0028035179e001c1f483f70d7e45e48bd80c7008e102c219861111de039c2c289590c1a01ac237800b22be1ddc4e7897d0ee616b406b4067806a019c5654095812a01641428035000e05440268bcf008e019c8bc917b01c610640b54067967e2cd40338b3681af155c29a4095800e081c2fd8151009a004c4ba80d70029016613982451be2099c02c800702a201340f0827b012a3cd2122c00703c601640a8804d243e23c420c816b021a09146b4807f099a15845c5426784ce09ce041800684cf016413a8df104ce069c0268272834f37c45b18b5d2626069a139c00702a20252133c0071be217cc02c8151009a424c38c8095192e2d74989803680b3005c43f805880cf0f3c0ad405984e6005c01a800703c601641de82751c9e051c1e78acd0dee019c13d879a80b309cc00b87fb04ee0164063cb4502462daa02cc27304ee2f3c00b800703c61fec3038285006a0fa413e8b4d16c62b6c2f4883f107a1d3c02c8c090b66233c4fd80c708d62a3401683e304ce15fc4de84c309de1a2213ec04d050a056c5a18c21164a09ee90f80b084ef005c13ac437000d09ce00b8005800a001a138c20b03e107b636c86dd03aa029c03f41c788d207b201ac007010600d2000c363000102a605481c684cf02a4229425f8a6e000212cca410001095e8a9800084ab) (ReplayFast.packedGroup 6 0x180409d8419039a04cc479402b8a4e15fc54188ef11e21b1c42f400b8046000c00f802b006a2b6c2058b7116d61d5c3038a490c66001c1f480290d7e178c8bc88ef03d2302c0738a83128e01340e089c115e6002c105915f04224a1c2d3402b8c0e000c003802900061dd435f85e322f634442e982fb081638542c2802b0c1900a60a885fb030235043b2887b032603840808c9f0052091c0c786a312022a5a014c22104a6335c3fc4013908e004a011c003006a001c0a88029008e008c59b8b3f14522cc49a293471672057446d83891a5e3e6c7168ce317821f9c110826309ca1774291805315c6150c4e782a70996345c05c82bf0ece02841154023800e000c02e8047005200d40438075010201c49b291ef17fa008c5758b65168a2c9c49484eb009201da011c8db241201cc4358022810f001c001805d008e00a401a8b6b15b62bcc5b88b4d17f2020459784ef0afa042203ac5f5000e000c02e8047005200d4040807100ea2bac5b28b45164e24a4716804900ee21c437f890880ef00d49b2809108e6149c4c9896f04da01dc54680bb150611fc478407788f211f44798149035202ea03ac00707d2236c90480731c9a1d5c1c48d2f21d621ac37990d704ca117c3d8803702d2265c4d4883b09e60b1c68b407396522d1c02484ef027e0452038cad315aa2b3499c8ac880d717cc32e81fd00e9017604287e904aa2a7c64f810d03a9011e0148003000e011c59b8b3f14524d149a38b3912121eb437984e503b606048f78022808f000c01a80070be60204022c65d0089008e46d8a33004501160fe824d193e01d437180a703aa3fec1284029800600a40228763108e00d40038b37167e2b2c59888db1f36011c04440458052000c3b18847046a1fec3ba8035000e352c9b280c323de031c030908717fa236c239896f008a011c5728b210092042405d805d121611ec47888f3019a02aa02ec05d11b61eac4838bbd054a11fc10b86c311e50176484890d0f5611f45de4047800e0fa467191b9239e17a437b886902323f9c4464045806a2b346108ac88053000c00fc847000e004e3b181131b4a3c8c07c801f04ae0fcc6e7400583da18ba001c0070106000c119800504d600d41378013059634cc16d8045044e04ac02e82e501de00a42f1804680bb0174035800304c200141358013059624a411988a10a4e242437f888b04762fb412d4029806a01140298003044e01ac00983c9000a09ac13783cf0466001c0a88f9503ee03bc024814304b6045c3ed84930bba08ec1eb8029220a50041a0828f08aa12bc3c08a0910622abc1dd405d80060114113806b006a09bc1e7826117fa117c716890b121a08ec051849304b50116035800304c20014135803504de004c1658929046634cc1e483cf05b6001c1f4828500ba31b4486804500e2149c4cf82e503ee02da038c2db03ea075c99980a880d7000c130800504d600d41378013059624a41198d3307920b6c00383e904d20bbc19b838921ae393487587b103b2265c035812b204e1e2418f875d01de28c45e9868b0c2501ae001800500260f24130826921ae0b2c4948e4d21d60764048899305de1ec44d48389066e276c04983f0808f1b04309402983ee440c24440138ff6000c002826b006a09bc1e7826104660b6c00380890bc62374009812304d208ec3b4887d036e096c1ed94010052089c7f68f9909ca274c3e78a23078900a60018013148e09a2009c003000a09ac01a826f0466001c04488dd0bc609845fe87fb079e0fa43a7881121ae0244291857f119e264c4e389cf005208ec00982270516070c2f18009017e031406485570c260eb40a1869b0d7619942ee80e88053001c1f491b906b2473a009c285000e0544026909300e6276c0098ba31e46323c84b801509ca1754248865a800b001c04180350006011c01487a5000a0b2c119800702a20fa41308bfd00d6089c038823b0bd21bdc8dc8ee11cca474c63284df04ba115408b80c50a4612541dd81c3138e13e413182310a32109a038c00304c200a4393865d0be6001c07a810f01a227e400a921f0502119c3cb406b84c21f7402e91b9121608ec20b88690cde073c206823c80bb11540e940478052001400386d1011500a600280070052020c0018261066e242437986f70476105c4bc82ee8053000c134800507920b2c119800707d200c41308337121202cc40882ef21ae43ac0ec8086800b005c002800310fe09843fd8233000e0fa4134874f1022435c5fe857f08e626a40148227008e08ec2f486f72372473c46780c5035e259c44682310aee0f1a023c5f300d500a643f800504c2001c0f1921f04ea08ec06f86f7178602b2013c25f2085000e1398002802f001c0a880290ed200d411c82dd04fe0b14400807702062622001c027002e011c4788603151606ac00186c30d7e10cc59f8b39005702f41724003804e005c02388f1151606ac301802b02e61b1c21983c505ca274c4ca8ce9011a000c07f80a5006a01740388ead203e125c39b4003811a009c00b80350006011c3018a8b11e205cc36381ab000e0fa4015843305ca4c1c029809716c62d345b88eb51d92474c7eb84af041606c450480c5043d025e00b88f108662a2c36381ab0c06000c04b80a596ba146c5a140978a3223c421982e519d20f144e1803500a6001c20c87a51862)) (q (ReplayFast.packedGroup 6 0x12010c0010186007e001854d0ab20aac0018559003e008c0908000803f000c2a6855916fe006e001854d000e1a14000865110d221e43b18847046a209c6a587030ac61a740b084ef095e017c7f68660800f000402d80890052000402d805d03a100060018001000e194400186850a9a338c00185b50a9a00443ef887510ee006c47788f3086a007a00dc011002e1b1436183c50006006c342401f8006004400b8685005a006e716857e800f000c328854d0002001c01780890dda1a147168f9b003e006c2bf401f80060044335801f1516004400b86c70d920f1200fc01100061f7c2da401b88ba43aa003c003005e19442da854d000e01ec37693870022000c43c800f0dda17d4328874f006d001e00180010d0a00bc32885b50a9a02243688879000601340588d550d39000600186510b6a153401a80070e060004335801700221d3c35f8eb1260a3f3c020895e8003004400185b50a9a19440038703260a3f3c01a8001005e19742f981fd000619442a6801b0dda008400f86fd1c9900865458010803f004400b86c50d860f142bf86fb1c99006e2f98066800f00d4000802f000e19742f981fd01b2013401081e121260714101921f1746006a003c007003d01063e18010800f19940a8804d0042424c003401f8006004433586bf0bc6007c2da40358022000c01786510b6a1d3c2a687070bf60224376800f10f200da000c003005e153410780030cd20544328806f007a08fc0948205043a000402b8ba302da196471481a3040213940f28d2f0dd900be001854d0ab2116c01786852372000c01780410e06156401185b50a9a014401a866a805f000c00880470ca201043818559084200bc335917b00b7000c2ac802301ca0164418806100d901663028010805f000c2da854d005e0fe400b8011260a3f3c36286c312bd011e00180410e0616d401e8047013e19ac028c0030ab20fe40018011002e19443a7854d1d621a149828fcf0d920f1403187010dfe15fa023c03d00b501060018041008e01442ac802300b2018c379800300c2013407981a50a261abc359856b1b2a0194160801480cb01340f382df13f9018e0018ebb0a99018635d83f880b3000c008804100a2156401180e50c0a3154418843880a30044001804b8cd634b42ac404780060104335854d0ab2194410786850006178409a828502fa1a742778f9b1d761c0400185b50e9e282c3204041800615642a6845b0082011c024d1b90d09011e02681268083000c2ac80230a9a00d675d86f3009500be368865d00b10096085821b016a19d40ee927d020a18b401782228047000c180854c803f000c1d7401780061bba008c0030561002e3b28e9e800b17d40024009821a086464f81fa800f014400a4003800e020c004800b0022000c130800700c202743e8815115ce11a43274009801609a41308003002209ac01a826f11b6001c1f4801705960cdc3ab83891a5e43ac86b845f0122148c2948993138e007c2f18ce3181608440e089db0012039c062928909ed007e005826100060044135803504de09a400b82cb21d6117c46d875721ae02444c98e4d1a5e1ec44d484e507120cdc16d800700520fc411d83d706560a1481387e70bba03040a280e71e71005e1308007046a007c11d808919c60b3443487e70bba032a008c00b0046005c165803500060664020800700220984494892112d20da412d826f044e012430381510fa2395c0a681cd00fe066c08680bb030a08b40358299047611f48dc40238046002c13482610006009416583370eae020412d8c2104761eb4484824d09ca1bcc4f640258046002c003800300ba089c1348261006a09bc16d8763108e007c6a5823b081e1bdc4014023800e000c02e800b04c2030c0e880810655002e0018035000e054400583bd0046026c98340238046002c01a8e4f028e000c1de800702a200d498380850396019411a8f030d6a115487540238016000c01a800700ba4c1a005c063008e009401a800300164d943ba91ef00462cfc35f88ef1c2a20c4551402380e2008c59c4063808e009401a800300164d941b48761006a001c0a887d100ba395c0a681cd00fe04340c2822d00c62b6c5798b2f250e098c55e87cb13f238a40c1841080c71f440a68e5700fe066c3d2806300e302f41f28a830969018e091806b168d011e0058003008e000c00380618fa21d840a881870c02028413f81f91a9e2f9c02187c9020e38a420840478022001a012c00300160094015c1990ec21f4443e8985147e16dc3e34025802e002a011c6bf22f634440788e148017011c011803500163184303800300c22dac56d8b71169a3b242058bf900c600ac887802480c744dc18c8af308320922012c007006a2b6c001815103ea046c0128395090646a48d280e30832139459781ef02fe06143f385dd04b20514265819280c33184303806102ea24a4205875721d6435c22f802a80c3102c01a8c610c0e000c3ba8ad516ca2d1c46d8f9b0bc20d740cf80fb0a4e10cc0b789b911e2343422a806115da03340318141027a18548d484f30989018601a800702a2021402681cb0769011e0238003046a008c005800716d6022403086bf0fce4e3c70a40478ff6008c0058c610816011c35f917b1a22031c8438bfd1c2a0bec46d85270b0a0b92023c003108e001c3b190e5029e) (q (ReplayFast.packedGroup 5 0x15340028199005601e444981370012128c6f680531411002e0028001000e1f4400981f91e46061a003c00b000e00560088003000a3444335401397da0002005c01100060014000807d148e06d43908003002200143358ceb000f000c00280190586000c00280310a9a006c342866b1c5a006437685b5000e286c00880170fbe102c08e82e4800f000c008801708aa0014018854d0002004c00d866b000e00640058559001e1bb42da87df11e22a2c08e891508321aec2cf8989192a2acc55a80430502005200cc0030022006c000808907d6156447c800110fa0ab2003c03100021f740968279000e013400c805523da2b3c0af401b8006001400084930d3a17ec2da866b00361bb400786168037055c000401380061e3c00280130586000400e803d034a00c443e8a47011200cc02b8dcd007e04940ff81f302ca0edc6b4827f0de203f2009c00300621534004c00300021f6c0d2867f007a00740d6844900f215640ff803916fe13fc6394005800200143b087d106d22e7c0344005832a000c009854d00020014342800914e21cc471940098012065c6d280030022002400081970342003c37685b5044a367400181970b6a18bc2578eac800b00140008013001205440bc801a800b000c00880050b6a000409686710132014c1d186ed1b3a04ba009c0090026000200dc5f3011e009c46b86e318e1004e2fa816314f639cc04582250ed61b6436e819303d601fa004c0030a9a156400087a500121a1400587fb0246058a005c70b002100260018001023e15640bc800f00b1001e000804d01a6052a002c195000616d400280030cea042c000804f042608340e381cd045a27e437180950c62003c2578786800b0014000803d0482027a002c0030022086c01281dd001e14ca000c195000619442a68001000a0024003866b00161a1437b82d70006004c211869c802708d43f385dd019621a4671400b8006004400280070cd6002c0078d10801700240098000800f000c002854d000e21e406780010102002405785f30089001e0018009000200142a680070d0a1bdc6b180030d0a1d8c5d6921f14e208da004c0030022001402580030ab215340048b7e800f00043b188471a9619740038159212d00260018559000a153422d80490006153443c8869000f0004423806b014e0a0c0828f4d0ec609343128fff03090016001854d0ca2001c342801f01121bb443c87570612000c0008007003e0014044854d10f2088401d80091ad6073464a818b0222077c03f40098bba1f9c42d86d309aa002c12b81451d7a090a002c003003e001c34280010ca2006c01086ed0eae0c243f384d70012) (ReplayFast.packedGroup 2 0x2001c3b087d1001a000c008800700021f440a68761000a19ac2a6800b0d0a178400486bf0dee31542ac800f03f2243422a802b2292470a007c0030012004c007801480130014004800703120002009c0070002211c11a81ba8013000c00380010fa205343b08e3d00fe))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2704,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 Z778 112),Z3866,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1460,(R u121 Z2107 121)⟩,⟨⟨(R u7 Z285 7),(R u120 Z2835 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u91 Z942 91),Z3974,(R u91 Z942 91),(R u91 Z942 91)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R u112 Z2268 112)⟩,⟨⟨Z453,(R (R Z3209 u122 122) u125 125),Z453,Z453⟩,⟨(R u70 Z1089 70),Z4057,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,Z2401⟩,⟨⟨Z607,Z3470,Z607,Z607⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1921 6),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2739,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z828 65),Z3911,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1485 32),Z2156⟩,⟨⟨(R u71 Z312 71),(R u120 Z2887 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z983,Z3994,Z983,Z983⟩,(R u65 Z1676 65),Z2306⟩,⟨⟨(R u91 Z503 91),(R Z3261 u125 125),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u7 Z1124 7),Z4103,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1821 u44 44) u164 164),Z2424⟩,⟨⟨(R u6 Z642 6),Z3546,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1349 91),(R u7 Z1965 7),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2776 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z870,Z3933,Z870,Z870⟩,Z1514,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),(R u120 Z2908 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1013,Z4014,Z1013,Z1013⟩,Z1710,Z2336⟩,⟨⟨Z538,Z3322,Z538,Z538⟩,⟨Z1163,Z4123,Z1163,Z1163⟩,Z1847,(R u112 Z2482 112)⟩,⟨⟨(R u70 Z679 70),Z3642,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1387 32),(R u71 Z2000 71),Z2632⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2794 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z897,Z3952,Z897,Z897⟩,Z1549,Z2252⟩,⟨⟨Z417,(R (R Z3099 u122 122) u123 123),Z417,Z417⟩,⟨(R Z1053 u69 69),Z4036,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1744,Z2365⟩,⟨⟨Z569,Z3385,Z569,Z569⟩,⟨(R u121 Z1249 121),Z4151,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1884,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z720 71),Z3750,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,(R u57 Z2067 57),Z2682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z798 1),Z3897,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,Z2122⟩,⟨⟨(R u7 Z294 7),(R u120 Z2839 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z953,Z3978,Z953,Z953⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2277⟩,⟨⟨Z460,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z460,Z460⟩,⟨(R u70 Z1097 70),Z4062,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,(R u112 Z2410 112)⟩,⟨⟨Z613,Z3489,Z613,Z613⟩,Z1296,(R u70 Z1935 70),Z2568⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2748 u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z837 65),Z3917,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1490,Z2165⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z2892 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z989,Z3998,Z989,Z989⟩,(R u65 Z1684 65),Z2315⟩,⟨⟨(R u91 Z510 91),(R u120 Z3295 120),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u7 Z1130 7),Z4108,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1826,(R u112 Z2462 112)⟩,⟨⟨(R u6 Z651 6),Z3557,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1356 91),(R u7 Z1973 7),Z2610⟩⟩,⟨⟨⟨Z161,(R u120 Z2781 120),Z161,Z161⟩,⟨Z875,Z3937,Z875,Z875⟩,Z1526,Z2198⟩,⟨⟨(R u1 Z385 1),(R u57 Z2926 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1027 u5 5),Z4020,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1721,Z2348⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3328,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u120 Z1193 120),Z4129,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1851,(R u112 Z2486 112)⟩,⟨⟨(R u7 Z691 7),Z3661,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1391,Z2005,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2806,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z911,Z3958,Z911,Z911⟩,(R u91 Z1572 91),(R u112 Z2256 112)⟩,⟨⟨Z428,(R Z3104 u122 122),Z428,Z428⟩,⟨(R u6 Z1060 6),Z4041,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1749,(R u112 Z2369 112)⟩,⟨⟨Z576,Z3412,Z576,Z576⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4156,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1892,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z727 71),Z3757,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,(R u57 Z2076 57),(R u120 Z2686 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2724 u61 61) u181 181),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z806 1),Z3901,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1477 u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2844,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z972 u148 148),Z3982,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1649 1),Z2283⟩,⟨⟨Z469,(R (R (R Z3237 u59 59) u61 61) u191 191),Z469,Z469⟩,⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1795,(R u112 Z2414 112)⟩,⟨⟨Z622,Z3501,Z622,Z622⟩,Z1307,(R u70 Z1944 70),Z2577⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2753,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z849,Z3921,Z849,Z849⟩,(R u32 Z1494 32),(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u120 Z2899 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z995,Z4004,Z995,Z995⟩,Z1695,Z2324⟩,⟨⟨(R u91 Z519 91),(R u112 Z3302 112),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u71 Z1146 71),Z4113,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1832,(R u112 Z2467 112)⟩,⟨⟨(R u70 Z664 70),Z3602,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1369 91),(R u7 Z1978 7),(R (R Z2617 u52 52) u179 179)⟩⟩,⟨⟨⟨Z187,Z2785,Z187,Z187⟩,⟨Z882,Z3942,Z882,Z882⟩,(R Z1531 u96 96),Z2214⟩,⟨⟨(R u65 Z399 65),(R u121 Z2942 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1035,Z4025,Z1035,Z1035⟩,Z1727,(R u112 Z2356 112)⟩,⟨⟨Z559,Z3372,Z559,Z559⟩,⟨Z1216,Z4134,Z1216,Z1216⟩,Z1866,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z700 7),Z3689,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1395,(R u112 Z2042 112),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2820,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u91 Z926 91),Z3962,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1578 91),(R u112 Z2260 112)⟩,⟨⟨Z437,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z437,Z437⟩,⟨(R u6 Z1069 6),Z4046,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1758,Z2380⟩,⟨⟨Z580,Z3422,Z580,Z580⟩,⟨Z1269,Z4161,Z1269,Z1269⟩,(R Z1902 u69 69),(R u121 Z2532 121)⟩,⟨⟨Z735,Z3816,Z735,Z735⟩,Z1440,(R u57 Z2083 57),(R u120 Z2690 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2730,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z814 u145 145),Z3905,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1481,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z2849,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z977 u52 52) u148 148),Z3988,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R Z1661 u161 161),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z478,Z3257,Z478,Z478⟩,⟨(R u7 Z1116 7),Z4087,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,Z2419⟩,⟨⟨(R Z630 u69 69),Z3521,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1318 u122 122),(R u70 Z1950 70),Z2586⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2761,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z860,Z3927,Z860,Z860⟩,Z1500,Z2185⟩,⟨⟨Z368,(R u120 Z2903 120),Z368,Z368⟩,⟨Z1001,Z4010,Z1001,Z1001⟩,Z1701,(R Z2328 u125 125)⟩,⟨⟨Z529,Z3318,Z529,Z529⟩,⟨(R u71 Z1153 71),Z4118,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1837,(R u112 Z2473 112)⟩,⟨⟨(R u70 Z673 70),Z3632,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u91 Z1373 91) u123 123),(R u71 Z1993 71),Z2623⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2790 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z892,Z3946,Z892,Z892⟩,(R u32 Z1537 32),(R Z2221 u123 123)⟩,⟨⟨(R u65 Z408 65),Z3052,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1043,Z4030,Z1043,Z1043⟩,Z1736,Z2360⟩,⟨⟨Z564,Z3378,Z564,Z564⟩,⟨(R u57 Z1234 57),Z4139,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1876 u5 5),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z706 7),Z3743,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1409 91),(R u120 Z2049 120),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2829 u56 56),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u91 Z933 91),Z3968,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u32 Z1589 32),Z2264⟩,⟨⟨Z446,Z3204,Z446,Z446⟩,⟨(R u6 Z1076 6),Z4052,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1769,Z2395⟩,⟨⟨(R Z601 u5 5),Z3443,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1275,(R u6 Z1914 6),Z2548⟩,⟨⟨(R Z761 u48 48),Z3823,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1453 u61 61) u157 157),(R u121 Z2100 121),Z2697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2706,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z786 u96 96),Z3868,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1462,(R u121 Z2109 121)⟩,⟨⟨(R u7 Z286 7),(R u120 Z2836 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z947,Z3975,Z947,Z947⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2269⟩,⟨⟨Z454,(R Z3210 u122 122),Z454,Z454⟩,⟨(R u70 Z1091 70),Z4058,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,(R Z2404 u48 48)⟩,⟨⟨Z609,Z3472,Z609,Z609⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1923 6),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨Z35,Z2742,Z35,Z35⟩,⟨(R u65 Z830 65),Z3912,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,Z2158⟩,⟨⟨(R u71 Z313 71),(R u120 Z2888 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z984,Z3995,Z984,Z984⟩,(R u65 Z1679 65),Z2309⟩,⟨⟨Z504,(R (R Z3263 u123 123) u125 125),Z504,Z504⟩,⟨(R u7 Z1126 7),Z4104,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2425⟩,⟨⟨(R u6 Z644 6),Z3550,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1351 91),(R u7 Z1967 7),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2777 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z871,Z3934,Z871,Z871⟩,Z1516,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),(R u120 Z2909 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1019,Z4015,Z1019,Z1019⟩,Z1715,Z2337⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3323,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u32 Z1168 32),Z4125,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1848,(R u112 Z2483 112)⟩,⟨⟨Z682,Z3644,Z682,Z682⟩,(R u32 Z1388 32),(R u71 Z2002 71),Z2636⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2796,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z898,Z3955,Z898,Z898⟩,Z1550,Z2253⟩,⟨⟨Z421,(R (R Z3100 u122 122) u123 123),Z421,Z421⟩,⟨(R Z1054 u69 69),Z4037,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1745,(R u112 Z2366 112)⟩,⟨⟨Z570,Z3386,Z570,Z570⟩,⟨(R u121 Z1251 121),Z4152,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1886,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z721 71),Z3753,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1417,(R u57 Z2070 57),Z2683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z800 1),Z3898,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1471,Z2124⟩,⟨⟨(R u7 Z295 7),(R u120 Z2840 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z954,Z3979,Z954,Z954⟩,Z1640,Z2278⟩,⟨⟨Z463,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z463,Z463⟩,⟨(R u70 Z1099 70),Z4078,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,(R u112 Z2411 112)⟩,⟨⟨Z616,Z3491,Z616,Z616⟩,Z1300,(R u70 Z1938 70),Z2570⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2750 u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z840,Z3918,Z840,Z840⟩,Z1491,(R Z2166 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u120 Z2893 120),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z990,Z4001,Z990,Z990⟩,(R u65 Z1685 65),Z2317⟩,⟨⟨(R u91 Z512 91),(R u112 Z3296 112),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u71 Z1139 71),Z4110,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1827,(R u112 Z2463 112)⟩,⟨⟨(R u6 Z653 6),Z3559,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1359 91),(R u7 Z1974 7),Z2613⟩⟩,⟨⟨⟨Z162,(R u120 Z2782 120),Z162,Z162⟩,⟨Z876,Z3938,Z876,Z876⟩,(R Z1528 u96 96),Z2203⟩,⟨⟨(R u1 Z386 1),(R u57 Z2927 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1028 u5 5),Z4021,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1722,(R Z2351 u48 48)⟩,⟨⟨Z554,Z3351,Z554,Z554⟩,⟨(R u120 Z1196 120),Z4130,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1852,(R u112 Z2487 112)⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1392 32),Z2011,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2817,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z919 u27 27),Z3959,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u91 Z1573 91),Z2257⟩,⟨⟨Z431,Z3158,Z431,Z431⟩,⟨(R u6 Z1063 6),Z4042,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1751,(R u112 Z2371 112)⟩,⟨⟨Z577,Z3413,Z577,Z577⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4157,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1895,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z729 71),Z3810,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1429,(R u57 Z2078 57),Z2687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2725 u61 61) u181 181),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z808 1),Z3902,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1478 u125 125),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z301 71),Z2845,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z973 u52 52) u148 148),Z3983,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u1 Z1650 1),Z2289⟩,⟨⟨Z472,Z3245,Z472,Z472⟩,⟨Z1105,Z4083,Z1105,Z1105⟩,Z1796,(R u112 Z2415 112)⟩,⟨⟨Z625,Z3505,Z625,Z625⟩,Z1312,(R u70 Z1946 70),Z2579⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2758,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z854,Z3922,Z854,Z854⟩,(R u32 Z1496 32),Z2170⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u120 Z2900 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z998,Z4005,Z998,Z998⟩,Z1696,(R Z2325 u125 125)⟩,⟨⟨Z522,(R u120 (R u112 Z3304 112) 120),Z522,Z522⟩,⟨(R u71 Z1148 71),Z4114,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1833,(R u112 Z2468 112)⟩,⟨⟨(R u70 Z667 70),Z3603,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u91 Z1370 91) u123 123),(R Z1979 u167 167),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z188,Z2786,Z188,Z188⟩,⟨Z884,Z3943,Z884,Z884⟩,(R Z1533 u96 96),(R Z2217 u123 123)⟩,⟨⟨(R u65 Z402 65),(R u121 Z2943 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1037,Z4026,Z1037,Z1037⟩,Z1730,(R u112 Z2357 112)⟩,⟨⟨Z560,Z3373,Z560,Z560⟩,⟨(R u57 Z1223 57),Z4135,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1869,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z701 7),Z3690,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1403 91),(R u120 Z2043 120),Z2675⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2821,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z928,Z3965,Z928,Z928⟩,(R u91 Z1579 91),(R u112 Z2261 112)⟩,⟨⟨Z440,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z440,Z440⟩,⟨(R u6 Z1071 6),Z4047,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1760,Z2382⟩,⟨⟨Z590,Z3425,Z590,Z590⟩,⟨Z1271,Z4165,Z1271,Z1271⟩,(R Z1903 u69 69),Z2537⟩,⟨⟨Z739,Z3817,Z739,Z739⟩,(R (R Z1450 u61 61) u157 157),(R u121 Z2093 121),(R u120 Z2691 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z821 65),Z3906,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1482 32),Z2145⟩,⟨⟨(R u71 Z309 71),Z2850,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z978,Z3991,Z978,Z978⟩,(R u65 Z1670 65),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z481,(R (R Z3258 u123 123) u125 125),Z481,Z481⟩,⟨(R u7 Z1118 7),Z4088,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1803,Z2420⟩,⟨⟨Z633,Z3522,Z633,Z633⟩,(R Z1319 u122 122),(R u70 Z1951 70),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z863,Z3928,Z863,Z863⟩,Z1506,Z2188⟩,⟨⟨(R u1 Z370 1),(R u120 Z2904 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1002,Z4011,Z1002,Z1002⟩,Z1704,Z2329⟩,⟨⟨Z530,Z3319,Z530,Z530⟩,⟨(R u71 Z1155 71),Z4120,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1839,(R u112 Z2475 112)⟩,⟨⟨(R u70 Z674 70),Z3633,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R u91 Z1374 91) u123 123),(R u71 Z1994 71),Z2624⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2791 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z894,Z3947,Z894,Z894⟩,(R u32 Z1538 32),(R Z2222 u123 123)⟩,⟨⟨(R u65 Z409 65),Z3095,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1045,Z4031,Z1045,Z1045⟩,Z1741,Z2361⟩,⟨⟨Z565,Z3380,Z565,Z565⟩,⟨(R u57 Z1235 57),Z4147,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1880,(R u57 Z2503 57)⟩,⟨⟨(R Z709 u143 143),Z3745,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u91 Z1410 91),(R u120 (R u112 Z2051 112) 120),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2830 u56 56),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u91 Z935 91),Z3969,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u32 Z1590 32),Z2265⟩,⟨⟨Z448,(R (R Z3205 u122 122) u125 125),Z448,Z448⟩,⟨(R u6 Z1077 6),Z4053,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1772,Z2396⟩,⟨⟨(R Z602 u5 5),Z3445,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1277,(R u6 Z1915 6),Z2551⟩,⟨⟨Z766,Z3824,Z766,Z766⟩,(R (R Z1454 u61 61) u157 157),(R u121 Z2102 121),Z2700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2707,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z792,Z3895,Z792,Z792⟩,Z1465,Z2112⟩,⟨⟨(R u7 Z287 7),(R u120 Z2837 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z951,Z3976,Z951,Z951⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2273⟩,⟨⟨Z457,Z3211,Z457,Z457⟩,⟨(R u70 Z1093 70),Z4060,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,(R Z2406 u48 48)⟩,⟨⟨Z610,Z3475,Z610,Z610⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1924 6),(R (R Z2566 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2745,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z832 65),Z3915,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1487,Z2161⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z2890 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z986,Z3996,Z986,Z986⟩,(R u65 Z1681 65),Z2311⟩,⟨⟨(R u91 Z506 91),(R u120 Z3292 120),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u7 Z1127 7),Z4106,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2427⟩,⟨⟨(R u6 Z648 6),Z3553,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1353 91),(R u7 Z1968 7),Z2594⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2779 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z872,Z3935,Z872,Z872⟩,Z1517,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u1 Z382 1),(R u120 Z2910 120),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1022,Z4016,Z1022,Z1022⟩,Z1716,Z2339⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3325,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u32 Z1174 32),Z4126,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1849,(R u112 Z2484 112)⟩,⟨⟨Z686,Z3645,Z686,Z686⟩,Z1389,(R u71 Z2003 71),Z2639⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2797,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z902,Z3956,Z902,Z902⟩,(R Z1560 u27 27),(R u112 Z2254 112)⟩,⟨⟨Z424,(R (R Z3101 u122 122) u123 123),Z424,Z424⟩,⟨(R Z1055 u69 69),Z4038,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1746,(R u112 Z2367 112)⟩,⟨⟨Z574,Z3388,Z574,Z574⟩,⟨(R u121 Z1252 121),Z4153,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1889,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z723 71),Z3754,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,(R u57 Z2072 57),(R u120 Z2684 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2721 u61 61) u181 181),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z802 1),Z3899,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1475,Z2126⟩,⟨⟨(R u7 Z296 7),(R u120 Z2841 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z957,Z3980,Z957,Z957⟩,(R u1 Z1644 1),Z2280⟩,⟨⟨Z466,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z466,Z466⟩,⟨(R u70 Z1100 70),Z4079,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,(R u112 Z2412 112)⟩,⟨⟨Z618,Z3495,Z618,Z618⟩,Z1301,(R u70 Z1940 70),Z2571⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2751 u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z845,Z3919,Z845,Z845⟩,(R u32 Z1492 32),(R Z2167 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u120 Z2896 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z992,Z4002,Z992,Z992⟩,Z1687,Z2320⟩,⟨⟨Z513,(R u120 (R u112 Z3298 112) 120),Z513,Z513⟩,⟨(R u71 Z1142 71),Z4111,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,(R u112 Z2464 112)⟩,⟨⟨(R Z656 u142 142),Z3560,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u91 Z1360 91),(R u7 Z1976 7),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z163,(R u120 Z2783 120),Z163,Z163⟩,⟨Z878,Z3940,Z878,Z878⟩,(R Z1529 u96 96),Z2209⟩,⟨⟨(R Z391 u137 137),(R u57 Z2928 57),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1032,Z4022,Z1032,Z1032⟩,Z1724,(R Z2353 u48 48)⟩,⟨⟨Z556,Z3352,Z556,Z556⟩,⟨(R u120 Z1202 120),Z4131,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1860,Z2488⟩,⟨⟨(R u7 Z695 7),Z3668,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1393 32),(R (R Z2035 u48 48) u56 56),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2818,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z924 u27 27),Z3960,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1575,Z2258⟩,⟨⟨Z433,Z3178,Z433,Z433⟩,⟨(R u6 Z1065 6),Z4043,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1752,Z2372⟩,⟨⟨Z578,Z3415,Z578,Z578⟩,⟨(R u121 Z1260 121),Z4159,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1900 u69 69),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z730 71),Z3811,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1430,(R u57 Z2080 57),Z2688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2726 u61 61) u181 181),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z809 1),Z3903,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1479 u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z302 71),Z2846,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z975 u52 52) u148 148),Z3984,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u1 Z1653 1),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z473,Z3246,Z473,Z473⟩,⟨Z1110,Z4084,Z1110,Z1110⟩,Z1797,(R u112 Z2416 112)⟩,⟨⟨(R Z627 u69 69),Z3517,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1316,(R u70 Z1947 70),Z2580⟩⟩,⟨⟨⟨Z88,Z2759,Z88,Z88⟩,⟨Z856,Z3925,Z856,Z856⟩,(R u32 Z1497 32),Z2181⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u120 Z2901 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z999,Z4006,Z999,Z999⟩,Z1698,(R Z2326 u125 125)⟩,⟨⟨Z527,(R u120 (R u112 Z3307 112) 120),Z527,Z527⟩,⟨(R u71 Z1150 71),Z4116,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1834,(R u112 Z2469 112)⟩,⟨⟨(R u70 Z668 70),Z3611,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u91 Z1371 91) u123 123),(R u71 Z1988 71),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z189,Z2787,Z189,Z189⟩,⟨Z886,Z3944,Z886,Z886⟩,Z1534,(R Z2219 u123 123)⟩,⟨⟨(R u65 Z403 65),(R u121 Z2944 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1039,Z4027,Z1039,Z1039⟩,Z1731,(R u112 Z2358 112)⟩,⟨⟨Z561,Z3375,Z561,Z561⟩,⟨(R u57 Z1225 57),Z4137,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1874 u5 5),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z703 7),Z3696,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1404 91),(R u120 (R u112 Z2045 112) 120),Z2676⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2823,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u91 Z929 91),Z3966,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1584 u96 96),(R u112 Z2262 112)⟩,⟨⟨Z442,(R (R (R Z3183 u58 58) u61 61) u190 190),Z442,Z442⟩,⟨(R u6 Z1073 6),Z4049,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,Z2393⟩,⟨⟨Z596,Z3427,Z596,Z596⟩,⟨Z1272,Z4166,Z1272,Z1272⟩,Z1905,Z2541⟩,⟨⟨(R u32 Z745 32),Z3818,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1451 u61 61) u157 157),(R u121 Z2096 121),(R u120 Z2692 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2736,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z824 65),Z3907,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1483 32),Z2147⟩,⟨⟨(R u71 Z310 71),Z2858,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z979,Z3992,Z979,Z979⟩,(R u65 Z1673 65),Z2303⟩,⟨⟨(R Z495 u27 27),(R (R Z3259 u123 123) u125 125),(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u7 Z1120 7),Z4089,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1806,Z2421⟩,⟨⟨(R u6 Z638 6),Z3524,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1320 u122 122),Z1952,(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2770,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z866,Z3929,Z866,Z866⟩,Z1512,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),(R u120 Z2906 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1003,Z4012,Z1003,Z1003⟩,Z1705,Z2334⟩,⟨⟨Z532,Z3320,Z532,Z532⟩,⟨(R u71 Z1156 71),Z4121,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1842,(R u112 Z2478 112)⟩,⟨⟨(R u70 Z676 70),Z3635,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1375,(R u71 Z1997 71),Z2627⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2792 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z895,Z3948,Z895,Z895⟩,(R u32 Z1543 32),(R u112 Z2250 112)⟩,⟨⟨(R u65 Z411 65),Z3097,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1048,Z4032,Z1048,Z1048⟩,Z1742,Z2362⟩,⟨⟨Z566,Z3382,Z566,Z566⟩,⟨(R Z1237 u27 27),Z4148,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1881,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z714 71),Z3746,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1411 91),(R u120 (R u112 Z2054 112) 120),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2833 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z937,Z3970,Z937,Z937⟩,(R u32 Z1595 32),(R u112 Z2266 112)⟩,⟨⟨Z450,(R (R Z3206 u122 122) u125 125),Z450,Z450⟩,⟨(R Z1079 u150 150),Z4054,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1774,Z2398⟩,⟨⟨(R Z604 u5 5),Z3446,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1286,(R u6 Z1918 6),Z2560⟩,⟨⟨(R u112 Z769 112),Z3825,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1456,(R u121 Z2104 121),Z2701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z795 1),Z3896,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1466,Z2117⟩,⟨⟨(R u7 Z292 7),(R u120 Z2838 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z952,Z3977,Z952,Z952⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2276⟩,⟨⟨Z459,Z3231,Z459,Z459⟩,⟨(R u70 Z1095 70),Z4061,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,(R u112 Z2409 112)⟩,⟨⟨Z612,Z3488,Z612,Z612⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1925 6),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2747 u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z834 65),Z3916,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1488,(R Z2164 u122 122)⟩,⟨⟨Z315,(R u120 Z2891 120),Z315,Z315⟩,⟨Z988,Z3997,Z988,Z988⟩,(R u65 Z1682 65),Z2313⟩,⟨⟨Z507,(R u112 Z3293 112),Z507,Z507⟩,⟨(R u7 Z1129 7),Z4107,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2434⟩,⟨⟨(R u6 Z650 6),Z3555,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1354 91),(R u7 Z1971 7),Z2606⟩⟩,⟨⟨⟨Z141,(R u120 Z2780 120),Z141,Z141⟩,⟨Z873,Z3936,Z873,Z873⟩,Z1525,Z2197⟩,⟨⟨(R u1 Z383 1),(R u120 Z2911 120),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1025 u5 5),Z4018,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1718,Z2346⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3327,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R Z1186 u56 56),Z4127,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1850,(R u112 Z2485 112)⟩,⟨⟨(R u7 Z688 7),Z3651,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1390,(R u71 Z2004 71),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2804,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z905,Z3957,Z905,Z905⟩,(R u91 Z1571 91),(R u112 Z2255 112)⟩,⟨⟨Z425,(R (R Z3102 u122 122) u123 123),Z425,Z425⟩,⟨Z1057,Z4039,Z1057,Z1057⟩,Z1748,(R u112 Z2368 112)⟩,⟨⟨Z575,Z3390,Z575,Z575⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4155,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1890,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z726 71),Z3756,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1427 u96 96),(R u57 Z2074 57),(R u120 Z2685 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2722 u61 61) u181 181),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z804 1),Z3900,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1476 u125 125),Z2135⟩,⟨⟨(R u7 Z297 7),Z2843,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z963,Z3981,Z963,Z963⟩,(R u1 Z1647 1),Z2281⟩,⟨⟨Z468,(R (R (R Z3236 u59 59) u64 64) u191 191),Z468,Z468⟩,⟨(R u70 Z1102 70),Z4080,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1794,(R u112 Z2413 112)⟩,⟨⟨Z619,Z3500,Z619,Z619⟩,Z1306,(R u70 Z1941 70),Z2573⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2752 u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z847,Z3920,Z847,Z847⟩,(R u32 Z1493 32),(R Z2168 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u120 Z2897 120),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z994,Z4003,Z994,Z994⟩,Z1693,(R Z2323 u125 125)⟩,⟨⟨(R u91 Z516 91),(R u120 Z3301 120),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u71 Z1144 71),Z4112,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1829,(R u112 Z2466 112)⟩,⟨⟨(R u70 Z661 70),Z3561,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1365 91),(R u7 Z1977 7),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z164,Z2784,Z164,Z164⟩,⟨Z880,Z3941,Z880,Z880⟩,(R Z1530 u96 96),Z2211⟩,⟨⟨(R u65 Z396 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1034,Z4023,Z1034,Z1034⟩,Z1725,(R Z2355 u48 48)⟩,⟨⟨Z557,Z3353,Z557,Z557⟩,⟨(R Z1210 u96 96),Z4133,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1863,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z697 7),Z3670,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1394 32),Z2038,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2819,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z925,Z3961,Z925,Z925⟩,Z1576,Z2259⟩,⟨⟨Z434,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z434,Z434⟩,⟨(R u6 Z1067 6),Z4045,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1754,Z2374⟩,⟨⟨Z579,Z3417,Z579,Z579⟩,⟨(R u121 Z1261 121),Z4160,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1901 u69 69),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z732 71),Z3813,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1434,(R u57 Z2081 57),Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2727,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z811 1),Z3904,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1480 u125 125),(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),Z2847,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z976 u52 52) u148 148),Z3987,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u1 Z1655 1),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z474,Z3247,Z474,Z474⟩,⟨(R u7 Z1113 7),Z4085,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1798,(R u112 Z2418 112)⟩,⟨⟨(R Z628 u69 69),Z3519,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1317 u122 122),(R u70 Z1949 70),Z2583⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2760,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z858,Z3926,Z858,Z858⟩,Z1499,Z2183⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u120 Z2902 120),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1000,Z4009,Z1000,Z1000⟩,Z1699,(R Z2327 u125 125)⟩,⟨⟨Z528,Z3317,Z528,Z528⟩,⟨(R u71 Z1152 71),Z4117,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1836,(R u112 Z2472 112)⟩,⟨⟨(R u70 Z670 70),Z3613,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u91 Z1372 91) u123 123),(R u71 Z1991 71),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨Z190,Z2788,Z190,Z190⟩,⟨Z889,Z3945,Z889,Z889⟩,(R u32 Z1536 32),(R Z2220 u123 123)⟩,⟨⟨(R u65 Z405 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z4029,Z1041,Z1041⟩,Z1733,(R u112 Z2359 112)⟩,⟨⟨Z563,Z3376,Z563,Z563⟩,⟨(R u57 Z1226 57),Z4138,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1875 u5 5),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z704 7),Z3742,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u91 Z1405 91),(R u112 Z2048 112),Z2677⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2824,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z931,Z3967,Z931,Z931⟩,(R u32 Z1588 32),Z2263⟩,⟨⟨Z443,(R (R (R Z3184 u58 58) u64 64) u190 190),Z443,Z443⟩,⟨(R u6 Z1074 6),Z4051,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1768,Z2394⟩,⟨⟨Z599,Z3441,Z599,Z599⟩,⟨Z1274,Z4167,Z1274,Z1274⟩,(R u6 Z1912 6),Z2547⟩,⟨⟨(R u32 Z751 32),Z3820,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1452 u61 61) u157 157),(R u121 Z2098 121),Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z826 65),Z3908,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1484 32),Z2148⟩,⟨⟨(R u71 Z311 71),(R u120 Z2886 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z981,Z3993,Z981,Z981⟩,(R u65 Z1675 65),Z2304⟩,⟨⟨(R Z500 u27 27),(R (R Z3260 u123 123) u125 125),(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u7 Z1122 7),Z4102,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2422⟩,⟨⟨(R u6 Z641 6),Z3545,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1321 u122 122),Z1958,(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2771,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z868,Z3930,Z868,Z868⟩,Z1513,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),(R u120 Z2907 120),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1004,Z4013,Z1004,Z1004⟩,Z1707,Z2335⟩,⟨⟨Z535,Z3321,Z535,Z535⟩,⟨Z1158,Z4122,Z1158,Z1158⟩,Z1846,(R u112 Z2480 112)⟩,⟨⟨(R u70 Z677 70),Z3641,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1386 32),(R u71 Z1999 71),Z2630⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 Z2793 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z896,Z3951,Z896,Z896⟩,(R u32 Z1544 32),Z2251⟩,⟨⟨(R u65 Z412 65),Z3098,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1051 u69 69),Z4034,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1743,Z2363⟩,⟨⟨Z567,Z3384,Z567,Z567⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4150,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1883,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z717 71),Z3749,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,Z2064,Z2681⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2834 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u91 Z939 91),Z3973,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u32 Z1601 32),(R u112 Z2267 112)⟩,⟨⟨Z451,(R (R Z3207 u122 122) u125 125),Z451,Z451⟩,⟨(R u70 Z1086 70),Z4056,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,Z2399⟩,⟨⟨(R Z605 u5 5),Z3469,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1920 6),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u112 Z772 112),Z3854,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1457,(R u121 Z2106 121),Z2703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
